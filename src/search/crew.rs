use super::*;

pub fn default_threads() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}

// More threads than processors would only wait for one.
pub fn usable_threads(threads: usize) -> usize {
    threads.clamp(1, default_threads())
}

// Items that threads take one by one, each by the next number, with no lock between them.
pub(super) struct Taken<'a, T, W> {
    pub(super) next: AtomicUsize,
    pub(super) first: *mut T,
    pub(super) count: usize,
    pub(super) work: &'a W,
}

// SAFETY: every number is given out once, so no two threads have the same item.
unsafe impl<T: Send, W: Sync> Sync for Taken<'_, T, W> {}

impl<'a, T: Send, W: Fn(usize, &mut T) + Sync> Taken<'a, T, W> {
    pub(super) fn new(items: &'a mut [T], work: &'a W) -> Self {
        Taken {
            next: AtomicUsize::new(0),
            first: items.as_mut_ptr(),
            count: items.len(),
            work,
        }
    }

    // Works on the items that are left, until none is.
    pub(super) fn run(&self) {
        loop {
            let i = self.next.fetch_add(1, Ordering::Relaxed);
            if i >= self.count {
                break;
            }

            // SAFETY: `i` is below the length, and only this thread got it.
            (self.work)(i, unsafe { &mut *self.first.add(i) });
        }
    }
}

// Runs `work` on every item, on as many threads as there are items; if the system gives fewer, those do the rest too.
pub fn on_threads<T: Send>(items: &mut [T], work: impl Fn(usize, &mut T) + Sync) {
    let threads = items.len();
    let taken = Taken::new(items, &work);
    std::thread::scope(|scope| {
        for _ in 1..threads {
            if std::thread::Builder::new()
                .spawn_scoped(scope, || taken.run())
                .is_err()
            {
                break;
            }
        }

        taken.run();
    });
}

pub(super) type Job<'a> = &'a (dyn Fn() + Sync);

// Threads that stay for a whole search and do one job after another, with no lock between them.
// Making threads for every step of a batch would take as long as a small batch itself.
pub(super) struct Crew {
    // The job of the round, as a pointer of one word.
    pub(super) job: AtomicPtr<Job<'static>>,
    // The number of the round, and in its low bits how many of the workers it is for.
    pub(super) round: AtomicU64,
    // The workers that are not done with the round.
    pub(super) left: AtomicUsize,
    pub(super) quit: AtomicBool,
    // Whether a worker panicked in a job.
    pub(super) failed: AtomicBool,
    pub(super) caller: Thread,
    pub(super) workers: OnceLock<Vec<Thread>>,
}

// A waiting thread looks this many times before it sleeps: the steps of a batch follow each other at once.
// With 20,000 a search on every processor took 6% longer, and with 200,000 up to twice as long.
pub(super) const LOOKS: u32 = 2_000;

// The low bits of a round hold a number of workers.
pub(super) const WORKERS: u64 = 1 << 16;

// Stops the workers when the search ends, also by a panic.
pub(super) struct Dismiss<'a>(pub(super) &'a Crew);

impl Drop for Dismiss<'_> {
    fn drop(&mut self) {
        self.0.quit.store(true, Ordering::Release);
        self.0.workers().iter().for_each(Thread::unpark);
    }
}

impl Crew {
    pub(super) fn new() -> Self {
        Crew {
            job: AtomicPtr::new(std::ptr::null_mut()),
            round: AtomicU64::new(0),
            left: AtomicUsize::new(0),
            quit: AtomicBool::new(false),
            failed: AtomicBool::new(false),
            caller: std::thread::current(),
            workers: OnceLock::new(),
        }
    }

    pub(super) fn workers(&self) -> &[Thread] {
        self.workers.get().map_or(&[], Vec::as_slice)
    }

    // Waits until `done` holds: looking first, because the wait is mostly short, then asleep until another thread wakes it.
    pub(super) fn wait(done: impl Fn() -> bool) {
        let mut looks = 0;
        while !done() {
            if looks < LOOKS {
                looks += 1;
                std::hint::spin_loop();
            } else {
                std::thread::park();
            }
        }
    }

    // What the worker with this number does until the search ends.
    pub(super) fn work(&self, number: u64) {
        let mut seen = 0;
        loop {
            Self::wait(|| {
                self.round.load(Ordering::Acquire) != seen || self.quit.load(Ordering::Acquire)
            });
            let round = self.round.load(Ordering::Acquire);
            if round == seen {
                return;
            }

            seen = round;
            if number >= round % WORKERS {
                continue;
            }

            // SAFETY: `run` keeps the job alive until every worker of the round is done with it.
            let job: Job = unsafe { *self.job.load(Ordering::Acquire) };
            if catch_unwind(AssertUnwindSafe(job)).is_err() {
                self.failed.store(true, Ordering::Release);
            }

            if self.left.fetch_sub(1, Ordering::AcqRel) == 1 {
                self.caller.unpark();
            }
        }
    }

    // Runs `job` on this thread and on that many workers, and comes back when all are done.
    pub(super) fn run(&self, workers: usize, job: Job) {
        let woken = &self.workers()[..workers];
        // SAFETY: only the lifetime changes, and no worker has the job any more when this returns.
        let kept = unsafe { std::mem::transmute::<Job<'_>, Job<'static>>(job) };
        self.left.store(woken.len(), Ordering::Release);
        self.job
            .store(std::ptr::from_ref(&kept).cast_mut(), Ordering::Release);
        self.round.store(
            (self.round.load(Ordering::Relaxed) / WORKERS + 1) * WORKERS + woken.len() as u64,
            Ordering::Release,
        );
        woken.iter().for_each(Thread::unpark);
        let own = catch_unwind(AssertUnwindSafe(job));
        Self::wait(|| self.left.load(Ordering::Acquire) == 0);
        if let Err(panic) = own {
            resume_unwind(panic);
        }

        assert!(
            !self.failed.load(Ordering::Acquire),
            "a search thread panicked"
        );
    }

    // Runs `work` on every item; each thread takes the next one that is left, so none waits for a slower one.
    pub(super) fn each<T: Send>(&self, items: &mut [T], work: impl Fn(usize, &mut T) + Sync) {
        let workers = self.workers().len().min(items.len().saturating_sub(1));
        let taken = Taken::new(items, &work);
        if workers == 0 {
            return taken.run();
        }

        self.run(workers, &|| taken.run());
    }
}

// Where a choice leads: to a state that had a number, or to one of the thread's finds.
#[derive(Clone, Copy)]
pub(super) enum Next {
    Known(usize),
    Found(u32),
}
