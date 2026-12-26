use super::*;

// The steps that have a place of their own, each with where it is written.
pub type Placed = Vec<(usize, Span)>;

// What is known where steps are worked out: the running number, the answer and the numbers put aside.
// A skip copies it, so the numbers put aside are shared until one way changes them; the kept values are told apart by a `Mark`.
#[derive(Clone)]
pub(super) struct Known {
    pub(super) number: Option<i64>,
    pub(super) answer: Option<bool>,
    pub(super) saved: Saved,
}

impl Known {
    // What two ways into one step both know; None if they put aside different counts, which written steps never do.
    pub(super) fn meet(mut self, other: &Known) -> Option<Known> {
        if self.number != other.number {
            self.number = None;
        }

        if self.answer != other.answer {
            self.answer = None;
        }

        self.saved = self.saved.meet(&other.saved)?;
        Some(self)
    }
}

// The kept values known on the way being worked out, with every change to them in order.
// A way that left before is told by how many changes there were then, so a skip copies nothing and a meeting looks only at what changed since.
#[derive(Default)]
pub(super) struct Kept {
    pub(super) values: HashMap<u32, i64>,
    // Each change: the place and what it held before.
    pub(super) changes: Vec<(u32, Option<i64>)>,
    // Where the changes of each place are, in order.
    pub(super) changed_at: HashMap<u32, Vec<usize>>,
}

// The kept values of a way that left: those known after the first `at` changes, less the places in `unknown`.
#[derive(Default)]
pub(super) struct Mark {
    pub(super) at: usize,
    pub(super) unknown: HashSet<u32>,
}

impl Kept {
    pub(super) fn get(&self, place: u32) -> Option<i64> {
        self.values.get(&place).copied()
    }

    // What a kept place holds from now on, known or not.
    pub(super) fn know(&mut self, place: u32, value: Option<i64>) {
        let before = self.get(place);
        if before == value {
            return;
        }

        self.changed_at
            .entry(place)
            .or_default()
            .push(self.changes.len());
        self.changes.push((place, before));
        match value {
            Some(value) => self.values.insert(place, value),
            None => self.values.remove(&place),
        };
    }

    pub(super) fn mark(&self) -> Mark {
        Mark {
            at: self.changes.len(),
            unknown: HashSet::new(),
        }
    }

    // What a place held after the first `at` changes.
    pub(super) fn held(&self, place: u32, at: usize) -> Option<i64> {
        let changed = self
            .changed_at
            .get(&place)
            .and_then(|changed| changed.get(changed.partition_point(|&change| change < at)));
        match changed {
            Some(&change) => self.changes[change].1,
            None => self.get(place),
        }
    }

    // The places that held other values after the first `from` changes than after the first `to`.
    pub(super) fn differ(&self, from: usize, to: usize) -> Vec<u32> {
        self.changes[from..to]
            .iter()
            .map(|&(place, _)| place)
            .filter(|&place| self.held(place, from) != self.held(place, to))
            .collect()
    }

    // The way being worked out meets a way that left: what they hold differently is unknown from here on.
    pub(super) fn meet(&mut self, mark: &Mark) {
        for place in self.differ(mark.at, self.changes.len()) {
            self.know(place, None);
        }

        for &place in &mark.unknown {
            self.know(place, None);
        }
    }

    // The way being worked out goes on as a way that left.
    pub(super) fn restore(&mut self, mark: &Mark) {
        let back: Vec<(u32, Option<i64>)> = self.changes[mark.at..]
            .iter()
            .map(|&(place, _)| (place, self.held(place, mark.at)))
            .collect();
        for (place, value) in back {
            self.know(place, value);
        }

        for &place in &mark.unknown {
            self.know(place, None);
        }
    }

    // What two ways that left both know, as the later one less what changed between them.
    // The places unknown go into the larger set, so many ways to one step cost as many as their changes.
    pub(super) fn join(&self, first: Mark, second: Mark) -> Mark {
        let (earlier, later) = if first.at <= second.at {
            (first, second)
        } else {
            (second, first)
        };
        let (mut unknown, other) = if earlier.unknown.len() >= later.unknown.len() {
            (earlier.unknown, later.unknown)
        } else {
            (later.unknown, earlier.unknown)
        };
        unknown.extend(other);
        unknown.extend(self.differ(earlier.at, later.at));
        Mark {
            at: later.at,
            unknown,
        }
    }
}

// The numbers put aside, the last one first; the ones below are shared by every way that put the same ones aside.
#[derive(Clone, Default)]
pub(super) struct Saved(Option<Rc<Put>>);

pub(super) struct Put {
    pub(super) value: Option<i64>,
    pub(super) count: usize,
    pub(super) below: Saved,
}

impl Saved {
    pub(super) fn count(&self) -> usize {
        self.0.as_ref().map_or(0, |put| put.count)
    }

    pub(super) fn push(&mut self, value: Option<i64>) {
        let count = self.count() + 1;
        let below = std::mem::take(self);
        *self = Saved(Some(Rc::new(Put {
            value,
            count,
            below,
        })));
    }

    pub(super) fn pop(&mut self) -> Option<Option<i64>> {
        let put = self.0.take()?;
        let (value, below) = match Rc::try_unwrap(put) {
            Ok(mut put) => (put.value, std::mem::take(&mut put.below)),
            Err(shared) => (shared.value, shared.below.clone()),
        };
        *self = below;
        Some(value)
    }

    // What two ways both put aside: the same down to where they share it, and unknown where they differ above that.
    pub(super) fn meet(&self, other: &Saved) -> Option<Saved> {
        if self.count() != other.count() {
            return None;
        }

        let (mut mine, mut theirs) = (self.clone(), other.clone());
        let mut above = Vec::new();
        while let (Some(a), Some(b)) = (&mine.0, &theirs.0) {
            if Rc::ptr_eq(a, b) {
                break;
            }

            above.push(if a.value == b.value { a.value } else { None });
            let (next_mine, next_theirs) = (a.below.clone(), b.below.clone());
            (mine, theirs) = (next_mine, next_theirs);
        }

        for value in above.into_iter().rev() {
            mine.push(value);
        }

        Some(mine)
    }
}

// A long row of numbers put aside is taken apart from a list, not by one drop inside another.
impl Drop for Saved {
    fn drop(&mut self) {
        let mut left = self.0.take();
        while let Some(put) = left {
            left = match Rc::try_unwrap(put) {
                Ok(mut put) => put.below.0.take(),
                Err(_) => None,
            };
        }
    }
}
