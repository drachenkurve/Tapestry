use super::*;

// The distinct edges of the search, grouped by the state they leave.
#[derive(Default)]
pub(super) struct Edges {
    // Where the edges of each group of states start in `to`.
    pub(super) start: Vec<usize>,
    // How many edges each state has: at most one to every state, so 32 bits hold it.
    pub(super) count: Vec<u32>,
    // The state an edge leads to, with `SURE` set when it exists for every real state behind the abstract one.
    // An array holds at most 2^63 - 1 bytes, which is 2^61 - 1 edges.
    pub(super) to: Vec<u32>,
    // The edges of a state with many choices while they are sorted: the next state, `SURE` or 0, and the place first met; kept so its memory is reused.
    pub(super) sorting: Vec<(u32, u32, u32)>,
}

pub(super) const SURE: u32 = 1 << 31;

// States gone through between two questions whether to go on.
pub(super) const BLOCK: usize = 1 << 16;

// Witnesses replayed between two such questions.
pub(super) const WITNESSES: usize = 1 << 10;

// States that share one place in `Edges::start`; the counts before a state in its group are added up to find its own.
pub(super) const GROUP: usize = 16;

// From here on, sorting the edges of a state is faster than comparing each with the others.
pub(super) const MANY_CHOICES: usize = 32;

impl Edges {
    // The edges of the next state.
    pub(super) fn add(&mut self, choices: &Choices) {
        let first = self.to.len();
        let edges = choices.iter().filter_map(|(_, sure, next)| {
            next.as_ref()
                .ok()
                .map(|&next| (next as u32, if *sure { SURE } else { 0 }))
        });
        // Many rules can lead to the same next state; the loop check needs each pair once, sure if any of them is.
        // Each goes where it was first met, however many choices there are, so a trace does not change with their number.
        if choices.len() > MANY_CHOICES {
            let mut sorting = std::mem::take(&mut self.sorting);
            sorting.clear();
            sorting.extend(
                edges
                    .enumerate()
                    .map(|(place, (next, sure))| (next, sure, place as u32)),
            );
            sorting.sort_unstable_by_key(|&(next, _, place)| (next, place));
            sorting.dedup_by(|later, kept| {
                let same = later.0 == kept.0;
                kept.1 |= if same { later.1 } else { 0 };
                same
            });
            sorting.sort_unstable_by_key(|&(_, _, place)| place);
            self.to
                .extend(sorting.iter().map(|&(next, sure, _)| next | sure));
            self.sorting = sorting;
            self.finish(first);
            return;
        }

        for (next, sure) in edges {
            match self.to[first..].iter_mut().find(|to| **to & !SURE == next) {
                Some(to) => *to |= sure,
                None => self.to.push(next | sure),
            }
        }

        self.finish(first);
    }

    // The next state has the edges from `first` on.
    pub(super) fn finish(&mut self, first: usize) {
        self.push(first, (self.to.len() - first) as u32);
    }

    pub(super) fn push(&mut self, first: usize, count: u32) {
        if self.count.len().is_multiple_of(GROUP) {
            self.start.push(first);
        }

        self.count.push(count);
    }

    // Adds the edges of the states after these.
    pub(super) fn join(&mut self, later: &Edges) {
        let mut first = self.to.len();
        self.to.extend_from_slice(&later.to);
        for &count in &later.count {
            self.push(first, count);
            first += count as usize;
        }
    }

    pub(super) fn of(&self, state: usize) -> &[u32] {
        let group = state / GROUP;
        let start = self.start[group]
            + self.count[group * GROUP..state]
                .iter()
                .map(|&count| count as usize)
                .sum::<usize>();
        &self.to[start..start + self.count[state] as usize]
    }

    // Which states can reach a terminal one, by any edge or only by sure ones.
    // What it gives once `stop` calls it off means nothing; the caller asks too.
    pub(super) fn can_stop(
        &self,
        terminal: &[bool],
        only_sure: bool,
        back: &Back,
        stop: &Stop,
    ) -> Vec<bool> {
        let follows = |to: u32| !only_sure || to & SURE != 0;
        let mut can_stop = terminal.to_vec();
        // Most edges lead to a state found later, so one pass from the back settles nearly every story.
        for state in (0..terminal.len()).rev() {
            if state.is_multiple_of(BLOCK) && stop(0) {
                return can_stop;
            }

            can_stop[state] = can_stop[state]
                || self
                    .of(state)
                    .iter()
                    .any(|&to| follows(to) && can_stop[(to & !SURE) as usize]);
        }

        if can_stop.iter().all(|&stops| stops) {
            return can_stop;
        }

        // The rest needs the edges by the state they lead to.
        let Some((start, back)) = back.get(self, terminal.len(), only_sure, stop) else {
            return can_stop;
        };

        let mut queue: Vec<usize> = (0..terminal.len()).filter(|&i| can_stop[i]).collect();
        let mut done = 0usize;
        while let Some(state) = queue.pop() {
            done += 1;
            if done.is_multiple_of(BLOCK) && stop(0) {
                return can_stop;
            }

            for &previous in &back[start[state]..start[state + 1]] {
                if !can_stop[previous as usize] {
                    can_stop[previous as usize] = true;
                    queue.push(previous as usize);
                }
            }
        }

        can_stop
    }

    // The states each edge comes from, by the state it leads to: those of state `s` are `back[start[s]..start[s + 1]]`.
    // None once `stop` calls it off.
    pub(super) fn back(
        &self,
        states: usize,
        follows: impl Fn(u32) -> bool,
        stop: &Stop,
    ) -> Option<(Vec<usize>, Vec<u32>)> {
        // First where those of each state end; every one put in place moves that back, down to where they start.
        let mut start = vec![0usize; states + 1];
        for from in 0..states {
            if from.is_multiple_of(BLOCK) && stop(0) {
                return None;
            }

            self.of(from)
                .iter()
                .filter(|to| follows(**to))
                .for_each(|to| start[(to & !SURE) as usize] += 1);
        }

        for i in 0..states {
            start[i + 1] += start[i];
        }

        let mut back = vec![0u32; start[states]];
        for from in 0..states {
            if from.is_multiple_of(BLOCK) && stop(0) {
                return None;
            }

            for to in self.of(from).iter().filter(|to| follows(**to)) {
                let place = &mut start[(to & !SURE) as usize];
                *place -= 1;
                back[*place] = from as u32;
            }
        }

        Some((start, back))
    }

    // Which states every play from them takes to a target, without ending or going around forever on the way.
    // What it gives once `stop` calls it off means nothing; the caller asks too.
    pub(super) fn inevitable(&self, target: &[bool], back: &Back, stop: &Stop) -> Vec<bool> {
        let mut inevitable = target.to_vec();
        let Some((start, back)) = back.get(self, target.len(), false, stop) else {
            return inevitable;
        };

        // How many edges of each state still lead to one not known to get there; at 0 it gets there too.
        let mut left = self.count.clone();
        let mut queue: Vec<usize> = (0..target.len()).filter(|&i| target[i]).collect();
        let mut done = 0usize;
        while let Some(state) = queue.pop() {
            done += 1;
            if done.is_multiple_of(BLOCK) && stop(0) {
                return inevitable;
            }

            for &previous in &back[start[state]..start[state + 1]] {
                let previous = previous as usize;
                if !inevitable[previous] {
                    left[previous] -= 1;
                    if left[previous] == 0 {
                        inevitable[previous] = true;
                        queue.push(previous);
                    }
                }
            }
        }

        inevitable
    }
}

// The edges by the state they lead to, all of them and only the sure ones, each built the first time it is needed.
#[derive(Default)]
pub(super) struct Back {
    pub(super) all: std::cell::OnceCell<Option<(Vec<usize>, Vec<u32>)>>,
    pub(super) sure: std::cell::OnceCell<Option<(Vec<usize>, Vec<u32>)>>,
}

impl Back {
    pub(super) fn get(
        &self,
        edges: &Edges,
        states: usize,
        only_sure: bool,
        stop: &Stop,
    ) -> Option<&(Vec<usize>, Vec<u32>)> {
        let cell = if only_sure { &self.sure } else { &self.all };
        cell.get_or_init(|| edges.back(states, |to| !only_sure || to & SURE != 0, stop))
            .as_ref()
    }
}
