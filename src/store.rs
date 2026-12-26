use std::hash::Hasher;

use crate::model::{Model, State, Variable};

mod shard;
mod stored;

pub use shard::*;
pub use stored::*;

// FxHash: states come from our own model, so a fast non-keyed hash is enough.
#[derive(Default, Clone, Copy)]
pub struct FxHasher(u64);

impl Hasher for FxHasher {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(5) ^ value).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }

    fn write_i64(&mut self, value: i64) {
        self.write_u64(value as u64);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

// A set of numbers below some bound, one bit each.
#[derive(Clone, Default)]
pub struct Bits(Vec<u64>);

impl Bits {
    pub fn new(bound: usize) -> Self {
        Bits(vec![0; bound.div_ceil(64)])
    }

    pub fn insert(&mut self, number: usize) {
        self.0[number / 64] |= 1 << (number % 64);
    }

    // The same, and true if the number was not in yet.
    pub fn add(&mut self, number: usize) -> bool {
        let (word, bit) = (&mut self.0[number / 64], 1 << (number % 64));
        let new = *word & bit == 0;
        *word |= bit;
        new
    }

    // Adds every number of `other` that is not in `except`; true if any of them is new.
    pub fn join_except(&mut self, other: &Bits, except: &Bits) -> bool {
        let mut grown = 0;
        for ((word, more), out) in self.0.iter_mut().zip(&other.0).zip(&except.0) {
            let more = more & !out;
            grown |= more & !*word;
            *word |= more;
        }

        grown != 0
    }

    // Adds every number of `other`; true if any of them is new.
    pub fn join(&mut self, other: &Bits) -> bool {
        let mut grown = 0;
        for (word, more) in self.0.iter_mut().zip(&other.0) {
            grown |= more & !*word;
            *word |= more;
        }

        grown != 0
    }

    // The numbers below `bound` that are not in the set.
    pub fn others(mut self, bound: usize) -> Bits {
        self.0.iter_mut().for_each(|word| *word = !*word);
        if !bound.is_multiple_of(64)
            && let Some(last) = self.0.last_mut()
        {
            *last &= (1 << (bound % 64)) - 1;
        }

        self
    }

    pub fn iter(&self) -> impl Iterator<Item = usize> {
        self.0.iter().enumerate().flat_map(|(i, &word)| {
            let mut left = word;
            std::iter::from_fn(move || {
                let bit = (left != 0).then(|| left.trailing_zeros() as usize)?;
                left &= left - 1;
                Some(i * 64 + bit)
            })
        })
    }
}

// Where one value sits in a packed state: from bit `shift` of a word, and on into the next one if it does not fit.
// An `int` has at most 32 bits, so two words always hold it.
struct Field {
    min: i64,
    word: usize,
    shift: u32,
    mask: u64,
}

impl Field {
    fn value(&self, packed: &[u32]) -> i64 {
        let word = |at: usize| u64::from(packed.get(at).copied().unwrap_or(0));
        self.min + ((word(self.word) | word(self.word + 1) << 32) >> self.shift & self.mask) as i64
    }
}

// The bytes a vector holds, used or not.
pub fn held<T>(vector: &Vec<T>) -> usize {
    vector.capacity() * std::mem::size_of::<T>()
}

// The states, for reading while the shards change.
#[derive(Clone, Copy)]
pub struct Reader<'a>(&'a Stored);

impl Reader<'_> {
    pub fn read(&self, at: usize, state: &mut State) {
        self.0.read(at, state);
    }
}

fn stages(model: &Model) -> (i64, i64) {
    (0, model.stages.len() as i64 - 1)
}

// Distinct states, numbered in the order they are added.
// Threads add many at once in three steps: `Shard::claim` settles, in each shard on its own, which finds are new;
// `append` stores those in the order of their numbers; `Shard::number` puts the numbers in the tables.
pub struct States {
    stored: Stored,
    shards: Vec<Shard>,
    bits: u32,
}

impl States {
    // A masked variable always has its start value, so it takes no bits.
    pub fn new(model: &Model, mask: &[bool]) -> Self {
        let range = |(v, &masked): (&Variable, &bool)| {
            if masked {
                (v.initial, v.initial)
            } else {
                (v.min, v.max)
            }
        };
        Self::with_ranges(
            std::iter::once(stages(model)).chain(model.variables.iter().zip(mask).map(range)),
        )
    }

    // For states that hold only the stage and some of the variables.
    pub fn of(model: &Model, variables: impl Iterator<Item = usize>) -> Self {
        Self::with_ranges(
            std::iter::once(stages(model))
                .chain(variables.map(|v| (model.variables[v].min, model.variables[v].max))),
        )
    }

    pub fn with_ranges(ranges: impl Iterator<Item = (i64, i64)>) -> Self {
        States {
            stored: Stored::new(ranges),
            shards: vec![Shard::default()],
            bits: 0,
        }
    }

    // The same with `count` shards, a power of two, for that many threads adding at once.
    pub fn sharded(mut self, count: usize) -> Self {
        assert!(count.is_power_of_two() && self.len() == 0);
        self.bits = count.trailing_zeros();
        self.shards = (0..count)
            .map(|_| Shard {
                bits: self.bits,
                ..Shard::default()
            })
            .collect();
        self
    }

    pub fn shards(&self) -> usize {
        self.shards.len()
    }

    pub fn shard_of(&self, hash: u64) -> usize {
        shard_of(hash, self.bits)
    }

    pub fn len(&self) -> usize {
        self.stored.count
    }

    // The bytes of the stored states, and of the tables that look them up.
    pub fn bytes(&self) -> (usize, usize) {
        (
            self.stored.bytes(),
            self.shards
                .iter()
                .map(|shard| held(&shard.table) + held(&shard.new))
                .sum(),
        )
    }

    pub fn get(&self, at: usize) -> State {
        let mut state = State::new();
        self.read(at, &mut state);
        state
    }

    // `get` into a state that is already there.
    pub fn read(&self, at: usize, state: &mut State) {
        self.stored.read(at, state);
    }

    pub fn read_front(&self, at: usize, state: &mut [i64]) {
        self.stored.read_front(at, state);
    }

    // The values of a state: the stage and the variables.
    pub fn width(&self) -> usize {
        self.stored.fields.len()
    }

    // `state` as it is stored, for `find` and `add`.
    pub fn pack(&self, state: &State, packed: &mut Vec<u32>) {
        self.stored.pack(state, packed);
    }

    // One value of a state: the stage is the first, the variables follow.
    pub fn value(&self, at: usize, place: usize) -> i64 {
        self.stored.fields[place].value(self.stored.packed_at(at))
    }

    // Words in a packed state.
    pub fn size(&self) -> usize {
        self.stored.size
    }

    // The number of a packed state with this hash.
    pub fn find(&self, hash: u64, packed: &[u32]) -> Option<usize> {
        let shard = &self.shards[self.shard_of(hash)];
        if shard.table.is_empty() {
            return None;
        }

        shard.slot(&self.stored, hash, packed).ok()
    }

    // Asks for the slot that `find` reads first for this hash.
    pub fn expect(&self, hash: u64) {
        self.shards[self.shard_of(hash)].expect(hash);
    }

    // Asks for the state that `find` compares with first; the slot should be there by now.
    pub fn expect_state(&self, hash: u64) {
        let shard = &self.shards[self.shard_of(hash)];
        if shard.table.is_empty() {
            return;
        }

        let number = shard.table[shard.first_slot(hash)];
        if number != 0 && number & NEW == 0 {
            expect(&self.stored.packed_at(number as usize - 1)[0]);
        }
    }

    // Adds one packed state, unless it is there already.
    pub fn add(&mut self, packed: &[u32]) {
        let hash = hash(packed);
        let shard_of = self.shard_of(hash);
        let shard = &mut self.shards[shard_of];
        shard.make_room(Reader(&self.stored), 1);
        if let Err(slot) = shard.slot(&self.stored, hash, packed) {
            self.stored.append(packed);
            shard.count += 1;
            shard.table[slot] = self.stored.count as u32;
        }
    }

    // Adds every state of `other`, which holds the same variables.
    pub fn join(&mut self, other: &States) {
        (0..other.len()).for_each(|at| self.add(other.stored.packed_at(at)));
    }

    pub fn append(&mut self, packed: &[u32]) {
        self.stored.append(packed);
        assert!(
            self.stored.count < NEW as usize,
            "the state limit fits in 31 bits"
        );
    }

    pub fn split(&mut self) -> (&mut [Shard], Reader<'_>) {
        (&mut self.shards, Reader(&self.stored))
    }
}
