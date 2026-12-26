use std::hash::Hasher;

use crate::model::{Model, State, Variable};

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

// Rows of values, by number, each taking only the bits its values need, with no gaps between them.
pub struct Stored {
    fields: Vec<Field>,
    // Words per row.
    size: usize,
    count: usize,
    // Fixed blocks instead of one growing array, which would be copied, and held twice, each time it grows.
    blocks: Vec<Vec<u32>>,
}

const BLOCK_STATES: usize = 1 << 14;

impl Stored {
    // For rows of values that each stay in a range.
    pub fn new(ranges: impl Iterator<Item = (i64, i64)>) -> Self {
        let mut used = 0;
        let fields: Vec<Field> = ranges
            .map(|(min, max)| {
                let bits = 64 - ((max - min) as u64).leading_zeros();
                let field = Field {
                    min,
                    word: (used / 32) as usize,
                    shift: used % 32,
                    mask: (1 << bits) - 1,
                };
                used += bits;
                field
            })
            .collect();
        Stored {
            fields,
            size: (used as usize).div_ceil(32).max(1),
            count: 0,
            blocks: Vec::new(),
        }
    }

    // Words per row.
    pub fn size(&self) -> usize {
        self.size
    }

    pub fn bytes(&self) -> usize {
        held(&self.blocks) + self.blocks.iter().map(held).sum::<usize>()
    }

    pub fn read(&self, at: usize, values: &mut Vec<i64>) {
        let packed = self.packed_at(at);
        values.clear();
        values.extend(self.fields.iter().map(|f| f.value(packed)));
    }

    // The same into the front of a row at least as long, leaving what comes after as it was.
    pub fn read_front(&self, at: usize, values: &mut [i64]) {
        let packed = self.packed_at(at);
        values
            .iter_mut()
            .zip(&self.fields)
            .for_each(|(value, field)| *value = field.value(packed));
    }

    // A row as it is stored.
    pub fn pack(&self, values: &[i64], packed: &mut Vec<u32>) {
        packed.clear();
        // Two spare words let any value be written the same way, even one of no bits after the last word.
        packed.resize(self.size + 2, 0);
        for (&value, f) in values.iter().zip(&self.fields) {
            let bits = ((value - f.min) as u64) << f.shift;
            packed[f.word] |= bits as u32;
            packed[f.word + 1] |= (bits >> 32) as u32;
        }

        packed.truncate(self.size);
    }

    pub fn packed_at(&self, at: usize) -> &[u32] {
        let place = at % BLOCK_STATES * self.size;
        &self.blocks[at / BLOCK_STATES][place..place + self.size]
    }

    // Adds packed rows one after another.
    pub fn append(&mut self, mut packed: &[u32]) {
        while !packed.is_empty() {
            let used = self.count % BLOCK_STATES;
            if used == 0 {
                self.blocks.push(Vec::new());
            }

            let states = (packed.len() / self.size).min(BLOCK_STATES - used);
            let (now, later) = packed.split_at(states * self.size);
            self.blocks
                .last_mut()
                .expect("a block was just added")
                .extend_from_slice(now);
            self.count += states;
            packed = later;
        }
    }
}

// Asks for the memory at this place ahead of time, so that reading it later does not wait.
pub fn expect<T>(place: &T) {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: a prefetch reads nothing and cannot fail.
    unsafe {
        std::arch::x86_64::_mm_prefetch::<{ std::arch::x86_64::_MM_HINT_T0 }>(
            std::ptr::from_ref(place).cast(),
        );
    }

    #[cfg(not(target_arch = "x86_64"))]
    let _ = place;
}

pub fn hash(packed: &[u32]) -> u64 {
    let mut hasher = FxHasher::default();
    packed
        .iter()
        .for_each(|&word| hasher.write_u64(u64::from(word)));
    hasher.finish()
}

// States are looked up in this many tables, by the first bits of their hash, so several threads can add to them at once.
pub const SHARDS: usize = 64;

pub fn shard_of(hash: u64) -> usize {
    (hash >> (64 - SHARDS.trailing_zeros())) as usize
}

// A state found but not numbered yet: the thread that found it, and its place among that thread's finds.
pub type Find = (u32, u32);

// Open addressing: a state's number plus one, or 0 for a free slot. The length is 0 or a power of two.
// While a batch is being added, `NEW` marks a slot that holds a place in `new` instead.
#[derive(Default)]
pub struct Shard {
    table: Vec<u32>,
    count: usize,
    // The slot of each new state, and who found it first.
    new: Vec<(usize, Find)>,
}

const NEW: u32 = 1 << 31;

impl Shard {
    // FxHash mixes upward, so the slot comes from the high bits, after those that chose the shard.
    fn first_slot(&self, hash: u64) -> usize {
        (hash << SHARDS.trailing_zeros() >> (64 - self.table.len().trailing_zeros())) as usize
    }

    // The number of a packed state, or the free slot where it belongs.
    fn slot(&self, stored: &Stored, hash: u64, packed: &[u32]) -> Result<usize, usize> {
        let mut slot = self.first_slot(hash);
        loop {
            match self.table[slot] as usize {
                0 => return Err(slot),
                number if stored.packed_at(number - 1) == packed => return Ok(number - 1),
                _ => slot = (slot + 1) % self.table.len(),
            }
        }
    }

    // Asks for the slot where a lookup of this hash starts.
    pub fn expect(&self, hash: u64) {
        if !self.table.is_empty() {
            expect(&self.table[self.first_slot(hash)]);
        }
    }

    // Makes room for `more` states: at most three quarters full, so probing stays short.
    pub fn make_room(&mut self, states: Reader, more: usize) {
        let needed = (self.count + more) * 4;
        if needed <= self.table.len() * 3 {
            return;
        }

        let old = std::mem::take(&mut self.table);
        self.table = vec![0; needed.div_ceil(3).next_power_of_two().max(16)];
        for number in old.into_iter().filter(|&number| number != 0) {
            let mut slot = self.first_slot(hash(states.0.packed_at(number as usize - 1)));
            while self.table[slot] != 0 {
                slot = (slot + 1) % self.table.len();
            }

            self.table[slot] = number;
        }
    }

    // Who found a state first in this batch: `find`, unless an earlier call had the same state.
    // `packed` gives the state of a find; it must not have a number yet, and there must be room for it.
    pub fn claim<'a>(&mut self, hash: u64, find: Find, packed: impl Fn(Find) -> &'a [u32]) -> Find {
        let mut slot = self.first_slot(hash);
        loop {
            match self.table[slot] {
                0 => {
                    self.table[slot] = NEW | self.new.len() as u32;
                    self.new.push((slot, find));
                    self.count += 1;
                    return find;
                }
                entry if entry & NEW != 0 => {
                    let (_, first) = self.new[(entry & !NEW) as usize];
                    if packed(first) == packed(find) {
                        return first;
                    }
                }
                // A state that has a number is not this one.
                _ => {}
            }

            slot = (slot + 1) % self.table.len();
        }
    }

    // Puts the numbers of the states claimed in this batch in the table.
    pub fn number(&mut self, number: impl Fn(Find) -> usize) {
        for (slot, find) in self.new.drain(..) {
            self.table[slot] = number(find) as u32 + 1;
        }
    }

    // Takes back the states claimed in this batch, for a batch that is not added.
    // They went into free slots after every numbered state, so no lookup of a numbered state goes past them.
    pub fn unclaim(&mut self) {
        self.count -= self.new.len();
        for (slot, _) in self.new.drain(..) {
            self.table[slot] = 0;
        }
    }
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
            shards: (0..SHARDS).map(|_| Shard::default()).collect(),
        }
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
        let shard = &self.shards[shard_of(hash)];
        if shard.table.is_empty() {
            return None;
        }

        shard.slot(&self.stored, hash, packed).ok()
    }

    // Asks for the slot that `find` reads first for this hash.
    pub fn expect(&self, hash: u64) {
        self.shards[shard_of(hash)].expect(hash);
    }

    // Asks for the state that `find` compares with first; the slot should be there by now.
    pub fn expect_state(&self, hash: u64) {
        let shard = &self.shards[shard_of(hash)];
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
        let shard = &mut self.shards[shard_of(hash)];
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
