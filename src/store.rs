use std::hash::Hasher;

use crate::model::{Model, State};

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

// Where one value sits in a packed state: from bit `shift` of a word, and on into the next one if it does not fit.
// An `int` has at most 32 bits, so two words always hold it.
struct Field {
    min: i64,
    word: usize,
    shift: u32,
    mask: u64,
}

// Distinct states, numbered in the order they are added.
// Each value takes only the bits its declared range needs, with no gaps between them.
pub struct States {
    fields: Vec<Field>,
    // Words per state.
    size: usize,
    count: usize,
    // Fixed blocks instead of one growing array, which would be copied, and held twice, each time it grows.
    blocks: Vec<Vec<u32>>,
    // Open addressing: a state's number plus one, or 0 for a free slot. The length is a power of two.
    table: Vec<u32>,
    // The state being looked up, with a spare word so the last value can be written like any other.
    packed: Vec<u32>,
}

const BLOCK_STATES: usize = 1 << 14;

impl States {
    pub fn new(model: &Model) -> Self {
        let stages = (0, model.stages.len() as i64 - 1);
        Self::with_ranges(std::iter::once(stages).chain(model.variables.iter().map(|v| (v.min, v.max))))
    }

    // For states as `Model::visible` gives them.
    pub fn visible(model: &Model) -> Self {
        let stages = (0, model.stages.len() as i64 - 1);
        Self::with_ranges(std::iter::once(stages).chain(model.variables.iter().filter(|v| !v.hidden).map(|v| (v.min, v.max))))
    }

    pub fn with_ranges(ranges: impl Iterator<Item = (i64, i64)>) -> Self {
        let mut used = 0;
        let fields: Vec<Field> = ranges
            .map(|(min, max)| {
                let bits = 64 - ((max - min) as u64).leading_zeros();
                let field = Field { min, word: (used / 32) as usize, shift: used % 32, mask: (1 << bits) - 1 };
                used += bits;
                field
            })
            .collect();
        let size = (used as usize).div_ceil(32).max(1);
        States { fields, size, count: 0, blocks: Vec::new(), table: vec![0; 64], packed: vec![0; size + 1] }
    }

    pub fn len(&self) -> usize {
        self.count
    }

    pub fn get(&self, at: usize) -> State {
        let packed = self.packed_at(at);
        let two = |word: usize| u64::from(packed.get(word).copied().unwrap_or(0)) | u64::from(packed.get(word + 1).copied().unwrap_or(0)) << 32;
        self.fields.iter().map(|f| f.min + (two(f.word) >> f.shift & f.mask) as i64).collect()
    }

    pub fn iter(&self) -> impl Iterator<Item = State> {
        (0..self.count).map(|at| self.get(at))
    }

    pub fn find(&mut self, state: &State) -> Option<usize> {
        self.pack(state);
        self.slot().1
    }

    pub fn insert(&mut self, state: &State) {
        if self.find(state).is_none() {
            self.push(state);
        }
    }

    // Adds a state that `find` did not find.
    pub fn push(&mut self, state: &State) -> usize {
        // At most three quarters full, so probing stays short.
        if (self.count + 1) * 4 > self.table.len() * 3 {
            self.grow();
        }

        self.pack(state);
        let (slot, known) = self.slot();
        debug_assert!(known.is_none(), "a state is added once");
        if self.count.is_multiple_of(BLOCK_STATES) {
            self.blocks.push(Vec::new());
        }

        self.blocks.last_mut().expect("a block was just added").extend_from_slice(&self.packed[..self.size]);
        self.count += 1;
        self.table[slot] = u32::try_from(self.count).expect("the state limit fits in 32 bits");
        self.count - 1
    }

    fn pack(&mut self, state: &State) {
        self.packed.fill(0);
        for (&value, f) in state.iter().zip(&self.fields) {
            let bits = ((value - f.min) as u64) << f.shift;
            self.packed[f.word] |= bits as u32;
            self.packed[f.word + 1] |= (bits >> 32) as u32;
        }
    }

    fn packed_at(&self, at: usize) -> &[u32] {
        let place = at % BLOCK_STATES * self.size;
        &self.blocks[at / BLOCK_STATES][place..place + self.size]
    }

    // FxHash mixes upward, so the slot comes from the high bits.
    fn first_slot(&self, packed: &[u32]) -> usize {
        let mut hasher = FxHasher::default();
        packed.iter().for_each(|&word| hasher.write_u64(u64::from(word)));
        (hasher.finish() >> (64 - self.table.len().trailing_zeros())) as usize
    }

    // The slot of the packed state and its number, or the free slot where it belongs.
    fn slot(&self) -> (usize, Option<usize>) {
        let mut slot = self.first_slot(&self.packed[..self.size]);
        loop {
            match self.table[slot] as usize {
                0 => return (slot, None),
                number if self.packed_at(number - 1) == &self.packed[..self.size] => return (slot, Some(number - 1)),
                _ => slot = (slot + 1) % self.table.len(),
            }
        }
    }

    fn grow(&mut self) {
        let length = self.table.len() * 2;
        // The old table goes first, so the two are never held together.
        self.table = Vec::new();
        self.table = vec![0; length];
        for at in 0..self.count {
            let mut slot = self.first_slot(self.packed_at(at));
            while self.table[slot] != 0 {
                slot = (slot + 1) % self.table.len();
            }

            self.table[slot] = at as u32 + 1;
        }
    }
}
