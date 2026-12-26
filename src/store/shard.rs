use super::*;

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

// States are looked up in 2^bits tables, by the first bits of their hash, so several threads can add to them at once.
// Shifting in two steps keeps it in range for 0 bits too.
pub fn shard_of(hash: u64, bits: u32) -> usize {
    (hash >> 1 >> (63 - bits)) as usize
}

// A state found but not numbered yet: the thread that found it, and its place among that thread's finds.
pub type Find = (u32, u32);

// Open addressing: a state's number plus one, or 0 for a free slot. The length is 0 or a power of two.
// While a batch is being added, `NEW` marks a slot that holds a place in `new` instead.
#[derive(Default)]
pub struct Shard {
    pub(super) table: Vec<u32>,
    pub(super) count: usize,
    // The bits of the hash that chose the shard, which the slot comes after.
    pub(super) bits: u32,
    // The slot of each new state, and who found it first.
    pub(super) new: Vec<(usize, Find)>,
}

pub(super) const NEW: u32 = 1 << 31;

impl Shard {
    // FxHash mixes upward, so the slot comes from the high bits, after those that chose the shard.
    pub(super) fn first_slot(&self, hash: u64) -> usize {
        (hash << self.bits >> (64 - self.table.len().trailing_zeros())) as usize
    }

    // The number of a packed state, or the free slot where it belongs.
    pub(super) fn slot(&self, stored: &Stored, hash: u64, packed: &[u32]) -> Result<usize, usize> {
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
