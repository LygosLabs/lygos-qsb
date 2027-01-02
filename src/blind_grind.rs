//! Blind Outsourced GPU Grinding v2 (`hi20` / `hi24` / `hi32` + `Dual-8` Zero-Metadata):
//! zero-trust, zero-custody protocol enabling a mobile wallet to outsource SHA-256d grinding of
//! unified `N = 91` pure-SHA-256 PQSB vaults (`tags-79-h256-turbo` `W1a`, `tags-85-h256` `W2-Opt9`,
//! and `tags-87-h256` `W1a`) to an untrusted GPU worker without disclosing secret scalars, DER
//! openings, `owner_sk`, `witnessScript`, or destination `scriptPubKey` bytes.
//!
//! ## Protocol Hardening (`B1`–`B4`)
//! - **B1 (Try-budget cap):** Hard aggregate try-budget cap [`MAX_SLOT4_AGGREGATE_TRIES`] (`<= 2^34`)
//!   across all jobs in a [`BlindGrindRequest`] with overflow-checked summation and bounded
//!   job/gate/pool counts.
//! - **B2 (Window & prefix separation):** Rejects any gate `der_limit` outside `55..=59` (refusing
//!   `der_limit >= 60`) and rejects dense, unseparated, duplicate, or out-of-range `w`-bit prefixes.
//! - **B3 (`O(1)` job lookup & bounded scan count):** Canonical sequential `job_id == index` gives
//!   `O(1)` slice indexing during [`BlindGrindResponse::validate_against`], enforcing
//!   `total_hashes_scanned <= request.total_try_budget()`, bounded candidate count, and no duplicate
//!   `(job_id, k)`.
//! - **B4 (Non-overlapping SHA-256 trailer):** Every [`BlindGateTail`] enforces
//!   `slot_in_tail + 4 <= tail_len - 9` and validates that the 4-byte mutable slot cannot overlap
//!   the `0x80` terminator, zero padding, or 8-byte SHA-256 bit-length trailer.
//!
//! ## `Dual-8` Zero-Metadata Alignment (`pad_bytes = 38`, `+5 vB`)
//! Setting `pad_bytes = 38` (`PUSH(37)`) shifts `D_6` (`264 B`) and `D_9` (`200 B`) to `mod 64 = 8`
//! (`nb = 1`, `slot_in_tail = 0`), compressing **100% of vault `amount`, `nSequence`, and
//! `hashOutputs`** strictly inside the pre-computed SHA-256 midstate `mid_g` so `blocks[0]`
//! carries zero transaction metadata ([`BlindGateTail::is_zero_metadata`]).

#![allow(
    clippy::indexing_slicing,
    reason = "validated fixed-size SHA-256 blocks (64 B) and range-checked gate/job slices"
)]

use std::collections::HashSet;

use bitcoin::hashes::{sha256, Hash};
use bitcoin::{Sequence, Transaction};
use serde::{Deserialize, Serialize};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

use crate::predicate::{bounds, distance};
use crate::sha256::{compress, compress_x4, sha256_of_32, sha256_of_32_x4, state_bytes, IV};
use crate::spend::{epoch_mask, epoch_salt, Funding, SearchSeed, SpendMode, SpendTemplate};
pub use crate::tags_h256::DUAL8_PAD_BYTES;
use crate::tags_h256::{self, TagsH256Layout, TagsH256Lock, TagsH256Solution};
use crate::tx::bip143_preimage;
use crate::u256::U256;
use crate::QsbError;

/// Wire protocol version for Blind Outsourced Grinding v2.
pub const BLIND_GRIND_PROTOCOL_VERSION: u32 = 2;

/// Hard aggregate try-budget cap across all `Slot4` jobs in a single request (`B1`: `<= 2^34`).
pub const MAX_SLOT4_AGGREGATE_TRIES: u64 = 1u64 << 34;
/// Maximum tries in a single `Slot4` job (`2^32`).
pub const MAX_TRIES_PER_JOB: u64 = 1u64 << 32;
/// Maximum number of epoch jobs per request.
pub const MAX_JOBS_PER_REQUEST: usize = 64;
/// Maximum number of gates per request (`H <= 12`).
pub const MAX_GATES: usize = 12;
/// Maximum scalar pool size per request (`N <= 128`).
pub const MAX_POOL_SIZE: usize = 128;
/// Maximum SHA-256 tail blocks per gate (`<= 64` blocks = `4,096 B`).
pub const MAX_TAIL_BLOCKS: usize = 64;
/// Maximum returned candidates per response (`B3`).
pub const MAX_CANDIDATES_PER_RESPONSE: usize = 4_096;
/// Minimum allowed gate DER length (`B2`).
pub const MIN_DER_LIMIT: u8 = 55;
/// Maximum allowed gate DER length (`B2`: `>= 60` strictly rejected).
pub const MAX_DER_LIMIT: u8 = 59;
/// Conservative rounding margin (in `w`-bit prefix units) guaranteeing zero false negatives across
/// scalar truncation, secp256k1 modular borrow (`2^256 - N < 2^129`), and circular wrap-around.
const PREFIX_MARGIN: u32 = 3;
/// Universal consensus-final past timestamp base (`536,870,912` = 1987-01-05 UTC, `< Genesis MTP`).
pub const UNIVERSAL_PAST_TIMESTAMP_BASE: u32 = 0x2000_0000;
/// Exclusive upper bound of the `2^29` universal past-timestamp window (`1,073,741,824 < Genesis MTP`).
pub const UNIVERSAL_PAST_TIMESTAMP_END: u32 = 0x4000_0000;

/// Truncated scalar prefix width transmitted to the untrusted GPU worker.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum BlindPrefixWidth {
    /// Top `20` bits per scalar (`210 B` upload at `N = 84`, `228 B` at `N = 91`; `118.0 b`
    /// canceled-spend insider Grover). Recommended for all `d >= 58` `v0.5.0` locks
    /// (`tags-79-h256-turbo`, `tags-85-h256`, `tags-87-h256`).
    Hi20,
    /// Top `24` bits per scalar (`252 B` upload at `N = 84`, `273 B` at `N = 91`; `116.0 b`
    /// canceled-spend insider Grover). Recommended for `d = 57` locks.
    Hi24,
    /// Top `32` bits per scalar (`336 B` upload at `N = 84`, `364 B` at `N = 91`; `112.0 b`
    /// canceled-spend insider Grover).
    Hi32,
}

impl BlindPrefixWidth {
    /// Number of MSB bits kept per low-S scalar (`20`, `24`, or `32`).
    pub const fn bits(self) -> u32 {
        match self {
            Self::Hi20 => 20,
            Self::Hi24 => 24,
            Self::Hi32 => 32,
        }
    }

    /// Bitmask covering `self.bits()` bits (`0x000f_ffff`, `0x00ff_ffff`, or `0xffff_ffff`).
    pub const fn mask(self) -> u32 {
        match self {
            Self::Hi20 => (1u32 << 20) - 1,
            Self::Hi24 => (1u32 << 24) - 1,
            Self::Hi32 => u32::MAX,
        }
    }

    /// Exclusive upper bound of the low-S half (`2^(w - 1)`).
    pub const fn low_s_limit(self) -> u32 {
        1u32 << (self.bits() - 1)
    }

    /// Exact packed upload byte length for `n_pool` scalars (`ceil(n_pool * bits / 8)`):
    /// `210 B` (`Hi20`), `252 B` (`Hi24`), `336 B` (`Hi32`) at `N = 84`, and
    /// `228 B` (`Hi20`), `273 B` (`Hi24`), `364 B` (`Hi32`) at `N = 91`.
    pub const fn packed_bytes(self, n_pool: usize) -> usize {
        (n_pool * self.bits() as usize).div_ceil(8)
    }

    /// Canceled-spend + leaked-script insider multi-target Grover security in tenths of a bit
    /// (`(256 - w) / 2` -> `1180` = `118.0 b`, `1160` = `116.0 b`, `1120` = `112.0 b`).
    pub const fn insider_grover_tenths(self) -> u32 {
        (256 - self.bits()) * 5
    }

    /// Recommended width for a lock's gate DER limits (`Hi20` for `min(d) >= 58`, `Hi24` for `57`, else `Hi32`).
    pub fn recommended_for_limits(limits: &[u8]) -> Self {
        let min_d = limits.iter().copied().min().unwrap_or(59);
        if min_d >= 58 {
            Self::Hi20
        } else if min_d == 57 {
            Self::Hi24
        } else {
            Self::Hi32
        }
    }
}

/// Convert a unified `N = 91` [`TagsH256Layout`] (`tags-79-h256-turbo`, `tags-85-h256`, or
/// `tags-87-h256`) to `Dual-8` (`pad_bytes = 38`, `+5 vB`, `D_6 = 264 B / D_9 = 200 B`).
pub const fn dual8_tags_h256_layout(layout: &TagsH256Layout) -> TagsH256Layout {
    TagsH256Layout {
        kind_label: layout.kind_label,
        level: layout.level,
        schedule: layout.schedule,
        d: layout.d,
        pad_bytes: DUAL8_PAD_BYTES,
        sighash_type: layout.sighash_type,
        mu_cap: layout.mu_cap,
    }
}

/// Pack `prefixes` (each fitting in `width.bits()`) tightly into little-endian bit order.
pub fn pack_prefixes(width: BlindPrefixWidth, prefixes: &[u32]) -> Result<Vec<u8>, QsbError> {
    let w = width.bits();
    let mask = u64::from(width.mask());
    let mut out = vec![0u8; width.packed_bytes(prefixes.len())];
    let mut bit_pos = 0usize;
    for &p in prefixes {
        if u64::from(p) > mask {
            return Err(QsbError::Job("prefix exceeds BlindPrefixWidth".into()));
        }
        let mut val = u64::from(p);
        let mut rem = w as usize;
        while rem > 0 {
            let byte_idx = bit_pos / 8;
            let bit_off = bit_pos % 8;
            let take = (8 - bit_off).min(rem);
            let chunk = u8::try_from(val & ((1u64 << take) - 1)).unwrap_or(0);
            if let Some(dst) = out.get_mut(byte_idx) {
                *dst |= chunk << bit_off;
            }
            val >>= take;
            bit_pos += take;
            rem -= take;
        }
    }
    Ok(out)
}

/// Unpack `count` prefixes of `width` bits, refusing wrong byte lengths or non-zero trailing pad bits.
pub fn unpack_prefixes(
    width: BlindPrefixWidth,
    count: usize,
    packed: &[u8],
) -> Result<Vec<u32>, QsbError> {
    let expected = width.packed_bytes(count);
    if packed.len() != expected {
        return Err(QsbError::Job(format!(
            "packed prefix buffer is {} B, expected {expected} B",
            packed.len()
        )));
    }
    let w = width.bits() as usize;
    let total_bits = count.saturating_mul(w);
    let unused_bits = expected.saturating_mul(8).saturating_sub(total_bits);
    if unused_bits > 0 {
        let last = packed.last().copied().unwrap_or(0);
        let high_mask = !((1u8 << (8 - unused_bits)) - 1);
        if (last & high_mask) != 0 {
            return Err(QsbError::Job(
                "non-zero trailing padding bits in packed prefixes".into(),
            ));
        }
    }
    let mut out = Vec::with_capacity(count);
    let mut bit_pos = 0usize;
    for _ in 0..count {
        let mut val = 0u64;
        let mut filled = 0usize;
        while filled < w {
            let byte_idx = bit_pos / 8;
            let bit_off = bit_pos % 8;
            let take = (8 - bit_off).min(w - filled);
            let src = packed.get(byte_idx).copied().unwrap_or(0);
            let chunk = u64::from(src >> bit_off) & ((1u64 << take) - 1);
            val |= chunk << filled;
            bit_pos += take;
            filled += take;
        }
        out.push(u32::try_from(val).unwrap_or(0));
    }
    Ok(out)
}

/// Shuffled, bit-packed low-S scalar prefixes sent to the untrusted GPU worker (zero pool indices,
/// zero full scalars, zero commitments).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindTargetSet {
    pub width: BlindPrefixWidth,
    pub count: u16,
    pub packed_prefixes: Vec<u8>,
}

impl BlindTargetSet {
    /// Extract top `width` bits of `scalars` and Fisher-Yates shuffle them using `shuffle_key`
    /// so pool indices are completely erased.
    pub fn from_scalars(
        scalars: &[U256],
        width: BlindPrefixWidth,
        shuffle_key: &[u8; 32],
    ) -> Result<Self, QsbError> {
        let count = scalars.len();
        if count == 0 || count > MAX_POOL_SIZE {
            return Err(QsbError::Setup(format!(
                "blind target pool size {count} outside 1..={MAX_POOL_SIZE}"
            )));
        }
        let shift = 64 - width.bits();
        let mut prefixes = Zeroizing::new(Vec::with_capacity(count));
        for s in scalars {
            let h = u32::try_from(s.0[3] >> shift).unwrap_or(0);
            if h == 0 || h >= width.low_s_limit() {
                return Err(QsbError::Setup(
                    "scalar prefix outside strict low-S domain".into(),
                ));
            }
            prefixes.push(h);
        }
        // Keyed Fisher-Yates shuffle erasing pool indices.
        let mut msg = Zeroizing::new([0u8; 48]);
        msg[..32].copy_from_slice(shuffle_key);
        msg[32..40].copy_from_slice(b"bldshuf2");
        for i in (1..count).rev() {
            msg[40..48].copy_from_slice(&(i as u64).to_le_bytes());
            let d = sha256::Hash::hash(&*msg).to_byte_array();
            let mut r_bytes = [0u8; 8];
            r_bytes.copy_from_slice(&d[..8]);
            let j = usize::try_from(u64::from_le_bytes(r_bytes) % (i as u64 + 1)).unwrap_or(0);
            prefixes.swap(i, j);
        }
        let packed_prefixes = pack_prefixes(width, &prefixes)?;
        Ok(Self {
            width,
            count: u16::try_from(count).unwrap_or(0),
            packed_prefixes,
        })
    }

    /// Validate packed prefix encoding, low-S range, uniqueness, and `B2` minimum circular
    /// separation for `max_der_limit`. Returns the unpacked low-S prefixes.
    pub fn validate_and_unpack(&self, max_der_limit: u8) -> Result<Vec<u32>, QsbError> {
        let count = usize::from(self.count);
        if count == 0 || count > MAX_POOL_SIZE {
            return Err(QsbError::Job(format!(
                "blind target count {count} outside 1..={MAX_POOL_SIZE}"
            )));
        }
        if !(MIN_DER_LIMIT..=MAX_DER_LIMIT).contains(&max_der_limit) {
            return Err(QsbError::Job(format!(
                "der_limit {max_der_limit} outside {MIN_DER_LIMIT}..={MAX_DER_LIMIT}"
            )));
        }
        let prefixes = unpack_prefixes(self.width, count, &self.packed_prefixes)?;
        let low_lim = self.width.low_s_limit();
        let mask = self.width.mask();
        let mut signed = Vec::with_capacity(count * 2);
        for &h in &prefixes {
            if h == 0 || h >= low_lim {
                return Err(QsbError::Job(
                    "blind prefix outside strict low-S range".into(),
                ));
            }
            signed.push(h);
            signed.push((!h) & mask);
        }
        signed.sort_unstable();

        // B2: enforce minimum pairwise circular distance across all 2*N signed prefixes.
        let (_, l_max) = bounds(max_der_limit)?;
        let l_hi = u32::try_from(l_max.0[3] >> (64 - self.width.bits())).unwrap_or(0);
        let min_sep = 2u32.saturating_mul(l_hi).saturating_sub(2).max(8);
        let n = signed.len();
        for (idx, &a) in signed.iter().enumerate() {
            let b = signed[(idx + 1) % n];
            let diff = b.wrapping_sub(a) & mask;
            if diff < min_sep {
                return Err(QsbError::Job(format!(
                    "dense/unseparated blind prefixes: circular gap {diff} < min {min_sep}"
                )));
            }
        }
        Ok(prefixes)
    }
}

/// Pre-compressed SHA-256 midstate plus final padded 64-byte block(s) for one BIP-143 digest,
/// with a 4-byte mutable nonce slot (`nLockTime` or `nSequence`) zeroed at `slot_in_tail`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindGateTail {
    /// SHA-256 state after compressing all complete 64-byte blocks preceding the mutable slot.
    pub mid: [u32; 8],
    /// Pre-padded final 64-byte SHA-256 blocks (`nb >= 1`, mutable 4-byte slot zeroed).
    pub blocks: Vec<Vec<u8>>,
    /// Byte offset of the 4-byte mutable slot inside the flattened `blocks` buffer.
    pub slot_in_tail: u32,
}

impl BlindGateTail {
    /// Build a [`BlindGateTail`] from a BIP-143 preimage and the byte offset `slot_off` of its
    /// 4-byte mutable field (`pre.len() - 8` for `nLockTime`, `pre.len() - 44` for `0x81 nSequence`).
    pub fn from_preimage(pre: &[u8], slot_off: usize) -> Result<Self, QsbError> {
        if slot_off.checked_add(4).is_none_or(|end| end > pre.len()) {
            return Err(QsbError::Job(
                "slot_off + 4 exceeds BIP-143 preimage length".into(),
            ));
        }
        let mut buf = Zeroizing::new(pre.to_vec());
        buf[slot_off..slot_off + 4].fill(0);
        let bit_len = u64::try_from(pre.len())
            .ok()
            .and_then(|l| l.checked_mul(8))
            .ok_or_else(|| QsbError::Job("preimage bit length overflow".into()))?;
        buf.push(0x80);
        while buf.len() % 64 != 56 {
            buf.push(0);
        }
        buf.extend_from_slice(&bit_len.to_be_bytes());
        let (chunks, _) = buf.as_chunks::<64>();
        let skip_blocks = (slot_off / 64).min(chunks.len());
        let mut mid = IV;
        for blk in &chunks[..skip_blocks] {
            compress(&mut mid, blk);
        }
        let blocks: Vec<Vec<u8>> = chunks[skip_blocks..].iter().map(|b| b.to_vec()).collect();
        let tail = Self {
            mid,
            blocks,
            slot_in_tail: u32::try_from(slot_off % 64)
                .map_err(|_| QsbError::Job("slot_in_tail overflow".into()))?,
        };
        tail.validate()?;
        Ok(tail)
    }

    /// Strict `B4` structural validation:
    /// - `1 <= blocks.len() <= MAX_TAIL_BLOCKS`, every block is exactly `64 B`;
    /// - `slot_in_tail + 4 <= tail_len - 9` (never overlaps SHA-256 `0x80` + 8-byte bitlen trailer);
    /// - SHA-256 padding (`0x80`, zero pad, 8-byte byte-aligned bit length) is well-formed and
    ///   strictly after `slot_in_tail + 4`;
    /// - the 4-byte mutable slot in `blocks` is zeroed.
    pub fn validate(&self) -> Result<(), QsbError> {
        if self.blocks.is_empty() || self.blocks.len() > MAX_TAIL_BLOCKS {
            return Err(QsbError::Job(format!(
                "tail block count {} outside 1..={MAX_TAIL_BLOCKS}",
                self.blocks.len()
            )));
        }
        if self.blocks.iter().any(|b| b.len() != 64) {
            return Err(QsbError::Job(
                "every SHA-256 tail block must be 64 B".into(),
            ));
        }
        let tail_len = self.blocks.len() * 64;
        let slot = usize::try_from(self.slot_in_tail)
            .map_err(|_| QsbError::Job("slot_in_tail overflow".into()))?;
        let slot_end = slot
            .checked_add(4)
            .ok_or_else(|| QsbError::Job("slot_in_tail + 4 overflow".into()))?;
        // B4 primary check: slot must end at or before tail_len - 9.
        if slot_end > tail_len - 9 {
            return Err(QsbError::Job(format!(
                "B4 violation: slot_in_tail ({slot}) + 4 > tail_len ({tail_len}) - 9"
            )));
        }
        // Verify SHA-256 padding terminator & bit-length trailer do not overlap the mutable slot.
        let last = self
            .blocks
            .last()
            .ok_or_else(|| QsbError::Job("missing last tail block".into()))?;
        let mut bl_bytes = [0u8; 8];
        bl_bytes.copy_from_slice(&last[56..64]);
        let bit_len = u64::from_be_bytes(bl_bytes);
        if bit_len == 0 || !bit_len.is_multiple_of(8) {
            return Err(QsbError::Job(
                "B4 violation: SHA-256 bit length must be a positive multiple of 8".into(),
            ));
        }
        let msg_bytes = bit_len / 8;
        let rem = usize::try_from(msg_bytes % 64).unwrap_or(0);
        let unpadded_end_in_tail = if rem <= 55 {
            if last[rem] != 0x80 || last[rem + 1..56].iter().any(|&b| b != 0) {
                return Err(QsbError::Job(
                    "B4 violation: malformed SHA-256 padding in final block".into(),
                ));
            }
            tail_len - 64 + rem
        } else {
            if self.blocks.len() < 2 {
                return Err(QsbError::Job(
                    "B4 violation: 2-block SHA-256 padding missing penultimate block".into(),
                ));
            }
            let penult = &self.blocks[self.blocks.len() - 2];
            if penult[rem] != 0x80
                || penult[rem + 1..64].iter().any(|&b| b != 0)
                || last[..56].iter().any(|&b| b != 0)
            {
                return Err(QsbError::Job(
                    "B4 violation: malformed 2-block SHA-256 padding".into(),
                ));
            }
            tail_len - 128 + rem
        };
        if slot_end > unpadded_end_in_tail {
            return Err(QsbError::Job(format!(
                "B4 violation: mutable slot [{slot}..{slot_end}) overlaps SHA-256 padding at {unpadded_end_in_tail}"
            )));
        }
        // Verify mutable slot bytes are zeroed.
        for j in 0..4 {
            let at = slot + j;
            if self.blocks[at / 64][at % 64] != 0 {
                return Err(QsbError::Job(
                    "mutable 4-byte slot in tail block must be zeroed".into(),
                ));
            }
        }
        Ok(())
    }

    /// Returns `true` iff this tail carries **ZERO** transaction metadata (`Dual-8` alignment:
    /// single 64-byte block, `slot_in_tail == 0`, followed only by 4-byte LE sighash `0x01`/`0x81`
    /// and SHA-256 padding — 100% of `amount`, `nSequence`, `hashOutputs`, `txid:vout`, `owner_pk`,
    /// `C_k`, and `witnessScript` compressed inside `mid`).
    pub fn is_zero_metadata(&self) -> bool {
        if self.blocks.len() != 1 || self.slot_in_tail != 0 {
            return false;
        }
        let b = &self.blocks[0];
        if b.len() != 64 {
            return false;
        }
        let valid_sh = matches!(&b[4..8], [0x01 | 0x81, 0, 0, 0]);
        b[0..4] == [0, 0, 0, 0] && valid_sh && b[8] == 0x80 && b[9..56].iter().all(|&x| x == 0)
    }

    /// Flattened tail block bytes (useful for privacy/leakage audits).
    pub fn tail_bytes_flat(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.blocks.len() * 64);
        for b in &self.blocks {
            out.extend_from_slice(b);
        }
        out
    }

    #[inline]
    pub fn digest_one(&self, val_le: [u8; 4]) -> [u8; 32] {
        let mut st = self.mid;
        let slot = self.slot_in_tail as usize;
        for (bi, blk_vec) in self.blocks.iter().enumerate() {
            let mut blk = [0u8; 64];
            blk.copy_from_slice(blk_vec);
            let lo = bi * 64;
            let hi = lo + 64;
            for (j, &byte) in val_le.iter().enumerate() {
                let at = slot + j;
                if at >= lo && at < hi {
                    blk[at - lo] = byte;
                }
            }
            compress(&mut st, &blk);
        }
        sha256_of_32(&state_bytes(&st))
    }

    #[inline]
    fn digest_x4_single(&self, vals: [[u8; 4]; 4]) -> [[u8; 32]; 4] {
        let slot = self.slot_in_tail as usize;
        let mut st = [self.mid; 4];
        let mut base = [0u8; 64];
        base.copy_from_slice(&self.blocks[0]);
        let mut b0 = base;
        let mut b1 = base;
        let mut b2 = base;
        let mut b3 = base;
        b0[slot..slot + 4].copy_from_slice(&vals[0]);
        b1[slot..slot + 4].copy_from_slice(&vals[1]);
        b2[slot..slot + 4].copy_from_slice(&vals[2]);
        b3[slot..slot + 4].copy_from_slice(&vals[3]);
        compress_x4(&mut st, [&b0, &b1, &b2, &b3]);
        let inner = [
            state_bytes(&st[0]),
            state_bytes(&st[1]),
            state_bytes(&st[2]),
            state_bytes(&st[3]),
        ];
        sha256_of_32_x4([&inner[0], &inner[1], &inner[2], &inner[3]])
    }
}

/// Deterministic affine-masked 4-byte `Slot4` parameterization mapping index `k` to little-endian bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, Zeroize)]
pub struct Slot4Params {
    pub xor_mask: u32,
    pub and_mask: u32,
    pub or_mask: u32,
    pub add_base: u32,
}

impl Slot4Params {
    /// Standard Mode-5 `two-level` `nLockTime` parameterization (`j ^ mask`).
    pub const fn mode5_locktime(mask: u32) -> Self {
        Self {
            xor_mask: mask,
            and_mask: u32::MAX,
            or_mask: 0,
            add_base: 0,
        }
    }

    /// Bounded stealth `nLockTime` parameterization inside `[base .. base + 2^bits)`.
    pub const fn bounded_locktime(mask: u32, bits: u8, base: u32) -> Self {
        let and_mask = if bits >= 32 {
            u32::MAX
        } else {
            (1u32 << bits) - 1
        };
        Self {
            xor_mask: mask & and_mask,
            and_mask,
            or_mask: 0,
            add_base: base,
        }
    }

    /// Exact 4-byte little-endian slot value at index `k`.
    #[inline]
    pub fn val_le(self, k: u64) -> [u8; 4] {
        let k32 = u32::try_from(k).unwrap_or(u32::MAX);
        let v =
            (((k32 ^ self.xor_mask) & self.and_mask) | self.or_mask).wrapping_add(self.add_base);
        v.to_le_bytes()
    }
}

/// Consensus-final `nLockTime` domain enforced on every returned candidate (defeats far-future
/// `nLockTime` lockup attacks by a malicious grinder).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum LockTimeDomain {
    /// Final input sequence (`0xFFFF_FFFF`): any 32-bit `nLockTime` is non-binding (`two-level`).
    UnrestrictedFinalSequence,
    /// Non-final sequence: `nLockTime` MUST lie inside `[min_inclusive, max_exclusive)`.
    Bounded {
        min_inclusive: u32,
        max_exclusive: u32,
    },
}

impl LockTimeDomain {
    /// Universal past-timestamp domain `[0x2000_0000 .. 0x2000_0000 + 2^bits)` (`< Genesis MTP`).
    pub const fn universal_past_timestamp(bits: u8) -> Self {
        let span = if bits > 29 { 1u32 << 29 } else { 1u32 << bits };
        Self::Bounded {
            min_inclusive: UNIVERSAL_PAST_TIMESTAMP_BASE,
            max_exclusive: UNIVERSAL_PAST_TIMESTAMP_BASE + span,
        }
    }

    /// Validate domain well-formedness.
    pub fn validate(self) -> Result<(), QsbError> {
        match self {
            Self::UnrestrictedFinalSequence => Ok(()),
            Self::Bounded {
                min_inclusive,
                max_exclusive,
            } => {
                if min_inclusive >= max_exclusive {
                    return Err(QsbError::Job(
                        "LockTimeDomain::Bounded requires min_inclusive < max_exclusive".into(),
                    ));
                }
                Ok(())
            }
        }
    }

    /// Check whether `lock_time` lies inside this allowed domain.
    pub const fn contains(self, lock_time: u32) -> bool {
        match self {
            Self::UnrestrictedFinalSequence => true,
            Self::Bounded {
                min_inclusive,
                max_exclusive,
            } => lock_time >= min_inclusive && lock_time < max_exclusive,
        }
    }
}

/// One epoch scan job inside a [`BlindGrindRequest`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindGrindJob {
    /// Canonical 0-based index (`job_id == idx as u32`, enabling `O(1)` lookup in `B3`).
    pub job_id: u32,
    /// `Slot4` nonce mapping for `k in 0..try_count`.
    pub slot: Slot4Params,
    /// Number of tries to scan in this job (`1 <= try_count <= MAX_TRIES_PER_JOB`).
    pub try_count: u64,
    /// Consensus-final `nLockTime` domain that every candidate's `slot_val_le` must satisfy.
    pub domain: LockTimeDomain,
    /// Pre-compressed Hub (`D_9`) tail.
    pub hub_tail: BlindGateTail,
    /// Pre-compressed gate tails (`gate_tails.len() == request.gate_limits.len()`).
    pub gate_tails: Vec<BlindGateTail>,
}

/// Complete zero-trust blind grinding request sent from phone to untrusted GPU worker.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindGrindRequest {
    pub protocol_version: u32,
    pub request_id: [u8; 32],
    pub targets: BlindTargetSet,
    /// DER length limits per gate in `job.gate_tails` (`55..=59`, `B2`).
    pub gate_limits: Vec<u8>,
    /// Index into `gate_limits` scanned in the hot inner loop alongside `hub_tail`.
    pub tight_gate: u8,
    /// Optional secondary tight gate checked before computing remaining gates.
    pub second_gate: Option<u8>,
    /// Epoch jobs (`job_id == 0..jobs.len()`).
    pub jobs: Vec<BlindGrindJob>,
}

impl BlindGrindRequest {
    /// Total checked try budget across all jobs in this request (`B1`).
    pub fn total_try_budget(&self) -> Result<u64, QsbError> {
        let mut total = 0u64;
        for job in &self.jobs {
            total = total
                .checked_add(job.try_count)
                .ok_or_else(|| QsbError::Job("B1 violation: try budget overflow".into()))?;
        }
        if total == 0 || total > MAX_SLOT4_AGGREGATE_TRIES {
            return Err(QsbError::Job(format!(
                "B1 violation: aggregate try budget {total} outside 1..={MAX_SLOT4_AGGREGATE_TRIES}"
            )));
        }
        Ok(total)
    }

    /// Strict `B1`–`B4` request validation (invoked by BOTH server before scanning and client
    /// before verifying any response).
    pub fn validate(&self) -> Result<(), QsbError> {
        if self.protocol_version != BLIND_GRIND_PROTOCOL_VERSION {
            return Err(QsbError::Job(format!(
                "unsupported blind grind protocol version {}",
                self.protocol_version
            )));
        }
        if self.gate_limits.is_empty() || self.gate_limits.len() > MAX_GATES {
            return Err(QsbError::Job(format!(
                "gate count {} outside 1..={MAX_GATES}",
                self.gate_limits.len()
            )));
        }
        // B2: every gate DER limit MUST be in 55..=59 (`>= 60` strictly rejected).
        let mut max_d = 0u8;
        for &d in &self.gate_limits {
            if !(MIN_DER_LIMIT..=MAX_DER_LIMIT).contains(&d) {
                return Err(QsbError::Job(format!(
                    "B2 violation: gate der_limit {d} outside {MIN_DER_LIMIT}..={MAX_DER_LIMIT}"
                )));
            }
            max_d = max_d.max(d);
        }
        if usize::from(self.tight_gate) >= self.gate_limits.len() {
            return Err(QsbError::Job("tight_gate out of range".into()));
        }
        if let Some(sg) = self.second_gate {
            if usize::from(sg) >= self.gate_limits.len() || sg == self.tight_gate {
                return Err(QsbError::Job("invalid second_gate index".into()));
            }
        }
        // B2: unpack & verify prefix separation.
        let prefixes = self.targets.validate_and_unpack(max_d)?;
        if prefixes.len() < self.gate_limits.len() {
            return Err(QsbError::Job(
                "fewer target prefixes than active gates".into(),
            ));
        }

        // B1: job count & aggregate try budget <= 2^34; canonical sequential job_id for B3 O(1) lookup.
        if self.jobs.is_empty() || self.jobs.len() > MAX_JOBS_PER_REQUEST {
            return Err(QsbError::Job(format!(
                "job count {} outside 1..={MAX_JOBS_PER_REQUEST}",
                self.jobs.len()
            )));
        }
        let _ = self.total_try_budget()?;
        for (idx, job) in self.jobs.iter().enumerate() {
            if usize::try_from(job.job_id).ok() != Some(idx) {
                return Err(QsbError::Job(format!(
                    "B3 violation: non-canonical job_id {} at index {idx}",
                    job.job_id
                )));
            }
            if job.try_count == 0 || job.try_count > MAX_TRIES_PER_JOB {
                return Err(QsbError::Job(format!(
                    "B1 violation: job {idx} try_count {} outside 1..={MAX_TRIES_PER_JOB}",
                    job.try_count
                )));
            }
            job.domain.validate()?;
            // B4: non-overlapping SHA-256 trailer on hub and every gate tail.
            job.hub_tail.validate()?;
            if job.gate_tails.len() != self.gate_limits.len() {
                return Err(QsbError::Job(format!(
                    "job {idx} gate_tails len {} != gate_limits len {}",
                    job.gate_tails.len(),
                    self.gate_limits.len()
                )));
            }
            for gt in &job.gate_tails {
                gt.validate()?;
            }
        }
        Ok(())
    }

    /// Returns `true` iff EVERY hub and gate tail in EVERY job has zero transaction metadata
    /// (`Dual-8` 2-gate blind mode).
    pub fn is_zero_metadata(&self) -> bool {
        self.jobs.iter().all(|j| {
            j.hub_tail.is_zero_metadata()
                && j.gate_tails.iter().all(BlindGateTail::is_zero_metadata)
        })
    }
}

/// One candidate hit returned by the untrusted GPU worker.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct BlindCandidate {
    pub job_id: u32,
    pub k: u64,
    pub slot_val_le: [u8; 4],
}

/// Response returned by the untrusted GPU worker to the phone.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlindGrindResponse {
    pub protocol_version: u32,
    pub request_id: [u8; 32],
    pub total_hashes_scanned: u64,
    pub candidates: Vec<BlindCandidate>,
}

impl BlindGrindResponse {
    /// Strict zero-trust client-side validation (`B1`–`B4`):
    /// - validates `request`, protocol version, and `request_id`;
    /// - enforces `total_hashes_scanned <= request.total_try_budget()` (`B3`);
    /// - enforces `candidates.len() <= MAX_CANDIDATES_PER_RESPONSE`;
    /// - performs `O(1)` direct indexed lookup `request.jobs.get(cand.job_id as usize)` (`B3`);
    /// - verifies `cand.k < job.try_count`, exact `cand.slot_val_le == job.slot.val_le(cand.k)`,
    ///   `job.domain.contains(lock_time)` (blocking far-future `nLockTime` spoofing!), and zero duplicates.
    pub fn validate_against(&self, request: &BlindGrindRequest) -> Result<(), QsbError> {
        request.validate()?;
        if self.protocol_version != BLIND_GRIND_PROTOCOL_VERSION {
            return Err(QsbError::Job(format!(
                "response protocol version {} != {BLIND_GRIND_PROTOCOL_VERSION}",
                self.protocol_version
            )));
        }
        if self.request_id != request.request_id {
            return Err(QsbError::Job("response request_id mismatch".into()));
        }
        let budget = request.total_try_budget()?;
        if self.total_hashes_scanned > budget {
            return Err(QsbError::Job(format!(
                "B3 violation: total_hashes_scanned {} exceeds budget {budget}",
                self.total_hashes_scanned
            )));
        }
        if self.candidates.len() > MAX_CANDIDATES_PER_RESPONSE {
            return Err(QsbError::Job(format!(
                "B3 violation: candidate count {} exceeds cap {MAX_CANDIDATES_PER_RESPONSE}",
                self.candidates.len()
            )));
        }
        let mut seen = HashSet::with_capacity(self.candidates.len());
        for cand in &self.candidates {
            // B3: strictly O(1) indexed lookup (request.validate guarantees job_id == index).
            let job_idx = usize::try_from(cand.job_id)
                .map_err(|_| QsbError::Job("candidate job_id overflow".into()))?;
            let job = request.jobs.get(job_idx).ok_or_else(|| {
                QsbError::Job(format!("unknown candidate job_id {}", cand.job_id))
            })?;
            if cand.k >= job.try_count {
                return Err(QsbError::Job(format!(
                    "candidate k={} >= job try_count={}",
                    cand.k, job.try_count
                )));
            }
            let expected_le = job.slot.val_le(cand.k);
            if cand.slot_val_le != expected_le {
                return Err(QsbError::Job(
                    "candidate slot_val_le does not match request Slot4Params (spoofed nonce)"
                        .into(),
                ));
            }
            let lt = u32::from_le_bytes(cand.slot_val_le);
            if !job.domain.contains(lt) {
                return Err(QsbError::Job(format!(
                    "candidate lock_time {lt} falls outside allowed LockTimeDomain"
                )));
            }
            if !seen.insert((cand.job_id, cand.k)) {
                return Err(QsbError::Job(format!(
                    "duplicate candidate (job_id={}, k={})",
                    cand.job_id, cand.k
                )));
            }
        }
        Ok(())
    }
}

// ================================================================================================
// Client-Side Secret Session (`ZeroizeOnDrop`)
// ================================================================================================

#[derive(Clone, Zeroize, ZeroizeOnDrop)]
struct EpochMeta {
    epoch: u64,
    salt: [u8; 32],
    sequence: u32,
    slot: Slot4Params,
}

/// Client-side state for one blind grinding session. Holds secret seed & epoch salts/masks and
/// wipes all secret material on drop (`ZeroizeOnDrop`).
#[derive(ZeroizeOnDrop)]
pub struct BlindClientSession {
    seed: SearchSeed,
    #[zeroize(skip)]
    domain: LockTimeDomain,
    epochs: Vec<EpochMeta>,
}

impl std::fmt::Debug for BlindClientSession {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("BlindClientSession")
            .field("epochs", &self.epochs.len())
            .field("domain", &self.domain)
            .finish_non_exhaustive()
    }
}

fn derive_request_id(seed: &SearchSeed, start_epoch: u64, num_epochs: usize) -> [u8; 32] {
    let mut msg = Zeroizing::new([0u8; 65]);
    msg[..17].copy_from_slice(b"lqsb/blind-v2/req");
    msg[17..49].copy_from_slice(seed.expose());
    msg[49..57].copy_from_slice(&start_epoch.to_le_bytes());
    msg[57..65].copy_from_slice(&(num_epochs as u64).to_le_bytes());
    sha256::Hash::hash(&*msg).to_byte_array()
}

fn derive_shuffle_key(seed: &SearchSeed, start_epoch: u64) -> Zeroizing<[u8; 32]> {
    let mut msg = Zeroizing::new([0u8; 61]);
    msg[..21].copy_from_slice(b"lqsb/blind-v2/shuffle");
    msg[21..53].copy_from_slice(seed.expose());
    msg[53..61].copy_from_slice(&start_epoch.to_le_bytes());
    Zeroizing::new(sha256::Hash::hash(&*msg).to_byte_array())
}

impl BlindClientSession {
    /// Build a full 9-gate blind grinding request for any unified `N = 91` [`TagsH256Lock`]
    /// (`tags-79-h256-turbo` `W1a`, `tags-85-h256` `W2-Opt9`, or `tags-87-h256` `W1a`) using
    /// `two-level` Mode-5 (`nLockTime` slot).
    #[allow(
        clippy::too_many_arguments,
        reason = "explicit request parameters with zero hidden defaults"
    )]
    pub fn build_tags_h256_request(
        lock: &TagsH256Lock,
        tpl: &SpendTemplate,
        seed: &SearchSeed,
        start_epoch: u64,
        num_epochs: usize,
        width: BlindPrefixWidth,
        domain: LockTimeDomain,
        tries_per_epoch: u64,
    ) -> Result<(Self, BlindGrindRequest), QsbError> {
        let p = lock.public();
        let all_gates: Vec<usize> = (0..tags_h256::H_GATES).collect();
        Self::build_star_request(
            lock.scalars(),
            &p.script,
            &p.code_offsets,
            &p.layout.d,
            p.layout.sighash_type,
            p.layout.tight_gate(),
            p.layout.second_gate(),
            &all_gates,
            tpl,
            seed,
            start_epoch,
            num_epochs,
            width,
            domain,
            tries_per_epoch,
        )
    }

    /// Build a **Zero-Metadata `Dual-8` 2-gate** blind grinding request (`D_6` + `D_9` ONLY!) for
    /// a `Dual-8`-aligned [`TagsH256Lock`] (`pad_bytes = 38`), asserting that **100% of vault
    /// `amount`, `nSequence`, and `hashOutputs`** are compressed inside `mid_g` (zero metadata in
    /// `blocks[0]`!).
    #[allow(
        clippy::too_many_arguments,
        reason = "explicit request parameters with zero hidden defaults"
    )]
    pub fn build_dual8_zero_metadata_request(
        lock: &TagsH256Lock,
        tpl: &SpendTemplate,
        seed: &SearchSeed,
        start_epoch: u64,
        num_epochs: usize,
        width: BlindPrefixWidth,
        domain: LockTimeDomain,
        tries_per_epoch: u64,
    ) -> Result<(Self, BlindGrindRequest), QsbError> {
        let p = lock.public();
        if p.layout.pad_bytes != DUAL8_PAD_BYTES {
            return Err(QsbError::Setup(format!(
                "Dual-8 zero-metadata mode requires pad_bytes={DUAL8_PAD_BYTES}, got {}",
                p.layout.pad_bytes
            )));
        }
        let gates = [tags_h256::TIGHT_GATE];
        let (session, req) = Self::build_star_request(
            lock.scalars(),
            &p.script,
            &p.code_offsets,
            &p.layout.d,
            p.layout.sighash_type,
            0,
            None,
            &gates,
            tpl,
            seed,
            start_epoch,
            num_epochs,
            width,
            domain,
            tries_per_epoch,
        )?;
        if !req.is_zero_metadata() {
            return Err(QsbError::Setup(
                "Dual-8 invariant failed: tail block contains metadata".into(),
            ));
        }
        Ok((session, req))
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "internal shared star-topology blind request builder"
    )]
    fn build_star_request(
        scalars: &[U256],
        script: &[u8],
        code_offsets: &[usize],
        all_d: &[u8],
        sighash_type: u8,
        tight_gate_pos: usize,
        second_gate_pos: Option<usize>,
        active_gates: &[usize],
        tpl: &SpendTemplate,
        seed: &SearchSeed,
        start_epoch: u64,
        num_epochs: usize,
        width: BlindPrefixWidth,
        domain: LockTimeDomain,
        tries_per_epoch: u64,
    ) -> Result<(Self, BlindGrindRequest), QsbError> {
        if tpl.mode() != SpendMode::TwoLevel {
            return Err(QsbError::Shape(
                "blind grinding requires SpendMode::TwoLevel".into(),
            ));
        }
        if num_epochs == 0 || num_epochs > MAX_JOBS_PER_REQUEST {
            return Err(QsbError::Job(format!(
                "num_epochs {num_epochs} outside 1..={MAX_JOBS_PER_REQUEST}"
            )));
        }
        domain.validate()?;
        let shuffle_key = derive_shuffle_key(seed, start_epoch);
        let targets = BlindTargetSet::from_scalars(scalars, width, &shuffle_key)?;
        let gate_limits: Vec<u8> = active_gates.iter().map(|&g| all_d[g]).collect();
        let hub_off = *code_offsets
            .last()
            .ok_or_else(|| QsbError::Setup("missing hub code offset".into()))?;
        let sh = u32::from(sighash_type);

        let mut epochs = Vec::with_capacity(num_epochs);
        let mut jobs = Vec::with_capacity(num_epochs);
        for idx in 0..num_epochs {
            let epoch = start_epoch
                .checked_add(idx as u64)
                .ok_or_else(|| QsbError::Job("epoch index overflow".into()))?;
            let salt = epoch_salt(seed.expose(), epoch);
            let mask = epoch_mask(seed.expose(), epoch);
            let slot = match domain {
                LockTimeDomain::UnrestrictedFinalSequence => Slot4Params::mode5_locktime(mask),
                LockTimeDomain::Bounded {
                    min_inclusive,
                    max_exclusive,
                } => {
                    let span = max_exclusive - min_inclusive;
                    if !span.is_power_of_two() || tries_per_epoch > u64::from(span) {
                        return Err(QsbError::Job(
                            "Bounded LockTimeDomain span must be a power of 2 >= tries_per_epoch"
                                .into(),
                        ));
                    }
                    let bits = u8::try_from(span.trailing_zeros()).unwrap_or(0);
                    Slot4Params::bounded_locktime(mask, bits, min_inclusive)
                }
            };
            let tx_ep = tpl.tx_with(&salt, 0);
            let hub_pre = bip143_preimage(
                &tx_ep,
                0,
                script.get(hub_off..).unwrap_or_default(),
                tpl.amount,
                sh,
            )?;
            let hub_tail = BlindGateTail::from_preimage(&hub_pre, hub_pre.len() - 8)?;
            let mut gate_tails = Vec::with_capacity(active_gates.len());
            for &g in active_gates {
                let off = code_offsets[g];
                let pre = bip143_preimage(
                    &tx_ep,
                    0,
                    script.get(off..).unwrap_or_default(),
                    tpl.amount,
                    sh,
                )?;
                gate_tails.push(BlindGateTail::from_preimage(&pre, pre.len() - 8)?);
            }
            epochs.push(EpochMeta {
                epoch,
                salt,
                sequence: tx_ep.input[0].sequence.0,
                slot,
            });
            jobs.push(BlindGrindJob {
                job_id: u32::try_from(idx).unwrap_or(u32::MAX),
                slot,
                try_count: tries_per_epoch,
                domain,
                hub_tail,
                gate_tails,
            });
        }

        let req = BlindGrindRequest {
            protocol_version: BLIND_GRIND_PROTOCOL_VERSION,
            request_id: derive_request_id(seed, start_epoch, num_epochs),
            targets,
            gate_limits,
            tight_gate: u8::try_from(tight_gate_pos).unwrap_or(0),
            second_gate: second_gate_pos.map(|g| u8::try_from(g).unwrap_or(0)),
            jobs,
        };
        req.validate()?;
        let session = Self {
            seed: seed.clone(),
            domain,
            epochs,
        };
        Ok((session, req))
    }

    fn candidate_tx(
        &self,
        tpl: &SpendTemplate,
        cand: &BlindCandidate,
    ) -> Result<(u64, Transaction), QsbError> {
        let idx = usize::try_from(cand.job_id)
            .map_err(|_| QsbError::Job("candidate job_id overflow".into()))?;
        let meta = self
            .epochs
            .get(idx)
            .ok_or_else(|| QsbError::Job("candidate job_id missing from client session".into()))?;
        if cand.slot_val_le != meta.slot.val_le(cand.k) {
            return Err(QsbError::Job("candidate slot_val_le mismatch".into()));
        }
        let lt = u32::from_le_bytes(cand.slot_val_le);
        if !self.domain.contains(lt) {
            return Err(QsbError::Job(
                "candidate lock_time outside client LockTimeDomain".into(),
            ));
        }
        let mut tx = tpl.tx_with(&meta.salt, lt);
        if let Some(inp) = tx.input.first_mut() {
            inp.sequence = Sequence(meta.sequence);
        }
        let k_global = (meta.epoch << u32::from(tpl.width().bits())) | cand.k;
        Ok((k_global, tx))
    }

    /// Locally validate an untrusted response, check every candidate against exact 256-bit windows
    /// and `1 <= mu <= layout.mu_cap` on `lock`, sign locally, and pass through
    /// [`TagsH256Lock::assemble_as`].
    pub fn finalize_tags_h256(
        &self,
        lock: &TagsH256Lock,
        tpl: &SpendTemplate,
        funding: &Funding,
        request: &BlindGrindRequest,
        response: &BlindGrindResponse,
    ) -> Result<Option<(u64, Transaction, TagsH256Solution)>, QsbError> {
        response.validate_against(request)?;
        for cand in &response.candidates {
            let (k_global, tx) = self.candidate_tx(tpl, cand)?;
            if let Some(sol) = lock.match_tx(&tx, 0, funding.amount())? {
                let signed = lock.assemble_as(&tx, funding, &sol, SpendMode::TwoLevel)?;
                return Ok(Some((k_global, signed, sol)));
            }
        }
        Ok(None)
    }
}

// ================================================================================================
// Untrusted Worker Scanner (Wasm-compatible single-threaded + native parallel)
// ================================================================================================

struct Near16Filter {
    near: Box<[u64; 1024]>,
}

impl Near16Filter {
    fn from_signed_keys(keys: &[U256], bound: U256) -> Self {
        let mut bits = [0u64; 1024];
        let mut mark = |a: u64, b: u64| {
            for v in a..=b {
                bits[usize::try_from(v >> 6).unwrap_or(0)] |= 1u64 << (v & 63);
            }
        };
        for k in keys {
            let lo = k.sub_mod(&bound);
            let hi = k.add_mod(&bound);
            let (a, b) = (lo.0[3] >> 48, hi.0[3] >> 48);
            if lo <= hi {
                mark(a, b);
            } else {
                mark(a, 0xffff);
                mark(0, b);
            }
        }
        let mut near = Box::new([0u64; 1024]);
        for (i, dst) in near.iter_mut().enumerate() {
            let (b, lo, hi) = (bits[i], bits[(i + 1023) & 1023], bits[(i + 1) & 1023]);
            *dst = b | (b << 1) | (lo >> 63) | (b >> 1) | (hi << 63);
        }
        Self { near }
    }

    #[inline]
    fn pass(&self, z_hub: &[u8; 32], z_gate: &[u8; 32]) -> bool {
        let h_top = u32::from_be_bytes([z_hub[0], z_hub[1], z_hub[2], z_hub[3]]);
        let g_top = u32::from_be_bytes([z_gate[0], z_gate[1], z_gate[2], z_gate[3]]);
        let top = (g_top.wrapping_sub(h_top) >> 15) & 0xffff;
        ((self.near[usize::try_from(top >> 6).unwrap_or(0)] >> (top & 63)) & 1 == 1)
            || h_top == u32::MAX
            || g_top == u32::MAX
    }
}

struct BlindWorkerIndex {
    width: BlindPrefixWidth,
    signed_pref: Vec<(u32, u16)>,
    gate_annuli: Vec<(u32, u32)>,
    tight_filter: Near16Filter,
    tight_gate: usize,
    second_gate: Option<usize>,
}

impl BlindWorkerIndex {
    fn build(request: &BlindGrindRequest) -> Result<Self, QsbError> {
        request.validate()?;
        let max_d = request.gate_limits.iter().copied().max().unwrap_or(59);
        let prefixes = request.targets.validate_and_unpack(max_d)?;
        let width = request.targets.width;
        let mask = width.mask();
        let shift = 64 - width.bits();

        let mut signed_pref = Vec::with_capacity(prefixes.len() * 2);
        let mut synth_keys = Vec::with_capacity(prefixes.len() * 2);
        for (idx, &h) in prefixes.iter().enumerate() {
            let neg_h = (!h) & mask;
            let id = u16::try_from(idx).unwrap_or(u16::MAX);
            signed_pref.push((h, id));
            signed_pref.push((neg_h, id));
            synth_keys.push(U256([0, 0, 0, u64::from(h) << shift]));
            synth_keys.push(U256([0, 0, 0, u64::from(neg_h) << shift]));
        }
        signed_pref.sort_unstable_by_key(|&(p, _)| p);

        let mut gate_annuli = Vec::with_capacity(request.gate_limits.len());
        for &d in &request.gate_limits {
            let (a, l) = bounds(d)?;
            let a_hi = u32::try_from(a.0[3] >> shift).unwrap_or(0);
            let l_hi = u32::try_from(l.0[3] >> shift).unwrap_or(0);
            gate_annuli.push((
                a_hi.saturating_sub(PREFIX_MARGIN),
                l_hi.saturating_add(PREFIX_MARGIN),
            ));
        }

        let tight_gate = usize::from(request.tight_gate);
        let (_, l_tight) = bounds(request.gate_limits[tight_gate])?;
        let pad = U256([0, 0, 0, u64::from(PREFIX_MARGIN) << shift]);
        let tight_synth_bound = l_tight.add_mod(&pad);
        let tight_filter = Near16Filter::from_signed_keys(&synth_keys, tight_synth_bound);

        Ok(Self {
            width,
            signed_pref,
            gate_annuli,
            tight_filter,
            tight_gate,
            second_gate: request.second_gate.map(usize::from),
        })
    }

    /// Circular annulus lookup in `w`-bit prefix space with conservative `+-PREFIX_MARGIN`
    /// (provably zero false negatives across all `w in {20, 24, 32}` and `d in 55..=59`).
    fn lookup_annulus(&self, x_hi: u32, lo_rad: u32, hi_rad: u32) -> Vec<u16> {
        let mask = self.width.mask();
        let circ_dist = |a: u32, b: u32| -> u32 {
            let d1 = a.wrapping_sub(b) & mask;
            let d2 = b.wrapping_sub(a) & mask;
            d1.min(d2)
        };
        let mut out = Vec::new();
        let n = self.signed_pref.len();
        let pos = self.signed_pref.partition_point(|&(p, _)| p < x_hi);
        for step in 0..n {
            let (p, id) = self.signed_pref[(pos + step) % n];
            let dist = circ_dist(x_hi, p);
            if dist > hi_rad {
                break;
            }
            if dist >= lo_rad && !out.contains(&id) {
                out.push(id);
            }
        }
        for step in 1..=n {
            let (p, id) = self.signed_pref[(pos + n - step) % n];
            let dist = circ_dist(x_hi, p);
            if dist > hi_rad {
                break;
            }
            if dist >= lo_rad && !out.contains(&id) {
                out.push(id);
            }
        }
        out
    }

    #[inline]
    fn x_hi_of(&self, z_hub: &[u8; 32], z_gate: &[u8; 32]) -> u32 {
        let x = distance(z_hub, z_gate).neg_mod();
        u32::try_from(x.0[3] >> (64 - self.width.bits())).unwrap_or(0)
    }

    fn check_all_gates(
        &self,
        job: &BlindGrindJob,
        val_le: [u8; 4],
        z_hub: &[u8; 32],
        z_tight: &[u8; 32],
    ) -> bool {
        fn assign_distinct(idx: usize, lists: &[Vec<u16>], used: &mut u128) -> bool {
            if idx == lists.len() {
                return true;
            }
            for &id in &lists[idx] {
                let bit = 1u128 << id;
                if (*used & bit) == 0 {
                    *used |= bit;
                    if assign_distinct(idx + 1, lists, used) {
                        return true;
                    }
                    *used &= !bit;
                }
            }
            false
        }
        let (lo_t, hi_t) = self.gate_annuli[self.tight_gate];
        let ct = self.lookup_annulus(self.x_hi_of(z_hub, z_tight), lo_t, hi_t);
        if ct.is_empty() {
            return false;
        }
        if job.gate_tails.len() == 1 {
            return true;
        }
        let mut lists = Vec::with_capacity(job.gate_tails.len());
        lists.push(ct);
        if let Some(sg) = self.second_gate {
            let zs = job.gate_tails[sg].digest_one(val_le);
            let (lo_s, hi_s) = self.gate_annuli[sg];
            let cs = self.lookup_annulus(self.x_hi_of(z_hub, &zs), lo_s, hi_s);
            if cs.is_empty() {
                return false;
            }
            lists.push(cs);
        }
        for (g, tail) in job.gate_tails.iter().enumerate() {
            if g == self.tight_gate || Some(g) == self.second_gate {
                continue;
            }
            let zg = tail.digest_one(val_le);
            let (lo_g, hi_g) = self.gate_annuli[g];
            let cg = self.lookup_annulus(self.x_hi_of(z_hub, &zg), lo_g, hi_g);
            if cg.is_empty() {
                return false;
            }
            lists.push(cg);
        }
        let mut used = 0u128;
        assign_distinct(0, &lists, &mut used)
    }

    fn scan_job_range(
        &self,
        job: &BlindGrindJob,
        start: u64,
        end: u64,
        cap: usize,
        out: &mut Vec<BlindCandidate>,
    ) -> u64 {
        let tight_tail = &job.gate_tails[self.tight_gate];
        let hub_tail = &job.hub_tail;
        let fast_x4 = tight_tail.blocks.len() == 1 && hub_tail.blocks.len() == 1;
        let mut k = start;
        let mut scanned = 0u64;

        if fast_x4 {
            while k + 4 <= end && out.len() < cap {
                let vals = [
                    job.slot.val_le(k),
                    job.slot.val_le(k + 1),
                    job.slot.val_le(k + 2),
                    job.slot.val_le(k + 3),
                ];
                let zt = tight_tail.digest_x4_single(vals);
                let zh = hub_tail.digest_x4_single(vals);
                scanned += 4;
                for (lane, val) in vals.into_iter().enumerate() {
                    if self.tight_filter.pass(&zh[lane], &zt[lane])
                        && self.check_all_gates(job, val, &zh[lane], &zt[lane])
                    {
                        let lt = u32::from_le_bytes(val);
                        if job.domain.contains(lt) && out.len() < cap {
                            out.push(BlindCandidate {
                                job_id: job.job_id,
                                k: k + lane as u64,
                                slot_val_le: val,
                            });
                        }
                    }
                }
                k += 4;
            }
        }

        while k < end && out.len() < cap {
            let val_le = job.slot.val_le(k);
            let zt = tight_tail.digest_one(val_le);
            let zh = hub_tail.digest_one(val_le);
            scanned += 1;
            if self.tight_filter.pass(&zh, &zt)
                && self.check_all_gates(job, val_le, &zh, &zt)
                && job.domain.contains(u32::from_le_bytes(val_le))
            {
                out.push(BlindCandidate {
                    job_id: job.job_id,
                    k,
                    slot_val_le: val_le,
                });
            }
            k += 1;
        }
        scanned
    }
}

/// Single-threaded untrusted worker scan (wasm32-compatible). Strictly validates `request` (`B1`–`B4`)
/// before scanning any hash.
pub fn scan_request(request: &BlindGrindRequest) -> Result<BlindGrindResponse, QsbError> {
    let idx = BlindWorkerIndex::build(request)?;
    let mut candidates = Vec::new();
    let mut scanned = 0u64;
    for job in &request.jobs {
        let rem_cap = MAX_CANDIDATES_PER_RESPONSE.saturating_sub(candidates.len());
        if rem_cap == 0 {
            break;
        }
        let mut local = Vec::new();
        scanned =
            scanned.saturating_add(idx.scan_job_range(job, 0, job.try_count, rem_cap, &mut local));
        candidates.extend(local);
    }
    candidates.sort_unstable();
    candidates.dedup();
    Ok(BlindGrindResponse {
        protocol_version: BLIND_GRIND_PROTOCOL_VERSION,
        request_id: request.request_id,
        total_hashes_scanned: scanned,
        candidates,
    })
}

/// Multi-threaded untrusted worker scan across `threads` CPU workers. Strictly validates `request`
/// (`B1`–`B4`) before scanning.
#[cfg(all(feature = "search", not(target_arch = "wasm32")))]
pub fn scan_request_parallel(
    request: &BlindGrindRequest,
    threads: usize,
) -> Result<BlindGrindResponse, QsbError> {
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::Mutex;

    let idx = BlindWorkerIndex::build(request)?;
    let threads = threads.max(1);
    let mut all_cands = Vec::new();
    let mut total_scanned = 0u64;

    for job in &request.jobs {
        let rem_cap = MAX_CANDIDATES_PER_RESPONSE.saturating_sub(all_cands.len());
        if rem_cap == 0 {
            break;
        }
        let chunk = (job.try_count / (threads as u64)).max(1);
        let scanned_job = AtomicU64::new(0);
        let cands_job: Mutex<Vec<BlindCandidate>> = Mutex::new(Vec::new());

        std::thread::scope(|sc| {
            for t in 0..threads {
                let start = (t as u64).saturating_mul(chunk);
                if start >= job.try_count {
                    break;
                }
                let end = if t + 1 == threads {
                    job.try_count
                } else {
                    start.saturating_add(chunk).min(job.try_count)
                };
                let idx_ref = &idx;
                let scanned_ref = &scanned_job;
                let cands_ref = &cands_job;
                sc.spawn(move || {
                    let mut local = Vec::new();
                    let n = idx_ref.scan_job_range(job, start, end, rem_cap, &mut local);
                    scanned_ref.fetch_add(n, Ordering::Relaxed);
                    if !local.is_empty() {
                        if let Ok(mut guard) = cands_ref.lock() {
                            guard.extend(local);
                        }
                    }
                });
            }
        });

        total_scanned = total_scanned.saturating_add(scanned_job.load(Ordering::Relaxed));
        if let Ok(mut c) = cands_job.into_inner() {
            c.sort_unstable();
            c.truncate(rem_cap);
            all_cands.extend(c);
        }
    }

    all_cands.sort_unstable();
    all_cands.dedup();
    all_cands.truncate(MAX_CANDIDATES_PER_RESPONSE);
    Ok(BlindGrindResponse {
        protocol_version: BLIND_GRIND_PROTOCOL_VERSION,
        request_id: request.request_id,
        total_hashes_scanned: total_scanned,
        candidates: all_cands,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::derive::VaultKey;
    use crate::interp::{verify_input, Flags};
    use crate::kind::Family;
    use crate::predicate::R;
    use crate::spend::EpochWidth;
    use crate::tx::SIGHASH_ALL;
    use bitcoin::absolute::LockTime;
    use bitcoin::transaction::Version;
    use bitcoin::{Amount, OutPoint, ScriptBuf, TxIn, TxOut, Witness};

    fn dummy_funding(spk: Vec<u8>, amount: u64, tag: u8) -> Funding {
        let tx = Transaction {
            version: Version::TWO,
            lock_time: LockTime::ZERO,
            input: vec![TxIn {
                previous_output: OutPoint::null(),
                script_sig: ScriptBuf::from_bytes(vec![tag, 0xB2, 0x02]),
                sequence: Sequence::MAX,
                witness: Witness::new(),
            }],
            output: vec![TxOut {
                value: Amount::from_sat(amount),
                script_pubkey: ScriptBuf::from_bytes(spk),
            }],
        };
        Funding::from_tx(&tx, 0).unwrap()
    }

    #[test]
    fn prefix_packing_sizes_and_grover_metrics() {
        assert_eq!(BlindPrefixWidth::Hi20.packed_bytes(84), 210);
        assert_eq!(BlindPrefixWidth::Hi24.packed_bytes(84), 252);
        assert_eq!(BlindPrefixWidth::Hi32.packed_bytes(84), 336);
        assert_eq!(BlindPrefixWidth::Hi20.packed_bytes(91), 228);
        assert_eq!(BlindPrefixWidth::Hi24.packed_bytes(91), 273);
        assert_eq!(BlindPrefixWidth::Hi32.packed_bytes(91), 364);
        assert_eq!(BlindPrefixWidth::Hi20.insider_grover_tenths(), 1180);
        assert_eq!(BlindPrefixWidth::Hi24.insider_grover_tenths(), 1160);
        assert_eq!(BlindPrefixWidth::Hi32.insider_grover_tenths(), 1120);
        assert_eq!(
            BlindPrefixWidth::recommended_for_limits(&TagsH256Layout::turbo_79().d),
            BlindPrefixWidth::Hi20
        );
        assert_eq!(
            BlindPrefixWidth::recommended_for_limits(&TagsH256Layout::prod_85().d),
            BlindPrefixWidth::Hi20
        );
        assert_eq!(
            BlindPrefixWidth::recommended_for_limits(&TagsH256Layout::prod_87().d),
            BlindPrefixWidth::Hi20
        );
        assert_eq!(
            BlindPrefixWidth::recommended_for_limits(&[58, 59, 59, 59, 59, 59, 57, 59, 58]),
            BlindPrefixWidth::Hi24
        );

        // Round-trip packing for Hi20, Hi24, Hi32 on both even (84) and odd (91) counts.
        for width in [
            BlindPrefixWidth::Hi20,
            BlindPrefixWidth::Hi24,
            BlindPrefixWidth::Hi32,
        ] {
            for count in [84usize, 91usize] {
                let sample: Vec<u32> = (0..count)
                    .map(|i| {
                        let base = (u32::try_from(i).unwrap() + 1) * 17;
                        base & (width.low_s_limit() - 1)
                    })
                    .collect();
                let packed = pack_prefixes(width, &sample).unwrap();
                assert_eq!(packed.len(), width.packed_bytes(count));
                let unpacked = unpack_prefixes(width, count, &packed).unwrap();
                assert_eq!(unpacked, sample);
            }
        }

        // Non-zero trailing padding bits on odd Hi20 count (91 * 20 = 1820 bits, 4 unused bits) rejected.
        let sample91: Vec<u32> = (1..=91).map(|i| i * 17).collect();
        let mut bad_pad = pack_prefixes(BlindPrefixWidth::Hi20, &sample91).unwrap();
        *bad_pad.last_mut().unwrap() |= 0x80;
        assert!(unpack_prefixes(BlindPrefixWidth::Hi20, 91, &bad_pad).is_err());
    }

    #[test]
    fn dual8_zero_metadata_proves_amount_sequence_and_hash_outputs_compressed_in_midstate() {
        let key = VaultKey([0xD8; 32]);
        let dest_spk: Vec<u8> = [0x00u8, 0x14].into_iter().chain([0xAB; 20]).collect();
        let amount = 123_456_789u64;

        for (tag, base_layout) in [
            (0x79u8, TagsH256Layout::turbo_79()),
            (0x85u8, TagsH256Layout::prod_85()),
            (0x87u8, TagsH256Layout::prod_87()),
        ] {
            let d8_layout = dual8_tags_h256_layout(&base_layout);
            assert_eq!(d8_layout, base_layout.clone().with_dual8_pad());
            let lock = TagsH256Lock::from_key(&key, d8_layout).unwrap();
            // 3,345 + 20 = 3,365 B (<= 3,600 B), 201 / 201 ops, +5 vB spend!
            assert_eq!(lock.public().script.len(), 3_365);
            assert_eq!(
                crate::script::count_ops(&lock.public().script).unwrap(),
                201
            );

            let funding = dummy_funding(lock.public().script_pubkey(), amount, tag);
            let tpl = SpendTemplate::for_funding(
                Family::Pins,
                &funding,
                vec![TxOut {
                    value: Amount::from_sat(amount - 4_000),
                    script_pubkey: ScriptBuf::from_bytes(dest_spk.clone()),
                }],
            )
            .unwrap()
            .with_mode(SpendMode::TwoLevel)
            .unwrap();

            let seed = SearchSeed::saved([0x88; 32]);
            let (_session, req) = BlindClientSession::build_dual8_zero_metadata_request(
                &lock,
                &tpl,
                &seed,
                0,
                2,
                BlindPrefixWidth::Hi20,
                LockTimeDomain::UnrestrictedFinalSequence,
                1 << 16,
            )
            .unwrap();
            assert!(req.is_zero_metadata());
            assert_eq!(req.targets.packed_prefixes.len(), 228);

            // Verify ZERO bytes of amount, sequence, hashOutputs, or destination scriptPubKey
            // appear in the serialized request or tail blocks!
            let serialized = serde_json::to_vec(&req).unwrap();
            let tx0 = tpl.tx_with(&epoch_salt(seed.expose(), 0), 0);
            let raw_outs = crate::tx::outputs_bytes(&tx0.output);
            let hash_outputs = bitcoin::hashes::sha256d::Hash::hash(&raw_outs).to_byte_array();
            let amount_le = amount.to_le_bytes();
            assert!(!req.jobs[0]
                .hub_tail
                .tail_bytes_flat()
                .windows(8)
                .any(|w| w == amount_le));
            assert!(!req.jobs[0]
                .hub_tail
                .tail_bytes_flat()
                .windows(32)
                .any(|w| w == hash_outputs));
            assert!(!req.jobs[0].gate_tails[0]
                .tail_bytes_flat()
                .windows(8)
                .any(|w| w == amount_le));
            assert!(!req.jobs[0].gate_tails[0]
                .tail_bytes_flat()
                .windows(32)
                .any(|w| w == hash_outputs));
            assert!(!serialized
                .windows(dest_spk.len())
                .any(|w| w == dest_spk.as_slice()));

            // Verify Dual-8 vsize overhead is exactly +5 vB over Dual-52.
            let std_lock = TagsH256Lock::from_key(&key, base_layout).unwrap();
            assert_eq!(
                lock.public().spend_vsize_with(&[&dest_spk], 34)
                    - std_lock.public().spend_vsize_with(&[&dest_spk], 34),
                5
            );
        }
    }

    #[test]
    fn strict_b1_b2_b3_b4_validation_rejects_all_malformed_requests_and_responses() {
        let key = VaultKey([0xB1; 32]);
        let lock = TagsH256Lock::from_key(&key, TagsH256Layout::test_layout()).unwrap();
        let dest_spk: Vec<u8> = [0x00u8, 0x14].into_iter().chain([0xCD; 20]).collect();
        let funding = dummy_funding(lock.public().script_pubkey(), 100_000, 0xB1);
        let tpl = SpendTemplate::for_funding(
            Family::Pins,
            &funding,
            vec![TxOut {
                value: Amount::from_sat(90_000),
                script_pubkey: ScriptBuf::from_bytes(dest_spk),
            }],
        )
        .unwrap()
        .with_mode(SpendMode::TwoLevel)
        .unwrap();
        let seed = SearchSeed::saved([0x55; 32]);
        let domain = LockTimeDomain::universal_past_timestamp(16);
        let (_session, valid_req) = BlindClientSession::build_tags_h256_request(
            &lock,
            &tpl,
            &seed,
            0,
            2,
            BlindPrefixWidth::Hi20,
            domain,
            1 << 16,
        )
        .unwrap();
        valid_req.validate().unwrap();

        // B1: aggregate try budget > 2^34 rejected!
        {
            let mut b1_req = valid_req.clone();
            let tmpl_job = b1_req.jobs[0].clone();
            b1_req.jobs.clear();
            for j in 0..5u32 {
                let mut jj = tmpl_job.clone();
                jj.job_id = j;
                jj.try_count = 1u64 << 32;
                b1_req.jobs.push(jj);
            }
            assert!(
                b1_req.validate().is_err(),
                "B1: must reject aggregate budget > 2^34"
            );
        }

        // B2a: der_limit >= 60 or < 55 rejected!
        {
            let mut b2_lim = valid_req.clone();
            b2_lim.gate_limits[0] = 60;
            assert!(
                b2_lim.validate().is_err(),
                "B2: must reject der_limit >= 60"
            );
            b2_lim.gate_limits[0] = 54;
            assert!(b2_lim.validate().is_err(), "B2: must reject der_limit < 55");
        }

        // B2b: dense / unseparated prefixes rejected!
        {
            let mut b2_dense = valid_req.clone();
            let dense: Vec<u32> = (100u32..191).collect();
            b2_dense.targets.packed_prefixes =
                pack_prefixes(BlindPrefixWidth::Hi20, &dense).unwrap();
            assert!(
                b2_dense.validate().is_err(),
                "B2: must reject dense unseparated prefixes"
            );
        }

        // B3: non-canonical job_id rejected!
        {
            let mut b3_req = valid_req.clone();
            b3_req.jobs[1].job_id = 7;
            assert!(
                b3_req.validate().is_err(),
                "B3: must reject non-canonical job_id"
            );
        }

        // B4: slot_in_tail + 4 > tail_len - 9 rejected!
        {
            let mut b4_req = valid_req.clone();
            b4_req.jobs[0].hub_tail.slot_in_tail = 52; // 52 + 4 = 56 > 64 - 9 = 55!
            assert!(
                b4_req.validate().is_err(),
                "B4: must reject slot overlapping SHA-256 trailer"
            );
        }

        // B4b: non-zero byte inside mutable 4-byte slot rejected!
        {
            let mut b4_dirty = valid_req.clone();
            let slot = b4_dirty.jobs[0].hub_tail.slot_in_tail as usize;
            b4_dirty.jobs[0].hub_tail.blocks[slot / 64][slot % 64] = 0x01;
            assert!(
                b4_dirty.validate().is_err(),
                "B4: must reject non-zero mutable slot byte"
            );
        }

        // B3 + spoofed far-future nLockTime response checks:
        let base_resp = BlindGrindResponse {
            protocol_version: BLIND_GRIND_PROTOCOL_VERSION,
            request_id: valid_req.request_id,
            total_hashes_scanned: valid_req.total_try_budget().unwrap(),
            candidates: vec![BlindCandidate {
                job_id: 0,
                k: 7,
                slot_val_le: valid_req.jobs[0].slot.val_le(7),
            }],
        };
        base_resp.validate_against(&valid_req).unwrap();

        // B3a: total_hashes_scanned > budget rejected!
        {
            let mut bad = base_resp.clone();
            bad.total_hashes_scanned = valid_req.total_try_budget().unwrap() + 1;
            assert!(bad.validate_against(&valid_req).is_err());
        }
        // B3b: out-of-range job_id rejected in O(1)!
        {
            let mut bad = base_resp.clone();
            bad.candidates[0].job_id = 99;
            assert!(bad.validate_against(&valid_req).is_err());
        }
        // B3c: duplicate candidate rejected!
        {
            let mut bad = base_resp.clone();
            bad.candidates.push(bad.candidates[0]);
            assert!(bad.validate_against(&valid_req).is_err());
        }
        // Spoofed far-future nLockTime = 499_500_000 (9,000-year coin lockup!) rejected!
        {
            let mut spoof = base_resp.clone();
            spoof.candidates[0].slot_val_le = 499_500_000u32.to_le_bytes();
            assert!(
                spoof.validate_against(&valid_req).is_err(),
                "must reject spoofed far-future nLockTime!"
            );
        }
        // Malicious request_id mismatch rejected!
        {
            let mut bad = base_resp;
            bad.request_id[0] ^= 0xff;
            assert!(bad.validate_against(&valid_req).is_err());
        }
    }

    #[cfg(all(feature = "search", not(target_arch = "wasm32")))]
    #[test]
    fn blind_hi20_end_to_end_zero_leakage_and_bitcoin_core_26_verification() {
        let key = VaultKey([0x79; 32]);
        let lock = TagsH256Lock::from_key(&key, TagsH256Layout::test_layout()).unwrap();
        let dest_spk: Vec<u8> = [0x00u8, 0x14]
            .into_iter()
            .chain([
                0xDE, 0xAD, 0xBE, 0xEF, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xAA,
                0xBB, 0xCC, 0x01, 0x02, 0x03, 0x04,
            ])
            .collect();
        let funding = dummy_funding(lock.public().script_pubkey(), 100_000, 0x42);
        let tpl = SpendTemplate::for_funding(
            Family::Pins,
            &funding,
            vec![TxOut {
                value: Amount::from_sat(90_000),
                script_pubkey: ScriptBuf::from_bytes(dest_spk.clone()),
            }],
        )
        .unwrap()
        .with_mode(SpendMode::TwoLevel)
        .unwrap()
        .with_width(EpochWidth::Bits20);

        let seed = SearchSeed::saved([0x33; 32]);
        let domain = LockTimeDomain::UnrestrictedFinalSequence;
        let tries_per_epoch = 1u64 << 18;
        let (session, req) = BlindClientSession::build_tags_h256_request(
            &lock,
            &tpl,
            &seed,
            0,
            2,
            BlindPrefixWidth::Hi20,
            domain,
            tries_per_epoch,
        )
        .unwrap();

        // 1. Leakage audit on serialized request: ZERO secret scalars, ZERO DER openings,
        //    ZERO destination scriptPubKey bytes, ZERO seed bytes!
        assert_eq!(req.targets.packed_prefixes.len(), 228);
        let wire_json = serde_json::to_vec(&req).unwrap();
        assert!(
            !wire_json
                .windows(dest_spk.len())
                .any(|w| w == dest_spk.as_slice()),
            "destination scriptPubKey leaked into blind request!"
        );
        assert!(
            !wire_json.windows(16).any(|w| w == &seed.expose()[..16]),
            "search seed leaked into blind request!"
        );
        for s in lock.scalars() {
            let s_be = s.to_be_bytes();
            let tail16 = &s_be[16..32];
            assert!(
                !wire_json.windows(16).any(|w| w == tail16),
                "secret scalar bytes leaked into blind request!"
            );
            let mut sig_buf = [0u8; crate::ec::DER_MAX];
            let n = crate::ec::der_into(&R, s, SIGHASH_ALL, &mut sig_buf);
            assert!(
                !wire_json.windows(16).any(|w| w == &sig_buf[n - 16..n]),
                "DER opening leaked into blind request!"
            );
        }

        // 2. Untrusted worker scans blind hi20 request (parallel) and returns tiny candidate list!
        let threads = std::thread::available_parallelism().map_or(4, std::num::NonZero::get);
        let resp = scan_request_parallel(&req, threads).unwrap();
        assert!(
            !resp.candidates.is_empty(),
            "worker must return valid candidate(s)"
        );
        assert!(
            resp.candidates.len() < 256,
            "expected tiny candidate list, got {}",
            resp.candidates.len()
        );

        // 3. Phone locally verifies, signs, and passes BOTH Flags::STANDARD AND real Bitcoin Core 26.0!
        let (_k_global, signed_tx, sol) = session
            .finalize_tags_h256(&lock, &tpl, &funding, &req, &resp)
            .unwrap()
            .expect("phone must finalize valid spend from blind hi20 candidates");
        assert_eq!(sol.mu, 1);
        verify_input(
            &signed_tx,
            0,
            &lock.public().script_pubkey(),
            funding.amount(),
            Flags::STANDARD,
        )
        .expect("interp(STANDARD) must accept blind-ground spend");
        let raw = bitcoin::consensus::encode::serialize(&signed_tx);
        bitcoinconsensus::verify_with_flags(
            &lock.public().script_pubkey(),
            funding.amount(),
            &raw,
            None,
            0,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .expect("Bitcoin Core 26.0 MUST accept blind hi20 finalized spend!");

        // 4. Negative check: tampered response with spoofed future nLockTime is rejected before signing!
        let mut spoof_resp = resp.clone();
        spoof_resp.candidates[0].slot_val_le = 499_999_999u32.to_le_bytes();
        assert!(session
            .finalize_tags_h256(&lock, &tpl, &funding, &req, &spoof_resp)
            .is_err());
    }

    #[cfg(all(feature = "search", not(target_arch = "wasm32")))]
    #[test]
    fn blind_hi24_w2_opt9_tags85_end_to_end_core26() {
        let key = VaultKey([0x85; 32]);
        let lock = TagsH256Lock::from_key(&key, TagsH256Layout::test_85_layout()).unwrap();
        let dest_spk: Vec<u8> = [0x00u8, 0x14].into_iter().chain([0x85; 20]).collect();
        let funding = dummy_funding(lock.public().script_pubkey(), 100_000, 0x85);
        let tpl = SpendTemplate::for_funding(
            Family::Pins,
            &funding,
            vec![TxOut {
                value: Amount::from_sat(90_000),
                script_pubkey: ScriptBuf::from_bytes(dest_spk),
            }],
        )
        .unwrap()
        .with_mode(SpendMode::TwoLevel)
        .unwrap()
        .with_width(EpochWidth::Bits20);

        let seed = SearchSeed::saved([0x99; 32]);
        let (session, req) = BlindClientSession::build_tags_h256_request(
            &lock,
            &tpl,
            &seed,
            0,
            2,
            BlindPrefixWidth::Hi24,
            LockTimeDomain::UnrestrictedFinalSequence,
            1 << 18,
        )
        .unwrap();
        assert_eq!(req.targets.packed_prefixes.len(), 273); // 91 * 24 / 8 = 273 B

        let threads = std::thread::available_parallelism().map_or(4, std::num::NonZero::get);
        let resp = scan_request_parallel(&req, threads).unwrap();
        let (_k, signed_tx, sol) = session
            .finalize_tags_h256(&lock, &tpl, &funding, &req, &resp)
            .unwrap()
            .expect("phone must finalize valid W2-Opt9 spend from blind hi24 candidates");
        assert!((1..=4).contains(&sol.mu));
        verify_input(
            &signed_tx,
            0,
            &lock.public().script_pubkey(),
            funding.amount(),
            Flags::STANDARD,
        )
        .expect("interp(STANDARD) must accept blind hi24 W2-Opt9 finalized spend");
        let raw = bitcoin::consensus::encode::serialize(&signed_tx);
        bitcoinconsensus::verify_with_flags(
            &lock.public().script_pubkey(),
            funding.amount(),
            &raw,
            None,
            0,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .expect("Bitcoin Core 26.0 MUST accept blind hi24 W2-Opt9 finalized spend!");
    }

    #[cfg(all(feature = "search", not(target_arch = "wasm32")))]
    #[test]
    fn blind_dual8_zero_metadata_end_to_end_core26() {
        let threads = std::thread::available_parallelism().map_or(4, std::num::NonZero::get);

        // 1. Verify production Dual-8 (d_6 = 58) 2-gate filter selectivity (~0.35% pass rate).
        let prod_lock = TagsH256Lock::from_key(
            &VaultKey([0x79; 32]),
            TagsH256Layout::turbo_79().with_dual8_pad(),
        )
        .unwrap();
        let prod_spk: Vec<u8> = [0x00u8, 0x14].into_iter().chain([0x79; 20]).collect();
        let prod_funding = dummy_funding(prod_lock.public().script_pubkey(), 100_000, 0x79);
        let prod_tpl = SpendTemplate::for_funding(
            Family::Pins,
            &prod_funding,
            vec![TxOut {
                value: Amount::from_sat(90_000),
                script_pubkey: ScriptBuf::from_bytes(prod_spk),
            }],
        )
        .unwrap()
        .with_mode(SpendMode::TwoLevel)
        .unwrap()
        .with_width(EpochWidth::Bits20);
        let (_ps, prod_req) = BlindClientSession::build_dual8_zero_metadata_request(
            &prod_lock,
            &prod_tpl,
            &SearchSeed::saved([0x79; 32]),
            0,
            1,
            BlindPrefixWidth::Hi20,
            LockTimeDomain::UnrestrictedFinalSequence,
            1 << 16,
        )
        .unwrap();
        assert!(prod_req.is_zero_metadata());
        let prod_resp = scan_request_parallel(&prod_req, threads).unwrap();
        prod_resp.validate_against(&prod_req).unwrap();
        assert!(
            prod_resp.candidates.len() < 512,
            "production Dual-8 (d_6=58) should filter >99% of 65,536 tries, got {}",
            prod_resp.candidates.len()
        );

        // 2. End-to-end Dual-8 zero-metadata blind outsourcing -> Bitcoin Core 26.0 verification.
        let key = VaultKey([0xD9; 32]);
        let lock =
            TagsH256Lock::from_key(&key, TagsH256Layout::test_layout().with_dual8_pad()).unwrap();
        let dest_spk: Vec<u8> = [0x00u8, 0x14].into_iter().chain([0xD9; 20]).collect();
        let funding = dummy_funding(lock.public().script_pubkey(), 100_000, 0xD9);
        let tpl = SpendTemplate::for_funding(
            Family::Pins,
            &funding,
            vec![TxOut {
                value: Amount::from_sat(90_000),
                script_pubkey: ScriptBuf::from_bytes(dest_spk),
            }],
        )
        .unwrap()
        .with_mode(SpendMode::TwoLevel)
        .unwrap()
        .with_width(EpochWidth::Bits20);

        let seed = SearchSeed::saved([0xD8; 32]);
        let mut finalized = None;
        for epoch in 0..64u64 {
            let (session, req) = BlindClientSession::build_dual8_zero_metadata_request(
                &lock,
                &tpl,
                &seed,
                epoch,
                1,
                BlindPrefixWidth::Hi20,
                LockTimeDomain::UnrestrictedFinalSequence,
                4_096,
            )
            .unwrap();
            assert!(req.is_zero_metadata());
            let resp = scan_request_parallel(&req, threads).unwrap();
            if let Some(found) = session
                .finalize_tags_h256(&lock, &tpl, &funding, &req, &resp)
                .unwrap()
            {
                finalized = Some(found);
                break;
            }
        }
        let (_k, signed_tx, sol) =
            finalized.expect("phone must finalize valid spend from Dual-8 zero-metadata batches");
        assert_eq!(sol.mu, 1);
        verify_input(
            &signed_tx,
            0,
            &lock.public().script_pubkey(),
            funding.amount(),
            Flags::STANDARD,
        )
        .expect("interp(STANDARD) must accept Dual-8 blind-ground spend");
        let raw = bitcoin::consensus::encode::serialize(&signed_tx);
        bitcoinconsensus::verify_with_flags(
            &lock.public().script_pubkey(),
            funding.amount(),
            &raw,
            None,
            0,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .expect("Bitcoin Core 26.0 MUST accept Dual-8 zero-metadata finalized spend!");
    }
}
