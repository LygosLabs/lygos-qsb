//! Minimal-AND `SHA-256d` Garbled Circuit Engine (`56,833` ANDs), `H1` Free-XOR `hi16`/`hi20`
//! Authenticated Outputs (`0` Extra ANDs), Hardware AES-NI `GKWY20` TCCR (+ Portable Fallback),
//! 4-Round Malicious 3-Way Rotated `3PC-GC`, and Hardened Dual-Execution `2PC-GC`.
//!
//! Security properties built in from day 1:
//! - **`H1` Fixed:** `hi16_offsets` (`2PC`) and `hi20_offsets` (`3PC`) are computed directly
//!   inside the garbled circuit as Free-XOR output wires (`0` extra AND gates) and authenticated
//!   by the garbled output-label MAC + commit-then-reveal check.
//! - **`H3`/`G3` Fixed:** All-zero seeds and duplicate session IDs are rejected; every 2PC
//!   direction carries an explicit [`GcDirection`] domain tag preventing reflection attacks.
//! - **`G1` Fixed:** `session_id` and `direction` are bound into every `secp256k1` Base OT point,
//!   ephemeral key, OT pad, IKNP PRG expansion, and KOS15 `chi` challenge.
//! - **`G2` Fixed:** All binary wire decoders enforce strict static byte and count caps before
//!   allocating.
//! - **`G4` Fixed:** Aligned cell prefixes are validated for bounds & `2*L_59` separation and
//!   bound into every transcript digest and output-label MAC.

use bitcoin::hashes::{sha256, Hash, HashEngine};
use bitcoin::secp256k1::{PublicKey, Scalar, Secp256k1, SecretKey};
use lygos_qsb::aes::{self, RoundKeys};
use lygos_qsb::predicate::R as PQSB_R;
use lygos_qsb::sha256::{IV, K256};
use lygos_qsb::u256::U256;
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

use crate::{
    ct_eq, require_nonzero_seed, sha256_parts, validate_aligned_cell_prefixes, MultisigError,
    WireReader, MAX_ALIGNED_CELL_PREFIX, MAX_MPC_COMMITMENTS, MIN_ALIGNED_CELL_PREFIX,
};

// ================================================================================================
// Constants & Domain-Separated TCCR Tweaks
// ================================================================================================

/// Computational security parameter for `secp256k1` Endemic Base OT (`128` base OTs).
pub const OT_BASE_COUNT: usize = 128;
/// Extra consistency check rows for maliciously-secure KOS15 IKNP OT extension.
const OT_KOS_CHECK_BITS: usize = 128;
/// Max wire size of a `Gc2PcBatchMsg2` frame (`G2` DoS cap).
pub const MAX_2PC_MSG2_BYTES: usize = 64 * 1024;
/// Max wire size of an `OtBaseQuery` frame (`G2` DoS cap).
pub const MAX_OT_BASE_QUERY_BYTES: usize = 16 * 1024;
/// Max wire size of an `OtEvalResponse` frame (`G2` DoS cap).
pub const MAX_OT_EVAL_RESP_BYTES: usize = 4 * 1024 * 1024;
/// Max wire size of an `OtCiphertexts` frame (`G2` DoS cap).
pub const MAX_OT_CT_BYTES: usize = 4 * 1024 * 1024;

/// Disjoint TCCR tweak high-words (zero collision across AND gates, label commits, output auth).
const TWEAK_AND_GATE: u64 = 0;
const TWEAK_OUT_AUTH_0: u64 = 1;
const TWEAK_OUT_AUTH_1: u64 = 2;
const TWEAK_INPUT_COMMIT_0: u64 = 3;
const TWEAK_INPUT_COMMIT_1: u64 = 4;
const TWEAK_OT_EXT: u64 = 5;

// ================================================================================================
// Aligned-Cell 240-Bit XOR Secret Share (`ZeroizeOnDrop`)
// ================================================================================================

/// Aligned-cell 240-bit XOR secret share (`s = (prefix << 240) | (off_1 ^ off_2)`).
#[derive(Clone, PartialEq, Eq, Zeroize, ZeroizeOnDrop)]
pub struct XorCellShare {
    prefix: u16,
    offset: [u8; 30],
}

impl std::fmt::Debug for XorCellShare {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("XorCellShare")
            .field("prefix", &format_args!("{:#06x}", self.prefix))
            .finish_non_exhaustive()
    }
}

impl XorCellShare {
    /// Construct a validated aligned-cell XOR share.
    pub fn new(prefix: u16, offset: [u8; 30]) -> Result<Self, MultisigError> {
        if !(MIN_ALIGNED_CELL_PREFIX..=MAX_ALIGNED_CELL_PREFIX).contains(&prefix) {
            return Err(MultisigError::Setup(format!(
                "XorCellShare prefix {prefix:#06x} outside valid low-S range"
            )));
        }
        Ok(Self { prefix, offset })
    }

    /// Deterministically derive a batch of aligned-cell XOR shares from a non-zero party seed.
    pub fn derive_batch(
        seed: &[u8; 32],
        domain: &[u8],
        prefixes: &[u16],
    ) -> Result<Vec<Self>, MultisigError> {
        require_nonzero_seed(seed, "xor_cell_seed")?;
        validate_aligned_cell_prefixes(prefixes)?;
        let mut out = Vec::with_capacity(prefixes.len());
        for (i, &prefix) in prefixes.iter().enumerate() {
            let h = Zeroizing::new(sha256_parts(&[seed, domain, &(i as u64).to_le_bytes()]));
            let mut offset = [0u8; 30];
            offset.copy_from_slice(&h[..30]);
            out.push(Self { prefix, offset });
        }
        Ok(out)
    }

    pub const fn prefix(&self) -> u16 {
        self.prefix
    }

    pub const fn offset(&self) -> &[u8; 30] {
        &self.offset
    }

    /// Top 16 bits of this party's 240-bit XOR offset share.
    pub const fn hi16_offset(&self) -> u16 {
        u16::from_be_bytes([self.offset[0], self.offset[1]])
    }

    /// Reconstruct combined big-endian 32-byte scalar `s = (prefix << 240) | (self ^ other)`.
    pub fn combine_be(&self, other: &Self) -> Result<Zeroizing<[u8; 32]>, MultisigError> {
        if self.prefix != other.prefix {
            return Err(MultisigError::Setup(format!(
                "XorCellShare prefix mismatch: {:#06x} vs {:#06x}",
                self.prefix, other.prefix
            )));
        }
        let mut s_be = Zeroizing::new([0u8; 32]);
        s_be[0] = (self.prefix >> 8) as u8;
        s_be[1] = (self.prefix & 0xff) as u8;
        for i in 0..30 {
            s_be[2 + i] = self.offset[i] ^ other.offset[i];
        }
        Ok(s_be)
    }

    /// Reconstruct combined `U256` scalar.
    pub fn combine_u256(&self, other: &Self) -> Result<U256, MultisigError> {
        let s_be = self.combine_be(other)?;
        Ok(U256::from_be_bytes(&s_be))
    }
}

// ================================================================================================
// Optimized Minimal-AND SHA-256d Boolean Circuit Compiler (`56,833` ANDs!)
// ================================================================================================

type Wire = u32;
const W_ZERO: Wire = 0;
const W_ONE: Wire = 1;

#[derive(Clone, Copy, Debug)]
enum Gate {
    Inv(Wire, Wire),
    Xor(Wire, Wire, Wire),
    And(Wire, Wire, Wire),
}

/// Compiled minimal-AND `SHA-256d` boolean circuit for `XorCellDer60`.
#[derive(Clone)]
pub struct Sha256dCircuit {
    pub num_wires: usize,
    pub num_inputs: usize,
    gates: Vec<Gate>,
    pub outputs: Vec<Wire>,
    pub and_count: usize,
    pub xor_count: usize,
    pub block_ands: [usize; 3],
}

struct CircuitBuilder {
    next_wire: Wire,
    num_inputs: usize,
    gates: Vec<Gate>,
    and_count: usize,
    xor_count: usize,
}

impl CircuitBuilder {
    fn new(num_inputs: usize) -> Self {
        Self {
            next_wire: (2 + num_inputs) as Wire,
            num_inputs,
            gates: Vec::with_capacity(210_000),
            and_count: 0,
            xor_count: 0,
        }
    }

    #[inline]
    fn alloc(&mut self) -> Wire {
        let w = self.next_wire;
        self.next_wire += 1;
        w
    }

    #[inline]
    const fn const_bit(b: bool) -> Wire {
        if b {
            W_ONE
        } else {
            W_ZERO
        }
    }

    #[inline]
    fn const_u32(v: u32) -> [Wire; 32] {
        core::array::from_fn(|i| Self::const_bit(((v >> i) & 1) != 0))
    }

    #[inline]
    fn is_const_word(w: &[Wire; 32]) -> Option<u32> {
        let mut v = 0u32;
        for (i, &wire) in w.iter().enumerate() {
            if wire == W_ONE {
                v |= 1u32 << i;
            } else if wire != W_ZERO {
                return None;
            }
        }
        Some(v)
    }

    #[inline]
    fn not(&mut self, a: Wire) -> Wire {
        if a == W_ZERO {
            return W_ONE;
        }
        if a == W_ONE {
            return W_ZERO;
        }
        let o = self.alloc();
        self.gates.push(Gate::Inv(a, o));
        o
    }

    #[inline]
    fn xor(&mut self, a: Wire, b: Wire) -> Wire {
        if a == W_ZERO {
            return b;
        }
        if b == W_ZERO {
            return a;
        }
        if a == W_ONE {
            return self.not(b);
        }
        if b == W_ONE {
            return self.not(a);
        }
        if a == b {
            return W_ZERO;
        }
        let o = self.alloc();
        self.gates.push(Gate::Xor(a, b, o));
        self.xor_count += 1;
        o
    }

    #[inline]
    fn and(&mut self, a: Wire, b: Wire) -> Wire {
        if a == W_ZERO || b == W_ZERO {
            return W_ZERO;
        }
        if a == W_ONE {
            return b;
        }
        if b == W_ONE {
            return a;
        }
        if a == b {
            return a;
        }
        let o = self.alloc();
        self.gates.push(Gate::And(a, b, o));
        self.and_count += 1;
        o
    }

    #[inline]
    fn xor32(&mut self, a: [Wire; 32], b: [Wire; 32]) -> [Wire; 32] {
        core::array::from_fn(|i| self.xor(a[i], b[i]))
    }

    #[inline]
    fn xor3_32(&mut self, a: [Wire; 32], b: [Wire; 32], c: [Wire; 32]) -> [Wire; 32] {
        let ab = self.xor32(a, b);
        self.xor32(ab, c)
    }

    #[inline]
    fn rotr32(a: [Wire; 32], r: usize) -> [Wire; 32] {
        core::array::from_fn(|i| a[(i + r) & 31])
    }

    #[inline]
    fn shr32(a: [Wire; 32], r: usize) -> [Wire; 32] {
        core::array::from_fn(|i| if i + r < 32 { a[i + r] } else { W_ZERO })
    }

    #[inline]
    fn full_adder(&mut self, a: Wire, b: Wire, cin: Wire) -> (Wire, Wire) {
        let axc = self.xor(a, cin);
        let bxc = self.xor(b, cin);
        let sum = self.xor(axc, b);
        let t = self.and(axc, bxc);
        let cout = self.xor(cin, t);
        (sum, cout)
    }

    fn add32(&mut self, a: [Wire; 32], b: [Wire; 32]) -> [Wire; 32] {
        if let (Some(ca), Some(cb)) = (Self::is_const_word(&a), Self::is_const_word(&b)) {
            return Self::const_u32(ca.wrapping_add(cb));
        }
        let mut out = [W_ZERO; 32];
        out[0] = self.xor(a[0], b[0]);
        let mut c = self.and(a[0], b[0]);
        for i in 1..31 {
            let (s, nc) = self.full_adder(a[i], b[i], c);
            out[i] = s;
            c = nc;
        }
        let ab = self.xor(a[31], b[31]);
        out[31] = self.xor(ab, c);
        out
    }

    fn csa32(&mut self, a: [Wire; 32], b: [Wire; 32], c: [Wire; 32]) -> ([Wire; 32], [Wire; 32]) {
        let mut sum = [W_ZERO; 32];
        let mut carry = [W_ZERO; 32];
        for i in 0..31 {
            let (s, co) = self.full_adder(a[i], b[i], c[i]);
            sum[i] = s;
            carry[i + 1] = co;
        }
        let ab = self.xor(a[31], b[31]);
        sum[31] = self.xor(ab, c[31]);
        (sum, carry)
    }

    fn sum_words_opt(&mut self, words: &[[Wire; 32]]) -> [Wire; 32] {
        let mut csum = 0u32;
        let mut vars: Vec<[Wire; 32]> = Vec::with_capacity(words.len());
        for w in words {
            if let Some(c) = Self::is_const_word(w) {
                csum = csum.wrapping_add(c);
            } else {
                vars.push(*w);
            }
        }
        if vars.is_empty() {
            return Self::const_u32(csum);
        }
        if csum != 0 {
            let v0 = vars.remove(0);
            let folded = self.add32(Self::const_u32(csum), v0);
            vars.push(folded);
        }
        while vars.len() >= 3 {
            let a = vars.pop().unwrap_or([W_ZERO; 32]);
            let b = vars.pop().unwrap_or([W_ZERO; 32]);
            let c = vars.pop().unwrap_or([W_ZERO; 32]);
            let (s, cy) = self.csa32(a, b, c);
            vars.push(s);
            vars.push(cy);
        }
        if vars.len() == 2 {
            self.add32(vars[0], vars[1])
        } else {
            vars[0]
        }
    }

    fn ch32(&mut self, e: [Wire; 32], f: [Wire; 32], g: [Wire; 32]) -> [Wire; 32] {
        core::array::from_fn(|i| {
            let fg = self.xor(f[i], g[i]);
            let t = self.and(e[i], fg);
            self.xor(g[i], t)
        })
    }

    fn maj32(&mut self, a: [Wire; 32], b: [Wire; 32], c: [Wire; 32]) -> [Wire; 32] {
        core::array::from_fn(|i| {
            let ab = self.xor(a[i], b[i]);
            let ac = self.xor(a[i], c[i]);
            let t = self.and(ab, ac);
            self.xor(a[i], t)
        })
    }

    fn sha256_compress_opt(
        &mut self,
        state: &[[Wire; 32]; 8],
        w_in: &[[Wire; 32]; 16],
    ) -> [[Wire; 32]; 8] {
        let mut w = [[W_ZERO; 32]; 64];
        w[..16].copy_from_slice(w_in);
        for i in 16..64 {
            let s0 = self.xor3_32(
                Self::rotr32(w[i - 15], 7),
                Self::rotr32(w[i - 15], 18),
                Self::shr32(w[i - 15], 3),
            );
            let s1 = self.xor3_32(
                Self::rotr32(w[i - 2], 17),
                Self::rotr32(w[i - 2], 19),
                Self::shr32(w[i - 2], 10),
            );
            w[i] = self.sum_words_opt(&[w[i - 16], s0, w[i - 7], s1]);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for (i, &ki) in K256.iter().enumerate() {
            let sig1 = self.xor3_32(Self::rotr32(e, 6), Self::rotr32(e, 11), Self::rotr32(e, 25));
            let ch = self.ch32(e, f, g);
            let sig0 = self.xor3_32(Self::rotr32(a, 2), Self::rotr32(a, 13), Self::rotr32(a, 22));
            let maj = self.maj32(a, b, c);

            let (e_new, a_new) =
                if let (Some(ch_), Some(cs1), Some(cch), Some(cd), Some(cs0), Some(cmaj)) = (
                    Self::is_const_word(&h),
                    Self::is_const_word(&sig1),
                    Self::is_const_word(&ch),
                    Self::is_const_word(&d),
                    Self::is_const_word(&sig0),
                    Self::is_const_word(&maj),
                ) {
                    let base_t1 = ch_.wrapping_add(ki).wrapping_add(cs1).wrapping_add(cch);
                    let ce = cd.wrapping_add(base_t1);
                    let ca = cs0.wrapping_add(cmaj).wrapping_add(base_t1);
                    (
                        self.add32(Self::const_u32(ce), w[i]),
                        self.add32(Self::const_u32(ca), w[i]),
                    )
                } else {
                    let t1 = self.sum_words_opt(&[Self::const_u32(ki), w[i], h, sig1, ch]);
                    let en = self.add32(d, t1);
                    let an = self.sum_words_opt(&[t1, sig0, maj]);
                    (en, an)
                };
            h = g;
            g = f;
            f = e;
            e = e_new;
            d = c;
            c = b;
            b = a;
            a = a_new;
        }
        let fin = [a, b, c, d, e, f, g, h];
        core::array::from_fn(|i| self.add32(state[i], fin[i]))
    }

    fn emit_der60_sha256d(
        &mut self,
        prefix: u16,
        off: &[Wire; 240],
    ) -> ([[Wire; 32]; 8], [[Wire; 32]; 8], [usize; 3]) {
        let r_bytes = PQSB_R.to_be_bytes();
        let const_byte = |byte: u8| -> [Wire; 8] {
            core::array::from_fn(|bit| Self::const_bit(((byte >> bit) & 1) != 0))
        };
        let mut der = Vec::with_capacity(60);
        for &byte in &[0x30u8, 0x39, 0x02, 0x15] {
            der.push(const_byte(byte));
        }
        for &byte in &r_bytes[11..32] {
            der.push(const_byte(byte));
        }
        der.push(const_byte(0x02));
        der.push(const_byte(0x20));
        der.push(const_byte((prefix >> 8) as u8));
        der.push(const_byte((prefix & 0xff) as u8));
        for byte_idx in 0..30 {
            let base = 8 * (29 - byte_idx);
            der.push(core::array::from_fn(|bit| off[base + bit]));
        }
        der.push(const_byte(0x01));

        let mut padded = der;
        padded.push(const_byte(0x80));
        while padded.len() % 64 != 56 {
            padded.push([W_ZERO; 8]);
        }
        for byte in (60u64 * 8).to_be_bytes() {
            padded.push(const_byte(byte));
        }

        let pack_block = |blk: &[[Wire; 8]]| -> [[Wire; 32]; 16] {
            let mut w = [[W_ZERO; 32]; 16];
            for wi in 0..16 {
                for byte_in_w in 0..4 {
                    let shift = 8 * (3 - byte_in_w);
                    for bit in 0..8 {
                        w[wi][shift + bit] = blk[4 * wi + byte_in_w][bit];
                    }
                }
            }
            w
        };

        let iv: [[Wire; 32]; 8] = core::array::from_fn(|i| Self::const_u32(IV[i]));
        let w0 = pack_block(&padded[0..64]);
        let w1 = pack_block(&padded[64..128]);

        let a0 = self.and_count;
        let mid = self.sha256_compress_opt(&iv, &w0);
        let b0_ands = self.and_count - a0;

        let a1 = self.and_count;
        let inner = self.sha256_compress_opt(&mid, &w1);
        let b1_ands = self.and_count - a1;

        let mut w2 = [[W_ZERO; 32]; 16];
        w2[..8].copy_from_slice(&inner);
        w2[8] = Self::const_u32(0x8000_0000);
        w2[15] = Self::const_u32(256);
        let a2 = self.and_count;
        let outer = self.sha256_compress_opt(&iv, &w2);
        let b2_ands = self.and_count - a2;

        (inner, outer, [b0_ands, b1_ands, b2_ands])
    }
}

impl Sha256dCircuit {
    /// Build optimized 2PC Circuit B (`480` inputs = `o1(240) || o2(240)`):
    /// `272` outputs = `256` `OP_HASH256` commitment bits + `16` **`H1` authenticated Free-XOR
    /// `hi16_offset` bits** (`0` extra AND gates; `56,833` ANDs for `prefix = 0x1234`).
    pub fn build_2pc_h1(prefix: u16) -> Self {
        let mut b = CircuitBuilder::new(480);
        let o1: [Wire; 240] = core::array::from_fn(|i| (2 + i) as Wire);
        let o2: [Wire; 240] = core::array::from_fn(|i| (2 + 240 + i) as Wire);
        let off: [Wire; 240] = core::array::from_fn(|i| b.xor(o1[i], o2[i]));

        let (_inner, outer, block_ands) = b.emit_der60_sha256d(prefix, &off);

        let mut outputs = Vec::with_capacity(272);
        for w in &outer {
            for byte_in_w in (0..4).rev() {
                for bit in 0..8 {
                    outputs.push(w[8 * byte_in_w + bit]);
                }
            }
        }
        // `H1` FIX: expose top 16 bits of combined 240-bit offset (`off[224..240]`) directly as
        // authenticated Free-XOR outputs (`0` extra AND gates!).
        for bit in 0..16 {
            outputs.push(off[224 + bit]);
        }

        Self {
            num_wires: b.next_wire as usize,
            num_inputs: b.num_inputs,
            gates: b.gates,
            outputs,
            and_count: b.and_count,
            xor_count: b.xor_count,
            block_ands,
        }
    }

    /// Build optimized 3PC Circuit B (`1,232` inputs = `off_A(240) || off_B(240) || off_C(240) ||
    /// share_A(256) || share_B(256)`):
    /// `532` outputs = `256` `C_j` (`OP_HASH256`) + `20` `hi20` (for `hi36(s_j)`) + `256`
    /// `share_C = Tag_j ^ share_A ^ share_B` (all extra wires Free-XOR, **`0` extra ANDs**!).
    pub fn build_3pc_rss(prefix: u16) -> Self {
        let mut b = CircuitBuilder::new(240 * 3 + 256 * 2);
        let off_a: [Wire; 240] = core::array::from_fn(|i| (2 + i) as Wire);
        let off_b: [Wire; 240] = core::array::from_fn(|i| (2 + 240 + i) as Wire);
        let off_c: [Wire; 240] = core::array::from_fn(|i| (2 + 480 + i) as Wire);
        let sh_a: [Wire; 256] = core::array::from_fn(|i| (2 + 720 + i) as Wire);
        let sh_b: [Wire; 256] = core::array::from_fn(|i| (2 + 976 + i) as Wire);

        let off_ab: [Wire; 240] = core::array::from_fn(|i| b.xor(off_a[i], off_b[i]));
        let off: [Wire; 240] = core::array::from_fn(|i| b.xor(off_ab[i], off_c[i]));

        let (inner, outer, block_ands) = b.emit_der60_sha256d(prefix, &off);

        let mut outputs = Vec::with_capacity(532);
        // 0..256: C_j = SHA256d(DER(R, s_j, 0x01))
        for w in &outer {
            for byte_in_w in (0..4).rev() {
                for bit in 0..8 {
                    outputs.push(w[8 * byte_in_w + bit]);
                }
            }
        }
        // 256..276: hi20 = off[220..240] (top 20 bits of 240-bit offset -> exact hi36(s_j)!)
        for bit in 0..20 {
            outputs.push(off[220 + bit]);
        }
        // 276..532: share_C = Tag_j ^ share_A ^ share_B (0 extra ANDs!)
        let mut tag_bits = [W_ZERO; 256];
        let mut k = 0usize;
        for w in &inner {
            for byte_in_w in (0..4).rev() {
                for bit in 0..8 {
                    tag_bits[k] = w[8 * byte_in_w + bit];
                    k += 1;
                }
            }
        }
        for ((&tb, &sa), &sb) in tag_bits.iter().zip(&sh_a).zip(&sh_b) {
            let ab = b.xor(sa, sb);
            outputs.push(b.xor(tb, ab));
        }

        Self {
            num_wires: b.next_wire as usize,
            num_inputs: b.num_inputs,
            gates: b.gates,
            outputs,
            and_count: b.and_count,
            xor_count: b.xor_count,
            block_ands,
        }
    }

    /// Plaintext evaluation helper for verification tests.
    pub fn eval_plain(&self, input_bits: &[bool]) -> Vec<bool> {
        let mut w = vec![false; self.num_wires];
        w[1] = true;
        for (i, &bit) in input_bits.iter().take(self.num_inputs).enumerate() {
            w[2 + i] = bit;
        }
        for &g in &self.gates {
            match g {
                Gate::Inv(a, o) => w[o as usize] = !w[a as usize],
                Gate::Xor(a, b, o) => w[o as usize] = w[a as usize] ^ w[b as usize],
                Gate::And(a, b, o) => w[o as usize] = w[a as usize] & w[b as usize],
            }
        }
        self.outputs.iter().map(|&ow| w[ow as usize]).collect()
    }
}

/// Pack a 30-byte offset into 240 LSB-first circuit bits matching `emit_der60_sha256d`.
#[inline]
fn offset30_to_bits(off: &[u8; 30]) -> [bool; 240] {
    let mut bits = [false; 240];
    for (byte_idx, &byte) in off.iter().enumerate() {
        let base = 8 * (29 - byte_idx);
        for bit in 0..8 {
            bits[base + bit] = ((byte >> bit) & 1) != 0;
        }
    }
    bits
}

/// Pack a 32-byte tag share into 256 circuit bits matching byte-LSB order.
#[inline]
fn bytes32_to_bits(bytes: &[u8; 32]) -> [bool; 256] {
    let mut bits = [false; 256];
    for i in 0..256 {
        bits[i] = ((bytes[i / 8] >> (i % 8)) & 1) != 0;
    }
    bits
}

/// Unpack 256 circuit bits into a 32-byte array.
#[inline]
fn bits256_to_bytes(bits: &[bool]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, &b) in bits.iter().take(256).enumerate() {
        if b {
            out[i / 8] |= 1u8 << (i % 8);
        }
    }
    out
}

/// Unpack `hi16` (16 bits `off[224..240]`) into big-endian `u16` matching `offset[0..2]`.
#[inline]
fn bits16_to_hi16(bits: &[bool]) -> u16 {
    let mut v = 0u16;
    for (bit, &b) in bits.iter().take(16).enumerate() {
        if b {
            v |= 1u16 << bit;
        }
    }
    v
}

/// Unpack `hi20` (20 bits `off[220..240]`) combined with 16-bit `prefix` into exact 36-bit `hi36`.
#[inline]
fn prefix_and_bits20_to_hi36(prefix: u16, bits20: &[bool]) -> u64 {
    let mut lo20 = 0u64;
    for (bit, &b) in bits20.iter().take(20).enumerate() {
        if b {
            lo20 |= 1u64 << bit;
        }
    }
    (u64::from(prefix) << 20) | lo20
}

// ================================================================================================
// Hardware AES-NI GKWY20 Theorem 4 TCCR + Bit-Exact Portable Fallback
// ================================================================================================

/// Fixed-key AES-128 GKWY20 Theorem 4 TCCR engine:
/// `H(x, t) = AES_K(AES_K(x) ^ t) ^ AES_K(x)` (2 AES calls per hash).
#[derive(Clone)]
pub struct TccrEngine {
    rk: RoundKeys,
    rk_bytes: [[u8; 16]; 11],
    use_aesni: bool,
}

impl TccrEngine {
    /// Construct a TCCR engine auto-selecting x86_64 AES-NI when available, else portable AES.
    pub fn new(key: [u8; 16]) -> Self {
        let rk = RoundKeys::expand(&key);
        let rk_bytes = rk.bytes();
        #[cfg(target_arch = "x86_64")]
        let use_aesni = std::arch::is_x86_feature_detected!("aes");
        #[cfg(not(target_arch = "x86_64"))]
        let use_aesni = false;
        Self {
            rk,
            rk_bytes,
            use_aesni,
        }
    }

    /// Construct a strictly portable TCCR engine (for differential verification against AES-NI).
    pub fn new_portable(key: [u8; 16]) -> Self {
        let rk = RoundKeys::expand(&key);
        let rk_bytes = rk.bytes();
        Self {
            rk,
            rk_bytes,
            use_aesni: false,
        }
    }

    pub const fn is_hardware_aesni(&self) -> bool {
        self.use_aesni
    }

    #[inline]
    fn tweak_block(tweak_hi: u64, tweak_lo: u64) -> [u8; 16] {
        let mut t = [0u8; 16];
        t[..8].copy_from_slice(&tweak_lo.to_le_bytes());
        t[8..16].copy_from_slice(&tweak_hi.to_le_bytes());
        t
    }

    #[inline]
    fn xor16(a: [u8; 16], b: [u8; 16]) -> [u8; 16] {
        core::array::from_fn(|i| a[i] ^ b[i])
    }

    /// Single TCCR evaluation `H(x, (tweak_hi, tweak_lo))`.
    #[inline]
    pub fn hash(&self, x: [u8; 16], tweak_hi: u64, tweak_lo: u64) -> [u8; 16] {
        #[cfg(target_arch = "x86_64")]
        if self.use_aesni {
            // SAFETY: `self.use_aesni` verified `aes` CPU feature at construction.
            #[allow(unsafe_code)]
            return unsafe { aesni::tccr_hash1(&self.rk_bytes, x, tweak_hi, tweak_lo) };
        }
        let y = aes::encrypt(&self.rk, &x);
        let yt = Self::xor16(y, Self::tweak_block(tweak_hi, tweak_lo));
        let e = aes::encrypt(&self.rk, &yt);
        Self::xor16(e, y)
    }

    /// Dual TCCR evaluation `(H(x0, t0), H(x1, t1))`.
    #[inline]
    pub fn hash2(
        &self,
        x0: [u8; 16],
        x1: [u8; 16],
        t0: (u64, u64),
        t1: (u64, u64),
    ) -> ([u8; 16], [u8; 16]) {
        #[cfg(target_arch = "x86_64")]
        if self.use_aesni {
            // SAFETY: `self.use_aesni` verified `aes` CPU feature at construction.
            #[allow(unsafe_code)]
            return unsafe { aesni::tccr_hash2(&self.rk_bytes, x0, x1, t0, t1) };
        }
        (self.hash(x0, t0.0, t0.1), self.hash(x1, t1.0, t1.1))
    }

    /// Quad TCCR evaluation for Half-Gates garbling (4 AES pipelines in parallel).
    #[inline]
    pub fn hash4(&self, xs: [[u8; 16]; 4], tweaks: [(u64, u64); 4]) -> [[u8; 16]; 4] {
        #[cfg(target_arch = "x86_64")]
        if self.use_aesni {
            // SAFETY: `self.use_aesni` verified `aes` CPU feature at construction.
            #[allow(unsafe_code)]
            return unsafe { aesni::tccr_hash4(&self.rk_bytes, xs, tweaks) };
        }
        core::array::from_fn(|i| self.hash(xs[i], tweaks[i].0, tweaks[i].1))
    }
}

#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
mod aesni {
    use std::arch::x86_64::*;

    #[inline]
    #[target_feature(enable = "aes,sse2")]
    unsafe fn load_rk(rk_bytes: &[[u8; 16]; 11]) -> [__m128i; 11] {
        core::array::from_fn(|r| _mm_loadu_si128(rk_bytes[r].as_ptr().cast()))
    }

    #[inline]
    #[target_feature(enable = "aes,sse2")]
    unsafe fn enc1(rk: &[__m128i; 11], mut x: __m128i) -> __m128i {
        x = _mm_xor_si128(x, rk[0]);
        for key in &rk[1..10] {
            x = _mm_aesenc_si128(x, *key);
        }
        _mm_aesenclast_si128(x, rk[10])
    }

    #[inline]
    #[target_feature(enable = "aes,sse2")]
    unsafe fn enc2(rk: &[__m128i; 11], mut a: __m128i, mut b: __m128i) -> (__m128i, __m128i) {
        a = _mm_xor_si128(a, rk[0]);
        b = _mm_xor_si128(b, rk[0]);
        for key in &rk[1..10] {
            a = _mm_aesenc_si128(a, *key);
            b = _mm_aesenc_si128(b, *key);
        }
        (
            _mm_aesenclast_si128(a, rk[10]),
            _mm_aesenclast_si128(b, rk[10]),
        )
    }

    #[inline]
    #[target_feature(enable = "aes,sse2")]
    unsafe fn enc4(rk: &[__m128i; 11], mut b: [__m128i; 4]) -> [__m128i; 4] {
        for v in &mut b {
            *v = _mm_xor_si128(*v, rk[0]);
        }
        for key in &rk[1..10] {
            for v in &mut b {
                *v = _mm_aesenc_si128(*v, *key);
            }
        }
        for v in &mut b {
            *v = _mm_aesenclast_si128(*v, rk[10]);
        }
        b
    }

    #[target_feature(enable = "aes,sse2")]
    pub unsafe fn tccr_hash1(
        rk_bytes: &[[u8; 16]; 11],
        x: [u8; 16],
        tweak_hi: u64,
        tweak_lo: u64,
    ) -> [u8; 16] {
        let rk = load_rk(rk_bytes);
        let vx = _mm_loadu_si128(x.as_ptr().cast());
        let vt = _mm_set_epi64x(tweak_hi as i64, tweak_lo as i64);
        let y = enc1(&rk, vx);
        let e = enc1(&rk, _mm_xor_si128(y, vt));
        let mut out = [0u8; 16];
        _mm_storeu_si128(out.as_mut_ptr().cast(), _mm_xor_si128(e, y));
        out
    }

    #[target_feature(enable = "aes,sse2")]
    pub unsafe fn tccr_hash2(
        rk_bytes: &[[u8; 16]; 11],
        x0: [u8; 16],
        x1: [u8; 16],
        t0: (u64, u64),
        t1: (u64, u64),
    ) -> ([u8; 16], [u8; 16]) {
        let rk = load_rk(rk_bytes);
        let v0 = _mm_loadu_si128(x0.as_ptr().cast());
        let v1 = _mm_loadu_si128(x1.as_ptr().cast());
        let vt0 = _mm_set_epi64x(t0.0 as i64, t0.1 as i64);
        let vt1 = _mm_set_epi64x(t1.0 as i64, t1.1 as i64);
        let (y0, y1) = enc2(&rk, v0, v1);
        let (e0, e1) = enc2(&rk, _mm_xor_si128(y0, vt0), _mm_xor_si128(y1, vt1));
        let mut o0 = [0u8; 16];
        let mut o1 = [0u8; 16];
        _mm_storeu_si128(o0.as_mut_ptr().cast(), _mm_xor_si128(e0, y0));
        _mm_storeu_si128(o1.as_mut_ptr().cast(), _mm_xor_si128(e1, y1));
        (o0, o1)
    }

    #[target_feature(enable = "aes,sse2")]
    pub unsafe fn tccr_hash4(
        rk_bytes: &[[u8; 16]; 11],
        xs: [[u8; 16]; 4],
        tweaks: [(u64, u64); 4],
    ) -> [[u8; 16]; 4] {
        let rk = load_rk(rk_bytes);
        let vx: [__m128i; 4] = core::array::from_fn(|i| _mm_loadu_si128(xs[i].as_ptr().cast()));
        let vt: [__m128i; 4] =
            core::array::from_fn(|i| _mm_set_epi64x(tweaks[i].0 as i64, tweaks[i].1 as i64));
        let y = enc4(&rk, vx);
        let e = enc4(&rk, core::array::from_fn(|i| _mm_xor_si128(y[i], vt[i])));
        let mut out = [[0u8; 16]; 4];
        for ((slot, &ei), &yi) in out.iter_mut().zip(&e).zip(&y) {
            _mm_storeu_si128(slot.as_mut_ptr().cast(), _mm_xor_si128(ei, yi));
        }
        out
    }
}

// ================================================================================================
// Half-Gates Garbler & Evaluator Core (ZRE15 + GKWY20 TCCR)
// ================================================================================================

#[inline]
fn xor_label(a: [u8; 16], b: [u8; 16]) -> [u8; 16] {
    core::array::from_fn(|i| a[i] ^ b[i])
}

/// Garbled circuit artifact (garbled AND table + per-output-wire decode authenticators).
#[derive(Clone, PartialEq, Eq)]
pub struct GarbledCircuitData {
    pub tccr_key: [u8; 16],
    pub tables: Vec<[[u8; 16]; 2]>,
    pub out_dec: Vec<([u8; 16], [u8; 16])>,
}

impl GarbledCircuitData {
    /// Deterministic `SHA256(tccr_key || tables || out_dec)` for malicious 3PC-GC check.
    pub fn digest(&self) -> [u8; 32] {
        use bitcoin::hashes::{sha256, Hash, HashEngine};
        let mut eng = sha256::HashEngine::default();
        eng.input(b"lqsb/gc/table-hash/v1");
        eng.input(&self.tccr_key);
        for [tg, te] in &self.tables {
            eng.input(tg);
            eng.input(te);
        }
        for (c0, c1) in &self.out_dec {
            eng.input(c0);
            eng.input(c1);
        }
        sha256::Hash::from_engine(eng).to_byte_array()
    }

    /// Exact wire byte size of this garbled circuit (`16 + 32*ANDs + 32*outputs`).
    pub fn wire_bytes(&self) -> usize {
        16 + self.tables.len() * 32 + self.out_dec.len() * 32
    }
}

/// Garbler-side secret labels retained for verification (`ZeroizeOnDrop`).
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct GarblerWireSecrets {
    pub delta: [u8; 16],
    pub input_l0: Vec<[u8; 16]>,
    pub output_l0: Vec<[u8; 16]>,
}

impl GarblerWireSecrets {
    #[inline]
    pub fn active_input_label(&self, idx: usize, bit: bool) -> [u8; 16] {
        if bit {
            xor_label(self.input_l0[idx], self.delta)
        } else {
            self.input_l0[idx]
        }
    }

    #[inline]
    pub fn active_output_label(&self, idx: usize, bit: bool) -> [u8; 16] {
        if bit {
            xor_label(self.output_l0[idx], self.delta)
        } else {
            self.output_l0[idx]
        }
    }
}

/// Deterministic PRG expansion from a 32-byte seed using AES-128 CTR (`lygos_qsb::aes`).
fn prg_expand_labels(seed: &[u8; 32], domain: &[u8], count: usize) -> Vec<[u8; 16]> {
    let key_h = Zeroizing::new(sha256_parts(&[b"lqsb/gc/prg-key/v1", domain, seed]));
    let mut k = [0u8; 16];
    k.copy_from_slice(&key_h[..16]);
    let rk = RoundKeys::expand(&k);
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let mut ctr = [0u8; 16];
        ctr[..8].copy_from_slice(&(i as u64).to_le_bytes());
        out.push(aes::encrypt(&rk, &ctr));
    }
    out
}

/// Garble a [`Sha256dCircuit`] deterministically from `garble_seed` (shared by `G0` and `G1` in
/// 3PC-GC, or private to the Garbler in 2PC-GC).
pub fn garble_circuit(
    circ: &Sha256dCircuit,
    garble_seed: &[u8; 32],
    domain: &[u8],
) -> (GarbledCircuitData, GarblerWireSecrets) {
    let k_h = Zeroizing::new(sha256_parts(&[b"lqsb/gc/tccr-key/v1", domain, garble_seed]));
    let mut tccr_key = [0u8; 16];
    tccr_key.copy_from_slice(&k_h[..16]);

    let d_h = Zeroizing::new(sha256_parts(&[b"lqsb/gc/delta/v1", domain, garble_seed]));
    let mut delta = [0u8; 16];
    delta.copy_from_slice(&d_h[..16]);
    delta[0] |= 1; // Free-XOR point-and-permute LSB = 1

    let input_l0 = prg_expand_labels(garble_seed, domain, circ.num_inputs);
    let tccr = TccrEngine::new(tccr_key);

    let mut w_g = vec![[0u8; 16]; circ.num_wires];
    w_g[W_ONE as usize] = delta;
    for (i, &lbl) in input_l0.iter().enumerate() {
        w_g[2 + i] = lbl;
    }

    let mut tables = Vec::with_capacity(circ.and_count);
    let mut gid = 1u64;
    for &g in &circ.gates {
        match g {
            Gate::Inv(a, o) => {
                w_g[o as usize] = xor_label(w_g[a as usize], delta);
            }
            Gate::Xor(a, b, o) => {
                w_g[o as usize] = xor_label(w_g[a as usize], w_g[b as usize]);
            }
            Gate::And(a, b, o) => {
                let wa0 = w_g[a as usize];
                let wb0 = w_g[b as usize];
                let wa1 = xor_label(wa0, delta);
                let wb1 = xor_label(wb0, delta);
                let pa = (wa0[0] & 1) != 0;
                let pb = (wb0[0] & 1) != 0;
                let t0 = (TWEAK_AND_GATE, gid * 2);
                let t1 = (TWEAK_AND_GATE, gid * 2 + 1);
                gid += 1;

                let h = tccr.hash4([wa0, wa1, wb0, wb1], [t0, t0, t1, t1]);
                let mut tg = xor_label(h[0], h[1]);
                if pb {
                    tg = xor_label(tg, delta);
                }
                let wg = if pa { xor_label(h[0], tg) } else { h[0] };

                let te = xor_label(xor_label(h[2], h[3]), wa0);
                let we = if pb {
                    xor_label(xor_label(h[2], te), wa0)
                } else {
                    h[2]
                };
                w_g[o as usize] = xor_label(wg, we);
                tables.push([tg, te]);
            }
        }
    }

    let mut output_l0 = Vec::with_capacity(circ.outputs.len());
    let mut out_dec = Vec::with_capacity(circ.outputs.len());
    for (idx, &ow) in circ.outputs.iter().enumerate() {
        let l0 = w_g[ow as usize];
        let l1 = xor_label(l0, delta);
        output_l0.push(l0);
        let (c0, c1) = tccr.hash2(
            l0,
            l1,
            (TWEAK_OUT_AUTH_0, idx as u64),
            (TWEAK_OUT_AUTH_1, idx as u64),
        );
        out_dec.push((c0, c1));
    }

    (
        GarbledCircuitData {
            tccr_key,
            tables,
            out_dec,
        },
        GarblerWireSecrets {
            delta,
            input_l0,
            output_l0,
        },
    )
}

/// Evaluate a garbled [`Sha256dCircuit`] given active input labels, returning decoded output bits
/// AND the active output wire labels (for unforgeable MAC verification!).
pub fn eval_garbled_circuit(
    circ: &Sha256dCircuit,
    gc: &GarbledCircuitData,
    active_inputs: &[[u8; 16]],
) -> Result<(Vec<bool>, Vec<[u8; 16]>), MultisigError> {
    if active_inputs.len() != circ.num_inputs {
        return Err(MultisigError::Wire(format!(
            "active input label count {} != {}",
            active_inputs.len(),
            circ.num_inputs
        )));
    }
    if gc.tables.len() != circ.and_count || gc.out_dec.len() != circ.outputs.len() {
        return Err(MultisigError::Wire("garbled circuit size mismatch".into()));
    }
    let tccr = TccrEngine::new(gc.tccr_key);
    let mut w_e = vec![[0u8; 16]; circ.num_wires];
    for (i, &lbl) in active_inputs.iter().enumerate() {
        w_e[2 + i] = lbl;
    }

    let mut tidx = 0usize;
    let mut gid = 1u64;
    for &g in &circ.gates {
        match g {
            Gate::Inv(a, o) => w_e[o as usize] = w_e[a as usize],
            Gate::Xor(a, b, o) => w_e[o as usize] = xor_label(w_e[a as usize], w_e[b as usize]),
            Gate::And(a, b, o) => {
                let wa = w_e[a as usize];
                let wb = w_e[b as usize];
                let sa = (wa[0] & 1) != 0;
                let sb = (wb[0] & 1) != 0;
                let [tg, te] = gc.tables[tidx];
                tidx += 1;
                let t0 = (TWEAK_AND_GATE, gid * 2);
                let t1 = (TWEAK_AND_GATE, gid * 2 + 1);
                gid += 1;

                let (ha, hb) = tccr.hash2(wa, wb, t0, t1);
                let wg = if sa { xor_label(ha, tg) } else { ha };
                let we = if sb {
                    xor_label(xor_label(hb, te), wa)
                } else {
                    hb
                };
                w_e[o as usize] = xor_label(wg, we);
            }
        }
    }

    let mut out_bits = Vec::with_capacity(circ.outputs.len());
    let mut out_labels = Vec::with_capacity(circ.outputs.len());
    for (idx, (&ow, &(c0, c1))) in circ.outputs.iter().zip(gc.out_dec.iter()).enumerate() {
        let lw = w_e[ow as usize];
        let (h0, h1) = tccr.hash2(
            lw,
            lw,
            (TWEAK_OUT_AUTH_0, idx as u64),
            (TWEAK_OUT_AUTH_1, idx as u64),
        );
        let bit = if ct_eq(&h0, &c0) {
            false
        } else if ct_eq(&h1, &c1) {
            true
        } else {
            return Err(MultisigError::Auth(format!(
                "garbled circuit output wire {idx} label authentication failed"
            )));
        };
        out_bits.push(bit);
        out_labels.push(lw);
    }
    Ok((out_bits, out_labels))
}

// ================================================================================================
// 4-Round Malicious 3-Way Rotated `3PC-GC` (Zero-OT, Active Security `t = 1 / 3`)
// ================================================================================================

/// Round 1 message sent by `G0` to `E` for one commitment in its assigned slice.
#[derive(Clone)]
pub struct Gc3PcCommitG0ToE {
    pub commit_idx: usize,
    pub prefix: u16,
    pub gc: GarbledCircuitData,
    /// Active labels for `off_B` (240) + `share_B` (256) = 496 labels (shared with `G1`).
    pub labels_b: Vec<[u8; 16]>,
    /// Active labels for `off_A` (240) + `share_A` (256) = 496 labels (shared with `E`).
    pub labels_a: Vec<[u8; 16]>,
    /// Per-bit label commitments `(H0, H1)` for `off_C` (240) so `E` verifies `G1`'s `labels_c`.
    pub commit_c: Vec<([u8; 16], [u8; 16])>,
}

/// Round 1 message sent by `G1` to `E` for one commitment in its assigned slice.
#[derive(Clone)]
pub struct Gc3PcCommitG1ToE {
    pub commit_idx: usize,
    pub prefix: u16,
    /// `32 B` `SHA256(GC || out_dec)` independently computed by `G1`.
    pub gc_hash: [u8; 32],
    /// `32 B` `SHA256(labels_b)` independently computed by `G1`.
    pub lb_hash: [u8; 32],
    /// Active labels for `off_C` (240) (shared with `E`).
    pub labels_c: Vec<[u8; 16]>,
    /// Per-bit label commitments `(H0, H1)` for `off_A` (240) + `share_A` (256) so `E` verifies `G0`.
    pub commit_a: Vec<([u8; 16], [u8; 16])>,
}

/// Round 2 broadcast from `E` to BOTH `G0` and `G1`: evaluated public commitment `C_j`, `hi36(s_j)`,
/// and unforgeable aggregate active-output-label MAC over wires `0..276`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gc3PcEvalPublic {
    pub commit_idx: usize,
    pub commitment: [u8; 32],
    pub hi36: u64,
    pub public_out_mac: [u8; 32],
}

/// Round 2 private message from `E` ONLY to `G1`: evaluated `share_C = Tag_j ^ share_A ^ share_B`
/// and unforgeable active-output-label MAC over wires `276..532` (never seen by `G0`!).
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct Gc3PcEvalTagShareToG1 {
    #[zeroize(skip)]
    pub commit_idx: usize,
    pub share_c: [u8; 32],
    pub tag_share_out_mac: [u8; 32],
}

/// Retained garbler state for Round 3 verification (`ZeroizeOnDrop`).
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct Gc3PcGarblerState {
    #[zeroize(skip)]
    pub commit_idx: usize,
    #[zeroize(skip)]
    pub prefix: u16,
    pub secrets: GarblerWireSecrets,
}

fn hash_label_slice(domain: &[u8], labels: &[[u8; 16]]) -> [u8; 32] {
    use bitcoin::hashes::{sha256, Hash, HashEngine};
    let mut eng = sha256::HashEngine::default();
    eng.input(domain);
    for l in labels {
        eng.input(l);
    }
    sha256::Hash::from_engine(eng).to_byte_array()
}

fn commit_input_labels(
    tccr: &TccrEngine,
    secrets: &GarblerWireSecrets,
    wire_indices: &[usize],
) -> Vec<([u8; 16], [u8; 16])> {
    wire_indices
        .iter()
        .map(|&wi| {
            let l0 = secrets.input_l0[wi];
            let l1 = xor_label(l0, secrets.delta);
            tccr.hash2(
                l0,
                l1,
                (TWEAK_INPUT_COMMIT_0, wi as u64),
                (TWEAK_INPUT_COMMIT_1, wi as u64),
            )
        })
        .collect()
}

fn verify_input_labels(
    tccr: &TccrEngine,
    labels: &[[u8; 16]],
    commits: &[([u8; 16], [u8; 16])],
    wire_indices: &[usize],
    known_bits: &[bool],
    who: &str,
) -> Result<(), MultisigError> {
    if labels.len() != wire_indices.len()
        || commits.len() != wire_indices.len()
        || known_bits.len() != wire_indices.len()
    {
        return Err(MultisigError::Wire(format!(
            "3PC-GC {who} input label length mismatch"
        )));
    }
    for (k, &wi) in wire_indices.iter().enumerate() {
        let bit = known_bits[k];
        let tweak = if bit {
            (TWEAK_INPUT_COMMIT_1, wi as u64)
        } else {
            (TWEAK_INPUT_COMMIT_0, wi as u64)
        };
        let got = tccr.hash(labels[k], tweak.0, tweak.1);
        let expected = if bit { commits[k].1 } else { commits[k].0 };
        if !ct_eq(&got, &expected) {
            return Err(MultisigError::Auth(format!(
                "3PC-GC malicious input label detected from {who} at wire {wi}"
            )));
        }
    }
    Ok(())
}

/// Round 1 (`G0`): garble one 3PC commitment and prepare `Gc3PcCommitG0ToE`.
#[allow(clippy::too_many_arguments)]
pub fn gc3pc_g0_round1(
    session_id: &[u8; 32],
    commit_idx: usize,
    prefix: u16,
    shared_garble_seed: &[u8; 32],
    off_a: &[u8; 30],
    off_b: &[u8; 30],
    share_a: &[u8; 32],
    share_b: &[u8; 32],
) -> Result<(Gc3PcCommitG0ToE, Gc3PcGarblerState), MultisigError> {
    require_nonzero_seed(session_id, "gc3pc_session_id")?;
    require_nonzero_seed(shared_garble_seed, "gc3pc_shared_garble_seed")?;
    let circ = Sha256dCircuit::build_3pc_rss(prefix);
    let dom = sha256_parts(&[
        b"lqsb/gc3pc/commit/v1",
        session_id,
        &(commit_idx as u64).to_le_bytes(),
        &prefix.to_le_bytes(),
    ]);
    let (gc, secrets) = garble_circuit(&circ, shared_garble_seed, &dom);
    let tccr = TccrEngine::new(gc.tccr_key);

    let bits_off_a = offset30_to_bits(off_a);
    let bits_off_b = offset30_to_bits(off_b);
    let bits_sh_a = bytes32_to_bits(share_a);
    let bits_sh_b = bytes32_to_bits(share_b);

    let mut labels_b = Vec::with_capacity(496);
    for (i, &bit) in bits_off_b.iter().enumerate() {
        labels_b.push(secrets.active_input_label(240 + i, bit));
    }
    for (i, &bit) in bits_sh_b.iter().enumerate() {
        labels_b.push(secrets.active_input_label(976 + i, bit));
    }

    let mut labels_a = Vec::with_capacity(496);
    for (i, &bit) in bits_off_a.iter().enumerate() {
        labels_a.push(secrets.active_input_label(i, bit));
    }
    for (i, &bit) in bits_sh_a.iter().enumerate() {
        labels_a.push(secrets.active_input_label(720 + i, bit));
    }

    let c_indices: Vec<usize> = (480..720).collect();
    let commit_c = commit_input_labels(&tccr, &secrets, &c_indices);

    Ok((
        Gc3PcCommitG0ToE {
            commit_idx,
            prefix,
            gc,
            labels_b,
            labels_a,
            commit_c,
        },
        Gc3PcGarblerState {
            commit_idx,
            prefix,
            secrets,
        },
    ))
}

/// Round 1 (`G1`): independently garble the identical circuit, compute `32 B` `gc_hash` + `lb_hash`,
/// and send `labels_c` + `commit_a` to `E`.
#[allow(clippy::too_many_arguments)]
pub fn gc3pc_g1_round1(
    session_id: &[u8; 32],
    commit_idx: usize,
    prefix: u16,
    shared_garble_seed: &[u8; 32],
    off_b: &[u8; 30],
    off_c: &[u8; 30],
    share_b: &[u8; 32],
) -> Result<(Gc3PcCommitG1ToE, Gc3PcGarblerState), MultisigError> {
    require_nonzero_seed(session_id, "gc3pc_session_id")?;
    require_nonzero_seed(shared_garble_seed, "gc3pc_shared_garble_seed")?;
    let circ = Sha256dCircuit::build_3pc_rss(prefix);
    let dom = sha256_parts(&[
        b"lqsb/gc3pc/commit/v1",
        session_id,
        &(commit_idx as u64).to_le_bytes(),
        &prefix.to_le_bytes(),
    ]);
    let (gc, secrets) = garble_circuit(&circ, shared_garble_seed, &dom);
    let tccr = TccrEngine::new(gc.tccr_key);

    let bits_off_b = offset30_to_bits(off_b);
    let bits_off_c = offset30_to_bits(off_c);
    let bits_sh_b = bytes32_to_bits(share_b);

    let mut labels_b = Vec::with_capacity(496);
    for (i, &bit) in bits_off_b.iter().enumerate() {
        labels_b.push(secrets.active_input_label(240 + i, bit));
    }
    for (i, &bit) in bits_sh_b.iter().enumerate() {
        labels_b.push(secrets.active_input_label(976 + i, bit));
    }

    let mut labels_c = Vec::with_capacity(240);
    for (i, &bit) in bits_off_c.iter().enumerate() {
        labels_c.push(secrets.active_input_label(480 + i, bit));
    }

    let mut a_indices = Vec::with_capacity(496);
    a_indices.extend(0..240);
    a_indices.extend(720..976);
    let commit_a = commit_input_labels(&tccr, &secrets, &a_indices);

    let gc_hash = gc.digest();
    let lb_hash = hash_label_slice(b"lqsb/gc3pc/lb/v1", &labels_b);

    Ok((
        Gc3PcCommitG1ToE {
            commit_idx,
            prefix,
            gc_hash,
            lb_hash,
            labels_c,
            commit_a,
        },
        Gc3PcGarblerState {
            commit_idx,
            prefix,
            secrets,
        },
    ))
}

/// Round 2 (`E`): verify `gc_hash`, `lb_hash`, `G0`'s `labels_a`, and `G1`'s `labels_c`, then
/// evaluate the garbled circuit and compute aggregate output-label MACs.
pub fn gc3pc_eval_round2(
    g0: &Gc3PcCommitG0ToE,
    g1: &Gc3PcCommitG1ToE,
    off_a: &[u8; 30],
    off_c: &[u8; 30],
    share_a: &[u8; 32],
) -> Result<(Gc3PcEvalPublic, Gc3PcEvalTagShareToG1), MultisigError> {
    if g0.commit_idx != g1.commit_idx || g0.prefix != g1.prefix {
        return Err(MultisigError::Wire(
            "3PC-GC G0/G1 commit_idx or prefix mismatch".into(),
        ));
    }
    // 1. Verify G0's garbled table matches G1's 32 B hash.
    if !ct_eq(&g0.gc.digest(), &g1.gc_hash) {
        return Err(MultisigError::Auth(
            "3PC-GC garbled table hash mismatch between G0 and G1".into(),
        ));
    }
    // 2. Verify G0's shared-input labels L_B match G1's hash.
    let lb_h = hash_label_slice(b"lqsb/gc3pc/lb/v1", &g0.labels_b);
    if !ct_eq(&lb_h, &g1.lb_hash) {
        return Err(MultisigError::Auth(
            "3PC-GC L_B input label hash mismatch between G0 and G1".into(),
        ));
    }
    let tccr = TccrEngine::new(g0.gc.tccr_key);

    // 3. Verify G0's L_A against G1's per-bit commitments using E's known (off_A, share_A).
    let bits_off_a = offset30_to_bits(off_a);
    let bits_sh_a = bytes32_to_bits(share_a);
    let mut a_indices = Vec::with_capacity(496);
    a_indices.extend(0..240);
    a_indices.extend(720..976);
    let mut a_bits = Vec::with_capacity(496);
    a_bits.extend_from_slice(&bits_off_a);
    a_bits.extend_from_slice(&bits_sh_a);
    verify_input_labels(&tccr, &g0.labels_a, &g1.commit_a, &a_indices, &a_bits, "G0")?;

    // 4. Verify G1's L_C against G0's per-bit commitments using E's known off_C.
    let bits_off_c = offset30_to_bits(off_c);
    let c_indices: Vec<usize> = (480..720).collect();
    verify_input_labels(
        &tccr,
        &g1.labels_c,
        &g0.commit_c,
        &c_indices,
        &bits_off_c,
        "G1",
    )?;

    // Assemble full 1,232 active input labels: off_A | off_B | off_C | share_A | share_B.
    let mut active_in = vec![[0u8; 16]; 1232];
    active_in[0..240].copy_from_slice(&g0.labels_a[0..240]);
    active_in[240..480].copy_from_slice(&g0.labels_b[0..240]);
    active_in[480..720].copy_from_slice(&g1.labels_c[0..240]);
    active_in[720..976].copy_from_slice(&g0.labels_a[240..496]);
    active_in[976..1232].copy_from_slice(&g0.labels_b[240..496]);

    let circ = Sha256dCircuit::build_3pc_rss(g0.prefix);
    let (out_bits, out_labels) = eval_garbled_circuit(&circ, &g0.gc, &active_in)?;

    let commitment = bits256_to_bytes(&out_bits[0..256]);
    let hi36 = prefix_and_bits20_to_hi36(g0.prefix, &out_bits[256..276]);
    let share_c = bits256_to_bytes(&out_bits[276..532]);

    let public_out_mac = hash_label_slice(b"lqsb/gc3pc/pub-out-mac/v1", &out_labels[0..276]);
    let tag_share_out_mac = hash_label_slice(b"lqsb/gc3pc/tag-out-mac/v1", &out_labels[276..532]);

    Ok((
        Gc3PcEvalPublic {
            commit_idx: g0.commit_idx,
            commitment,
            hi36,
            public_out_mac,
        },
        Gc3PcEvalTagShareToG1 {
            commit_idx: g0.commit_idx,
            share_c,
            tag_share_out_mac,
        },
    ))
}

/// Round 3 (`G0` & `G1`): verify `E`'s public output `(commitment, hi36)` against garbler labels.
pub fn gc3pc_verify_public_output(
    state: &Gc3PcGarblerState,
    eval_pub: &Gc3PcEvalPublic,
) -> Result<(), MultisigError> {
    if state.commit_idx != eval_pub.commit_idx {
        return Err(MultisigError::Wire("3PC-GC commit_idx mismatch".into()));
    }
    if ((eval_pub.hi36 >> 20) as u16) != state.prefix {
        return Err(MultisigError::Auth(
            "3PC-GC evaluated hi36 prefix mismatch".into(),
        ));
    }
    let mut expected_labels = Vec::with_capacity(276);
    let com_bits = bytes32_to_bits(&eval_pub.commitment);
    for (i, &bit) in com_bits.iter().enumerate() {
        expected_labels.push(state.secrets.active_output_label(i, bit));
    }
    for bit_idx in 0..20 {
        let bit = ((eval_pub.hi36 >> bit_idx) & 1) != 0;
        expected_labels.push(state.secrets.active_output_label(256 + bit_idx, bit));
    }
    let exp_mac = hash_label_slice(b"lqsb/gc3pc/pub-out-mac/v1", &expected_labels);
    if !ct_eq(&exp_mac, &eval_pub.public_out_mac) {
        return Err(MultisigError::Auth(
            "3PC-GC Evaluator public output-label MAC verification failed".into(),
        ));
    }
    Ok(())
}

/// Round 3 (`G1` ONLY): verify `E`'s private `share_C` output against `G1`'s garbled labels.
pub fn gc3pc_verify_tag_share_output(
    state: &Gc3PcGarblerState,
    eval_tag: &Gc3PcEvalTagShareToG1,
) -> Result<(), MultisigError> {
    if state.commit_idx != eval_tag.commit_idx {
        return Err(MultisigError::Wire(
            "3PC-GC tag share commit_idx mismatch".into(),
        ));
    }
    let mut expected_labels = Vec::with_capacity(256);
    let sh_bits = bytes32_to_bits(&eval_tag.share_c);
    for (i, &bit) in sh_bits.iter().enumerate() {
        expected_labels.push(state.secrets.active_output_label(276 + i, bit));
    }
    let exp_mac = hash_label_slice(b"lqsb/gc3pc/tag-out-mac/v1", &expected_labels);
    if !ct_eq(&exp_mac, &eval_tag.tag_share_out_mac) {
        return Err(MultisigError::Auth(
            "3PC-GC Evaluator tag-share output-label MAC verification failed".into(),
        ));
    }
    Ok(())
}

/// Exact wire statistics measured during 3-Way Rotated `3PC-GC` vault minting.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Gc3PcWireStats {
    pub num_commitments: usize,
    pub total_ands: usize,
    pub bytes_sent_per_party: usize,
    pub rounds: usize,
}

/// Per-party 3-Seed RSS `Tag_j` shares output by rotated `3PC-GC` (`ZeroizeOnDrop`).
///
/// Party `p` holds `(slot_p, slot_{(p+1)%3})` so `Tag_j = slot_0 ^ slot_1 ^ slot_2`, while
/// learning `0` bits about `Tag_j` alone.
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct Party3PcTagShares {
    pub slot_own0: Vec<[u8; 32]>,
    pub slot_own1: Vec<[u8; 32]>,
}

/// Complete verified output of 4-Round 3-Way Rotated `3PC-GC` vault minting.
pub struct Gc3PcVaultOutput {
    pub commitments: Vec<[u8; 32]>,
    pub hi36: Vec<u64>,
    pub party_tag_shares: [Party3PcTagShares; 3],
    pub transcript_digest: [u8; 32],
    pub wire_stats: Gc3PcWireStats,
}

/// Run the full 4-round 3-way rotated malicious `3PC-GC` minting protocol across all `N`
/// commitments in parallel via `rayon`.
///
/// - `party_slot_seeds`: `[seed_a, seed_b, seed_c]` where in real deployment `P0` holds `(A, B)`,
///   `P1` holds `(B, C)`, `P2` holds `(C, A)` (each slice strictly accesses ONLY the two seeds
///   belonging to each role!).
pub fn run_3pc_gc_rotated_mint(
    session_id: &[u8; 32],
    prefixes: &[u16],
    slot_seeds: &[[u8; 32]; 3],
) -> Result<Gc3PcVaultOutput, MultisigError> {
    require_nonzero_seed(session_id, "gc3pc_session_id")?;
    for (i, s) in slot_seeds.iter().enumerate() {
        require_nonzero_seed(s, &format!("slot_seed[{i}]"))?;
    }
    validate_aligned_cell_prefixes(prefixes)?;

    let n = prefixes.len();
    // Derive per-slot 30 B offsets and 32 B tag masks deterministically from each slot seed.
    let derive_slot_off = |slot: usize, j: usize| -> Zeroizing<[u8; 30]> {
        let h = Zeroizing::new(sha256_parts(&[
            b"lqsb/shamir-2of3/off/v2",
            &slot_seeds[slot],
            &(j as u64).to_le_bytes(),
        ]));
        let mut out = Zeroizing::new([0u8; 30]);
        out.copy_from_slice(&h[..30]);
        out
    };
    let derive_slot_tag_mask = |slot: usize, j: usize| -> Zeroizing<[u8; 32]> {
        Zeroizing::new(sha256_parts(&[
            b"lqsb/shamir-2of3/tag-mask/v2",
            &slot_seeds[slot],
            &(j as u64).to_le_bytes(),
        ]))
    };

    // Each commitment `j` is assigned to rotation slice `r = j % 3`:
    //   r = 0: G0 = P0 (A,B), G1 = P1 (B,C), E = P2 (C,A) -> shared garble seed = B, share_C goes to C
    //   r = 1: G0 = P1 (B,C), G1 = P2 (C,A), E = P0 (A,B) -> shared garble seed = C, share_C goes to A
    //   r = 2: G0 = P2 (C,A), G1 = P0 (A,B), E = P1 (B,C) -> shared garble seed = A, share_C goes to B
    type CommitRes = ([u8; 32], u64, [[u8; 32]; 3], usize, usize);

    let results: Result<Vec<CommitRes>, MultisigError> = (0..n)
        .into_par_iter()
        .map(|j| {
            let r = j % 3;
            let slot_a = r;
            let slot_b = (r + 1) % 3;
            let slot_c = (r + 2) % 3;
            let pfx = prefixes[j];

            let off_a = derive_slot_off(slot_a, j);
            let off_b = derive_slot_off(slot_b, j);
            let off_c = derive_slot_off(slot_c, j);
            let sh_a = derive_slot_tag_mask(slot_a, j);
            let sh_b = derive_slot_tag_mask(slot_b, j);

            let garble_seed = Zeroizing::new(sha256_parts(&[
                b"lqsb/gc3pc/garble-seed/v1",
                session_id,
                &slot_seeds[slot_b],
                &(j as u64).to_le_bytes(),
            ]));

            // Round 1: G0 and G1 garble independently in parallel.
            let (msg_g0, st_g0) = gc3pc_g0_round1(
                session_id,
                j,
                pfx,
                &garble_seed,
                &off_a,
                &off_b,
                &sh_a,
                &sh_b,
            )?;
            let (msg_g1, st_g1) =
                gc3pc_g1_round1(session_id, j, pfx, &garble_seed, &off_b, &off_c, &sh_b)?;

            let ands = msg_g0.gc.tables.len();
            let g0_bytes = msg_g0.gc.wire_bytes()
                + (msg_g0.labels_b.len() + msg_g0.labels_a.len()) * 16
                + msg_g0.commit_c.len() * 32;
            let g1_bytes = 64 + msg_g1.labels_c.len() * 16 + msg_g1.commit_a.len() * 32;
            let e_bytes = 32 + 8 + 32 + 32 + 32; // eval_pub + eval_tag

            // Round 2: E verifies both garblers and evaluates.
            let (eval_pub, eval_tag) = gc3pc_eval_round2(&msg_g0, &msg_g1, &off_a, &off_c, &sh_a)?;

            // Round 3: G0 verifies public output; G1 verifies BOTH public output and share_C.
            gc3pc_verify_public_output(&st_g0, &eval_pub)?;
            gc3pc_verify_public_output(&st_g1, &eval_pub)?;
            gc3pc_verify_tag_share_output(&st_g1, &eval_tag)?;

            let mut tag_slots = [[0u8; 32]; 3];
            tag_slots[slot_a] = *sh_a;
            tag_slots[slot_b] = *sh_b;
            tag_slots[slot_c] = eval_tag.share_c;

            Ok((
                eval_pub.commitment,
                eval_pub.hi36,
                tag_slots,
                ands,
                g0_bytes + g1_bytes + e_bytes,
            ))
        })
        .collect();

    let rows = results?;
    let mut commitments = Vec::with_capacity(n);
    let mut hi36 = Vec::with_capacity(n);
    let mut p0_s0 = Vec::with_capacity(n);
    let mut p0_s1 = Vec::with_capacity(n);
    let mut p1_s0 = Vec::with_capacity(n);
    let mut p1_s1 = Vec::with_capacity(n);
    let mut p2_s0 = Vec::with_capacity(n);
    let mut p2_s1 = Vec::with_capacity(n);
    let mut total_ands = 0usize;
    let mut total_bytes_all3 = 0usize;

    for (com, h36, slots, ands, bytes) in rows {
        commitments.push(com);
        hi36.push(h36);
        p0_s0.push(slots[0]);
        p0_s1.push(slots[1]);
        p1_s0.push(slots[1]);
        p1_s1.push(slots[2]);
        p2_s0.push(slots[2]);
        p2_s1.push(slots[0]);
        total_ands += ands;
        total_bytes_all3 += bytes;
    }

    // Round 4: Final transcript digest verified across all 3 parties (`G4` prefix-bound).
    let mut eng = sha256::HashEngine::default();
    eng.input(b"lqsb/gc3pc/transcript/v1");
    eng.input(session_id);
    for &p in prefixes {
        eng.input(&p.to_be_bytes());
    }
    for c in &commitments {
        eng.input(c);
    }
    for &h in &hi36 {
        eng.input(&h.to_be_bytes());
    }
    let transcript_digest = sha256::Hash::from_engine(eng).to_byte_array();

    Ok(Gc3PcVaultOutput {
        commitments,
        hi36,
        party_tag_shares: [
            Party3PcTagShares {
                slot_own0: p0_s0,
                slot_own1: p0_s1,
            },
            Party3PcTagShares {
                slot_own0: p1_s0,
                slot_own1: p1_s1,
            },
            Party3PcTagShares {
                slot_own0: p2_s0,
                slot_own1: p2_s1,
            },
        ],
        transcript_digest,
        wire_stats: Gc3PcWireStats {
            num_commitments: n,
            total_ands,
            bytes_sent_per_party: total_bytes_all3.div_ceil(3) + 64,
            rounds: 4,
        },
    })
}

// ================================================================================================
// Hardened Malicious Dual-Execution `2PC-GC` (with `H1`, `H3/G3`, `G1`, `G2`, `G4` Fixed!)
// ================================================================================================

/// Explicit 2PC Dual-Execution direction tag (`H3`/`G3`: defeats reflection attacks).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum GcDirection {
    Hot1ToHot2 = 0,
    Hot2ToHot1 = 1,
}

impl GcDirection {
    pub const fn to_byte(self) -> u8 {
        self as u8
    }

    pub fn from_byte(b: u8) -> Result<Self, MultisigError> {
        match b {
            0 => Ok(Self::Hot1ToHot2),
            1 => Ok(Self::Hot2ToHot1),
            _ => Err(MultisigError::Wire(format!("invalid GcDirection byte {b}"))),
        }
    }
}

// --- Session-Bound secp256k1 Endemic Base OT + KOS15 Malicious IKNP OT Extension (`G1` + `G2`) ---

/// Try-and-increment random-oracle hash-to-curve bound to `(tag, session_id, direction, idx, msg)` (`G1`).
fn secp_hash_to_point(
    tag: u8,
    session_id: &[u8; 32],
    dir: GcDirection,
    idx: u16,
    msg: &[u8],
) -> Result<PublicKey, MultisigError> {
    for ctr in 0u32..1024 {
        let h = sha256_parts(&[
            b"lqsb/gc2pc/ot-h2c/v2",
            &[tag, dir.to_byte()],
            session_id,
            &idx.to_be_bytes(),
            msg,
            &ctr.to_be_bytes(),
        ]);
        let mut buf = [0u8; 33];
        buf[0] = 0x02;
        buf[1..33].copy_from_slice(&h);
        if let Ok(pk) = PublicKey::from_slice(&buf) {
            return Ok(pk);
        }
    }
    Err(MultisigError::Setup("secp hash-to-curve exhausted".into()))
}

fn derive_secp_sk(
    seed: &[u8; 32],
    session_id: &[u8; 32],
    dir: GcDirection,
    domain: &[u8],
    idx: u16,
) -> Result<SecretKey, MultisigError> {
    for ctr in 0u32..1024 {
        let h = Zeroizing::new(sha256_parts(&[
            domain,
            &[dir.to_byte()],
            session_id,
            seed,
            &idx.to_be_bytes(),
            &ctr.to_be_bytes(),
        ]));
        if let Ok(sk) = SecretKey::from_slice(&*h) {
            return Ok(sk);
        }
    }
    Err(MultisigError::Setup(
        "failed to derive OT secret key".into(),
    ))
}

fn base_ot_pad(
    session_id: &[u8; 32],
    dir: GcDirection,
    idx: u16,
    branch: u8,
    ephem_pk: &[u8; 33],
    shared_pt: &[u8; 33],
) -> [u8; 16] {
    let h = Zeroizing::new(sha256_parts(&[
        b"lqsb/gc2pc/base-ot-pad/v2",
        &[dir.to_byte(), branch],
        session_id,
        &idx.to_be_bytes(),
        ephem_pk,
        shared_pt,
    ]));
    let mut out = [0u8; 16];
    out.copy_from_slice(&h[..16]);
    out
}

fn iknp_prg_expand(
    key: &[u8; 16],
    session_id: &[u8; 32],
    dir: GcDirection,
    idx: u16,
    n_bytes: usize,
) -> Vec<u8> {
    let k_h = Zeroizing::new(sha256_parts(&[
        b"lqsb/gc2pc/iknp-prg/v2",
        &[dir.to_byte()],
        session_id,
        &idx.to_be_bytes(),
        key,
    ]));
    let mut aes_k = [0u8; 16];
    aes_k.copy_from_slice(&k_h[..16]);
    let rk = RoundKeys::expand(&aes_k);
    let blocks = n_bytes.div_ceil(16);
    let mut out = Vec::with_capacity(blocks * 16);
    for blk in 0..blocks {
        let mut ctr = [0u8; 16];
        ctr[..8].copy_from_slice(&(blk as u64).to_le_bytes());
        ctr[8..10].copy_from_slice(&idx.to_le_bytes());
        ctr[10] = dir.to_byte();
        out.extend_from_slice(&aes::encrypt(&rk, &ctr));
    }
    out.truncate(n_bytes);
    out
}

/// Carryless GF(2^128) multiplication (for KOS15 correlation check).
fn gf128_mul(a: u128, b: u128) -> u128 {
    let mut res = 0u128;
    let mut x = a;
    let mut y = b;
    for _ in 0..128 {
        if (y & 1) != 0 {
            res ^= x;
        }
        let hi = (x >> 127) != 0;
        x <<= 1;
        if hi {
            x ^= 0x87; // x^128 + x^7 + x^2 + x + 1
        }
        y >>= 1;
    }
    res
}

fn kos15_derive_chis(
    session_id: &[u8; 32],
    dir: GcDirection,
    u_cols: &[Vec<u8>],
    m: usize,
) -> Vec<u128> {
    use bitcoin::hashes::{sha256, Hash, HashEngine};
    let mut eng = sha256::HashEngine::default();
    eng.input(b"lqsb/gc2pc/kos15-chi/v2");
    eng.input(&[dir.to_byte()]);
    eng.input(session_id);
    for col in u_cols {
        eng.input(col);
    }
    let seed = sha256::Hash::from_engine(eng).to_byte_array();
    let mut k = [0u8; 16];
    k.copy_from_slice(&seed[..16]);
    let rk = RoundKeys::expand(&k);
    let mut out = Vec::with_capacity(m);
    for i in 0..m {
        let mut ctr = [0u8; 16];
        ctr[..8].copy_from_slice(&(i as u64).to_le_bytes());
        out.push(u128::from_le_bytes(aes::encrypt(&rk, &ctr)));
    }
    out
}

/// Base OT Round 1 message (Garbler -> Evaluator, `128` `secp256k1` Endemic OT queries).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OtBaseQuery {
    pub session_id: [u8; 32],
    pub direction: GcDirection,
    pub items: Vec<([u8; 33], [u8; 33])>,
}

impl OtBaseQuery {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(35 + self.items.len() * 66);
        out.extend_from_slice(&self.session_id);
        out.push(self.direction.to_byte());
        out.extend_from_slice(&(self.items.len() as u16).to_be_bytes());
        for (r0, r1) in &self.items {
            out.extend_from_slice(r0);
            out.extend_from_slice(r1);
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MultisigError> {
        let mut r = WireReader::new(bytes, MAX_OT_BASE_QUERY_BYTES)?;
        let session_id = r.read_exact::<32>()?;
        let direction = GcDirection::from_byte(r.read_u8()?)?;
        let count = usize::from(r.read_u16_be()?);
        if count != OT_BASE_COUNT {
            return Err(MultisigError::Wire(format!(
                "OtBaseQuery count {count} != {OT_BASE_COUNT}"
            )));
        }
        let mut items = Vec::with_capacity(count);
        for _ in 0..count {
            items.push((r.read_exact::<33>()?, r.read_exact::<33>()?));
        }
        r.finish()?;
        Ok(Self {
            session_id,
            direction,
            items,
        })
    }
}

/// Garbler Base-OT secret state (`ZeroizeOnDrop`).
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct OtGarblerState {
    session_id: [u8; 32],
    #[zeroize(skip)]
    direction: GcDirection,
    s_bits: [u8; 16],
    sks: Vec<[u8; 32]>,
}

/// Base OT + KOS15 IKNP Round 2 response (Evaluator -> Garbler).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OtEvalResponse {
    pub session_id: [u8; 32],
    pub direction: GcDirection,
    pub m_ext: usize,
    pub base_resp: Vec<([u8; 33], [u8; 16], [u8; 16])>,
    pub u_cols: Vec<Vec<u8>>,
    pub kos_x: u128,
    pub kos_t: u128,
}

impl OtEvalResponse {
    pub fn to_bytes(&self) -> Vec<u8> {
        let m_bytes = self.m_ext.div_ceil(8);
        let mut out = Vec::with_capacity(72 + self.base_resp.len() * 65 + OT_BASE_COUNT * m_bytes);
        out.extend_from_slice(&self.session_id);
        out.push(self.direction.to_byte());
        out.extend_from_slice(&(self.m_ext as u32).to_be_bytes());
        out.extend_from_slice(&(self.base_resp.len() as u16).to_be_bytes());
        for (epk, c0, c1) in &self.base_resp {
            out.extend_from_slice(epk);
            out.extend_from_slice(c0);
            out.extend_from_slice(c1);
        }
        for col in &self.u_cols {
            out.extend_from_slice(col);
        }
        out.extend_from_slice(&self.kos_x.to_le_bytes());
        out.extend_from_slice(&self.kos_t.to_le_bytes());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MultisigError> {
        let mut r = WireReader::new(bytes, MAX_OT_EVAL_RESP_BYTES)?;
        let session_id = r.read_exact::<32>()?;
        let direction = GcDirection::from_byte(r.read_u8()?)?;
        let m_ext = r.read_u32_be()? as usize;
        let max_m_ext = MAX_MPC_COMMITMENTS * 240 + OT_KOS_CHECK_BITS;
        if m_ext <= OT_KOS_CHECK_BITS || m_ext > max_m_ext {
            return Err(MultisigError::Wire(format!(
                "OtEvalResponse m_ext {m_ext} outside valid bounds"
            )));
        }
        let count = usize::from(r.read_u16_be()?);
        if count != OT_BASE_COUNT {
            return Err(MultisigError::Wire(format!(
                "OtEvalResponse base count {count} != {OT_BASE_COUNT}"
            )));
        }
        let mut base_resp = Vec::with_capacity(count);
        for _ in 0..count {
            base_resp.push((
                r.read_exact::<33>()?,
                r.read_exact::<16>()?,
                r.read_exact::<16>()?,
            ));
        }
        let col_bytes = m_ext.div_ceil(8);
        let mut u_cols = Vec::with_capacity(OT_BASE_COUNT);
        for _ in 0..OT_BASE_COUNT {
            u_cols.push(r.read_bytes_capped(col_bytes, col_bytes)?);
        }
        let kos_x = u128::from_le_bytes(r.read_exact::<16>()?);
        let kos_t = u128::from_le_bytes(r.read_exact::<16>()?);
        r.finish()?;
        Ok(Self {
            session_id,
            direction,
            m_ext,
            base_resp,
            u_cols,
            kos_x,
            kos_t,
        })
    }
}

/// Evaluator OT secret state (`ZeroizeOnDrop`).
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct OtEvaluatorState {
    session_id: [u8; 32],
    #[zeroize(skip)]
    direction: GcDirection,
    choice_bits: Vec<bool>,
    t_rows: Vec<[u8; 16]>,
}

/// Encrypted OT label ciphertexts (Garbler -> Evaluator).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OtCiphertexts {
    pub session_id: [u8; 32],
    pub direction: GcDirection,
    pub pairs: Vec<([u8; 16], [u8; 16])>,
}

impl OtCiphertexts {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(37 + self.pairs.len() * 32);
        out.extend_from_slice(&self.session_id);
        out.push(self.direction.to_byte());
        out.extend_from_slice(&(self.pairs.len() as u32).to_be_bytes());
        for (c0, c1) in &self.pairs {
            out.extend_from_slice(c0);
            out.extend_from_slice(c1);
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MultisigError> {
        let mut r = WireReader::new(bytes, MAX_OT_CT_BYTES)?;
        let session_id = r.read_exact::<32>()?;
        let direction = GcDirection::from_byte(r.read_u8()?)?;
        let count = r.read_u32_be()? as usize;
        let max_pairs = MAX_MPC_COMMITMENTS * 240;
        if count == 0 || count > max_pairs {
            return Err(MultisigError::Wire(format!(
                "OtCiphertexts pair count {count} outside 1..={max_pairs}"
            )));
        }
        let mut pairs = Vec::with_capacity(count);
        for _ in 0..count {
            pairs.push((r.read_exact::<16>()?, r.read_exact::<16>()?));
        }
        r.finish()?;
        Ok(Self {
            session_id,
            direction,
            pairs,
        })
    }
}

/// Step 1 of KOS15 IKNP OT Extension (Garbler acts as Base-OT receiver with secret correlation `s`).
pub fn ot_garbler_init(
    session_id: &[u8; 32],
    direction: GcDirection,
    garbler_seed: &[u8; 32],
) -> Result<(OtBaseQuery, OtGarblerState), MultisigError> {
    require_nonzero_seed(session_id, "ot_session_id")?;
    require_nonzero_seed(garbler_seed, "ot_garbler_seed")?;
    let secp = Secp256k1::new();

    let s_h = Zeroizing::new(sha256_parts(&[
        b"lqsb/gc2pc/ot-s-bits/v2",
        &[direction.to_byte()],
        session_id,
        garbler_seed,
    ]));
    let mut s_bits = [0u8; 16];
    s_bits.copy_from_slice(&s_h[..16]);

    let mut items = Vec::with_capacity(OT_BASE_COUNT);
    let mut sks = Vec::with_capacity(OT_BASE_COUNT);
    for i in 0..OT_BASE_COUNT {
        let idx = i as u16;
        let choice = ((s_bits[i / 8] >> (i % 8)) & 1) != 0;
        let sk = derive_secp_sk(
            garbler_seed,
            session_id,
            direction,
            b"lqsb/gc2pc/ot-sk/v2",
            idx,
        )?;
        let pk = PublicKey::from_secret_key(&secp, &sk);
        let other_tag = sha256_parts(&[
            b"lqsb/gc2pc/ot-other/v2",
            &[direction.to_byte()],
            session_id,
            garbler_seed,
            &idx.to_be_bytes(),
        ]);
        let r_other_pt = secp_hash_to_point(0xff, session_id, direction, idx, &other_tag)?;
        let r_other = r_other_pt.serialize();
        let h_pt = secp_hash_to_point(u8::from(!choice), session_id, direction, idx, &r_other)?;
        let r_choice = pk
            .combine(&h_pt)
            .map_err(|_| MultisigError::Setup("secp OT point add failed".into()))?
            .serialize();

        if choice {
            items.push((r_other, r_choice));
        } else {
            items.push((r_choice, r_other));
        }
        sks.push(sk.secret_bytes());
    }
    Ok((
        OtBaseQuery {
            session_id: *session_id,
            direction,
            items,
        },
        OtGarblerState {
            session_id: *session_id,
            direction,
            s_bits,
            sks,
        },
    ))
}

/// Step 2 of KOS15 IKNP OT Extension (Evaluator responds with 128 Base OTs + `u` matrix + KOS check).
pub fn ot_evaluator_respond(
    session_id: &[u8; 32],
    direction: GcDirection,
    eval_seed: &[u8; 32],
    query: &OtBaseQuery,
    choice_bits: &[bool],
) -> Result<(OtEvalResponse, OtEvaluatorState), MultisigError> {
    require_nonzero_seed(session_id, "ot_session_id")?;
    require_nonzero_seed(eval_seed, "ot_eval_seed")?;
    if !ct_eq(&query.session_id, session_id)
        || query.direction != direction
        || query.items.len() != OT_BASE_COUNT
    {
        return Err(MultisigError::Auth(
            "OtBaseQuery session_id, direction, or count mismatch".into(),
        ));
    }
    if choice_bits.is_empty() || choice_bits.len() > MAX_MPC_COMMITMENTS * 240 {
        return Err(MultisigError::Wire("invalid OT choice_bits length".into()));
    }
    let secp = Secp256k1::new();
    let m_real = choice_bits.len();
    let m_ext = m_real + OT_KOS_CHECK_BITS;
    let m_ext_bytes = m_ext.div_ceil(8);

    // Append 128 random KOS15 check bits derived from (eval_seed, session_id, direction).
    let r_pad = Zeroizing::new(sha256_parts(&[
        b"lqsb/gc2pc/kos-pad/v2",
        &[direction.to_byte()],
        session_id,
        eval_seed,
    ]));
    let mut ext_choices = vec![0u8; m_ext_bytes];
    for (j, &bit) in choice_bits.iter().enumerate() {
        if bit {
            ext_choices[j / 8] |= 1u8 << (j % 8);
        }
    }
    for j in 0..OT_KOS_CHECK_BITS {
        if ((r_pad[j / 8] >> (j % 8)) & 1) != 0 {
            let pos = m_real + j;
            ext_choices[pos / 8] |= 1u8 << (pos % 8);
        }
    }

    let mut base_resp = Vec::with_capacity(OT_BASE_COUNT);
    let mut u_cols = Vec::with_capacity(OT_BASE_COUNT);
    let mut t_cols = Vec::with_capacity(OT_BASE_COUNT);

    for (i, &(r0_b, r1_b)) in query.items.iter().enumerate().take(OT_BASE_COUNT) {
        let idx = i as u16;
        let r0_pt = PublicKey::from_slice(&r0_b)
            .map_err(|_| MultisigError::Wire("invalid Base-OT R0 point".into()))?;
        let r1_pt = PublicKey::from_slice(&r1_b)
            .map_err(|_| MultisigError::Wire("invalid Base-OT R1 point".into()))?;

        let ephem_sk = derive_secp_sk(
            eval_seed,
            session_id,
            direction,
            b"lqsb/gc2pc/ot-ephem/v2",
            idx,
        )?;
        let ephem_pk = PublicKey::from_secret_key(&secp, &ephem_sk).serialize();
        let scalar = Scalar::from(ephem_sk);

        let h1 = secp_hash_to_point(1, session_id, direction, idx, &r1_b)?.negate(&secp);
        let h0 = secp_hash_to_point(0, session_id, direction, idx, &r0_b)?.negate(&secp);
        let pk0 = r0_pt
            .combine(&h1)
            .map_err(|_| MultisigError::Auth("Base-OT pk0 combine failed".into()))?;
        let pk1 = r1_pt
            .combine(&h0)
            .map_err(|_| MultisigError::Auth("Base-OT pk1 combine failed".into()))?;

        let z0 = pk0
            .mul_tweak(&secp, &scalar)
            .map_err(|_| MultisigError::Auth("Base-OT DH0 failed".into()))?
            .serialize();
        let z1 = pk1
            .mul_tweak(&secp, &scalar)
            .map_err(|_| MultisigError::Auth("Base-OT DH1 failed".into()))?
            .serialize();

        let k0_h = Zeroizing::new(sha256_parts(&[
            b"lqsb/gc2pc/ot-k0/v2",
            &[direction.to_byte()],
            session_id,
            eval_seed,
            &idx.to_be_bytes(),
        ]));
        let k1_h = Zeroizing::new(sha256_parts(&[
            b"lqsb/gc2pc/ot-k1/v2",
            &[direction.to_byte()],
            session_id,
            eval_seed,
            &idx.to_be_bytes(),
        ]));
        let mut k0 = [0u8; 16];
        let mut k1 = [0u8; 16];
        k0.copy_from_slice(&k0_h[..16]);
        k1.copy_from_slice(&k1_h[..16]);

        let pad0 = base_ot_pad(session_id, direction, idx, 0, &ephem_pk, &z0);
        let pad1 = base_ot_pad(session_id, direction, idx, 1, &ephem_pk, &z1);
        base_resp.push((ephem_pk, xor_label(k0, pad0), xor_label(k1, pad1)));

        let col0 = iknp_prg_expand(&k0, session_id, direction, idx, m_ext_bytes);
        let col1 = iknp_prg_expand(&k1, session_id, direction, idx, m_ext_bytes);
        let u_col: Vec<u8> = col0
            .iter()
            .zip(&col1)
            .zip(&ext_choices)
            .map(|((&a, &b), &c)| a ^ b ^ c)
            .collect();
        t_cols.push(col0);
        u_cols.push(u_col);
    }

    // Transpose T columns -> rows (m_ext rows of 16 bytes each) and compute KOS15 check.
    let chis = kos15_derive_chis(session_id, direction, &u_cols, m_ext);
    let mut kos_x = 0u128;
    let mut kos_t = 0u128;
    let mut t_rows = Vec::with_capacity(m_real);
    for j in 0..m_ext {
        let mut row = [0u8; 16];
        for i in 0..OT_BASE_COUNT {
            if ((t_cols[i][j / 8] >> (j % 8)) & 1) != 0 {
                row[i / 8] |= 1u8 << (i % 8);
            }
        }
        let bit = ((ext_choices[j / 8] >> (j % 8)) & 1) != 0;
        if bit {
            kos_x ^= chis[j];
        }
        kos_t ^= gf128_mul(u128::from_le_bytes(row), chis[j]);
        if j < m_real {
            t_rows.push(row);
        }
    }

    Ok((
        OtEvalResponse {
            session_id: *session_id,
            direction,
            m_ext,
            base_resp,
            u_cols,
            kos_x,
            kos_t,
        },
        OtEvaluatorState {
            session_id: *session_id,
            direction,
            choice_bits: choice_bits.to_vec(),
            t_rows,
        },
    ))
}

/// Step 3 of KOS15 IKNP OT Extension (Garbler verifies KOS15 consistency check & encrypts labels).
pub fn ot_garbler_encrypt_labels(
    state: &OtGarblerState,
    resp: &OtEvalResponse,
    label_pairs: &[([u8; 16], [u8; 16])],
) -> Result<OtCiphertexts, MultisigError> {
    if !ct_eq(&resp.session_id, &state.session_id)
        || resp.direction != state.direction
        || resp.base_resp.len() != OT_BASE_COUNT
        || resp.u_cols.len() != OT_BASE_COUNT
    {
        return Err(MultisigError::Auth(
            "OtEvalResponse session_id, direction, or count mismatch".into(),
        ));
    }
    let m_real = label_pairs.len();
    let m_ext = m_real + OT_KOS_CHECK_BITS;
    if resp.m_ext != m_ext {
        return Err(MultisigError::Wire("OtEvalResponse m_ext mismatch".into()));
    }
    let m_ext_bytes = m_ext.div_ceil(8);
    let secp = Secp256k1::new();

    let mut q_cols = Vec::with_capacity(OT_BASE_COUNT);
    for i in 0..OT_BASE_COUNT {
        let idx = i as u16;
        if resp.u_cols[i].len() != m_ext_bytes {
            return Err(MultisigError::Wire("OT u_col byte length mismatch".into()));
        }
        let (ephem_pk_b, c0, c1) = resp.base_resp[i];
        let ephem_pt = PublicKey::from_slice(&ephem_pk_b)
            .map_err(|_| MultisigError::Wire("invalid Base-OT ephem pubkey".into()))?;
        let sk = SecretKey::from_slice(&state.sks[i])
            .map_err(|_| MultisigError::Setup("invalid stored OT sk".into()))?;
        let shared_pt = ephem_pt
            .mul_tweak(&secp, &Scalar::from(sk))
            .map_err(|_| MultisigError::Auth("Base-OT Garbler DH failed".into()))?
            .serialize();

        let choice = ((state.s_bits[i / 8] >> (i % 8)) & 1) != 0;
        let pad = base_ot_pad(
            &state.session_id,
            state.direction,
            idx,
            u8::from(choice),
            &ephem_pk_b,
            &shared_pt,
        );
        let k_sel = xor_label(if choice { c1 } else { c0 }, pad);
        let mut q_col =
            iknp_prg_expand(&k_sel, &state.session_id, state.direction, idx, m_ext_bytes);
        if choice {
            for (q_byte, &u_byte) in q_col.iter_mut().zip(resp.u_cols[i].iter()) {
                *q_byte ^= u_byte;
            }
        }
        q_cols.push(q_col);
    }

    // Verify KOS15 malicious correlation check: `q == t ^ (x * delta_s)`.
    let chis = kos15_derive_chis(&state.session_id, state.direction, &resp.u_cols, m_ext);
    let mut kos_q = 0u128;
    let mut q_rows = Vec::with_capacity(m_real);
    for j in 0..m_ext {
        let mut row = [0u8; 16];
        for i in 0..OT_BASE_COUNT {
            if ((q_cols[i][j / 8] >> (j % 8)) & 1) != 0 {
                row[i / 8] |= 1u8 << (i % 8);
            }
        }
        kos_q ^= gf128_mul(u128::from_le_bytes(row), chis[j]);
        if j < m_real {
            q_rows.push(row);
        }
    }
    let s_u128 = u128::from_le_bytes(state.s_bits);
    let expected_q = resp.kos_t ^ gf128_mul(resp.kos_x, s_u128);
    if kos_q != expected_q {
        return Err(MultisigError::Auth(
            "KOS15 malicious OT extension consistency check failed".into(),
        ));
    }

    let ot_tccr_key_h = Zeroizing::new(sha256_parts(&[
        b"lqsb/gc2pc/ot-crhf/v2",
        &[state.direction.to_byte()],
        &state.session_id,
    ]));
    let mut ot_key = [0u8; 16];
    ot_key.copy_from_slice(&ot_tccr_key_h[..16]);
    let tccr = TccrEngine::new(ot_key);

    let mut pairs = Vec::with_capacity(m_real);
    for j in 0..m_real {
        let q0 = q_rows[j];
        let q1 = xor_label(q0, state.s_bits);
        let (h0, h1) = tccr.hash2(q0, q1, (TWEAK_OT_EXT, j as u64), (TWEAK_OT_EXT, j as u64));
        pairs.push((
            xor_label(label_pairs[j].0, h0),
            xor_label(label_pairs[j].1, h1),
        ));
    }

    Ok(OtCiphertexts {
        session_id: state.session_id,
        direction: state.direction,
        pairs,
    })
}

/// Step 4 of KOS15 IKNP OT Extension (Evaluator decrypts chosen input wire labels).
pub fn ot_evaluator_decrypt_labels(
    state: &OtEvaluatorState,
    cts: &OtCiphertexts,
) -> Result<Vec<[u8; 16]>, MultisigError> {
    if !ct_eq(&cts.session_id, &state.session_id)
        || cts.direction != state.direction
        || cts.pairs.len() != state.choice_bits.len()
    {
        return Err(MultisigError::Auth(
            "OtCiphertexts session_id, direction, or count mismatch".into(),
        ));
    }
    let ot_tccr_key_h = Zeroizing::new(sha256_parts(&[
        b"lqsb/gc2pc/ot-crhf/v2",
        &[state.direction.to_byte()],
        &state.session_id,
    ]));
    let mut ot_key = [0u8; 16];
    ot_key.copy_from_slice(&ot_tccr_key_h[..16]);
    let tccr = TccrEngine::new(ot_key);

    let mut out = Vec::with_capacity(cts.pairs.len());
    for (j, (&bit, &(c0, c1))) in state.choice_bits.iter().zip(cts.pairs.iter()).enumerate() {
        let h = tccr.hash(state.t_rows[j], TWEAK_OT_EXT, j as u64);
        let ct = if bit { c1 } else { c0 };
        out.push(xor_label(ct, h));
    }
    Ok(out)
}

// --- Hardened 2PC Batch Messages (`H1` + `G2` + `G4`) ---

/// 2PC Message 1 (Garbler -> Evaluator): garbled circuits + garbler's active input labels.
#[derive(Clone)]
pub struct Gc2PcBatchMsg1 {
    pub session_id: [u8; 32],
    pub direction: GcDirection,
    pub prefixes: Vec<u16>,
    pub garbled: Vec<GarbledCircuitData>,
    pub garbler_input_labels: Vec<Vec<[u8; 16]>>,
}

/// Retained 2PC Garbler secrets (`ZeroizeOnDrop`) for verifying Evaluator's `Gc2PcBatchMsg2`.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct Gc2PcGarblerState {
    pub session_id: [u8; 32],
    #[zeroize(skip)]
    pub direction: GcDirection,
    #[zeroize(skip)]
    pub prefixes: Vec<u16>,
    pub wire_secrets: Vec<GarblerWireSecrets>,
    pub gc_digests: Vec<[u8; 32]>,
}

/// 2PC Message 2 (Evaluator -> Garbler): evaluated `OP_HASH256` commitments, **`H1`-authenticated
/// `hi16_offsets`** from wires `256..272`, aggregate `output_label_mac` over ALL `272 * N` wires,
/// and `G4` prefix-bound `transcript_digest`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gc2PcBatchMsg2 {
    pub session_id: [u8; 32],
    pub direction: GcDirection,
    pub commitments: Vec<[u8; 32]>,
    /// **`H1` FIX:** Combined `hi16_offsets` (`off_1[0..2] ^ off_2[0..2]`) extracted directly from
    /// the 16 Free-XOR authenticated circuit output wires `256..272`!
    pub hi16_offsets: Vec<u16>,
    pub output_label_mac: [u8; 32],
    pub transcript_digest: [u8; 32],
}

impl Gc2PcBatchMsg2 {
    /// Compact binary serialization.
    pub fn to_bytes(&self) -> Vec<u8> {
        let n = self.commitments.len();
        let mut out = Vec::with_capacity(99 + n * 34);
        out.extend_from_slice(&self.session_id);
        out.push(self.direction.to_byte());
        out.extend_from_slice(&(n as u16).to_be_bytes());
        for c in &self.commitments {
            out.extend_from_slice(c);
        }
        for &h in &self.hi16_offsets {
            out.extend_from_slice(&h.to_be_bytes());
        }
        out.extend_from_slice(&self.output_label_mac);
        out.extend_from_slice(&self.transcript_digest);
        out
    }

    /// Bounded wire deserialization (`G2`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MultisigError> {
        let mut r = WireReader::new(bytes, MAX_2PC_MSG2_BYTES)?;
        let session_id = r.read_exact::<32>()?;
        let direction = GcDirection::from_byte(r.read_u8()?)?;
        let n = usize::from(r.read_u16_be()?);
        if n == 0 || n > MAX_MPC_COMMITMENTS {
            return Err(MultisigError::Wire(format!(
                "Gc2PcBatchMsg2 commitment count {n} outside 1..={MAX_MPC_COMMITMENTS}"
            )));
        }
        let mut commitments = Vec::with_capacity(n);
        for _ in 0..n {
            commitments.push(r.read_exact::<32>()?);
        }
        let mut hi16_offsets = Vec::with_capacity(n);
        for _ in 0..n {
            hi16_offsets.push(r.read_u16_be()?);
        }
        let output_label_mac = r.read_exact::<32>()?;
        let transcript_digest = r.read_exact::<32>()?;
        r.finish()?;
        Ok(Self {
            session_id,
            direction,
            commitments,
            hi16_offsets,
            output_label_mac,
            transcript_digest,
        })
    }
}

fn compute_2pc_transcript(
    session_id: &[u8; 32],
    direction: GcDirection,
    prefixes: &[u16],
    gc_digests: &[[u8; 32]],
    commitments: &[[u8; 32]],
    hi16_offsets: &[u16],
) -> [u8; 32] {
    use bitcoin::hashes::{sha256, Hash, HashEngine};
    let mut eng = sha256::HashEngine::default();
    eng.input(b"lqsb/gc2pc/transcript/h1-g4/v2");
    eng.input(&[direction.to_byte()]);
    eng.input(session_id);
    for &p in prefixes {
        eng.input(&p.to_be_bytes());
    }
    for d in gc_digests {
        eng.input(d);
    }
    for c in commitments {
        eng.input(c);
    }
    for &h in hi16_offsets {
        eng.input(&h.to_be_bytes());
    }
    sha256::Hash::from_engine(eng).to_byte_array()
}

/// Garble a batch of `N` `2PC-GC` Circuit B (`H1`: `272` outputs) commitments in parallel.
pub fn garble_2pc_batch(
    shares: &[XorCellShare],
    session_id: &[u8; 32],
    direction: GcDirection,
    garble_seed: &[u8; 32],
) -> Result<(Gc2PcBatchMsg1, Gc2PcGarblerState), MultisigError> {
    require_nonzero_seed(session_id, "gc2pc_session_id")?;
    require_nonzero_seed(garble_seed, "gc2pc_garble_seed")?;
    let prefixes: Vec<u16> = shares.iter().map(XorCellShare::prefix).collect();
    validate_aligned_cell_prefixes(&prefixes)?;

    let rows: Vec<_> = shares
        .par_iter()
        .enumerate()
        .map(|(i, sh)| {
            let circ = Sha256dCircuit::build_2pc_h1(sh.prefix());
            let dom = sha256_parts(&[
                b"lqsb/gc2pc/commit/v2",
                &[direction.to_byte()],
                session_id,
                &(i as u64).to_le_bytes(),
                &sh.prefix().to_be_bytes(),
            ]);
            let (gc, secrets) = garble_circuit(&circ, garble_seed, &dom);
            let digest = gc.digest();
            let bits = offset30_to_bits(sh.offset());
            let g_in: Vec<[u8; 16]> = (0..240)
                .map(|b| secrets.active_input_label(b, bits[b]))
                .collect();
            (gc, g_in, secrets, digest)
        })
        .collect();

    let mut garbled = Vec::with_capacity(shares.len());
    let mut garbler_input_labels = Vec::with_capacity(shares.len());
    let mut wire_secrets = Vec::with_capacity(shares.len());
    let mut gc_digests = Vec::with_capacity(shares.len());
    for (gc, g_in, sec, dig) in rows {
        garbled.push(gc);
        garbler_input_labels.push(g_in);
        wire_secrets.push(sec);
        gc_digests.push(dig);
    }

    Ok((
        Gc2PcBatchMsg1 {
            session_id: *session_id,
            direction,
            prefixes: prefixes.clone(),
            garbled,
            garbler_input_labels,
        },
        Gc2PcGarblerState {
            session_id: *session_id,
            direction,
            prefixes,
            wire_secrets,
            gc_digests,
        },
    ))
}

/// Evaluate a `2PC-GC` batch (`H1`: extracts and authenticates ALL `272` wires = `256` hash + `16` `hi16`!).
pub fn eval_2pc_batch(
    msg1: &Gc2PcBatchMsg1,
    eval_ot_labels: &[[u8; 16]],
) -> Result<Gc2PcBatchMsg2, MultisigError> {
    validate_aligned_cell_prefixes(&msg1.prefixes)?;
    let n = msg1.prefixes.len();
    if msg1.garbled.len() != n
        || msg1.garbler_input_labels.len() != n
        || eval_ot_labels.len() != n * 240
    {
        return Err(MultisigError::Wire("2PC batch length mismatch".into()));
    }

    let rows: Result<Vec<_>, MultisigError> = (0..n)
        .into_par_iter()
        .map(|i| {
            let circ = Sha256dCircuit::build_2pc_h1(msg1.prefixes[i]);
            let mut active_in = Vec::with_capacity(480);
            active_in.extend_from_slice(&msg1.garbler_input_labels[i]);
            active_in.extend_from_slice(&eval_ot_labels[i * 240..(i + 1) * 240]);
            let (bits, labels) = eval_garbled_circuit(&circ, &msg1.garbled[i], &active_in)?;
            let com = bits256_to_bytes(&bits[0..256]);
            let hi16 = bits16_to_hi16(&bits[256..272]);
            let digest = msg1.garbled[i].digest();
            Ok((com, hi16, labels, digest))
        })
        .collect();
    let rows = rows?;

    let mut commitments = Vec::with_capacity(n);
    let mut hi16_offsets = Vec::with_capacity(n);
    let mut gc_digests = Vec::with_capacity(n);
    let mut mac_eng = sha256::HashEngine::default();
    mac_eng.input(b"lqsb/gc2pc/out-mac/h1/v2");
    mac_eng.input(&[msg1.direction.to_byte()]);
    mac_eng.input(&msg1.session_id);
    for (com, hi16, labels, dig) in rows {
        commitments.push(com);
        hi16_offsets.push(hi16);
        gc_digests.push(dig);
        for l in &labels {
            mac_eng.input(l);
        }
    }
    let output_label_mac = sha256::Hash::from_engine(mac_eng).to_byte_array();
    let transcript_digest = compute_2pc_transcript(
        &msg1.session_id,
        msg1.direction,
        &msg1.prefixes,
        &gc_digests,
        &commitments,
        &hi16_offsets,
    );

    Ok(Gc2PcBatchMsg2 {
        session_id: msg1.session_id,
        direction: msg1.direction,
        commitments,
        hi16_offsets,
        output_label_mac,
        transcript_digest,
    })
}

/// Garbler verifies Evaluator's [`Gc2PcBatchMsg2`]: checks `session_id`, `direction`, **`H1`
/// `hi16_offsets` wire labels**, all `256` hash wire labels, and `G4` `transcript_digest`!
pub fn verify_2pc_eval_message(
    state: &Gc2PcGarblerState,
    msg2: &Gc2PcBatchMsg2,
) -> Result<(), MultisigError> {
    if !ct_eq(&msg2.session_id, &state.session_id) || msg2.direction != state.direction {
        return Err(MultisigError::Auth(
            "Gc2PcBatchMsg2 session_id or direction mismatch".into(),
        ));
    }
    let n = state.prefixes.len();
    if msg2.commitments.len() != n || msg2.hi16_offsets.len() != n {
        return Err(MultisigError::Wire(
            "Gc2PcBatchMsg2 commitment or hi16_offsets count mismatch".into(),
        ));
    }

    // Recompute aggregate MAC across ALL `272 * N` output wire labels (`256` hash + `16` H1 `hi16`).
    let mut mac_eng = sha256::HashEngine::default();
    mac_eng.input(b"lqsb/gc2pc/out-mac/h1/v2");
    mac_eng.input(&[state.direction.to_byte()]);
    mac_eng.input(&state.session_id);

    for i in 0..n {
        let sec = &state.wire_secrets[i];
        let com_bits = bytes32_to_bits(&msg2.commitments[i]);
        for (bit_idx, &bit) in com_bits.iter().enumerate() {
            mac_eng.input(&sec.active_output_label(bit_idx, bit));
        }
        let hi16 = msg2.hi16_offsets[i];
        for bit_idx in 0..16 {
            let bit = ((hi16 >> bit_idx) & 1) != 0;
            mac_eng.input(&sec.active_output_label(256 + bit_idx, bit));
        }
    }
    let expected_mac = sha256::Hash::from_engine(mac_eng).to_byte_array();
    if !ct_eq(&expected_mac, &msg2.output_label_mac) {
        return Err(MultisigError::Auth(
            "2PC-GC H1 output-label MAC verification failed (forged commitment or hi16_offset)"
                .into(),
        ));
    }

    let expected_tx = compute_2pc_transcript(
        &state.session_id,
        state.direction,
        &state.prefixes,
        &state.gc_digests,
        &msg2.commitments,
        &msg2.hi16_offsets,
    );
    if !ct_eq(&expected_tx, &msg2.transcript_digest) {
        return Err(MultisigError::Auth(
            "2PC-GC G4 transcript digest verification failed".into(),
        ));
    }
    Ok(())
}

/// Output of Dual-Execution `2PC-GC` minting with **`H1`-authenticated `combined_hi32`**.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DualExec2PcResult {
    pub commitments: Vec<[u8; 32]>,
    pub hi16_offsets: Vec<u16>,
    pub combined_hi32: Vec<u32>,
}

/// Run a single direction of `2PC-GC` (`Garbler -> Evaluator`) using real KOS15 IKNP OT extension.
pub fn run_2pc_direction(
    garbler_shares: &[XorCellShare],
    eval_shares: &[XorCellShare],
    session_id: &[u8; 32],
    direction: GcDirection,
    garbler_seed: &[u8; 32],
    eval_seed: &[u8; 32],
) -> Result<(Gc2PcBatchMsg2, Gc2PcGarblerState), MultisigError> {
    require_nonzero_seed(session_id, "gc2pc_session_id")?;
    require_nonzero_seed(garbler_seed, "gc2pc_garbler_seed")?;
    require_nonzero_seed(eval_seed, "gc2pc_eval_seed")?;
    if ct_eq(garbler_seed, eval_seed) {
        return Err(MultisigError::InvalidSeed(
            "2PC garbler and evaluator seeds must be distinct".into(),
        ));
    }
    if garbler_shares.len() != eval_shares.len() {
        return Err(MultisigError::Setup("2PC share count mismatch".into()));
    }
    for (a, b) in garbler_shares.iter().zip(eval_shares.iter()) {
        if a.prefix() != b.prefix() {
            return Err(MultisigError::Setup("2PC prefix mismatch".into()));
        }
    }

    let (msg1, g_state) = garble_2pc_batch(garbler_shares, session_id, direction, garbler_seed)?;

    // Build Evaluator's choice bits and Garbler's OT input wire label pairs.
    let n = eval_shares.len();
    let mut choice_bits = Vec::with_capacity(n * 240);
    let mut label_pairs = Vec::with_capacity(n * 240);
    for (i, esh) in eval_shares.iter().enumerate() {
        let bits = offset30_to_bits(esh.offset());
        choice_bits.extend_from_slice(&bits);
        let sec = &g_state.wire_secrets[i];
        for b in 0..240 {
            let l0 = sec.input_l0[240 + b];
            let l1 = xor_label(l0, sec.delta);
            label_pairs.push((l0, l1));
        }
    }

    // Real session-bound secp256k1 Endemic Base OT + KOS15 Malicious IKNP OT Extension (`G1`).
    let (ot_q, ot_g_state) = ot_garbler_init(session_id, direction, garbler_seed)?;
    let (ot_resp, ot_e_state) =
        ot_evaluator_respond(session_id, direction, eval_seed, &ot_q, &choice_bits)?;
    let ot_cts = ot_garbler_encrypt_labels(&ot_g_state, &ot_resp, &label_pairs)?;
    let eval_ot_labels = ot_evaluator_decrypt_labels(&ot_e_state, &ot_cts)?;

    let msg2 = eval_2pc_batch(&msg1, &eval_ot_labels)?;
    verify_2pc_eval_message(&g_state, &msg2)?;
    Ok((msg2, g_state))
}

/// Complete maliciously-secure Dual-Execution `2PC-GC` minting with **`H1`–`G4` hardening**:
/// executes BOTH directions (`Hot1ToHot2` and `Hot2ToHot1`) with distinct non-zero session IDs
/// and seeds, authenticates ALL `272 * N` output wires (`commitments` + **`hi16_offsets`**!),
/// and enforces commit-then-reveal equality between both directions!
pub fn dual_exec_2pc_mint(
    hot1_shares: &[XorCellShare],
    hot2_shares: &[XorCellShare],
    session_id_12: &[u8; 32],
    session_id_21: &[u8; 32],
    seed_hot1: &[u8; 32],
    seed_hot2: &[u8; 32],
) -> Result<DualExec2PcResult, MultisigError> {
    // `H3`/`G3`: reject zero seeds and duplicate session IDs / seeds.
    require_nonzero_seed(session_id_12, "session_id_12")?;
    require_nonzero_seed(session_id_21, "session_id_21")?;
    require_nonzero_seed(seed_hot1, "seed_hot1")?;
    require_nonzero_seed(seed_hot2, "seed_hot2")?;
    if ct_eq(session_id_12, session_id_21) {
        return Err(MultisigError::InvalidSeed(
            "Dual-Execution session_id_12 and session_id_21 must be distinct".into(),
        ));
    }
    if ct_eq(seed_hot1, seed_hot2) {
        return Err(MultisigError::InvalidSeed(
            "Dual-Execution seed_hot1 and seed_hot2 must be distinct".into(),
        ));
    }

    let seed_12_g = Zeroizing::new(sha256_parts(&[
        b"lqsb/gc2pc/d12/g",
        session_id_12,
        seed_hot1,
    ]));
    let seed_12_e = Zeroizing::new(sha256_parts(&[
        b"lqsb/gc2pc/d12/e",
        session_id_12,
        seed_hot2,
    ]));
    let seed_21_g = Zeroizing::new(sha256_parts(&[
        b"lqsb/gc2pc/d21/g",
        session_id_21,
        seed_hot2,
    ]));
    let seed_21_e = Zeroizing::new(sha256_parts(&[
        b"lqsb/gc2pc/d21/e",
        session_id_21,
        seed_hot1,
    ]));

    let (msg2_12, _st12) = run_2pc_direction(
        hot1_shares,
        hot2_shares,
        session_id_12,
        GcDirection::Hot1ToHot2,
        &seed_12_g,
        &seed_12_e,
    )?;
    let (msg2_21, _st21) = run_2pc_direction(
        hot2_shares,
        hot1_shares,
        session_id_21,
        GcDirection::Hot2ToHot1,
        &seed_21_g,
        &seed_21_e,
    )?;

    finalize_dual_exec_equality(hot1_shares, &msg2_12, &msg2_21)
}

/// Commit-then-reveal equality check between both verified Dual-Execution directions (`H1` + `G4`).
pub fn finalize_dual_exec_equality(
    shares: &[XorCellShare],
    msg2_12: &Gc2PcBatchMsg2,
    msg2_21: &Gc2PcBatchMsg2,
) -> Result<DualExec2PcResult, MultisigError> {
    if msg2_12.direction != GcDirection::Hot1ToHot2 || msg2_21.direction != GcDirection::Hot2ToHot1
    {
        return Err(MultisigError::Auth(
            "Dual-Execution direction mismatch (possible reflection attack)".into(),
        ));
    }
    if msg2_12.commitments != msg2_21.commitments {
        return Err(MultisigError::Auth(
            "Dual-Execution commitment equality check failed".into(),
        ));
    }
    if msg2_12.hi16_offsets != msg2_21.hi16_offsets {
        return Err(MultisigError::Auth(
            "Dual-Execution H1 hi16_offsets equality check failed".into(),
        ));
    }
    if msg2_12.commitments.len() != shares.len() {
        return Err(MultisigError::Wire(
            "Dual-Execution commitment count != share count".into(),
        ));
    }
    let combined_hi32: Vec<u32> = shares
        .iter()
        .zip(msg2_12.hi16_offsets.iter())
        .map(|(sh, &hi16)| (u32::from(sh.prefix()) << 16) | u32::from(hi16))
        .collect();
    Ok(DualExec2PcResult {
        commitments: msg2_12.commitments.clone(),
        hi16_offsets: msg2_12.hi16_offsets.clone(),
        combined_hi32,
    })
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::{extract_hi36_be, reference_commitment_der60, reference_tag_der60};

    #[test]
    fn minimal_and_circuit_matches_sha256d_and_tccr_aesni_matches_portable() {
        let prefix = 0x1234u16;
        let c2 = Sha256dCircuit::build_2pc_h1(prefix);
        let c3 = Sha256dCircuit::build_3pc_rss(prefix);
        // Exact minimal-AND count verified: 56,833 ANDs, 0 extra ANDs for H1 / 3PC tag sharing!
        assert_eq!(c2.and_count, 56_833);
        assert_eq!(c3.and_count, 56_833);
        assert_eq!(c2.outputs.len(), 272);
        assert_eq!(c3.outputs.len(), 532);

        // Verify hardware AES-NI TCCR == portable TCCR bit-for-bit.
        let key = [0x42u8; 16];
        let hw = TccrEngine::new(key);
        let sw = TccrEngine::new_portable(key);
        let xs: [[u8; 16]; 4] = core::array::from_fn(|i| [(i as u8) * 37 + 11; 16]);
        let tws = [(0, 1), (0, 2), (1, 99), (2, 777)];
        assert_eq!(
            hw.hash(xs[0], tws[0].0, tws[0].1),
            sw.hash(xs[0], tws[0].0, tws[0].1)
        );
        assert_eq!(
            hw.hash2(xs[0], xs[1], tws[0], tws[1]),
            sw.hash2(xs[0], xs[1], tws[0], tws[1])
        );
        assert_eq!(hw.hash4(xs, tws), sw.hash4(xs, tws));

        // Verify 3PC circuit plaintext evaluation against sha256d / sha256 / hi36.
        let off_a = [0x11u8; 30];
        let off_b = [0x22u8; 30];
        let off_c = [0x44u8; 30];
        let sh_a = [0x55u8; 32];
        let sh_b = [0xaau8; 32];
        let mut s_be = [0u8; 32];
        s_be[0] = (prefix >> 8) as u8;
        s_be[1] = (prefix & 0xff) as u8;
        for i in 0..30 {
            s_be[2 + i] = off_a[i] ^ off_b[i] ^ off_c[i];
        }
        let exp_com = reference_commitment_der60(&s_be).unwrap();
        let exp_tag = reference_tag_der60(&s_be).unwrap();
        let exp_hi36 = extract_hi36_be(&s_be);

        let mut in_bits = Vec::with_capacity(1232);
        in_bits.extend_from_slice(&offset30_to_bits(&off_a));
        in_bits.extend_from_slice(&offset30_to_bits(&off_b));
        in_bits.extend_from_slice(&offset30_to_bits(&off_c));
        in_bits.extend_from_slice(&bytes32_to_bits(&sh_a));
        in_bits.extend_from_slice(&bytes32_to_bits(&sh_b));

        let out = c3.eval_plain(&in_bits);
        assert_eq!(bits256_to_bytes(&out[0..256]), exp_com);
        assert_eq!(prefix_and_bits20_to_hi36(prefix, &out[256..276]), exp_hi36);
        let sh_c = bits256_to_bytes(&out[276..532]);
        let mut rec_tag = [0u8; 32];
        for (((dst, &a), &b), &c) in rec_tag.iter_mut().zip(&sh_a).zip(&sh_b).zip(&sh_c) {
            *dst = a ^ b ^ c;
        }
        assert_eq!(rec_tag, exp_tag);
    }

    #[test]
    fn active_5of5_single_bit_fault_injection_3pc_gc_rejects_all() {
        let session_id = [0x99u8; 32];
        let garble_seed = [0x77u8; 32];
        let prefix = 0x1234u16;
        let off_a: [u8; 30] = core::array::from_fn(|i| (i as u8).wrapping_mul(13).wrapping_add(1));
        let off_b: [u8; 30] = core::array::from_fn(|i| (i as u8).wrapping_mul(29).wrapping_add(3));
        let off_c: [u8; 30] = core::array::from_fn(|i| (i as u8).wrapping_mul(41).wrapping_add(7));
        let sh_a = [0x33u8; 32];
        let sh_b = [0x66u8; 32];

        let (g0, st_g0) = gc3pc_g0_round1(
            &session_id,
            0,
            prefix,
            &garble_seed,
            &off_a,
            &off_b,
            &sh_a,
            &sh_b,
        )
        .unwrap();
        let (g1, st_g1) =
            gc3pc_g1_round1(&session_id, 0, prefix, &garble_seed, &off_b, &off_c, &sh_b).unwrap();

        // Honest execution succeeds.
        let (eval_pub, eval_tag) = gc3pc_eval_round2(&g0, &g1, &off_a, &off_c, &sh_a).unwrap();
        gc3pc_verify_public_output(&st_g0, &eval_pub).unwrap();
        gc3pc_verify_public_output(&st_g1, &eval_pub).unwrap();
        gc3pc_verify_tag_share_output(&st_g1, &eval_tag).unwrap();

        // Fault 1: Corrupt 1 bit in G0's garbled gate table.
        let mut f1 = g0.clone();
        f1.gc.tables[100][0][0] ^= 0x01;
        assert!(gc3pc_eval_round2(&f1, &g1, &off_a, &off_c, &sh_a).is_err());

        // Fault 2: Corrupt 1 bit in G1's 32 B gc_hash.
        let mut f2 = g1.clone();
        f2.gc_hash[15] ^= 0x80;
        assert!(gc3pc_eval_round2(&g0, &f2, &off_a, &off_c, &sh_a).is_err());

        // Fault 3: Corrupt 1 bit in G0's input labels (both L_A and L_B tested).
        let mut f3a = g0.clone();
        f3a.labels_a[17][3] ^= 0x04;
        assert!(gc3pc_eval_round2(&f3a, &g1, &off_a, &off_c, &sh_a).is_err());
        let mut f3b = g0.clone();
        f3b.labels_b[42][7] ^= 0x02;
        assert!(gc3pc_eval_round2(&f3b, &g1, &off_a, &off_c, &sh_a).is_err());

        // Fault 4: Corrupt 1 bit in G1's input labels (L_C).
        let mut f4 = g1.clone();
        f4.labels_c[88][11] ^= 0x10;
        assert!(gc3pc_eval_round2(&g0, &f4, &off_a, &off_c, &sh_a).is_err());

        // Fault 5: Corrupt 1 bit in Evaluator's output (C_j, hi36, AND share_C!).
        let mut f5_com = eval_pub.clone();
        f5_com.commitment[0] ^= 0x01;
        assert!(gc3pc_verify_public_output(&st_g0, &f5_com).is_err());
        assert!(gc3pc_verify_public_output(&st_g1, &f5_com).is_err());

        let mut f5_hi = eval_pub.clone();
        f5_hi.hi36 ^= 1u64 << 7;
        assert!(gc3pc_verify_public_output(&st_g0, &f5_hi).is_err());

        let mut f5_tag = eval_tag.clone();
        f5_tag.share_c[31] ^= 0x01;
        assert!(gc3pc_verify_tag_share_output(&st_g1, &f5_tag).is_err());
    }
}
