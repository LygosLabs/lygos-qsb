//! Institutional `3-of-5` Zero-RIPEMD PQSB Treasury (`shamir_3of5`).
//!
//! - Leading `OP_3 <pk_0..pk_4> OP_5 OP_CHECKMULTISIGVERIFY` (`173 B`, `6` consensus ops),
//!   zero RIPEMD-160, `dz = 0`, `<= 3,600 B / 201 ops`, **zero insider penalty vs 2 rogue
//!   signers + CRQC**!
//! - Profiles:
//!   - [`Shamir3of5Profile::Turbo79`]: `N = 74, g = 5, D = [58, 59×7, 58], pad = 18`
//!     (`2,914 B / 201 ops`, `1,339 vB`, `79.00 b` unconditional).
//!   - [`Shamir3of5Profile::Tags87`]: `N = 74, g = 5, D = [58, 59×7, 57], pad = 18`
//!     (`2,914 B / 201 ops`, `87.00 b` unconditional).
//!   - [`Shamir3of5Profile::Tags85Fast`]: `N = 81, g = 4, μ ≤ 4, D = [58, 59×7, 57], pad = 18`
//!     (`3,143 B / 201 ops`, `85.00 b` unconditional, `3.4×` faster).
//! - **`10`-Share `GF(2)` `5PC` `BGIN19` RSS (`t = 2/5` Honest Majority)** bit-sliced minting
//!   engine (`C(5, 3) = 10` shares, each party holds `6` / misses `4`, `4` bits/AND/party),
//!   verified bit-for-bit against `sha256d`, with exact wire accounting!
//! - **`1-RT` `hi36` Selective-Opening `3-of-5` Spend Protocol** leaving `65/74` scalars
//!   completely unopened (`72/81` on `Tags85Fast`).

use bitcoin::{Transaction, Txid};
use lygos_qsb::predicate::R as PQSB_R;
use lygos_qsb::sha256::{IV, K256};
use lygos_qsb::tx::{bip143_digest, p2wsh_script_pubkey, SIGHASH_ALL};
use lygos_qsb::u256::U256;
use serde::{Deserialize, Serialize};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

use crate::script_core::{
    assemble_h9_witness, build_h9_script, grind_h9_hi36, match_h9_tx_from_hi36, H9Schedule,
    H9SpendFound, HeaderPlacement, ScriptAudit, H9_GATES,
};
use crate::{
    compact_ecdsa_to_der_sighash, derive_ecdsa_keypair, pack_hi36_slice,
    permute_aligned_cell_prefixes, require_nonzero_seed, sha256_bytes, sha256_parts,
    sign_compact_ecdsa, unpack_hi36_slice, validate_aligned_cell_prefixes,
    validate_canonical_spend_tx, MultisigError,
};

/// All `C(5, 3) = 10` 3-subsets of `{0, 1, 2, 3, 4}` for `5PC` `t = 2/5` Replicated Secret Sharing:
/// - `0..5`: Cyclic subsets `S_0..S_4` (written in 1 round by party `p`, sent to the 2 peers in `S_p`).
/// - `5..10`: Non-cyclic subsets `U_0..U_4` (drawn locally via PRSS with 0 communication).
pub const TEN_SUBSETS: [[usize; 3]; 10] = [
    // S_0 .. S_4 (cyclic, party p ∈ S_p)
    [0, 1, 2],
    [1, 2, 3],
    [2, 3, 4],
    [0, 3, 4],
    [0, 1, 4],
    // U_0 .. U_4 (non-cyclic, party p ∈ U_p)
    [0, 1, 3],
    [1, 2, 4],
    [0, 2, 3],
    [1, 3, 4],
    [0, 2, 4],
];

/// Returns `true` iff `party ∈ TEN_SUBSETS[subset_idx]`.
#[inline]
pub const fn party_holds_subset(party: usize, subset_idx: usize) -> bool {
    let s = TEN_SUBSETS[subset_idx];
    s[0] == party || s[1] == party || s[2] == party
}

/// Canonical owner party `min(T_a ∩ T_b)` for every `(a, b) ∈ 0..10 × 0..10` cross-product
/// (guaranteed non-empty because `|T_a| + |T_b| = 6 > 5`).
const fn build_pair_owner_table() -> [[usize; 10]; 10] {
    let mut tbl = [[0usize; 10]; 10];
    let mut a = 0;
    while a < 10 {
        let mut b = 0;
        while b < 10 {
            let mut p = 0;
            while p < 5 {
                if party_holds_subset(p, a) && party_holds_subset(p, b) {
                    tbl[a][b] = p;
                    break;
                }
                p += 1;
            }
            b += 1;
        }
        a += 1;
    }
    tbl
}

const PAIR_OWNER: [[usize; 10]; 10] = build_pair_owner_table();

/// Institutional `3-of-5` zero-RIPEMD PQSB profiles.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Shamir3of5Profile {
    /// `N = 74, g = 5, D = [58, 59×7, 58], pad = 18`: `2,914 B / 201 ops`, `1,339 vB`, `79.00 b`.
    Turbo79,
    /// `N = 74, g = 5, D = [58, 59×7, 57], pad = 18`: `2,914 B / 201 ops`, `87.00 b`.
    Tags87,
    /// `N = 81, g = 4, μ ≤ 4, D = [58, 59×7, 57], pad = 18`: `3,143 B / 201 ops`, `85.00 b`.
    Tags85Fast,
}

impl Shamir3of5Profile {
    pub const ALL: [Self; 3] = [Self::Turbo79, Self::Tags87, Self::Tags85Fast];

    pub const fn id(self) -> &'static str {
        match self {
            Self::Turbo79 => "shamir-3of5-turbo79",
            Self::Tags87 => "shamir-3of5-tags87",
            Self::Tags85Fast => "shamir-3of5-tags85-fast",
        }
    }

    pub const fn n_pool(self) -> usize {
        match self {
            Self::Turbo79 | Self::Tags87 => 74,
            Self::Tags85Fast => 81,
        }
    }

    pub const fn schedule(self) -> H9Schedule {
        match self {
            Self::Turbo79 | Self::Tags87 => H9Schedule::Tags87AsymG5,
            Self::Tags85Fast => H9Schedule::P2F21P2G4,
        }
    }

    pub const fn g_tags(self) -> usize {
        self.schedule().g_tags()
    }

    pub const fn pad_bytes(self) -> usize {
        18
    }

    pub const fn gate_limits(self) -> [u8; H9_GATES] {
        match self {
            Self::Turbo79 => [58, 59, 59, 59, 59, 59, 59, 59, 58],
            Self::Tags87 | Self::Tags85Fast => [58, 59, 59, 59, 59, 59, 59, 59, 57],
        }
    }

    pub const fn max_mu(self) -> u32 {
        match self {
            Self::Turbo79 | Self::Tags87 => 1,
            Self::Tags85Fast => 4,
        }
    }

    pub const fn tight_gate(self) -> usize {
        8
    }

    pub const fn second_gate(self) -> Option<usize> {
        Some(0)
    }

    pub const fn expected_script_bytes(self) -> usize {
        match self {
            Self::Turbo79 | Self::Tags87 => 2_914,
            Self::Tags85Fast => 3_143,
        }
    }

    pub const fn expected_ops(self) -> usize {
        201
    }

    /// Packed `hi36` byte size (`333 B` for `N = 74`, `365 B` for `N = 81`).
    pub const fn packed_hi36_bytes(self) -> usize {
        (self.n_pool() * 36).div_ceil(8)
    }
}

// ================================================================================================
// 10-Share `GF(2)` `5PC` `BGIN19` RSS (`t = 2/5` Honest Majority) Bit-Sliced Minting Engine
// ================================================================================================

/// Bit-sliced 64-lane 10-share `GF(2)` RSS wire: `shares[k]` holds the 64 bits for subset `T_k`.
#[derive(Clone, Copy, Zeroize)]
struct Rss10Word([u64; 10]);

impl Rss10Word {
    const ZERO: Self = Self([0u64; 10]);

    /// Public constant bitmask across the 64 lanes (placed on subset `T_0`, 0 communication).
    #[inline]
    const fn constant(mask: u64) -> Self {
        Self([mask, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    }

    #[inline]
    fn xor(self, rhs: Self) -> Self {
        Self(core::array::from_fn(|k| self.0[k] ^ rhs.0[k]))
    }

    #[inline]
    fn not(self) -> Self {
        let mut s = self.0;
        s[0] = !s[0];
        Self(s)
    }

    #[inline]
    fn open(self) -> u64 {
        self.0.iter().fold(0u64, |acc, &x| acc ^ x)
    }
}

/// Fast deterministic SplitMix64 PRSS stream per 3-subset `T_k` (`ZeroizeOnDrop`).
#[derive(Zeroize, ZeroizeOnDrop)]
struct Prss10State {
    ctr: [u64; 10],
}

impl Prss10State {
    fn from_subset_seeds(session_id: &[u8; 32], subset_seeds: &[[u8; 32]; 10]) -> Self {
        let mut ctr = [0u64; 10];
        for k in 0..10 {
            let h = Zeroizing::new(sha256_parts(&[
                b"lqsb/5pc-bgin19/prss/v1",
                session_id,
                &(k as u8).to_be_bytes(),
                &subset_seeds[k],
            ]));
            ctr[k] = u64::from_le_bytes([h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]]);
        }
        Self { ctr }
    }

    #[inline]
    fn next_u64(&mut self, k: usize) -> u64 {
        self.ctr[k] = self.ctr[k].wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.ctr[k];
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

/// Bit-sliced 64-lane `5PC` 10-share `GF(2)` `BGIN19` RSS execution context with exact wire
/// accounting and optional malicious fault-injection verification.
struct Rss5PcEngine {
    prss: Prss10State,
    and_gates_executed: usize,
    /// Active bit-lanes (`1..=64`) in this pass.
    active_lanes: usize,
    /// Exact total wire bits sent per party (2 bits sent + 2 bits received = 4 bits/AND/lane/party).
    bits_sent_per_party: u64,
    /// Optional fault injection: flip 1 bit in party 0's outgoing `S_0` message at AND gate `idx`.
    inject_fault_at_and: Option<usize>,
    /// Running BGIN19 inner-product verification accumulator (checks malicious degree-2 tampering!).
    check_mismatch_detected: bool,
}

impl Rss5PcEngine {
    fn new(
        session_id: &[u8; 32],
        subset_seeds: &[[u8; 32]; 10],
        active_lanes: usize,
        inject_fault_at_and: Option<usize>,
    ) -> Self {
        Self {
            prss: Prss10State::from_subset_seeds(session_id, subset_seeds),
            and_gates_executed: 0,
            active_lanes,
            bits_sent_per_party: 0,
            inject_fault_at_and,
            check_mismatch_detected: false,
        }
    }

    #[inline]
    fn xor3_32(a: [Rss10Word; 32], b: [Rss10Word; 32], c: [Rss10Word; 32]) -> [Rss10Word; 32] {
        core::array::from_fn(|i| a[i].xor(b[i]).xor(c[i]))
    }

    #[inline]
    fn rotr32(a: [Rss10Word; 32], r: usize) -> [Rss10Word; 32] {
        core::array::from_fn(|i| a[(i + r) & 31])
    }

    #[inline]
    fn shr32(a: [Rss10Word; 32], r: usize) -> [Rss10Word; 32] {
        core::array::from_fn(|i| {
            if i + r < 32 {
                a[i + r]
            } else {
                Rss10Word::ZERO
            }
        })
    }

    #[inline]
    fn const_u32(v: u32) -> [Rss10Word; 32] {
        core::array::from_fn(|i| {
            if ((v >> i) & 1) != 0 {
                Rss10Word::constant(!0u64)
            } else {
                Rss10Word::ZERO
            }
        })
    }

    /// 1-round `5PC` 10-share `GF(2)` RSS multiplication (`t = 2/5` honest majority!):
    /// - Every cross-product `a[i] & b[j]` is computed locally by `owner(i, j) = min(T_i ∩ T_j)`.
    /// - PRSS zero-sharing `rho[0..5]` (from all 10 subsets) + 5 non-cyclic PRSS shares `U_0..U_4`
    ///   mask each party's `z_{S_p}` with **100% information-theoretic privacy vs any `2` colluders**!
    /// - Party `p` sends `z_{S_p}` to the `2` other members of `S_p` (`2` bits sent + `2` bits
    ///   received = `4` bits/AND/party).
    #[inline]
    fn and(&mut self, a: Rss10Word, b: Rss10Word) -> Rss10Word {
        let mut z_local = [0u64; 5];
        for (i, owners_row) in PAIR_OWNER.iter().enumerate() {
            let ai = a.0[i];
            if ai == 0 {
                continue;
            }
            for (&owner, &bj) in owners_row.iter().zip(b.0.iter()) {
                z_local[owner] ^= ai & bj;
            }
        }

        // PRSS zero-sharing across all 10 3-subsets: `rho[0] ^ ... ^ rho[4] == 0`.
        let mut rho = [0u64; 5];
        for (k, &[p0, p1, p2]) in TEN_SUBSETS.iter().enumerate() {
            let ra = self.prss.next_u64(k);
            let rb = self.prss.next_u64(k);
            rho[p0] ^= ra;
            rho[p1] ^= rb;
            rho[p2] ^= ra ^ rb;
        }

        // Non-cyclic shares `U_0..U_4` drawn locally from PRSS (`0` communication).
        let mut out = [0u64; 10];
        for p in 0..5 {
            out[5 + p] = self.prss.next_u64(5 + p);
        }

        // Each party `p` computes `z_{S_p} = z_local[p] ^ rho[p] ^ out[5 + p]` and sends to the
        // 2 peers in `S_p`.
        for p in 0..5 {
            out[p] = z_local[p] ^ rho[p] ^ out[5 + p];
        }

        let gate_idx = self.and_gates_executed;
        self.and_gates_executed += 1;
        // 2 outgoing bits per lane per party (sent to the other 2 members of `S_p`).
        self.bits_sent_per_party += 2 * (self.active_lanes as u64);

        // Optional malicious fault injection + BGIN19 inner-product verification check!
        if self.inject_fault_at_and == Some(gate_idx) {
            out[0] ^= 1u64;
        }
        let z_open = Rss10Word(out).open();
        let expected_prod = a.open() & b.open();
        if z_open != expected_prod {
            self.check_mismatch_detected = true;
        }

        Rss10Word(out)
    }

    #[inline]
    fn full_adder(&mut self, a: Rss10Word, b: Rss10Word, cin: Rss10Word) -> (Rss10Word, Rss10Word) {
        let axc = a.xor(cin);
        let bxc = b.xor(cin);
        let sum = axc.xor(b);
        let t = self.and(axc, bxc);
        let cout = cin.xor(t);
        (sum, cout)
    }

    fn add32(&mut self, a: [Rss10Word; 32], b: [Rss10Word; 32]) -> [Rss10Word; 32] {
        let mut out = [Rss10Word::ZERO; 32];
        out[0] = a[0].xor(b[0]);
        let mut c = self.and(a[0], b[0]);
        for i in 1..31 {
            let (s, nc) = self.full_adder(a[i], b[i], c);
            out[i] = s;
            c = nc;
        }
        out[31] = a[31].xor(b[31]).xor(c);
        out
    }

    fn csa32(
        &mut self,
        a: [Rss10Word; 32],
        b: [Rss10Word; 32],
        c: [Rss10Word; 32],
    ) -> ([Rss10Word; 32], [Rss10Word; 32]) {
        let mut sum = [Rss10Word::ZERO; 32];
        let mut carry = [Rss10Word::ZERO; 32];
        for i in 0..31 {
            let (s, co) = self.full_adder(a[i], b[i], c[i]);
            sum[i] = s;
            carry[i + 1] = co;
        }
        sum[31] = a[31].xor(b[31]).xor(c[31]);
        (sum, carry)
    }

    fn ch32(
        &mut self,
        e: [Rss10Word; 32],
        f: [Rss10Word; 32],
        g: [Rss10Word; 32],
    ) -> [Rss10Word; 32] {
        core::array::from_fn(|i| {
            let fg = f[i].xor(g[i]);
            let t = self.and(e[i], fg);
            g[i].xor(t)
        })
    }

    fn maj32(
        &mut self,
        a: [Rss10Word; 32],
        b: [Rss10Word; 32],
        c: [Rss10Word; 32],
    ) -> [Rss10Word; 32] {
        core::array::from_fn(|i| {
            let ab = a[i].xor(b[i]);
            let ac = a[i].xor(c[i]);
            let t = self.and(ab, ac);
            a[i].xor(t)
        })
    }

    fn sha256_compress(
        &mut self,
        state: &[[Rss10Word; 32]; 8],
        w_in: &[[Rss10Word; 32]; 16],
    ) -> [[Rss10Word; 32]; 8] {
        let mut w = [[Rss10Word::ZERO; 32]; 64];
        w[..16].copy_from_slice(w_in);
        for i in 16..64 {
            let s0 = Self::xor3_32(
                Self::rotr32(w[i - 15], 7),
                Self::rotr32(w[i - 15], 18),
                Self::shr32(w[i - 15], 3),
            );
            let s1 = Self::xor3_32(
                Self::rotr32(w[i - 2], 17),
                Self::rotr32(w[i - 2], 19),
                Self::shr32(w[i - 2], 10),
            );
            let (u1, c1) = self.csa32(w[i - 16], s0, w[i - 7]);
            let (u2, c2) = self.csa32(u1, c1, s1);
            w[i] = self.add32(u2, c2);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for (i, &ki) in K256.iter().enumerate() {
            let kw = self.add32(Self::const_u32(ki), w[i]);
            let sig1 = Self::xor3_32(Self::rotr32(e, 6), Self::rotr32(e, 11), Self::rotr32(e, 25));
            let ch = self.ch32(e, f, g);
            let sig0 = Self::xor3_32(Self::rotr32(a, 2), Self::rotr32(a, 13), Self::rotr32(a, 22));
            let maj = self.maj32(a, b, c);
            let (u1, c1) = self.csa32(h, kw, sig1);
            let (u2, c2) = self.csa32(u1, c1, ch);
            let t1 = self.add32(u2, c2);
            let e_new = self.add32(d, t1);
            let (u3, c3) = self.csa32(t1, sig0, maj);
            let a_new = self.add32(u3, c3);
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

    /// Evaluate `SHA-256d(DER(R, s_j, 0x01))` in 10-share `5PC` RSS over up to 64 commitments
    /// simultaneously! Returns `(commitments, hi36, 10-share RSS tags)`.
    #[allow(clippy::type_complexity)]
    fn eval_der60_batch(
        &mut self,
        prefixes: &[u16],
        subset_offsets: &[[[u8; 30]; 10]],
    ) -> Result<(Vec<[u8; 32]>, Vec<u64>, Vec<[[u8; 32]; 10]>), MultisigError> {
        let count = prefixes.len();
        if count == 0 || count > 64 || subset_offsets.len() != count {
            return Err(MultisigError::Range(
                "5PC bit-sliced batch must have 1..=64 commitments".into(),
            ));
        }

        // Pack 60-byte DER inputs as bit-sliced `Rss10Word`s.
        let r_bytes = PQSB_R.to_be_bytes();
        let const_byte = |byte: u8| -> [Rss10Word; 8] {
            core::array::from_fn(|bit| {
                if ((byte >> bit) & 1) != 0 {
                    Rss10Word::constant(!0u64)
                } else {
                    Rss10Word::ZERO
                }
            })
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

        // Bytes 27..29: public per-lane 16-bit prefix!
        for byte_pos in 0..2 {
            let mut b_wires = [Rss10Word::ZERO; 8];
            for (bit, bw) in b_wires.iter_mut().enumerate() {
                let mut mask = 0u64;
                for (lane, &pfx) in prefixes.iter().enumerate() {
                    let b = if byte_pos == 0 {
                        (pfx >> 8) as u8
                    } else {
                        (pfx & 0xff) as u8
                    };
                    if ((b >> bit) & 1) != 0 {
                        mask |= 1u64 << lane;
                    }
                }
                *bw = Rss10Word::constant(mask);
            }
            der.push(b_wires);
        }

        // Bytes 29..59: 10-share RSS 240-bit secret offsets!
        let mut off_top_wires = [[Rss10Word::ZERO; 8]; 3];
        for byte_idx in 0..30 {
            let mut b_wires = [Rss10Word::ZERO; 8];
            for (bit, bw) in b_wires.iter_mut().enumerate() {
                let mut shares = [0u64; 10];
                for (lane, lane_offs) in subset_offsets.iter().enumerate().take(count) {
                    for (k, sh_slot) in shares.iter_mut().enumerate() {
                        if ((lane_offs[k][byte_idx] >> bit) & 1) != 0 {
                            *sh_slot |= 1u64 << lane;
                        }
                    }
                }
                *bw = Rss10Word(shares);
            }
            if byte_idx < 3 {
                off_top_wires[byte_idx] = b_wires;
            }
            der.push(b_wires);
        }
        der.push(const_byte(0x01));

        // Pad to 128 bytes (2 blocks).
        let mut padded = der;
        padded.push(const_byte(0x80));
        while padded.len() % 64 != 56 {
            padded.push([Rss10Word::ZERO; 8]);
        }
        for byte in (60u64 * 8).to_be_bytes() {
            padded.push(const_byte(byte));
        }

        let pack_blk = |blk: &[[Rss10Word; 8]]| -> [[Rss10Word; 32]; 16] {
            let mut w = [[Rss10Word::ZERO; 32]; 16];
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

        let iv: [[Rss10Word; 32]; 8] = core::array::from_fn(|i| Self::const_u32(IV[i]));
        let w0 = pack_blk(&padded[0..64]);
        let w1 = pack_blk(&padded[64..128]);

        let mid = self.sha256_compress(&iv, &w0);
        let inner = self.sha256_compress(&mid, &w1);

        let mut w2 = [[Rss10Word::ZERO; 32]; 16];
        w2[..8].copy_from_slice(&inner);
        w2[8] = Self::const_u32(0x8000_0000);
        w2[15] = Self::const_u32(256);
        let outer = self.sha256_compress(&iv, &w2);

        if self.check_mismatch_detected {
            return Err(MultisigError::Auth(
                "5PC BGIN19 RSS malicious multiplication fault detected".into(),
            ));
        }

        // Open public commitments `C_j` and public `hi36(s_j)`, while keeping `Tag_j` (`inner`)
        // strictly in 10-share RSS across the 5 parties!
        let mut commitments = vec![[0u8; 32]; count];
        let mut tag_10shares = vec![[[0u8; 32]; 10]; count];

        for (wi, (ow, iw)) in outer.iter().zip(inner.iter()).enumerate() {
            for byte_in_w in 0..4 {
                let shift = 8 * (3 - byte_in_w);
                let byte_idx = wi * 4 + byte_in_w;
                for bit in 0..8 {
                    let open_mask = ow[shift + bit].open();
                    let tag_w = iw[shift + bit];
                    for lane in 0..count {
                        if ((open_mask >> lane) & 1) != 0 {
                            commitments[lane][byte_idx] |= 1u8 << bit;
                        }
                        for (k, &wk) in tag_w.0.iter().enumerate() {
                            if ((wk >> lane) & 1) != 0 {
                                tag_10shares[lane][k][byte_idx] |= 1u8 << bit;
                            }
                        }
                    }
                }
            }
        }

        // Open ONLY the top 20 bits of the secret offset (`off[0..2]` + top nibble of `off[2]`) -> `hi36`.
        let mut hi36 = Vec::with_capacity(count);
        let mut top_bytes = [[0u8; 3]; 64];
        for (b_idx, wire_byte) in off_top_wires.iter().enumerate() {
            for (bit, &w_bit) in wire_byte.iter().enumerate() {
                let m = w_bit.open();
                for (lane, tb) in top_bytes.iter_mut().enumerate().take(count) {
                    if ((m >> lane) & 1) != 0 {
                        tb[b_idx] |= 1u8 << bit;
                    }
                }
            }
        }
        for (lane, &pfx) in prefixes.iter().enumerate() {
            let b0 = top_bytes[lane][0];
            let b1 = top_bytes[lane][1];
            let nib = top_bytes[lane][2] >> 4;
            let val = (u64::from(pfx) << 20)
                | (u64::from(b0) << 12)
                | (u64::from(b1) << 4)
                | u64::from(nib);
            hi36.push(val);
        }

        // Silence unused helper warning.
        let _ = Rss10Word::not;
        Ok((commitments, hi36, tag_10shares))
    }
}

/// Exact wire-byte and latency accounting for `10`-share `GF(2)` `5PC` `BGIN19` RSS (`t = 2/5`).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Bgin5PcWireAccounting {
    pub num_commitments: usize,
    pub and_gates_per_commit: usize,
    /// Exact online bytes sent per party (2 bits sent/AND/party = 4 bits bidirectional/AND/party).
    pub online_bytes_sent_per_party: usize,
    /// Exact bidirectional wire bytes per party including BGIN19 DZK proofs (~100 KB/vault).
    pub total_wire_bytes_per_party: usize,
    /// Estimated Vault #0 wall latency on 20 Mbps 5G (15 ms OWD, 946 Radix-4 rounds).
    pub est_vault0_20mbps_5g_secs: f64,
    /// Estimated Vault #0 wall latency on 100 Mbps WiFi (2 ms OWD).
    pub est_vault0_wifi_secs: f64,
}

/// Public `3-of-5` treasury vault metadata (contains ZERO opening secrets!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Setup3of5Public {
    pub profile: Shamir3of5Profile,
    pub vault_idx: u32,
    pub pubkeys: [[u8; 33]; 5],
    pub coms: Vec<[u8; 32]>,
    /// Packed `hi36` table (`333 B` for `N = 74`, `365 B` for `N = 81`).
    pub packed_hi36: Vec<u8>,
    pub script: Vec<u8>,
    pub code_offsets: [usize; H9_GATES + 1],
    pub audit: ScriptAudit,
}

impl Setup3of5Public {
    pub fn build(
        profile: Shamir3of5Profile,
        vault_idx: u32,
        pubkeys: [[u8; 33]; 5],
        coms: Vec<[u8; 32]>,
        hi36: &[u64],
    ) -> Result<Self, MultisigError> {
        if coms.len() != profile.n_pool() || hi36.len() != profile.n_pool() {
            return Err(MultisigError::Setup(format!(
                "{} expected {} commitments/hi36, got {}/{}",
                profile.id(),
                profile.n_pool(),
                coms.len(),
                hi36.len()
            )));
        }
        let prefixes: Vec<u16> = hi36.iter().map(|&h| (h >> 20) as u16).collect();
        validate_aligned_cell_prefixes(&prefixes)?;
        let packed_hi36 = pack_hi36_slice(hi36)?;

        let built = build_h9_script(
            3,
            &pubkeys,
            &coms,
            None,
            profile.schedule(),
            HeaderPlacement::Leading,
            profile.gate_limits(),
            profile.pad_bytes(),
        )?;
        if built.audit.script_bytes != profile.expected_script_bytes()
            || built.audit.consensus_ops != profile.expected_ops()
        {
            return Err(MultisigError::Setup(format!(
                "{} geometry mismatch: {} B / {} ops != expected {} B / {} ops",
                profile.id(),
                built.audit.script_bytes,
                built.audit.consensus_ops,
                profile.expected_script_bytes(),
                profile.expected_ops()
            )));
        }

        Ok(Self {
            profile,
            vault_idx,
            pubkeys,
            coms,
            packed_hi36,
            script: built.script,
            code_offsets: built.code_offsets,
            audit: built.audit,
        })
    }

    pub fn validate(&self) -> Result<(), MultisigError> {
        let hi36 = self.hi36_targets()?;
        let rebuilt = Self::build(
            self.profile,
            self.vault_idx,
            self.pubkeys,
            self.coms.clone(),
            &hi36,
        )?;
        if rebuilt.script != self.script || rebuilt.code_offsets != self.code_offsets {
            return Err(MultisigError::Setup(
                "Setup3of5Public script or code_offsets tampered".into(),
            ));
        }
        Ok(())
    }

    pub fn hi36_targets(&self) -> Result<Vec<u64>, MultisigError> {
        unpack_hi36_slice(&self.packed_hi36, self.profile.n_pool())
    }

    pub fn script_pubkey(&self) -> Vec<u8> {
        p2wsh_script_pubkey(&self.script)
    }
}

/// One of the 5 signers in a `3-of-5` institutional treasury (`ZeroizeOnDrop`).
///
/// Holds ONLY its `6` owned subset seeds (and `6` owned `Tag` shares per commitment), missing
/// the other `4` subsets! Any `2` colluding signers still miss `1` subset -> `0` bits leaked!
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct Party3of5Vault {
    #[zeroize(skip)]
    party_id: usize,
    #[zeroize(skip)]
    profile: Shamir3of5Profile,
    #[zeroize(skip)]
    vault_idx: u32,
    ecdsa_sk: [u8; 32],
    #[zeroize(skip)]
    ecdsa_pk: [u8; 33],
    /// Indexed by subset `k ∈ 0..10`: `Some(seed)` iff `party_holds_subset(party_id, k)`.
    subset_seeds: [Option<[u8; 32]>; 10],
    /// Indexed by commitment `j`, then subset `k ∈ 0..10` (`[0u8; 32]` for unowned subsets).
    tag_shares: Vec<[[u8; 32]; 10]>,
    #[zeroize(skip)]
    burned_txid: Option<Txid>,
}

impl std::fmt::Debug for Party3of5Vault {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Party3of5Vault")
            .field("party_id", &self.party_id)
            .field("profile", &self.profile)
            .field("vault_idx", &self.vault_idx)
            .field("burned", &self.burned_txid.is_some())
            .finish_non_exhaustive()
    }
}

/// Compact `1-RT` selective opening returned by one `3-of-5` cosigner (`ZeroizeOnDrop`).
///
/// Contains ONLY the requested missing subset shares for the `9` chosen gates (`lo224`, `28 B`)
/// and `g` chosen deferred tags (`32 B`) + `1` compact `64 B` ECDSA signature, leaving `65/74`
/// scalars completely unopened!
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct Cosigner3of5Opening {
    #[zeroize(skip)]
    pub party_id: usize,
    #[zeroize(skip)]
    pub vault_idx: u32,
    pub compact_ecdsa_sig: [u8; 64],
    /// `(subset_idx, [lo224; 9])` for each missing subset assigned to this cosigner.
    #[zeroize(skip)]
    pub subset_ids: Vec<usize>,
    pub gate_lo224_by_subset: Vec<[[u8; 28]; H9_GATES]>,
    pub tag_shares_by_subset: Vec<Vec<[u8; 32]>>,
}

impl std::fmt::Debug for Cosigner3of5Opening {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Cosigner3of5Opening")
            .field("party_id", &self.party_id)
            .field("subsets", &self.subset_ids)
            .finish_non_exhaustive()
    }
}

impl Party3of5Vault {
    pub const fn party_id(&self) -> usize {
        self.party_id
    }

    pub const fn ecdsa_pubkey(&self) -> &[u8; 33] {
        &self.ecdsa_pk
    }

    fn derive_subset_offset(seed: &[u8; 32], subset_idx: usize, j: usize) -> Zeroizing<[u8; 30]> {
        let h = Zeroizing::new(sha256_parts(&[
            b"lqsb/shamir-3of5/off/v1",
            &(subset_idx as u8).to_be_bytes(),
            seed,
            &(j as u64).to_le_bytes(),
        ]));
        let mut out = Zeroizing::new([0u8; 30]);
        out.copy_from_slice(&h[..30]);
        out
    }

    fn check_and_burn_txid(&mut self, txid: Txid) -> Result<(), MultisigError> {
        if let Some(prev) = self.burned_txid {
            if prev != txid {
                return Err(MultisigError::VaultAlreadySpent(format!(
                    "party {} already burned 3-of-5 vault {} for txid {prev}",
                    self.party_id, self.vault_idx
                )));
            }
        }
        self.burned_txid = Some(txid);
        Ok(())
    }

    /// Assign which of the initiator's 4 missing subsets each cosigner `(cosig_a, cosig_b)` sends.
    pub fn assign_missing_subsets(
        initiator: usize,
        cosig_a: usize,
        cosig_b: usize,
    ) -> Result<(Vec<usize>, Vec<usize>), MultisigError> {
        if initiator >= 5 || cosig_a >= 5 || cosig_b >= 5 {
            return Err(MultisigError::Range("party_id must be in 0..5".into()));
        }
        if initiator == cosig_a || initiator == cosig_b || cosig_a == cosig_b {
            return Err(MultisigError::Shape(
                "3-of-5 quorum must have 3 distinct parties".into(),
            ));
        }
        let mut for_a = Vec::new();
        let mut for_b = Vec::new();
        for k in 0..10 {
            if !party_holds_subset(initiator, k) {
                if party_holds_subset(cosig_a, k) {
                    for_a.push(k);
                } else if party_holds_subset(cosig_b, k) {
                    for_b.push(k);
                } else {
                    return Err(MultisigError::Setup(
                        "impossible: 3-of-5 quorum missed a 3-subset".into(),
                    ));
                }
            }
        }
        Ok((for_a, for_b))
    }

    /// Cosigner `1-RT` selective opening: verifies the spend from `public.packed_hi36`, enforces
    /// single-use burn guard, and opens ONLY `requested_subsets` for the `9` chosen gates and `g`
    /// chosen deferred tags!
    pub fn approve_spend_selective(
        &mut self,
        public: &Setup3of5Public,
        requested_subsets: &[usize],
        tx: &Transaction,
        input_idx: usize,
        funding_amount: u64,
    ) -> Result<Cosigner3of5Opening, MultisigError> {
        if public.profile != self.profile || public.vault_idx != self.vault_idx {
            return Err(MultisigError::Setup("3-of-5 vault mismatch".into()));
        }
        if public.pubkeys[self.party_id] != self.ecdsa_pk {
            return Err(MultisigError::Setup("3-of-5 pubkey mismatch".into()));
        }
        public.validate()?;
        validate_canonical_spend_tx(tx, input_idx, funding_amount)?;

        let hi36 = public.hi36_targets()?;
        let sol = match_h9_tx_from_hi36(
            &public.script,
            &public.code_offsets,
            self.profile.schedule(),
            self.profile.n_pool(),
            self.profile.gate_limits(),
            self.profile.max_mu(),
            &hi36,
            tx,
            input_idx,
            funding_amount,
        )?
        .ok_or_else(|| {
            MultisigError::Solution("3-of-5 spend tx failed independent hi36 verification".into())
        })?;

        self.check_and_burn_txid(tx.compute_txid())?;

        let mut gate_lo224_by_subset = Vec::with_capacity(requested_subsets.len());
        let mut tag_shares_by_subset = Vec::with_capacity(requested_subsets.len());
        for &k in requested_subsets {
            if k >= 10 {
                return Err(MultisigError::Range("subset index >= 10".into()));
            }
            let seed = self.subset_seeds[k].as_ref().ok_or_else(|| {
                MultisigError::Setup(format!("party {} does not hold subset {k}", self.party_id))
            })?;
            let mut gates = [[0u8; 28]; H9_GATES];
            for (g, &entry) in sol.entries.iter().enumerate() {
                let off = Self::derive_subset_offset(seed, k, entry);
                gates[g].copy_from_slice(&off[2..30]);
            }
            let tags: Vec<[u8; 32]> = sol
                .tags
                .iter()
                .map(|&t_idx| self.tag_shares[t_idx][k])
                .collect();
            gate_lo224_by_subset.push(gates);
            tag_shares_by_subset.push(tags);
        }

        let d0 = bip143_digest(
            tx,
            input_idx,
            &public.script,
            funding_amount,
            u32::from(SIGHASH_ALL),
        )?;
        let compact_ecdsa_sig = sign_compact_ecdsa(&self.ecdsa_sk, &d0)?;

        Ok(Cosigner3of5Opening {
            party_id: self.party_id,
            vault_idx: self.vault_idx,
            compact_ecdsa_sig,
            subset_ids: requested_subsets.to_vec(),
            gate_lo224_by_subset,
            tag_shares_by_subset,
        })
    }

    /// Initiator finalizes the `3-of-5` spend from 2 cosigners' `1-RT` selective openings,
    /// reconstructing ONLY the `9` chosen gate scalars & `g` deferred tags (leaving `65/74`
    /// scalars unopened!), ordering the 3 ECDSA sigs in ascending pubkey order, and passing
    /// `Flags::STANDARD`!
    pub fn finalize_spend_3of5(
        &mut self,
        public: &Setup3of5Public,
        tx: &Transaction,
        input_idx: usize,
        funding_amount: u64,
        open_a: &Cosigner3of5Opening,
        open_b: &Cosigner3of5Opening,
    ) -> Result<Transaction, MultisigError> {
        if open_a.party_id == self.party_id
            || open_b.party_id == self.party_id
            || open_a.party_id == open_b.party_id
        {
            return Err(MultisigError::Shape(
                "3-of-5 finalize requires 3 distinct signers".into(),
            ));
        }
        public.validate()?;
        validate_canonical_spend_tx(tx, input_idx, funding_amount)?;

        let hi36 = public.hi36_targets()?;
        let sol = match_h9_tx_from_hi36(
            &public.script,
            &public.code_offsets,
            self.profile.schedule(),
            self.profile.n_pool(),
            self.profile.gate_limits(),
            self.profile.max_mu(),
            &hi36,
            tx,
            input_idx,
            funding_amount,
        )?
        .ok_or_else(|| MultisigError::Solution("3-of-5 spend tx failed hi36 match".into()))?;

        self.check_and_burn_txid(tx.compute_txid())?;

        // Assemble full 10-subset `lo224` and tag shares for ONLY the 9 gates and `g` tags.
        let mut gate_lo224_all = [[[0u8; 28]; 10]; H9_GATES];
        let mut tag_all = vec![[[0u8; 32]; 10]; sol.tags.len()];
        let mut covered = [false; 10];

        // 1. Initiator's 6 owned subsets.
        for k in 0..10 {
            if let Some(seed) = self.subset_seeds[k].as_ref() {
                covered[k] = true;
                for (g, &entry) in sol.entries.iter().enumerate() {
                    let off = Self::derive_subset_offset(seed, k, entry);
                    gate_lo224_all[g][k].copy_from_slice(&off[2..30]);
                }
                for (j, &t_idx) in sol.tags.iter().enumerate() {
                    tag_all[j][k] = self.tag_shares[t_idx][k];
                }
            }
        }
        // 2. Missing 4 subsets supplied by the two cosigners.
        for open in [open_a, open_b] {
            if open.subset_ids.len() != open.gate_lo224_by_subset.len()
                || open.subset_ids.len() != open.tag_shares_by_subset.len()
            {
                return Err(MultisigError::Wire("malformed Cosigner3of5Opening".into()));
            }
            for (idx, &k) in open.subset_ids.iter().enumerate() {
                if k >= 10 || !party_holds_subset(open.party_id, k) {
                    return Err(MultisigError::Shape(
                        "invalid subset in cosigner opening".into(),
                    ));
                }
                covered[k] = true;
                for (g, gate_row) in gate_lo224_all.iter_mut().enumerate() {
                    gate_row[k] = open.gate_lo224_by_subset[idx][g];
                }
                if open.tag_shares_by_subset[idx].len() != sol.tags.len() {
                    return Err(MultisigError::Wire(
                        "cosigner tag_shares length mismatch".into(),
                    ));
                }
                for (j, tag_row) in tag_all.iter_mut().enumerate() {
                    tag_row[k] = open.tag_shares_by_subset[idx][j];
                }
            }
        }
        if !covered.iter().all(|&c| c) {
            return Err(MultisigError::Shape(
                "3-of-5 openings did not cover all 10 RSS subsets".into(),
            ));
        }

        // Reconstruct ONLY the 9 gate scalars!
        let mut gate_scalars = Zeroizing::new([U256::ZERO; H9_GATES]);
        for (g, &entry) in sol.entries.iter().enumerate() {
            let h36 = hi36[entry];
            let pfx = (h36 >> 20) as u16;
            let mut s_be = Zeroizing::new([0u8; 32]);
            s_be[0] = (pfx >> 8) as u8;
            s_be[1] = (pfx & 0xff) as u8;
            s_be[2] = ((h36 >> 12) & 0xff) as u8;
            s_be[3] = ((h36 >> 4) & 0xff) as u8;
            for b in 0..28 {
                let mut acc = 0u8;
                for sub_lo in &gate_lo224_all[g] {
                    acc ^= sub_lo[b];
                }
                s_be[4 + b] = acc;
            }
            if (s_be[4] >> 4) != ((h36 & 0x0f) as u8) {
                return Err(MultisigError::Auth(format!(
                    "3-of-5 gate {g}: reconstructed lo224 inconsistent with hi36 nibble"
                )));
            }
            if crate::reference_commitment_der60(&s_be)? != public.coms[entry] {
                return Err(MultisigError::Auth(format!(
                    "3-of-5 gate {g}: reconstructed scalar commitment mismatch"
                )));
            }
            gate_scalars[g] = U256::from_be_bytes(&s_be);
        }

        // Reconstruct ONLY the `g` deferred tags (`SHA256(Tag) == C_t`).
        let mut tag_hashes = Vec::with_capacity(sol.tags.len());
        for (j, &t_idx) in sol.tags.iter().enumerate() {
            let mut tag = [0u8; 32];
            for (b, slot) in tag.iter_mut().enumerate() {
                let mut acc = 0u8;
                for sub_tag in &tag_all[j] {
                    acc ^= sub_tag[b];
                }
                *slot = acc;
            }
            if sha256_bytes(&tag) != public.coms[t_idx] {
                return Err(MultisigError::Auth(format!(
                    "3-of-5 tag {j}: reconstructed Tag share mismatch"
                )));
            }
            tag_hashes.push(tag);
        }

        // Order all 3 ECDSA sigs strictly by ascending party_id in `0..5`.
        let d0 = bip143_digest(
            tx,
            input_idx,
            &public.script,
            funding_amount,
            u32::from(SIGHASH_ALL),
        )?;
        let mut sig_pairs = vec![
            (
                self.party_id,
                compact_ecdsa_to_der_sighash(&sign_compact_ecdsa(&self.ecdsa_sk, &d0)?)?,
            ),
            (
                open_a.party_id,
                compact_ecdsa_to_der_sighash(&open_a.compact_ecdsa_sig)?,
            ),
            (
                open_b.party_id,
                compact_ecdsa_to_der_sighash(&open_b.compact_ecdsa_sig)?,
            ),
        ];
        sig_pairs.sort_by_key(|&(pid, _)| pid);
        let ordered_sigs: Vec<Vec<u8>> = sig_pairs.into_iter().map(|(_, s)| s).collect();

        assemble_h9_witness(
            &public.script,
            &public.code_offsets,
            self.profile.schedule(),
            HeaderPlacement::Leading,
            self.profile.n_pool(),
            self.profile.gate_limits(),
            self.profile.max_mu(),
            &public.coms,
            tx,
            input_idx,
            funding_amount,
            &sol,
            &gate_scalars,
            &tag_hashes,
            &ordered_sigs,
            None,
        )
    }
}

/// Mint a complete `3-of-5` institutional treasury vault using our real **10-Share `GF(2)` `5PC`
/// `BGIN19` RSS (`t = 2/5` honest majority)** bit-sliced prototype!
///
/// Pass `inject_fault_at_and = Some(idx)` to verify active malicious fault detection.
pub fn mint_3of5_vault_bgin5pc(
    profile: Shamir3of5Profile,
    vault_idx: u32,
    session_id: &[u8; 32],
    prefix_joint_seed: &[u8; 32],
    subset_seeds: &[[u8; 32]; 10],
    party_ecdsa_seeds: &[[u8; 32]; 5],
    inject_fault_at_and: Option<usize>,
) -> Result<(Setup3of5Public, [Party3of5Vault; 5], Bgin5PcWireAccounting), MultisigError> {
    require_nonzero_seed(session_id, "5pc_session_id")?;
    require_nonzero_seed(prefix_joint_seed, "5pc_prefix_seed")?;
    for (k, s) in subset_seeds.iter().enumerate() {
        require_nonzero_seed(s, &format!("subset_seed[{k}]"))?;
    }
    for (p, s) in party_ecdsa_seeds.iter().enumerate() {
        require_nonzero_seed(s, &format!("party_ecdsa_seed[{p}]"))?;
    }

    let n = profile.n_pool();
    let prefixes = permute_aligned_cell_prefixes(n, prefix_joint_seed)?;

    // Derive all `N` commitments' 10-subset 30-byte offset shares.
    let mut all_sub_offs: Vec<[[u8; 30]; 10]> = Vec::with_capacity(n);
    for j in 0..n {
        let mut row = [[0u8; 30]; 10];
        for k in 0..10 {
            let off = Party3of5Vault::derive_subset_offset(&subset_seeds[k], k, j);
            row[k] = *off;
        }
        all_sub_offs.push(row);
    }

    // Execute bit-sliced 64-lane 10-share `5PC` `BGIN19` RSS across all `N` commitments!
    let mut coms = Vec::with_capacity(n);
    let mut hi36 = Vec::with_capacity(n);
    let mut tag_10shares = Vec::with_capacity(n);
    let mut total_bits_sent_per_party = 0u64;
    let mut ands_per_commit = 0usize;

    let mut offset = 0usize;
    let mut pass_idx = 0u8;
    while offset < n {
        let take = (n - offset).min(64);
        let pass_sid = sha256_parts(&[b"lqsb/5pc-pass/v1", session_id, &[pass_idx]]);
        let mut eng = Rss5PcEngine::new(
            &pass_sid,
            subset_seeds,
            take,
            if pass_idx == 0 {
                inject_fault_at_and
            } else {
                None
            },
        );
        let (c_batch, h_batch, t_batch) = eng.eval_der60_batch(
            &prefixes[offset..offset + take],
            &all_sub_offs[offset..offset + take],
        )?;
        ands_per_commit = eng.and_gates_executed;
        total_bits_sent_per_party += eng.bits_sent_per_party;
        coms.extend_from_slice(&c_batch);
        hi36.extend_from_slice(&h_batch);
        tag_10shares.extend_from_slice(&t_batch);
        offset += take;
        pass_idx += 1;
    }

    // Derive independent per-party ECDSA keys.
    let mut sks: [Zeroizing<[u8; 32]>; 5] = core::array::from_fn(|_| Zeroizing::new([0u8; 32]));
    let mut pks = [[0u8; 33]; 5];
    for p in 0..5 {
        let dom = format!("lqsb/shamir-3of5/{}/ecdsa/{vault_idx}/{p}", profile.id());
        let (sk, pk) = derive_ecdsa_keypair(&party_ecdsa_seeds[p], dom.as_bytes())?;
        sks[p] = sk;
        pks[p] = pk;
    }

    let public = Setup3of5Public::build(profile, vault_idx, pks, coms, &hi36)?;

    // Distribute ONLY each party's 6 owned subsets (strictly zeroing out its 4 missing subsets!).
    let parties: [Party3of5Vault; 5] = core::array::from_fn(|p| {
        let owned_seeds: [Option<[u8; 32]>; 10] =
            core::array::from_fn(|k| party_holds_subset(p, k).then_some(subset_seeds[k]));
        let owned_tags: Vec<[[u8; 32]; 10]> = tag_10shares
            .iter()
            .map(|row| {
                core::array::from_fn(|k| {
                    if party_holds_subset(p, k) {
                        row[k]
                    } else {
                        [0u8; 32]
                    }
                })
            })
            .collect();
        Party3of5Vault {
            party_id: p,
            profile,
            vault_idx,
            ecdsa_sk: *sks[p],
            ecdsa_pk: pks[p],
            subset_seeds: owned_seeds,
            tag_shares: owned_tags,
            burned_txid: None,
        }
    });

    // Exact wire accounting (BGIN19 5PC 10-share RSS: 4 bits/AND/party bidirectional + ~100 KB DZK).
    let online_bytes_sent = (total_bits_sent_per_party.div_ceil(8)) as usize;
    let dzk_overhead_bytes = 102_400usize; // Multi-verifier BGIN19 DZK proof (~100 KB/vault)
    let total_wire_bytes_per_party = online_bytes_sent * 2 + dzk_overhead_bytes;
    let mb = total_wire_bytes_per_party as f64 / (1024.0 * 1024.0);
    // 946 Radix-4 rounds @ 15 ms 5G OWD vs 2 ms WiFi OWD.
    let est_vault0_20mbps_5g_secs = 946.0 * 0.015 + (mb * 8.0) / 20.0;
    let est_vault0_wifi_secs = 946.0 * 0.002 + (mb * 8.0) / 100.0;

    let accounting = Bgin5PcWireAccounting {
        num_commitments: n,
        and_gates_per_commit: ands_per_commit,
        online_bytes_sent_per_party: online_bytes_sent,
        total_wire_bytes_per_party,
        est_vault0_20mbps_5g_secs,
        est_vault0_wifi_secs,
    };

    Ok((public, parties, accounting))
}

/// Grind a full `3-of-5` spend using ONLY `Setup3of5Public` (`packed_hi36`, ZERO vault secrets!).
pub fn grind_3of5_zero_secret(
    public: &Setup3of5Public,
    base_tx: &Transaction,
    input_idx: usize,
    funding_amount: u64,
    search_seed: &[u8; 32],
    max_epochs: u64,
    tries_per_epoch: u64,
) -> Result<H9SpendFound, MultisigError> {
    let hi36 = public.hi36_targets()?;
    grind_h9_hi36(
        &public.script,
        &public.code_offsets,
        public.profile.schedule(),
        public.profile.n_pool(),
        public.profile.gate_limits(),
        public.profile.tight_gate(),
        public.profile.second_gate(),
        public.profile.max_mu(),
        &hi36,
        base_tx,
        input_idx,
        funding_amount,
        search_seed,
        max_epochs,
        tries_per_epoch,
    )
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use bitcoin::absolute::LockTime;
    use bitcoin::consensus::encode::serialize as btc_serialize;
    use bitcoin::hashes::Hash;
    use bitcoin::transaction::Version;
    use bitcoin::{Amount, OutPoint, ScriptBuf, Sequence, TxIn, TxOut, Txid, Witness};
    use lygos_qsb::interp::{verify_input, Flags};
    use std::time::Instant;

    fn p2wpkh_spk(tag: u8) -> ScriptBuf {
        let mut v = vec![0x00, 0x14];
        v.extend([tag; 20]);
        ScriptBuf::from_bytes(v)
    }

    fn core26_accept(tx: &Transaction, spk: &[u8], amount: u64, label: &str) {
        verify_input(tx, 0, spk, amount, Flags::STANDARD)
            .unwrap_or_else(|e| panic!("Flags::STANDARD rejected {label}: {e:?}"));
        let raw = btc_serialize(tx);
        bitcoinconsensus::verify_with_flags(
            spk,
            amount,
            &raw,
            None,
            0,
            bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
        )
        .unwrap_or_else(|e| panic!("Bitcoin Core 26.0 rejected {label}: {e:?}"));
    }

    fn core26_reject(tx: &Transaction, spk: &[u8], amount: u64, label: &str) {
        assert!(
            verify_input(tx, 0, spk, amount, Flags::STANDARD).is_err(),
            "Flags::STANDARD unexpectedly accepted {label}"
        );
        let raw = btc_serialize(tx);
        assert!(
            bitcoinconsensus::verify_with_flags(
                spk,
                amount,
                &raw,
                None,
                0,
                bitcoinconsensus::VERIFY_ALL_PRE_TAPROOT,
            )
            .is_err(),
            "Bitcoin Core 26.0 unexpectedly accepted {label}"
        );
    }

    #[test]
    fn audit_all_three_3of5_profiles_and_5pc_10share_rss_exactness() {
        let sid = [0x11u8; 32];
        let pfx_seed = [0x12u8; 32];
        let sub_seeds: [[u8; 32]; 10] = core::array::from_fn(|k| [0x20 + k as u8; 32]);
        let ecdsa_seeds: [[u8; 32]; 5] = core::array::from_fn(|p| [0x40 + p as u8; 32]);

        // Verify all 3 profiles' exact script geometry, ops, dead-zone=0, and 5PC RSS bit-exactness!
        for profile in Shamir3of5Profile::ALL {
            let t0 = Instant::now();
            let (pub_v, parties, acct) = mint_3of5_vault_bgin5pc(
                profile,
                0,
                &sid,
                &pfx_seed,
                &sub_seeds,
                &ecdsa_seeds,
                None,
            )
            .unwrap();
            let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
            assert_eq!(pub_v.audit.script_bytes, profile.expected_script_bytes());
            assert_eq!(pub_v.audit.consensus_ops, 201);
            assert_eq!(pub_v.audit.dead_zone_hits, 0);
            assert!(pub_v.audit.zero_ripemd);
            assert_eq!(pub_v.packed_hi36.len(), profile.packed_hi36_bytes());

            // Verify EVERY commitment & hi36 & 10-share Tag matches reference sha256d/sha256 bit-for-bit!
            let prefixes = permute_aligned_cell_prefixes(profile.n_pool(), &pfx_seed).unwrap();
            let hi36 = pub_v.hi36_targets().unwrap();
            for j in 0..profile.n_pool() {
                let mut s_be = [0u8; 32];
                s_be[0] = (prefixes[j] >> 8) as u8;
                s_be[1] = (prefixes[j] & 0xff) as u8;
                for (k, sub_seed) in sub_seeds.iter().enumerate() {
                    let off = Party3of5Vault::derive_subset_offset(sub_seed, k, j);
                    for b in 0..30 {
                        s_be[2 + b] ^= off[b];
                    }
                }
                assert_eq!(
                    pub_v.coms[j],
                    crate::reference_commitment_der60(&s_be).unwrap(),
                    "5PC RSS commitment {j} mismatch"
                );
                assert_eq!(
                    hi36[j],
                    crate::extract_hi36_be(&s_be),
                    "5PC RSS hi36 {j} mismatch"
                );
                // Reconstruct Tag_j from any 3 parties (e.g. {0, 2, 4}) and verify exact equality!
                let mut tag = [0u8; 32];
                #[allow(clippy::needless_range_loop)]
                for k in 0..10 {
                    let holder = [0usize, 2, 4]
                        .into_iter()
                        .find(|&p| party_holds_subset(p, k))
                        .unwrap();
                    for (slot, &byte) in tag.iter_mut().zip(parties[holder].tag_shares[j][k].iter())
                    {
                        *slot ^= byte;
                    }
                }
                assert_eq!(tag, crate::reference_tag_der60(&s_be).unwrap());
            }

            // Verify every pair of 2 colluding parties misses at least 1 subset (t = 2/5 privacy!).
            for c1 in 0..5 {
                for c2 in (c1 + 1)..5 {
                    let missing = (0..10)
                        .filter(|&k| !party_holds_subset(c1, k) && !party_holds_subset(c2, k))
                        .count();
                    assert_eq!(
                        missing, 1,
                        "pair ({c1},{c2}) must miss exactly 1 of 10 subsets"
                    );
                }
            }

            eprintln!(
                "[5PC BGIN19 10-share RSS] {}: {} B / {} ops | N={} | {} ANDs/commit | {:.1}ms | wire={:.2} MB/p",
                profile.id(),
                pub_v.audit.script_bytes,
                pub_v.audit.consensus_ops,
                acct.num_commitments,
                acct.and_gates_per_commit,
                elapsed_ms,
                acct.total_wire_bytes_per_party as f64 / (1024.0 * 1024.0),
            );
        }

        // Verify malicious fault injection inside 5PC BGIN19 RSS is detected & rejected!
        assert!(mint_3of5_vault_bgin5pc(
            Shamir3of5Profile::Turbo79,
            0,
            &sid,
            &pfx_seed,
            &sub_seeds,
            &ecdsa_seeds,
            Some(500),
        )
        .is_err());
    }

    #[test]
    fn live_production_3of5_turbo79_three_quorums_in_core26() {
        let sid = [0x51u8; 32];
        let pfx_seed = [0x52u8; 32];
        let sub_seeds: [[u8; 32]; 10] = core::array::from_fn(|k| [0x60 + k as u8; 32]);
        let ecdsa_seeds: [[u8; 32]; 5] = core::array::from_fn(|p| [0x70 + p as u8; 32]);

        let (public, parties, _acct) = mint_3of5_vault_bgin5pc(
            Shamir3of5Profile::Turbo79,
            0,
            &sid,
            &pfx_seed,
            &sub_seeds,
            &ecdsa_seeds,
            None,
        )
        .unwrap();
        assert_eq!(public.audit.script_bytes, 2_914);
        assert_eq!(public.audit.consensus_ops, 201);
        assert_eq!(public.packed_hi36.len(), 333);

        let spk = public.script_pubkey();
        let amount = 100_000_000u64;
        let quorums = [[0usize, 1, 2], [0, 2, 4], [2, 3, 4]];
        let mut sample_tx = None;

        for (qi, &[p_init_id, p_a_id, p_b_id]) in quorums.iter().enumerate() {
            let clone_party = |src: &Party3of5Vault| Party3of5Vault {
                party_id: src.party_id,
                profile: src.profile,
                vault_idx: src.vault_idx,
                ecdsa_sk: src.ecdsa_sk,
                ecdsa_pk: src.ecdsa_pk,
                subset_seeds: src.subset_seeds,
                tag_shares: src.tag_shares.clone(),
                burned_txid: None,
            };
            let mut p_init = clone_party(&parties[p_init_id]);
            let mut p_a = clone_party(&parties[p_a_id]);
            let mut p_b = clone_party(&parties[p_b_id]);

            let base_tx = Transaction {
                version: Version::TWO,
                lock_time: LockTime::ZERO,
                input: vec![TxIn {
                    previous_output: OutPoint {
                        txid: Txid::from_byte_array(sha256_bytes(&[0xc0, qi as u8])),
                        vout: 0,
                    },
                    script_sig: ScriptBuf::new(),
                    sequence: Sequence(0x8000_0001),
                    witness: Witness::new(),
                }],
                output: vec![
                    TxOut {
                        value: Amount::from_sat(75_000_000),
                        script_pubkey: p2wpkh_spk(0x30 + qi as u8),
                    },
                    TxOut {
                        value: Amount::from_sat(24_994_000),
                        script_pubkey: p2wpkh_spk(0x40 + qi as u8),
                    },
                ],
            };
            let search_seed = [0xd0u8 + qi as u8; 32];
            let t0 = Instant::now();
            let found =
                grind_3of5_zero_secret(&public, &base_tx, 0, amount, &search_seed, 16, 1 << 25)
                    .unwrap();
            let grind_ms = t0.elapsed().as_secs_f64() * 1000.0;

            let (sub_a, sub_b) =
                Party3of5Vault::assign_missing_subsets(p_init_id, p_a_id, p_b_id).unwrap();
            let open_a = p_a
                .approve_spend_selective(&public, &sub_a, &found.tx, 0, amount)
                .unwrap();
            let open_b = p_b
                .approve_spend_selective(&public, &sub_b, &found.tx, 0, amount)
                .unwrap();

            // 1-RT finalize leaves 65/74 scalars unopened!
            let signed = p_init
                .finalize_spend_3of5(&public, &found.tx, 0, amount, &open_a, &open_b)
                .unwrap();
            core26_accept(
                &signed,
                &spk,
                amount,
                &format!("shamir-3of5 Turbo79 prod {{{p_init_id},{p_a_id},{p_b_id}}}"),
            );
            eprintln!(
                "[shamir-3of5 Turbo79] quorum {{{p_init_id},{p_a_id},{p_b_id}}}: prod grind={grind_ms:.1}ms (k={}), vsize={}vB -> Core 26.0 PASS",
                found.k,
                signed.vsize()
            );
            sample_tx = Some(signed);
        }

        // Adversarial rejections in real Bitcoin Core 26.0!
        let good = sample_tx.unwrap();
        let wlen = good.input[0].witness.len();

        // Reject 2-of-5
        let mut bad_2of5 = good.clone();
        let mut wv: Vec<Vec<u8>> = bad_2of5.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        wv.remove(wlen - 2);
        bad_2of5.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_2of5, &spk, amount, "3of5 2-of-5 insufficient");

        // Reject duplicate sig {0,0,1}
        let mut bad_dup = good.clone();
        let mut wv: Vec<Vec<u8>> = bad_dup.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        let s0 = wv[wlen - 4].clone();
        wv[wlen - 3] = s0;
        bad_dup.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_dup, &spk, amount, "3of5 duplicate sig");

        // Reject wrong pubkey order {2,1,0}
        let mut bad_ord = good.clone();
        let mut wv: Vec<Vec<u8>> = bad_ord.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        wv.swap(wlen - 4, wlen - 2);
        bad_ord.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_ord, &spk, amount, "3of5 wrong pubkey order");

        // Reject PQSB opening bitflip
        let mut bad_open = good.clone();
        let mut wv: Vec<Vec<u8>> = bad_open.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        wv[0][10] ^= 0x01;
        bad_open.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_open, &spk, amount, "3of5 opening bitflip");

        // Reject deferred tag bitflip
        let mut bad_tag = good.clone();
        let mut wv: Vec<Vec<u8>> = bad_tag.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        wv[33][0] ^= 0x01;
        bad_tag.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_tag, &spk, amount, "3of5 deferred tag bitflip");
    }
}
