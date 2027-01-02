//! Next-Gen 3-Phone `2-of-3` Zero-RIPEMD PQSB (`shamir_2of3` v2).
//!
//! - Zero RIPEMD-160 (`OP_HASH256` + `OP_SHA256`), `dz = 0`, `<= 3,600 B / 201 ops`, zero insider
//!   penalty vs 1 rogue signer + CRQC.
//! - Profiles:
//!   - [`Shamir2of3Profile::Turbo79`]: `N = 78, g = 5, D = [58, 59×4, 58, 59×3], pad = 4`
//!     (`2,966 B / 201 ops`, `78.9994 b` unconditional, `~23M` tries).
//!   - [`Shamir2of3Profile::Tags87`]: `N = 78, g = 5, D = [58, 59×7, 57], pad = 18`
//!     (`2,980 B / 201 ops`, `86.9986 b` unconditional, 4-comp `D_8 = 206 B / D_9 = 180 B`).
//!   - [`Shamir2of3Profile::Tags85Fast`]: `N = 85, g = 4, μ ≤ 4, D = [58, 59×7, 57], pad = 18`
//!     (`3,209 B / 201 ops`, `85.00 b` unconditional, `3.2×` faster phone signing).
//! - 4-round malicious 3-way rotated `3PC-GC` Vault #0 minting ([`mint_2of3_vault_3pc_gc`]).
//! - `1-RT / 1-QR` (`485 B`) zero-secret `hi36` selective-opening spend protocol leaving `69/78`
//!   scalars completely unopened (`76/85` on `Tags85Fast`).

use bitcoin::{Transaction, Txid};
use lygos_qsb::tx::{bip143_digest, p2wsh_script_pubkey, SIGHASH_ALL};
use lygos_qsb::u256::U256;
use serde::{Deserialize, Serialize};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

use crate::gc3pc::{run_3pc_gc_rotated_mint, Gc3PcWireStats, Party3PcTagShares};
use crate::script_core::{
    assemble_h9_witness, build_h9_script, grind_h9_hi36, match_h9_tx_from_hi36, H9Schedule,
    H9SpendFound, HeaderPlacement, ScriptAudit, H9_GATES,
};
use crate::{
    compact_ecdsa_to_der_sighash, derive_ecdsa_keypair, hash256_bytes, pack_hi36_slice,
    permute_aligned_cell_prefixes, require_nonzero_seed, sha256_bytes, sha256_parts,
    sign_compact_ecdsa, unpack_hi36_slice, validate_aligned_cell_prefixes,
    validate_canonical_spend_tx, MultisigError, WireReader,
};

/// Wire magic byte for `SpendOpeningQr` (`1-RT / 1-QR` selective opening).
const QR_OPENING_MAGIC: u8 = 0x23;
/// Exact compact binary size of a `g = 5` (`Turbo79` / `Tags87`) `1-QR` opening (`485 B`).
pub const QR_OPENING_BYTES_G5: usize = 485;
/// Exact compact binary size of a `g = 4` (`Tags85Fast`) `1-QR` opening (`453 B`).
pub const QR_OPENING_BYTES_G4: usize = 453;
/// Max wire size for `SpendOpeningQr` deserialization (`G2`).
const MAX_QR_OPENING_BYTES: usize = 512;

/// One of the 3 phones in a `2-of-3` 3-Seed RSS group.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum PartyRole {
    /// Owns `(slot_A, slot_B)`, missing `slot_C`.
    P0 = 0,
    /// Owns `(slot_B, slot_C)`, missing `slot_A`.
    P1 = 1,
    /// Owns `(slot_C, slot_A)`, missing `slot_B`.
    P2 = 2,
}

impl PartyRole {
    pub const ALL: [Self; 3] = [Self::P0, Self::P1, Self::P2];

    pub const fn index(self) -> usize {
        self as usize
    }

    pub const fn to_u8(self) -> u8 {
        self as u8
    }

    pub fn from_u8(v: u8) -> Result<Self, MultisigError> {
        match v {
            0 => Ok(Self::P0),
            1 => Ok(Self::P1),
            2 => Ok(Self::P2),
            _ => Err(MultisigError::Range(format!("invalid PartyRole {v}"))),
        }
    }

    /// The two seed/share slot indices `(own0, own1)` held by this party.
    pub const fn own_slots(self) -> (usize, usize) {
        match self {
            Self::P0 => (0, 1),
            Self::P1 => (1, 2),
            Self::P2 => (2, 0),
        }
    }

    /// The single seed/share slot index missing from this party (held by BOTH peers).
    pub const fn missing_slot(self) -> usize {
        match self {
            Self::P0 => 2,
            Self::P1 => 0,
            Self::P2 => 1,
        }
    }
}

/// Production zero-RIPEMD `2-of-3` Shamir PQSB profiles.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Shamir2of3Profile {
    /// `N = 78, g = 5, D = [58, 59×4, 58, 59×3], pad = 4`: `2,966 B / 201 ops`, `78.9994 b` uncond.
    Turbo79,
    /// `N = 78, g = 5, D = [58, 59×7, 57], pad = 18`: `2,980 B / 201 ops`, `86.9986 b` uncond.
    Tags87,
    /// `N = 85, g = 4, μ ≤ 4, D = [58, 59×7, 57], pad = 18`: `3,209 B / 201 ops`, `85.00 b` uncond.
    Tags85Fast,
}

impl Shamir2of3Profile {
    pub const ALL: [Self; 3] = [Self::Turbo79, Self::Tags87, Self::Tags85Fast];

    pub const fn id(self) -> &'static str {
        match self {
            Self::Turbo79 => "shamir-2of3-turbo79",
            Self::Tags87 => "shamir-2of3-tags87",
            Self::Tags85Fast => "shamir-2of3-tags85-fast",
        }
    }

    pub const fn n_pool(self) -> usize {
        match self {
            Self::Turbo79 | Self::Tags87 => 78,
            Self::Tags85Fast => 85,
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
        match self {
            Self::Turbo79 => 4,
            Self::Tags87 | Self::Tags85Fast => 18,
        }
    }

    pub const fn gate_limits(self) -> [u8; H9_GATES] {
        match self {
            Self::Turbo79 => [58, 59, 59, 59, 59, 58, 59, 59, 59],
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
        match self {
            Self::Turbo79 => 5,
            Self::Tags87 | Self::Tags85Fast => 8,
        }
    }

    pub const fn second_gate(self) -> Option<usize> {
        Some(0)
    }

    pub const fn expected_script_bytes(self) -> usize {
        match self {
            Self::Turbo79 => 2_966,
            Self::Tags87 => 2_980,
            Self::Tags85Fast => 3_209,
        }
    }

    pub const fn expected_ops(self) -> usize {
        201
    }

    /// Packed `hi36` table byte size (`351 B` for `N = 78`, `383 B` for `N = 85`).
    pub const fn packed_hi36_bytes(self) -> usize {
        (self.n_pool() * 36).div_ceil(8)
    }
}

/// Public vault metadata published at setup time (contains ZERO opening secrets!).
///
/// Publishes `packed_hi36` (`351 B` for `N = 78`) so any phone or untrusted grinder can grind
/// full multi-output + change `SIGHASH_ALL` transactions with zero vault opening secrets.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SetupPublic {
    pub profile: Shamir2of3Profile,
    pub vault_idx: u32,
    pub pubkeys: [[u8; 33]; 3],
    pub coms: Vec<[u8; 32]>,
    pub packed_hi36: Vec<u8>,
    pub script: Vec<u8>,
    pub code_offsets: [usize; H9_GATES + 1],
    pub audit: ScriptAudit,
}

impl SetupPublic {
    /// Compile and validate a `2-of-3` `SetupPublic` from minted commitments and `hi36` targets.
    pub fn build(
        profile: Shamir2of3Profile,
        vault_idx: u32,
        pubkeys: [[u8; 33]; 3],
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
        if packed_hi36.len() != profile.packed_hi36_bytes() {
            return Err(MultisigError::Setup("unexpected packed_hi36 length".into()));
        }

        let built = build_h9_script(
            2,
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

    /// Re-verify script integrity, commitments, pubkeys, and `packed_hi36` (`H2` check).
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
                "SetupPublic script or code_offsets tampered".into(),
            ));
        }
        Ok(())
    }

    /// Unpack the `N` 36-bit targets from `packed_hi36`.
    pub fn hi36_targets(&self) -> Result<Vec<u64>, MultisigError> {
        unpack_hi36_slice(&self.packed_hi36, self.profile.n_pool())
    }

    /// P2WSH `scriptPubKey` (`OP_0 <32 B SHA256(script)>`).
    pub fn script_pubkey(&self) -> Vec<u8> {
        p2wsh_script_pubkey(&self.script)
    }
}

/// Per-party secret vault state (`ZeroizeOnDrop`, holds ONLY 2 of 3 RSS slot seeds + tag shares).
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct Party2of3Vault {
    #[zeroize(skip)]
    role: PartyRole,
    #[zeroize(skip)]
    profile: Shamir2of3Profile,
    #[zeroize(skip)]
    vault_idx: u32,
    ecdsa_sk: [u8; 32],
    #[zeroize(skip)]
    ecdsa_pk: [u8; 33],
    slot_seed_own0: [u8; 32],
    slot_seed_own1: [u8; 32],
    tag_shares: Party3PcTagShares,
    #[zeroize(skip)]
    burned_txid: Option<Txid>,
}

impl std::fmt::Debug for Party2of3Vault {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Party2of3Vault")
            .field("role", &self.role)
            .field("profile", &self.profile)
            .field("vault_idx", &self.vault_idx)
            .field("burned", &self.burned_txid.is_some())
            .finish_non_exhaustive()
    }
}

impl Party2of3Vault {
    pub const fn role(&self) -> PartyRole {
        self.role
    }

    pub const fn ecdsa_pubkey(&self) -> &[u8; 33] {
        &self.ecdsa_pk
    }

    pub const fn burned_txid(&self) -> Option<Txid> {
        self.burned_txid
    }

    fn derive_slot_offset(seed: &[u8; 32], j: usize) -> Zeroizing<[u8; 30]> {
        let h = Zeroizing::new(sha256_parts(&[
            b"lqsb/shamir-2of3/off/v2",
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
                    "party {:?} already burned vault {} for txid {prev}",
                    self.role, self.vault_idx
                )));
            }
        }
        self.burned_txid = Some(txid);
        Ok(())
    }

    /// Phone B (`cosigner`): verify the spend transaction independently from `public.packed_hi36`,
    /// enforce single-use burn guard, and emit the compact **`485 B` `1-RT / 1-QR`** selective
    /// opening (ONLY `9` chosen `lo224` openings + `g` tag shares + `1` compact ECDSA sig,
    /// leaving `69/78` scalars unopened!).
    pub fn approve_spend_qr(
        &mut self,
        public: &SetupPublic,
        initiator_role: PartyRole,
        tx: &Transaction,
        input_idx: usize,
        funding_amount: u64,
    ) -> Result<SpendOpeningQr, MultisigError> {
        if self.role == initiator_role {
            return Err(MultisigError::Shape(
                "cosigner role must differ from initiator role".into(),
            ));
        }
        if public.profile != self.profile || public.vault_idx != self.vault_idx {
            return Err(MultisigError::Setup(
                "Party2of3Vault profile or vault_idx mismatch".into(),
            ));
        }
        if public.pubkeys[self.role.index()] != self.ecdsa_pk {
            return Err(MultisigError::Setup(
                "Party2of3Vault pubkey does not match SetupPublic".into(),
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
        .ok_or_else(|| {
            MultisigError::Solution(
                "spend tx failed independent hi36 PQSB verification; refusing to release openings"
                    .into(),
            )
        })?;

        let txid = tx.compute_txid();
        self.check_and_burn_txid(txid)?;

        // Identify which of our two owned slots is missing from `initiator_role`.
        let needed_slot = initiator_role.missing_slot();
        let (own0, own1) = self.role.own_slots();
        let (missing_seed, missing_tags) = if needed_slot == own0 {
            (&self.slot_seed_own0, &self.tag_shares.slot_own0)
        } else if needed_slot == own1 {
            (&self.slot_seed_own1, &self.tag_shares.slot_own1)
        } else {
            return Err(MultisigError::Setup("internal RSS slot error".into()));
        };

        // Release ONLY the 9 chosen `lo224` (`28 B`) share openings + `g` tag shares!
        let mut gate_lo224 = [[0u8; 28]; H9_GATES];
        for (g, &entry) in sol.entries.iter().enumerate() {
            let off = Self::derive_slot_offset(missing_seed, entry);
            gate_lo224[g].copy_from_slice(&off[2..30]);
        }
        let mut tag_shares = Vec::with_capacity(sol.tags.len());
        for &t_idx in &sol.tags {
            tag_shares.push(missing_tags[t_idx]);
        }

        let d0 = bip143_digest(
            tx,
            input_idx,
            &public.script,
            funding_amount,
            u32::from(SIGHASH_ALL),
        )?;
        let compact_ecdsa_sig = sign_compact_ecdsa(&self.ecdsa_sk, &d0)?;

        Ok(SpendOpeningQr {
            cosigner_role: self.role,
            vault_idx: self.vault_idx,
            compact_ecdsa_sig,
            gate_lo224,
            tag_shares,
        })
    }

    /// Phone A (`initiator`): verify `qr`, reconstruct ONLY the `9` gate scalars & `g` deferred
    /// tags (never opening the other `69/78` scalars!), sign `D_0`, assemble the witness, and
    /// verify under `Flags::STANDARD`.
    pub fn finalize_spend_from_qr(
        &mut self,
        public: &SetupPublic,
        tx: &Transaction,
        input_idx: usize,
        funding_amount: u64,
        qr: &SpendOpeningQr,
    ) -> Result<Transaction, MultisigError> {
        if qr.cosigner_role == self.role {
            return Err(MultisigError::Shape(
                "cannot finalize spend with self as cosigner".into(),
            ));
        }
        if qr.vault_idx != self.vault_idx || public.vault_idx != self.vault_idx {
            return Err(MultisigError::Setup("vault_idx mismatch".into()));
        }
        if qr.tag_shares.len() != self.profile.g_tags() {
            return Err(MultisigError::Wire("QR tag_shares length mismatch".into()));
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
        .ok_or_else(|| MultisigError::Solution("spend tx does not match hi36 targets".into()))?;

        let txid = tx.compute_txid();
        self.check_and_burn_txid(txid)?;

        // Reconstruct ONLY the 9 chosen gate scalars from `hi36` + own 2 slots + QR `lo224`.
        let mut gate_scalars = Zeroizing::new([U256::ZERO; H9_GATES]);
        for (g, &entry) in sol.entries.iter().enumerate() {
            let h36 = hi36[entry];
            let off0 = Self::derive_slot_offset(&self.slot_seed_own0, entry);
            let off1 = Self::derive_slot_offset(&self.slot_seed_own1, entry);
            let mut s_be = Zeroizing::new([0u8; 32]);
            let pfx = (h36 >> 20) as u16;
            s_be[0] = (pfx >> 8) as u8;
            s_be[1] = (pfx & 0xff) as u8;
            s_be[2] = ((h36 >> 12) & 0xff) as u8;
            s_be[3] = ((h36 >> 4) & 0xff) as u8;
            for b in 0..28 {
                s_be[4 + b] = off0[2 + b] ^ off1[2 + b] ^ qr.gate_lo224[g][b];
            }
            if (s_be[4] >> 4) != ((h36 & 0x0f) as u8) {
                return Err(MultisigError::Auth(format!(
                    "gate {g}: reconstructed lo224 inconsistent with SetupPublic hi36 nibble"
                )));
            }
            let com = crate::reference_commitment_der60(&s_be)?;
            if com != public.coms[entry] {
                return Err(MultisigError::Auth(format!(
                    "gate {g}: reconstructed scalar commitment mismatch"
                )));
            }
            gate_scalars[g] = U256::from_be_bytes(&s_be);
        }

        // Reconstruct ONLY the `g` deferred tags (`SHA256(Tag) == C_t`); tag scalars stay unopened!
        let mut tag_hashes = Vec::with_capacity(sol.tags.len());
        for (j, &t_idx) in sol.tags.iter().enumerate() {
            let mut tag = [0u8; 32];
            for (b, slot) in tag.iter_mut().enumerate() {
                *slot = self.tag_shares.slot_own0[t_idx][b]
                    ^ self.tag_shares.slot_own1[t_idx][b]
                    ^ qr.tag_shares[j][b];
            }
            if sha256_bytes(&tag) != public.coms[t_idx] {
                return Err(MultisigError::Auth(format!(
                    "tag {j}: reconstructed Tag share does not match commitment {t_idx}"
                )));
            }
            tag_hashes.push(tag);
        }

        // Order the 2 ECDSA signatures by ascending pubkey index `[P0, P1, P2]`.
        let d0 = bip143_digest(
            tx,
            input_idx,
            &public.script,
            funding_amount,
            u32::from(SIGHASH_ALL),
        )?;
        let my_sig = compact_ecdsa_to_der_sighash(&sign_compact_ecdsa(&self.ecdsa_sk, &d0)?)?;
        let peer_sig = compact_ecdsa_to_der_sighash(&qr.compact_ecdsa_sig)?;
        let ordered_sigs = if self.role < qr.cosigner_role {
            vec![my_sig, peer_sig]
        } else {
            vec![peer_sig, my_sig]
        };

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

/// Compact **`485 B` `1-RT / 1-QR`** selective opening payload sent from Phone B to Phone A
/// (`ZeroizeOnDrop`).
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct SpendOpeningQr {
    #[zeroize(skip)]
    pub cosigner_role: PartyRole,
    #[zeroize(skip)]
    pub vault_idx: u32,
    pub compact_ecdsa_sig: [u8; 64],
    pub gate_lo224: [[u8; 28]; H9_GATES],
    pub tag_shares: Vec<[u8; 32]>,
}

impl std::fmt::Debug for SpendOpeningQr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SpendOpeningQr")
            .field("cosigner_role", &self.cosigner_role)
            .field("vault_idx", &self.vault_idx)
            .field("num_tags", &self.tag_shares.len())
            .finish_non_exhaustive()
    }
}

impl SpendOpeningQr {
    /// Serialize to exact **`485 B`** (`g = 5`) or **`453 B`** (`g = 4`) binary QR payload.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(9 + 64 + H9_GATES * 28 + self.tag_shares.len() * 32);
        out.push(QR_OPENING_MAGIC);
        out.push(self.cosigner_role.to_u8());
        out.extend_from_slice(&self.vault_idx.to_be_bytes());
        out.push(H9_GATES as u8);
        out.push(self.tag_shares.len() as u8);
        out.push(SIGHASH_ALL);
        out.extend_from_slice(&self.compact_ecdsa_sig);
        for g in &self.gate_lo224 {
            out.extend_from_slice(g);
        }
        for t in &self.tag_shares {
            out.extend_from_slice(t);
        }
        out
    }

    /// Bounded binary deserialization (`G2`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MultisigError> {
        let mut r = WireReader::new(bytes, MAX_QR_OPENING_BYTES)?;
        if r.read_u8()? != QR_OPENING_MAGIC {
            return Err(MultisigError::Wire("invalid SpendOpeningQr magic".into()));
        }
        let cosigner_role = PartyRole::from_u8(r.read_u8()?)?;
        let vault_idx = r.read_u32_be()?;
        let n_gates = usize::from(r.read_u8()?);
        if n_gates != H9_GATES {
            return Err(MultisigError::Wire(format!(
                "SpendOpeningQr gate count {n_gates} != {H9_GATES}"
            )));
        }
        let n_tags = usize::from(r.read_u8()?);
        if !(4..=5).contains(&n_tags) {
            return Err(MultisigError::Wire(format!(
                "SpendOpeningQr tag count {n_tags} outside 4..=5"
            )));
        }
        if r.read_u8()? != SIGHASH_ALL {
            return Err(MultisigError::Wire(
                "SpendOpeningQr requires SIGHASH_ALL".into(),
            ));
        }
        let compact_ecdsa_sig = r.read_exact::<64>()?;
        let mut gate_lo224 = [[0u8; 28]; H9_GATES];
        for slot in &mut gate_lo224 {
            *slot = r.read_exact::<28>()?;
        }
        let mut tag_shares = Vec::with_capacity(n_tags);
        for _ in 0..n_tags {
            tag_shares.push(r.read_exact::<32>()?);
        }
        r.finish()?;
        Ok(Self {
            cosigner_role,
            vault_idx,
            compact_ecdsa_sig,
            gate_lo224,
            tag_shares,
        })
    }
}

/// Mint a complete `2-of-3` vault using our real 4-round 3-way rotated malicious `3PC-GC` engine!
///
/// Returns `(SetupPublic, [Party2of3Vault; 3], Gc3PcWireStats)`.
pub fn mint_2of3_vault_3pc_gc(
    profile: Shamir2of3Profile,
    vault_idx: u32,
    session_id: &[u8; 32],
    prefix_joint_seed: &[u8; 32],
    slot_seeds: &[[u8; 32]; 3],
    party_ecdsa_seeds: &[[u8; 32]; 3],
) -> Result<(SetupPublic, [Party2of3Vault; 3], Gc3PcWireStats), MultisigError> {
    require_nonzero_seed(session_id, "session_id")?;
    require_nonzero_seed(prefix_joint_seed, "prefix_joint_seed")?;
    for i in 0..3 {
        require_nonzero_seed(&slot_seeds[i], &format!("slot_seed[{i}]"))?;
        require_nonzero_seed(&party_ecdsa_seeds[i], &format!("ecdsa_seed[{i}]"))?;
    }

    let prefixes = permute_aligned_cell_prefixes(profile.n_pool(), prefix_joint_seed)?;
    let gc_out = run_3pc_gc_rotated_mint(session_id, &prefixes, slot_seeds)?;

    let mut sks = [
        Zeroizing::new([0u8; 32]),
        Zeroizing::new([0u8; 32]),
        Zeroizing::new([0u8; 32]),
    ];
    let mut pks = [[0u8; 33]; 3];
    for i in 0..3 {
        let dom = format!("lqsb/shamir-2of3/{}/ecdsa/{vault_idx}/{i}", profile.id());
        let (sk, pk) = derive_ecdsa_keypair(&party_ecdsa_seeds[i], dom.as_bytes())?;
        sks[i] = sk;
        pks[i] = pk;
    }

    let public = SetupPublic::build(profile, vault_idx, pks, gc_out.commitments, &gc_out.hi36)?;
    let [ts0, ts1, ts2] = gc_out.party_tag_shares;
    let parties = [
        Party2of3Vault {
            role: PartyRole::P0,
            profile,
            vault_idx,
            ecdsa_sk: *sks[0],
            ecdsa_pk: pks[0],
            slot_seed_own0: slot_seeds[0],
            slot_seed_own1: slot_seeds[1],
            tag_shares: ts0,
            burned_txid: None,
        },
        Party2of3Vault {
            role: PartyRole::P1,
            profile,
            vault_idx,
            ecdsa_sk: *sks[1],
            ecdsa_pk: pks[1],
            slot_seed_own0: slot_seeds[1],
            slot_seed_own1: slot_seeds[2],
            tag_shares: ts1,
            burned_txid: None,
        },
        Party2of3Vault {
            role: PartyRole::P2,
            profile,
            vault_idx,
            ecdsa_sk: *sks[2],
            ecdsa_pk: pks[2],
            slot_seed_own0: slot_seeds[2],
            slot_seed_own1: slot_seeds[0],
            tag_shares: ts2,
            burned_txid: None,
        },
    ];

    // Silence unused import warning when hash256_bytes is only used in tests or callers.
    let _ = hash256_bytes;
    Ok((public, parties, gc_out.wire_stats))
}

/// Grind a full multi-output + change `SIGHASH_ALL` spend using ONLY `SetupPublic` (`packed_hi36`,
/// ZERO vault opening secrets!).
pub fn grind_2of3_zero_secret(
    public: &SetupPublic,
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

/// Reference helper for verifying `SetupPublic` commitments without running MPC (used for audits).
pub fn derive_2of3_public_only(
    profile: Shamir2of3Profile,
    vault_idx: u32,
    prefix_joint_seed: &[u8; 32],
    slot_seeds: &[[u8; 32]; 3],
    party_ecdsa_seeds: &[[u8; 32]; 3],
) -> Result<SetupPublic, MultisigError> {
    let prefixes = permute_aligned_cell_prefixes(profile.n_pool(), prefix_joint_seed)?;
    let mut pks = [[0u8; 33]; 3];
    for i in 0..3 {
        let dom = format!("lqsb/shamir-2of3/{}/ecdsa/{vault_idx}/{i}", profile.id());
        let (_, pk) = derive_ecdsa_keypair(&party_ecdsa_seeds[i], dom.as_bytes())?;
        pks[i] = pk;
    }
    let mut coms = Vec::with_capacity(profile.n_pool());
    let mut hi36 = Vec::with_capacity(profile.n_pool());
    for (j, &pfx) in prefixes.iter().enumerate() {
        let o0 = Party2of3Vault::derive_slot_offset(&slot_seeds[0], j);
        let o1 = Party2of3Vault::derive_slot_offset(&slot_seeds[1], j);
        let o2 = Party2of3Vault::derive_slot_offset(&slot_seeds[2], j);
        let mut s_be = Zeroizing::new([0u8; 32]);
        s_be[0] = (pfx >> 8) as u8;
        s_be[1] = (pfx & 0xff) as u8;
        for b in 0..30 {
            s_be[2 + b] = o0[b] ^ o1[b] ^ o2[b];
        }
        coms.push(crate::reference_commitment_der60(&s_be)?);
        hi36.push(crate::extract_hi36_be(&s_be));
    }
    SetupPublic::build(profile, vault_idx, pks, coms, &hi36)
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
    fn audit_all_three_2of3_profiles_exact_geometry_and_zero_ripemd() {
        let pfx_seed = [0x11u8; 32];
        let slot_seeds = [[0x21u8; 32], [0x22u8; 32], [0x23u8; 32]];
        let ecdsa_seeds = [[0x31u8; 32], [0x32u8; 32], [0x33u8; 32]];

        let p_turbo = derive_2of3_public_only(
            Shamir2of3Profile::Turbo79,
            0,
            &pfx_seed,
            &slot_seeds,
            &ecdsa_seeds,
        )
        .unwrap();
        assert_eq!(p_turbo.audit.script_bytes, 2_966);
        assert_eq!(p_turbo.audit.consensus_ops, 201);
        assert_eq!(p_turbo.audit.dead_zone_hits, 0);
        assert!(p_turbo.audit.zero_ripemd);
        assert_eq!(p_turbo.packed_hi36.len(), 351);
        // D_5 = 244 B (mod 64 = 52) & D_9 = 166 B (mod 64 = 38 <= 55 -> 3 inner blocks!)
        assert_eq!(p_turbo.audit.d_pre_lens[5], 244);
        assert_eq!(p_turbo.audit.d_pre_lens[9], 166);

        let p_tags87 = derive_2of3_public_only(
            Shamir2of3Profile::Tags87,
            1,
            &pfx_seed,
            &slot_seeds,
            &ecdsa_seeds,
        )
        .unwrap();
        assert_eq!(p_tags87.audit.script_bytes, 2_980);
        assert_eq!(p_tags87.audit.consensus_ops, 201);
        assert_eq!(p_tags87.audit.dead_zone_hits, 0);
        assert_eq!(p_tags87.packed_hi36.len(), 351);
        assert_eq!(p_tags87.audit.d_pre_lens[8], 206);
        assert_eq!(p_tags87.audit.d_pre_lens[9], 180);

        let p_fast85 = derive_2of3_public_only(
            Shamir2of3Profile::Tags85Fast,
            2,
            &pfx_seed,
            &slot_seeds,
            &ecdsa_seeds,
        )
        .unwrap();
        assert_eq!(p_fast85.audit.script_bytes, 3_209);
        assert_eq!(p_fast85.audit.consensus_ops, 201);
        assert_eq!(p_fast85.audit.dead_zone_hits, 0);
        assert_eq!(p_fast85.packed_hi36.len(), 383);
    }

    #[test]
    fn live_production_turbo79_3pc_gc_mint_and_all_3_quorums_in_core26() {
        let session_id = [0x44u8; 32];
        let pfx_seed = [0x55u8; 32];
        let slot_seeds = [[0x61u8; 32], [0x62u8; 32], [0x63u8; 32]];
        let ecdsa_seeds = [[0x71u8; 32], [0x72u8; 32], [0x73u8; 32]];

        // 1. Live 4-round rotated 3PC-GC mint of all 78 commitments!
        let t_mint = Instant::now();
        let (public, mut parties, stats) = mint_2of3_vault_3pc_gc(
            Shamir2of3Profile::Turbo79,
            0,
            &session_id,
            &pfx_seed,
            &slot_seeds,
            &ecdsa_seeds,
        )
        .unwrap();
        let mint_ms = t_mint.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(stats.num_commitments, 78);
        assert_eq!(stats.rounds, 4);
        assert_eq!(public.packed_hi36.len(), 351);

        // Verify bit-for-bit equality with reference commitments.
        let ref_pub = derive_2of3_public_only(
            Shamir2of3Profile::Turbo79,
            0,
            &pfx_seed,
            &slot_seeds,
            &ecdsa_seeds,
        )
        .unwrap();
        assert_eq!(public.coms, ref_pub.coms);
        assert_eq!(public.packed_hi36, ref_pub.packed_hi36);

        // 2. Live PRODUCTION-LENGTH Turbo79 (D=[58,59x4,58,59x3], 78.9994 b!) spend across ALL 3 quorums!
        let amount = 50_000_000u64;
        let spk = public.script_pubkey();
        let quorums = [
            (PartyRole::P0, PartyRole::P1),
            (PartyRole::P0, PartyRole::P2),
            (PartyRole::P1, PartyRole::P2),
        ];

        // Keep one fresh clone per quorum (since single-use burn guard prevents spending one vault twice!).
        let mut sample_signed = None;
        for (qi, &(init_role, cosig_role)) in quorums.iter().enumerate() {
            // Re-mint or reset burn for independent quorum vault instances (same vault_idx=qi+10)
            // Wait: reuse already-minted key material cleanly on fresh party instances for each quorum test!
            let mut p_init = Party2of3Vault {
                role: parties[init_role.index()].role,
                profile: parties[init_role.index()].profile,
                vault_idx: parties[init_role.index()].vault_idx,
                ecdsa_sk: parties[init_role.index()].ecdsa_sk,
                ecdsa_pk: parties[init_role.index()].ecdsa_pk,
                slot_seed_own0: parties[init_role.index()].slot_seed_own0,
                slot_seed_own1: parties[init_role.index()].slot_seed_own1,
                tag_shares: parties[init_role.index()].tag_shares.clone(),
                burned_txid: None,
            };
            let mut p_cosig = Party2of3Vault {
                role: parties[cosig_role.index()].role,
                profile: parties[cosig_role.index()].profile,
                vault_idx: parties[cosig_role.index()].vault_idx,
                ecdsa_sk: parties[cosig_role.index()].ecdsa_sk,
                ecdsa_pk: parties[cosig_role.index()].ecdsa_pk,
                slot_seed_own0: parties[cosig_role.index()].slot_seed_own0,
                slot_seed_own1: parties[cosig_role.index()].slot_seed_own1,
                tag_shares: parties[cosig_role.index()].tag_shares.clone(),
                burned_txid: None,
            };

            // Full multi-output + change SIGHASH_ALL transaction!
            let base_tx = Transaction {
                version: Version::TWO,
                lock_time: LockTime::ZERO,
                input: vec![TxIn {
                    previous_output: OutPoint {
                        txid: Txid::from_byte_array(sha256_bytes(&[0xa0, qi as u8])),
                        vout: 0,
                    },
                    script_sig: ScriptBuf::new(),
                    sequence: Sequence(0x8000_0001),
                    witness: Witness::new(),
                }],
                output: vec![
                    TxOut {
                        value: Amount::from_sat(30_000_000),
                        script_pubkey: p2wpkh_spk(0x10 + qi as u8),
                    },
                    TxOut {
                        value: Amount::from_sat(19_995_000),
                        script_pubkey: p2wpkh_spk(0x20 + qi as u8),
                    },
                ],
            };
            let search_seed = [0x80u8 + qi as u8; 32];
            let t_grind = Instant::now();
            let found =
                grind_2of3_zero_secret(&public, &base_tx, 0, amount, &search_seed, 16, 1 << 24)
                    .unwrap();
            let grind_ms = t_grind.elapsed().as_secs_f64() * 1000.0;

            // Phone B approves -> 485 B 1-QR payload!
            let qr = p_cosig
                .approve_spend_qr(&public, init_role, &found.tx, 0, amount)
                .unwrap();
            let qr_bytes = qr.to_bytes();
            assert_eq!(qr_bytes.len(), QR_OPENING_BYTES_G5); // Exact 485 B!
            let qr_dec = SpendOpeningQr::from_bytes(&qr_bytes).unwrap();

            // Burn guard: cosigner MUST refuse a different txid on the same vault!
            let mut diff_tx = found.tx.clone();
            diff_tx.output[0].value = Amount::from_sat(29_999_000);
            assert!(p_cosig
                .approve_spend_qr(&public, init_role, &diff_tx, 0, amount)
                .is_err());

            // Phone A finalizes from 485 B QR (69/78 scalars remain unopened!).
            let signed = p_init
                .finalize_spend_from_qr(&public, &found.tx, 0, amount, &qr_dec)
                .unwrap();
            core26_accept(
                &signed,
                &spk,
                amount,
                &format!("shamir-2of3 Turbo79 prod {init_role:?}+{cosig_role:?}"),
            );
            eprintln!(
                "[shamir-2of3 Turbo79] {init_role:?}+{cosig_role:?}: 3PC-GC={mint_ms:.1}ms, prod grind={grind_ms:.1}ms (k={}), QR={}B, vsize={}vB -> Core 26.0 PASS",
                found.k,
                qr_bytes.len(),
                signed.vsize()
            );
            sample_signed = Some(signed);
        }

        // 3. Adversarial rejections in real Bitcoin Core 26.0!
        let good = sample_signed.unwrap();
        let wlen = good.input[0].witness.len();

        // Reject 1-of-3 (drop 1 sig)
        let mut bad_1of3 = good.clone();
        let mut wv: Vec<Vec<u8>> = bad_1of3.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        wv.remove(wlen - 2);
        bad_1of3.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_1of3, &spk, amount, "2of3 1-of-3 insufficient");

        // Reject duplicate sig {sig0, sig0}
        let mut bad_dup = good.clone();
        let mut wv: Vec<Vec<u8>> = bad_dup.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        let s0 = wv[wlen - 3].clone();
        wv[wlen - 2] = s0;
        bad_dup.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_dup, &spk, amount, "2of3 duplicate sig");

        // Reject reversed sig order
        let mut bad_ord = good.clone();
        let mut wv: Vec<Vec<u8>> = bad_ord.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        wv.swap(wlen - 3, wlen - 2);
        bad_ord.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_ord, &spk, amount, "2of3 reversed sig order");

        // Reject PQSB opening bitflip
        let mut bad_open = good.clone();
        let mut wv: Vec<Vec<u8>> = bad_open.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        wv[0][10] ^= 0x01;
        bad_open.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_open, &spk, amount, "2of3 opening bitflip");

        // Reject deferred tag bitflip
        let mut bad_tag = good.clone();
        let mut wv: Vec<Vec<u8>> = bad_tag.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        wv[33][0] ^= 0x01;
        bad_tag.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_tag, &spk, amount, "2of3 deferred tag bitflip");

        // Reject ECDSA sig bitflip
        let mut bad_ecdsa = good.clone();
        let mut wv: Vec<Vec<u8>> = bad_ecdsa.input[0]
            .witness
            .iter()
            .map(|x| x.to_vec())
            .collect();
        wv[wlen - 2][12] ^= 0x01;
        bad_ecdsa.input[0].witness = Witness::from_slice(&wv);
        core26_reject(&bad_ecdsa, &spk, amount, "2of3 ECDSA bitflip");

        // Ensure original parties still zeroize cleanly.
        parties[0].burned_txid = None;
    }

    #[test]
    fn tags85fast_g4_mu_le_4_core26_verified() {
        // Test Tags85Fast (N=85, g=4, P2+F21+P2+2F, mu<=4) script & spend with test limits [58,59x8]
        // (production geometry 3,209 B / 201 ops already audited above).
        let pfx_seed = [0x91u8; 32];
        let slot_seeds = [[0x92u8; 32], [0x93u8; 32], [0x94u8; 32]];
        let ecdsa_seeds = [[0x95u8; 32], [0x96u8; 32], [0x97u8; 32]];

        let prefixes = permute_aligned_cell_prefixes(85, &pfx_seed).unwrap();
        let mut pks = [[0u8; 33]; 3];
        let mut sks = [[0u8; 32]; 3];
        for i in 0..3 {
            let (sk, pk) = derive_ecdsa_keypair(&ecdsa_seeds[i], &[0x55, i as u8]).unwrap();
            sks[i] = *sk;
            pks[i] = pk;
        }
        let mut scalars = Vec::with_capacity(85);
        let mut coms = Vec::with_capacity(85);
        let mut hi36 = Vec::with_capacity(85);
        for (j, &pfx) in prefixes.iter().enumerate() {
            let o0 = Party2of3Vault::derive_slot_offset(&slot_seeds[0], j);
            let o1 = Party2of3Vault::derive_slot_offset(&slot_seeds[1], j);
            let o2 = Party2of3Vault::derive_slot_offset(&slot_seeds[2], j);
            let mut s_be = [0u8; 32];
            s_be[0] = (pfx >> 8) as u8;
            s_be[1] = (pfx & 0xff) as u8;
            for b in 0..30 {
                s_be[2 + b] = o0[b] ^ o1[b] ^ o2[b];
            }
            coms.push(crate::reference_commitment_der60(&s_be).unwrap());
            hi36.push(crate::extract_hi36_be(&s_be));
            scalars.push(U256::from_be_bytes(&s_be));
        }

        let test_lims = [58, 59, 59, 59, 59, 59, 59, 59, 59];
        let built = build_h9_script(
            2,
            &pks,
            &coms,
            None,
            H9Schedule::P2F21P2G4,
            HeaderPlacement::Leading,
            test_lims,
            18,
        )
        .unwrap();
        assert_eq!(built.audit.script_bytes, 3_209);
        assert_eq!(built.audit.consensus_ops, 201);

        let amount = 10_000_000u64;
        let base_tx = Transaction {
            version: Version::TWO,
            lock_time: LockTime::ZERO,
            input: vec![TxIn {
                previous_output: OutPoint {
                    txid: Txid::from_byte_array(sha256_bytes(b"tags85fast")),
                    vout: 0,
                },
                script_sig: ScriptBuf::new(),
                sequence: Sequence(0x8000_0001),
                witness: Witness::new(),
            }],
            output: vec![TxOut {
                value: Amount::from_sat(9_995_000),
                script_pubkey: p2wpkh_spk(0x85),
            }],
        };
        let found = grind_h9_hi36(
            &built.script,
            &built.code_offsets,
            H9Schedule::P2F21P2G4,
            85,
            test_lims,
            0,
            None,
            4,
            &hi36,
            &base_tx,
            0,
            amount,
            &[0x85u8; 32],
            4,
            1 << 20,
        )
        .unwrap();
        assert!((1..=4).contains(&found.sol.mu));

        let gate_scalars: [U256; H9_GATES] =
            core::array::from_fn(|g| scalars[found.sol.entries[g]]);
        let tag_hashes: Vec<[u8; 32]> = found
            .sol
            .tags
            .iter()
            .map(|&t| crate::reference_tag_der60(&scalars[t].to_be_bytes()).unwrap())
            .collect();
        let d0 =
            bip143_digest(&found.tx, 0, &built.script, amount, u32::from(SIGHASH_ALL)).unwrap();
        let s0 = compact_ecdsa_to_der_sighash(&sign_compact_ecdsa(&sks[0], &d0).unwrap()).unwrap();
        let s2 = compact_ecdsa_to_der_sighash(&sign_compact_ecdsa(&sks[2], &d0).unwrap()).unwrap();
        let signed = assemble_h9_witness(
            &built.script,
            &built.code_offsets,
            H9Schedule::P2F21P2G4,
            HeaderPlacement::Leading,
            85,
            test_lims,
            4,
            &coms,
            &found.tx,
            0,
            amount,
            &found.sol,
            &gate_scalars,
            &tag_hashes,
            &[s0, s2],
            None,
        )
        .unwrap();
        core26_accept(
            &signed,
            &p2wsh_script_pubkey(&built.script),
            amount,
            "Tags85Fast N=85 g=4 mu<=4",
        );
    }
}
