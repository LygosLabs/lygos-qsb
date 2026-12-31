//! The lock kinds and their layouts: the seam a later kind slots into.
//!
//! A kind is a family (legacy bare script, or SegWit v0 P2WSH) and a level, with a fixed layout. Its id
//! (`legacy-124`, `pins-80`) and its derivation label are frozen once a vault of it is funded
//! (docs/business-logic/quantum-vault-derivation.md). A new SegWit kind is a new variant here, a new [`Layout`] and
//! [`PinRule`], and, if its script differs, a new module beside `pins.rs` (`mpins.rs`, `tags.rs`). The layouts are
//! Espresso's `LEVELS` tables (`qsb2/legacy_four.py`, `qsb2/p2wsh_pins.py` at upstream 944bc93, `qsb2/p2wsh_tags.py`
//! at 7f04250).

use serde::{Deserialize, Serialize};

use crate::legacy::LegacyLock;
use crate::pins::PinsLock;
use crate::tags_87::Tags87Lock;
use crate::tags_h256::TagsH256Lock;
use crate::tags_v2::TagsV2Lock;
use crate::{Network, QsbError};

/// The script family a kind's lock belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Family {
    /// Legacy PQSB: a bare legacy output, nonstandard, sent to a miner directly.
    Legacy,
    /// SegWit PQSB with pins: a P2WSH output, standard. Both pin rules ([`PinRule`]) are this family: the same
    /// spend shape, job and gate, only the pins differ.
    Pins,
}

/// A lock kind. Ids are frozen.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[non_exhaustive]
pub enum LockKind {
    /// `legacy-124`: legacy PQSB, four components, list K = 206, 2^124 classical forgery work.
    #[serde(rename = "legacy-124")]
    Legacy124,
    /// `pins-80`: SegWit P2WSH PQSB with pins at level 80.
    #[serde(rename = "pins-80")]
    Pins80,
    /// `mpins-80-dev`: SegWit P2WSH PQSB with multi-position pins at level 80, rebuilt by Lygos from Bünz's
    /// Delving Bitcoin post (#3228, 2026-12-05) before Espresso published its code. Unaudited and retired: no new
    /// vault is made of it. See `crate::mpins` and docs/business-logic/quantum-vaults.md.
    #[serde(rename = "mpins-80-dev")]
    Mpins80Dev,
    /// `tags-80`: SegWit P2WSH PQSB with tags over groups at level 80, Espresso's `qsb2/p2wsh_tags.py` (PR #36,
    /// 7f04250), layout `AllBlCllllf 422` over 113 commitments. See `crate::tags`.
    #[serde(rename = "tags-80")]
    Tags80,
    /// `tags-80-v2`: Standard Lock v2 (`opt-v2-57-58-d5d6`), dual-bank `N=114, K=41`, star-topology `(D_i, D_8)` +
    /// `OP_SIZE OP_PICK` + `OP_12 OP_CHECKMULTISIGVERIFY`, deferred `g=4` `[2, 2+1, 2, f]`, `3,592 B / 201 ops`,
    /// `2^-79.725` unconditional all-16-key (`2^-79.999` matched-key) forgery bound. See `crate::tags_v2`.
    #[serde(rename = "tags-80-v2")]
    Tags80V2,
    /// `tags-87`: Standard+ Lock (`opt-87-1b-n84-d6d0`), single-bank `N=84`, star-topology `(D_i, D_9)` +
    /// `OP_SIZE OP_PICK` + `OP_15 OP_CHECKMULTISIGVERIFY`, deferred `g=5` `[P2, F3sf, F21, F1]`, `2,103 B / 201 ops`,
    /// `2^-82.183` unconditional all-18-key peeling (`2^-86.994` matched-key) forgery bound. See `crate::tags_87`.
    #[serde(rename = "tags-87")]
    Tags87,
    /// `tags-79-h256-turbo`: Zero-RIPEMD Turbo Lock (`N=84`, `H=9`, `g=5`, `D = [58, 59×5, 58, 59×2]`),
    /// `OP_HASH256` 32-byte openings + `OP_SHA256` 32-byte deferred tags, `3,111 B / 201 ops`, `~10.88M` expected
    /// tries, `EpochWidth::Bits20`, `2^-78.854` unconditional all-18-key (`2^-78.994` matched-key) in-flight /
    /// `~124.8 b` Grover preimage resistance. See `crate::tags_h256`.
    #[serde(rename = "tags-79-h256-turbo")]
    Tags79H256Turbo,
    /// `tags-87-h256`: Zero-RIPEMD Standard+ Lock (`N=84`, `H=9`, `g=5`, `D = [58, 59×5, 58, 59, 58]`),
    /// `OP_HASH256` 32-byte openings + `OP_SHA256` 32-byte deferred tags, `3,111 B / 201 ops`,
    /// `EpochWidth::Bits28`, `2^-86.843` unconditional all-18-key (`2^-86.850` matched-key) in-flight /
    /// `~124.8 b` Grover preimage resistance. See `crate::tags_h256`.
    #[serde(rename = "tags-87-h256")]
    Tags87H256,
}

impl LockKind {
    /// Every kind.
    pub const ALL: [Self; 8] = [
        Self::Legacy124,
        Self::Pins80,
        Self::Mpins80Dev,
        Self::Tags80,
        Self::Tags80V2,
        Self::Tags87,
        Self::Tags79H256Turbo,
        Self::Tags87H256,
    ];

    /// The id: `<family>-<level>`.
    pub fn id(self) -> &'static str {
        match self {
            Self::Legacy124 => "legacy-124",
            Self::Pins80 => "pins-80",
            Self::Mpins80Dev => "mpins-80-dev",
            Self::Tags80 => "tags-80",
            Self::Tags80V2 => "tags-80-v2",
            Self::Tags87 => "tags-87",
            Self::Tags79H256Turbo => "tags-79-h256-turbo",
            Self::Tags87H256 => "tags-87-h256",
        }
    }

    /// The id back to the kind, exactly.
    pub fn from_id(id: &str) -> Result<Self, QsbError> {
        Self::ALL
            .into_iter()
            .find(|k| k.id() == id)
            .ok_or_else(|| QsbError::Unknown {
                what: "lock kind",
                value: id.to_owned(),
            })
    }

    /// The family.
    pub fn family(self) -> Family {
        match self {
            Self::Legacy124 => Family::Legacy,
            Self::Pins80
            | Self::Mpins80Dev
            | Self::Tags80
            | Self::Tags80V2
            | Self::Tags87
            | Self::Tags79H256Turbo
            | Self::Tags87H256 => Family::Pins,
        }
    }

    /// Whether this kind can make a receive vault (derivation spec v1, section 2.1): Standard (`tags-80`) only.
    /// Legacy (`legacy-124`) has no Bitcoin address, retired SegWit kinds (`pins-80`, `mpins-80-dev`) make no new
    /// vaults, and `tags-80-v2` / `tags-87` / `tags-79-h256-turbo` / `tags-87-h256` are explicitly refused under
    /// receive-v1 until a dedicated receive spec defines their receive branch.
    pub fn supports_receive(self) -> bool {
        match self {
            Self::Tags80 => true,
            Self::Legacy124
            | Self::Pins80
            | Self::Mpins80Dev
            | Self::Tags80V2
            | Self::Tags87
            | Self::Tags79H256Turbo
            | Self::Tags87H256 => false,
        }
    }

    /// The layout.
    pub fn layout(self) -> Layout {
        match self {
            Self::Legacy124 => Layout::Legacy(LegacyLayout {
                kind_label: "legacy",
                level: "124",
                d: [56, 56, 56, 56],
                t: [4, 4, 4],
                k: 206,
                n: [30, 37, 40, 43],
            }),
            Self::Pins80 => Layout::Pins(PinsLayout {
                kind_label: "pins",
                level: "80",
                d: vec![56, 59, 59, 59, 59, 59, 59, 59, 59],
                n: 79,
                pins: 4,
                rule: PinRule::First,
            }),
            // T at 56 bytes (31 bits) at the first position and 59 (7 bits) at the other seven: 80 bits with one
            // arrangement left, as pins-80 spends its 87 against 120. Our choice: the post fixes the level, not the
            // lengths (notes/mpins-spec.md).
            Self::Mpins80Dev => Layout::Pins(PinsLayout {
                kind_label: "mpins-dev",
                level: "80",
                d: vec![56, 59, 59, 59, 59, 59, 59, 59],
                n: crate::mpins::N,
                pins: crate::mpins::PINS,
                rule: PinRule::Multi,
            }),
            // Espresso's level 80 (`p2wsh_tags.LEVELS[80]`): T at 56 bytes, then seven at 59; three groups, cap 1.
            Self::Tags80 => Layout::Pins(PinsLayout {
                kind_label: "tags",
                level: "80",
                d: vec![56, 59, 59, 59, 59, 59, 59, 59],
                n: crate::tags::N,
                pins: crate::tags::GROUPS,
                rule: PinRule::Tags,
            }),
            // Standard Lock v2 (`opt-v2-57-58-d5d6`): dual-bank N=114, K=41, deferred g=4, star-topology.
            Self::Tags80V2 => Layout::TagsV2(TagsV2Layout::opt_v2()),
            // Standard+ Lock (`opt-87-1b-n84-d6d0`): single-bank N=84, deferred g=5, star-topology.
            Self::Tags87 => Layout::Tags87(Tags87Layout::prod()),
            // Zero-RIPEMD Turbo Lock (`tags-79-h256-turbo`): single-bank N=84, OP_HASH256 + OP_SHA256.
            Self::Tags79H256Turbo => Layout::TagsH256(TagsH256Layout::turbo_79()),
            // Zero-RIPEMD Standard+ Lock (`tags-87-h256`): single-bank N=84, OP_HASH256 + OP_SHA256.
            Self::Tags87H256 => Layout::TagsH256(TagsH256Layout::prod_87()),
        }
    }
}

impl LockKind {
    /// The most virtual bytes a spend of any vault of this kind can take, paying `output_scripts` and its nonce
    /// output, every witness item at its longest ([`crate::legacy::LegacyPublic::spend_size`],
    /// [`crate::pins::PinsPublic::spend_vsize`]). The size depends on the layout alone (every commitment, key and
    /// signature has a fixed or bounded length), so it is read off public parts at the kind's layout with zeroed
    /// commitments: what the server, which holds only a vault's script hash, bounds a spend's fee rate by.
    pub fn spend_vsize_bound(self, output_scripts: &[&[u8]]) -> Result<u64, QsbError> {
        self.spend_vsize_bound_as(output_scripts, crate::spend::SpendMode::Fresh)
    }

    /// [`LockKind::spend_vsize_bound`] for a spend searched in `mode`: a `fresh-aligned` spend's nonce output carries
    /// its pad ([`crate::spend::aligned_script_len`]); a `two-level` spend is the size of a `fresh` one. Refused for a
    /// legacy kind in any mode but `fresh`.
    pub fn spend_vsize_bound_as(
        self,
        output_scripts: &[&[u8]],
        mode: crate::spend::SpendMode,
    ) -> Result<u64, QsbError> {
        if !mode.allowed_for(self.family()) {
            return Err(QsbError::Shape(format!(
                "a legacy vault's spend is never {mode}"
            )));
        }
        let nonce_script_len = match mode {
            crate::spend::SpendMode::FreshAligned => {
                crate::spend::aligned_script_len(output_scripts)
            }
            crate::spend::SpendMode::Fresh | crate::spend::SpendMode::TwoLevel => 34,
        };
        // Distinct stand-ins: every commitment is 20 bytes whatever its value.
        let mut next = 0u32;
        let mut stand_ins = |count: usize| -> Vec<[u8; 20]> {
            (0..count)
                .map(|_| {
                    next += 1;
                    let mut com = [0; 20];
                    com[..4].copy_from_slice(&next.to_be_bytes());
                    com
                })
                .collect()
        };
        Ok(match self.layout() {
            Layout::Legacy(layout) => {
                let scoms = layout.n.map(&mut stand_ins);
                let coms = stand_ins(layout.k);
                crate::legacy::LegacyPublic::for_kind(self, scoms, coms, [2; 33])?
                    .spend_size(output_scripts)
            }
            Layout::Pins(layout) => {
                crate::pins::PinsPublic::for_kind(self, stand_ins(layout.n), [2; 33])?
                    .spend_vsize_with(output_scripts, nonce_script_len)
            }
            Layout::TagsV2(layout) => {
                let shared = stand_ins(layout.shared_count());
                let bank0 = stand_ins(layout.k_private);
                let bank1 = stand_ins(layout.k_private);
                crate::tags_v2::TagsV2Public::for_layout(
                    layout, shared, bank0, bank1, [2; 33], &[1; 32],
                )?
                .spend_vsize_with(output_scripts, nonce_script_len)
            }
            Layout::Tags87(layout) => {
                let coms = stand_ins(crate::tags_87::N_POOL);
                crate::tags_87::Tags87Public::for_layout(layout, coms, [2; 33], &[1; 32])?
                    .spend_vsize_with(output_scripts, nonce_script_len)
            }
            Layout::TagsH256(layout) => {
                let coms: Vec<[u8; 32]> = (1u32..=u32::try_from(crate::tags_h256::N_POOL)
                    .unwrap_or(0))
                    .map(|n| {
                        let mut com = [0u8; 32];
                        com[..4].copy_from_slice(&n.to_be_bytes());
                        com
                    })
                    .collect();
                crate::tags_h256::TagsH256Public::for_layout(layout, coms, [2; 33], &[1; 32])?
                    .spend_vsize_with(output_scripts, nonce_script_len)
            }
        })
    }
}

impl std::fmt::Display for LockKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.id())
    }
}

/// A vault's lock, whatever its kind: the production way in. Built only from (SLIP-21 key, network, kind, index),
/// so the layout is always the kind's own and a restore rebuilds the funded script. Layouts of other sizes reach a
/// lock only through the test-build constructors.
#[derive(Debug)]
pub enum VaultLock {
    /// A legacy kind.
    Legacy(Box<LegacyLock>),
    /// A pins kind.
    Pins(Box<PinsLock>),
    /// Standard Lock v2 (`tags-80-v2`).
    TagsV2(Box<TagsV2Lock>),
    /// Standard+ Lock (`tags-87`).
    Tags87(Box<Tags87Lock>),
    /// Zero-RIPEMD `OP_HASH256` Lock (`tags-79-h256-turbo`, `tags-87-h256`).
    TagsH256(Box<TagsH256Lock>),
}

impl VaultLock {
    /// Vault `index` of `kind` from the wallet's SLIP-21 key.
    pub fn derive(
        slip21: &[u8; 32],
        network: Network,
        kind: LockKind,
        index: u32,
    ) -> Result<Self, QsbError> {
        Ok(match kind {
            LockKind::Legacy124 => {
                Self::Legacy(Box::new(LegacyLock::derive(slip21, network, kind, index)?))
            }
            LockKind::Pins80 | LockKind::Mpins80Dev | LockKind::Tags80 => {
                Self::Pins(Box::new(PinsLock::derive(slip21, network, kind, index)?))
            }
            LockKind::Tags80V2 => {
                Self::TagsV2(Box::new(TagsV2Lock::derive(slip21, network, index)?))
            }
            LockKind::Tags87 => Self::Tags87(Box::new(Tags87Lock::derive(slip21, network, index)?)),
            LockKind::Tags79H256Turbo | LockKind::Tags87H256 => Self::TagsH256(Box::new(
                TagsH256Lock::derive(slip21, network, kind, index)?,
            )),
        })
    }

    /// Receive vault `index` of `kind` from the wallet's SLIP-21 key. Standard (`tags-80`) only; refuses any kind
    /// where [`LockKind::supports_receive`] is false (including `tags-80-v2`, `tags-87`, `tags-79-h256-turbo`, and
    /// `tags-87-h256`).
    pub fn derive_receive(
        slip21: &[u8; 32],
        network: Network,
        kind: LockKind,
        index: u32,
    ) -> Result<Self, QsbError> {
        match kind {
            LockKind::Tags80 => Ok(Self::Pins(Box::new(PinsLock::derive_receive(
                slip21, network, kind, index,
            )?))),
            LockKind::Legacy124
            | LockKind::Pins80
            | LockKind::Mpins80Dev
            | LockKind::Tags80V2
            | LockKind::Tags87
            | LockKind::Tags79H256Turbo
            | LockKind::Tags87H256 => Err(QsbError::Setup(format!(
                "{kind} does not support receive vaults"
            ))),
        }
    }

    /// The funding output's scriptPubKey: the bare script for legacy, `0020 <sha256(script)>` for SegWit kinds.
    pub fn script_pubkey(&self) -> Vec<u8> {
        match self {
            Self::Legacy(l) => l.public().script.clone(),
            Self::Pins(p) => p.public().script_pubkey(),
            Self::TagsV2(v2) => v2.public().script_pubkey(),
            Self::Tags87(v) => v.public().script_pubkey(),
            Self::TagsH256(v) => v.public().script_pubkey(),
        }
    }

    /// The registry's script hash: SHA-256 of the scriptPubKey, lowercase hex.
    pub fn script_hash(&self) -> String {
        match self {
            Self::Legacy(l) => l.public().script_hash(),
            Self::Pins(p) => p.public().script_hash(),
            Self::TagsV2(v2) => v2.public().script_hash(),
            Self::Tags87(v) => v.public().script_hash(),
            Self::TagsH256(v) => v.public().script_hash(),
        }
    }

    /// The scriptPubKey a funding may pay, checked before anything is built or signed: for a SegWit vault the proven
    /// script rebuilt from the lock's own commitments and key, compared byte for byte with the witness script and its
    /// P2WSH output ([`PinsLock::proven_script_pubkey`], [`TagsV2Lock::proven_script_pubkey`],
    /// [`Tags87Lock::proven_script_pubkey`], [`TagsH256Lock::proven_script_pubkey`]); a kind with no proven script
    /// (`mpins-80-dev`) is refused. Legacy pays its own bare script.
    pub fn funding_script_pubkey(&self) -> Result<Vec<u8>, QsbError> {
        match self {
            Self::Legacy(l) => Ok(l.public().script.clone()),
            Self::Pins(p) => p.proven_script_pubkey().map(|spk| spk.to_vec()),
            Self::TagsV2(v2) => v2.proven_script_pubkey().map(|spk| spk.to_vec()),
            Self::Tags87(v) => v.proven_script_pubkey().map(|spk| spk.to_vec()),
            Self::TagsH256(v) => v.proven_script_pubkey().map(|spk| spk.to_vec()),
        }
    }
}

/// Legacy PQSB's sizes (`legacy_four.LEVELS`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegacyLayout {
    /// The family's word in the derivation label.
    pub kind_label: &'static str,
    /// The level's word in the derivation label.
    pub level: &'static str,
    /// T's exact length in components 0 to 3.
    pub d: [u8; 4],
    /// The list entries components 1 to 3 open.
    pub t: [usize; 3],
    /// The list's length K.
    pub k: usize,
    /// The scalar vectors' lengths N_0 to N_3.
    pub n: [usize; 4],
}

/// Where a pins layout's pins sit and what they take.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PinRule {
    /// Espresso's pins (`p2wsh_pins.py`, 944bc93): each of the first `pins` positions pins the entry `i` places
    /// below its own.
    First,
    /// Multi-position pins (`crate::mpins`): three pins after positions 2, 4 and 7, each at a depth worked out from
    /// several positions' numbers. Exactly [`crate::mpins::H`] positions over [`crate::mpins::N`] commitments.
    Multi,
    /// Tags over groups (`crate::tags`, Espresso's `p2wsh_tags.py`): three tags, one for each group of positions,
    /// checked before the group's lookups and carried at the bottom of the witness. Exactly [`crate::tags::H`]
    /// positions over [`crate::tags::N`] commitments; `pins` counts the groups.
    Tags,
}

/// SegWit PQSB with pins (`p2wsh_pins.LEVELS`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PinsLayout {
    /// The family's word in the derivation label.
    pub kind_label: &'static str,
    /// The level's word in the derivation label.
    pub level: &'static str,
    /// T's exact length at each position.
    pub d: Vec<u8>,
    /// Commitments in the pool.
    pub n: usize,
    /// How many pins: the first positions under [`PinRule::First`], three under [`PinRule::Multi`], the three groups'
    /// tags under [`PinRule::Tags`].
    pub pins: usize,
    /// The pin rule.
    pub rule: PinRule,
}

impl PinsLayout {
    /// The most arrangements a published spend may leave a forger: `(h - k)!`, over the positions past the pins,
    /// under [`PinRule::First`]; exactly one (`mu = 1`) under [`PinRule::Multi`]; the level's cap
    /// ([`crate::tags::CAP`], 1) under [`PinRule::Tags`].
    pub fn cutoff(&self) -> u64 {
        match self.rule {
            PinRule::First => (1..=self.d.len().saturating_sub(self.pins) as u64).product(),
            PinRule::Multi => 1,
            PinRule::Tags => crate::tags::CAP,
        }
    }

    /// The pin whose tag position `i`'s witness group carries: under [`PinRule::First`] position i's own, under
    /// [`PinRule::Multi`] the pin that fires after position i; never under [`PinRule::Tags`], whose tags sit at the
    /// bottom of the witness ([`PinsLayout::tags_below`]).
    pub fn pin_of(&self, i: usize) -> Option<usize> {
        match self.rule {
            PinRule::First => (i < self.pins).then_some(i),
            PinRule::Multi => crate::mpins::pin_after(i),
            PinRule::Tags => None,
        }
    }

    /// The tags the witness carries between the ordinary signature and the positions' groups: the groups' under
    /// [`PinRule::Tags`], none otherwise.
    pub fn tags_below(&self) -> usize {
        match self.rule {
            PinRule::Tags => self.pins,
            PinRule::First | PinRule::Multi => 0,
        }
    }
}

/// Standard Lock v2 (`tags-80-v2`, `opt-v2-57-58-d5d6`) layout parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TagsV2Layout {
    /// The family's word in the derivation label (`"tags-v2"`).
    pub kind_label: &'static str,
    /// The level's word in the derivation label (`"80"`, or `"test"` in test builds).
    pub level: &'static str,
    /// Exact DER lengths `d_0 .. d_7` for Gates `0..7`.
    pub d: [u8; crate::tags_v2::H_GATES],
    /// Private commitments per bank (`K = 41`).
    pub k_private: usize,
    /// Trailing truthy push size in bytes (`17` = `PUSH(16)`).
    pub pad_bytes: usize,
    /// Sighash byte committed in PQSB openings (`0x01` or `0x81`).
    pub sighash_type: u8,
}

impl TagsV2Layout {
    /// Production `opt-v2-57-58-d5d6` (`3,592 B`, `201 ops`, `80.0`-bit, `SIGHASH_ALL`).
    pub const fn opt_v2() -> Self {
        Self {
            kind_label: "tags-v2",
            level: "80",
            d: crate::tags_v2::LIMITS,
            k_private: crate::tags_v2::K_PRIVATE,
            pad_bytes: crate::tags_v2::PAD_BYTES,
            sighash_type: crate::tx::SIGHASH_ALL,
        }
    }

    /// `opt-v2-57-58-d5d6` with `SIGHASH_ALL | ANYONECANPAY` (`0x81`) for `O(k)` multi-input consolidation.
    pub const fn opt_v2_anyonecanpay() -> Self {
        Self {
            sighash_type: crate::tags_v2::SIGHASH_ALL_ANYONECANPAY,
            ..Self::opt_v2()
        }
    }

    /// Number of shared commitments (`N - K = 73`).
    pub const fn shared_count(&self) -> usize {
        crate::tags_v2::N_POOL.saturating_sub(self.k_private)
    }

    /// Tightest gate index evaluated in the hot loop alongside Hub `D_8`.
    pub fn tight_gate(&self) -> usize {
        if self.d[crate::tags_v2::TIGHT_GATE] <= *self.d.iter().min().unwrap_or(&59) {
            crate::tags_v2::TIGHT_GATE
        } else {
            self.d
                .iter()
                .enumerate()
                .min_by_key(|&(_, &v)| v)
                .map_or(crate::tags_v2::TIGHT_GATE, |(i, _)| i)
        }
    }

    /// Secondary tight gate (e.g. `d = 58` at `D_6`), checked before computing the remaining 6 digests.
    pub fn second_gate(&self) -> Option<usize> {
        let tg = self.tight_gate();
        if tg != crate::tags_v2::SECOND_GATE && self.d[crate::tags_v2::SECOND_GATE] < 59 {
            Some(crate::tags_v2::SECOND_GATE)
        } else {
            None
        }
    }
}

/// Standard+ Lock (`tags-87`, `opt-87-1b-n84-d6d0`) layout parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tags87Layout {
    /// The family's word in the derivation label (`"tags-87"`).
    pub kind_label: &'static str,
    /// The level's word in the derivation label (`"87"`, or `"test"` in test builds).
    pub level: &'static str,
    /// Exact DER lengths `d_0 .. d_8` for Gates `0..8`.
    pub d: [u8; crate::tags_87::H_GATES],
    /// Trailing truthy push size in bytes (`18` = `PUSH(17)`).
    pub pad_bytes: usize,
    /// Sighash byte committed in PQSB openings (`0x01` or `0x81`).
    pub sighash_type: u8,
}

impl Tags87Layout {
    /// Production `tags-87` (`2,103 B`, `201 ops`, `2^-82.183` all-18-key / `2^-86.994` matched, `mu = 1`, `SIGHASH_ALL`).
    pub const fn prod() -> Self {
        Self {
            kind_label: "tags-87",
            level: "87",
            d: crate::tags_87::LIMITS,
            pad_bytes: crate::tags_87::PAD_BYTES,
            sighash_type: crate::tx::SIGHASH_ALL,
        }
    }

    /// Production `tags-87` with `SIGHASH_ALL | ANYONECANPAY` (`0x81`) for `O(k)` multi-input consolidation.
    pub const fn prod_anyonecanpay() -> Self {
        Self {
            sighash_type: crate::tags_v2::SIGHASH_ALL_ANYONECANPAY,
            ..Self::prod()
        }
    }

    /// Tightest gate index evaluated in the hot loop alongside Hub `D_9` (`D_6` at `244 B`, `mod 64 = 52`).
    pub fn tight_gate(&self) -> usize {
        if self.d[crate::tags_87::TIGHT_GATE] <= *self.d.iter().min().unwrap_or(&59) {
            crate::tags_87::TIGHT_GATE
        } else {
            self.d
                .iter()
                .enumerate()
                .min_by_key(|&(_, &v)| v)
                .map_or(crate::tags_87::TIGHT_GATE, |(i, _)| i)
        }
    }

    /// Secondary tight gate (`D_0` at `d = 58`), checked before computing the remaining 7 digests.
    pub fn second_gate(&self) -> Option<usize> {
        let tg = self.tight_gate();
        if tg != crate::tags_87::SECOND_GATE && self.d[crate::tags_87::SECOND_GATE] < 59 {
            Some(crate::tags_87::SECOND_GATE)
        } else {
            None
        }
    }
}

/// Zero-RIPEMD `OP_HASH256` Lock (`tags-79-h256-turbo` and `tags-87-h256`) layout parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TagsH256Layout {
    /// The family's word in the derivation label (`"tags-79-h256-turbo"` or `"tags-87-h256"`).
    pub kind_label: &'static str,
    /// The level's word in the derivation label (`"79"`, `"87"`, or `"test"` in test builds).
    pub level: &'static str,
    /// Exact DER lengths `d_0 .. d_8` for Gates `0..8`.
    pub d: [u8; crate::tags_h256::H_GATES],
    /// Trailing truthy push size in bytes (`18` = `PUSH(17)`).
    pub pad_bytes: usize,
    /// Sighash byte committed in PQSB openings (`0x01` or `0x81`).
    pub sighash_type: u8,
}

impl TagsH256Layout {
    /// Production `tags-79-h256-turbo` (`3,111 B`, `201 ops`, `D = [58, 59×5, 58, 59×2]`,
    /// `~10.88M` expected tries, `2^-78.854` all-18-key / `2^-78.994` matched, `~124.8 b` Grover,
    /// `EpochWidth::Bits20`, `SIGHASH_ALL`).
    pub const fn turbo_79() -> Self {
        Self {
            kind_label: "tags-79-h256-turbo",
            level: "79",
            d: crate::tags_h256::LIMITS_79_TURBO,
            pad_bytes: crate::tags_h256::PAD_BYTES,
            sighash_type: crate::tx::SIGHASH_ALL,
        }
    }

    /// Production `tags-79-h256-turbo` with `SIGHASH_ALL | ANYONECANPAY` (`0x81`).
    pub const fn turbo_79_anyonecanpay() -> Self {
        Self {
            sighash_type: crate::tags_v2::SIGHASH_ALL_ANYONECANPAY,
            ..Self::turbo_79()
        }
    }

    /// Production `tags-87-h256` (`3,111 B`, `201 ops`, `D = [58, 59×5, 58, 59, 58]`,
    /// `2^-86.843` all-18-key / `2^-86.850` matched, `~124.8 b` Grover, `EpochWidth::Bits28`, `SIGHASH_ALL`).
    pub const fn prod_87() -> Self {
        Self {
            kind_label: "tags-87-h256",
            level: "87",
            d: crate::tags_h256::LIMITS_87,
            pad_bytes: crate::tags_h256::PAD_BYTES,
            sighash_type: crate::tx::SIGHASH_ALL,
        }
    }

    /// Production `tags-87-h256` with `SIGHASH_ALL | ANYONECANPAY` (`0x81`).
    pub const fn prod_87_anyonecanpay() -> Self {
        Self {
            sighash_type: crate::tags_v2::SIGHASH_ALL_ANYONECANPAY,
            ..Self::prod_87()
        }
    }

    /// Fast CI test layout (`d = [58, 59×8]`, `3,111 B / 201 ops`, zero `[64..=73]` dead-zone hits).
    #[cfg(any(test, feature = "test-lengths"))]
    pub const fn test_layout() -> Self {
        Self {
            level: "test",
            d: [58, 59, 59, 59, 59, 59, 59, 59, 59],
            ..Self::prod_87()
        }
    }

    /// Tightest gate index evaluated in the hot loop alongside Hub `D_9`. Prefers `D_6` (`244 B`,
    /// `mod 64 = 52`) on ties so both `tags-79-h256-turbo` and `tags-87-h256` hit the Dual-52 floor.
    pub fn tight_gate(&self) -> usize {
        if self.d[crate::tags_h256::TIGHT_GATE] <= *self.d.iter().min().unwrap_or(&59) {
            crate::tags_h256::TIGHT_GATE
        } else {
            self.d
                .iter()
                .enumerate()
                .min_by_key(|&(i, &v)| (v, std::cmp::Reverse(i)))
                .map_or(crate::tags_h256::TIGHT_GATE, |(i, _)| i)
        }
    }

    /// Secondary tight gate (`i != tight_gate()` with `d[i] < 59`), preferring the tightest gate
    /// and breaking ties by highest gate index `i` (shortest `scriptCode` after `OP_CODESEPARATOR`):
    /// `Some(0)` for `tags-79-h256-turbo` and `Some(8)` (`D_8 = 206 B`, `nb = 1`, 2 SHA-256
    /// compressions) for `tags-87-h256`.
    pub fn second_gate(&self) -> Option<usize> {
        let tg = self.tight_gate();
        self.d
            .iter()
            .enumerate()
            .filter(|&(i, &v)| i != tg && v < 59)
            .min_by_key(|&(i, &v)| (v, std::cmp::Reverse(i)))
            .map(|(i, _)| i)
    }

    /// Default two-level epoch width for this layout (`Bits20` for `tags-79-h256-turbo`, `Bits28` otherwise).
    pub fn epoch_width(&self) -> crate::spend::EpochWidth {
        if self.kind_label == "tags-79-h256-turbo" || self.d == crate::tags_h256::LIMITS_79_TURBO {
            crate::spend::EpochWidth::Bits20
        } else {
            crate::spend::EpochWidth::Bits28
        }
    }
}

/// A kind's layout.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Layout {
    /// Legacy PQSB.
    Legacy(LegacyLayout),
    /// SegWit PQSB with pins.
    Pins(PinsLayout),
    /// Standard Lock v2 (`tags-80-v2`).
    TagsV2(TagsV2Layout),
    /// Standard+ Lock (`tags-87`).
    Tags87(Tags87Layout),
    /// Zero-RIPEMD `OP_HASH256` Lock (`tags-79-h256-turbo`, `tags-87-h256`).
    TagsH256(TagsH256Layout),
}

impl Layout {
    /// The derivation label's `<kind>/<level>` words.
    pub fn label_words(&self) -> (&'static str, &'static str) {
        match self {
            Self::Legacy(l) => (l.kind_label, l.level),
            Self::Pins(p) => (p.kind_label, p.level),
            Self::TagsV2(v) => (v.kind_label, v.level),
            Self::Tags87(v) => (v.kind_label, v.level),
            Self::TagsH256(v) => (v.kind_label, v.level),
        }
    }
}

/// Layouts at test lengths: every T at 59 bytes, so a spend takes tens of tries. Their derivation label's level is
/// `test`, so no real vault's secrets can come out of them. Only with the `test-lengths` feature, which no
/// production build enables.
#[cfg(any(test, feature = "test-lengths"))]
pub mod test_lengths {
    use super::{LegacyLayout, PinRule, PinsLayout, Tags87Layout, TagsH256Layout, TagsV2Layout};

    /// Legacy 124's sizes, every T at 59 bytes.
    pub fn legacy() -> LegacyLayout {
        LegacyLayout {
            kind_label: "legacy",
            level: "test",
            d: [59, 59, 59, 59],
            t: [4, 4, 4],
            k: 206,
            n: [30, 37, 40, 43],
        }
    }

    /// Legacy with T at the given lengths (the solver tests of Espresso run 58 and 59).
    pub fn legacy_with(d: [u8; 4]) -> LegacyLayout {
        LegacyLayout { d, ..legacy() }
    }

    /// Pins 80's sizes, every T at 59 bytes.
    pub fn pins() -> PinsLayout {
        PinsLayout {
            kind_label: "pins",
            level: "test",
            d: vec![59; 9],
            n: 79,
            pins: 4,
            rule: PinRule::First,
        }
    }

    /// Pins with T at the given lengths.
    pub fn pins_with(d: Vec<u8>) -> PinsLayout {
        PinsLayout { d, ..pins() }
    }

    /// Multi-pins 80's sizes, every T at 59 bytes.
    pub fn mpins() -> PinsLayout {
        PinsLayout {
            kind_label: "mpins-dev",
            level: "test",
            d: vec![59; crate::mpins::H],
            n: crate::mpins::N,
            pins: crate::mpins::PINS,
            rule: PinRule::Multi,
        }
    }

    /// Multi-pins with T at the given lengths.
    pub fn mpins_with(d: Vec<u8>) -> PinsLayout {
        PinsLayout { d, ..mpins() }
    }

    /// Tags 80's sizes, every T at 59 bytes.
    pub fn tags() -> PinsLayout {
        PinsLayout {
            kind_label: "tags",
            level: "test",
            d: vec![59; crate::tags::H],
            n: crate::tags::N,
            pins: crate::tags::GROUPS,
            rule: PinRule::Tags,
        }
    }

    /// Tags with T at the given lengths.
    pub fn tags_with(d: Vec<u8>) -> PinsLayout {
        PinsLayout { d, ..tags() }
    }

    /// Standard Lock v2 (`tags-80-v2`) at test lengths: every T at 59 bytes (`3,592 B / 201 ops`).
    pub fn tags_v2() -> TagsV2Layout {
        TagsV2Layout {
            level: "test",
            d: [59; crate::tags_v2::H_GATES],
            ..TagsV2Layout::opt_v2()
        }
    }

    /// Standard+ Lock (`tags-87`) at test lengths: `d = [58, 59, 59, 59, 59, 59, 59, 59, 59]`
    /// (`2,103 B / 201 ops`, zero `[64..=73]` dead-zone hits, `~30k` tries / `< 1 ms` on CPU).
    pub fn tags_87() -> Tags87Layout {
        Tags87Layout {
            level: "test",
            d: [58, 59, 59, 59, 59, 59, 59, 59, 59],
            ..Tags87Layout::prod()
        }
    }

    /// Zero-RIPEMD `OP_HASH256` Lock (`tags-87-h256`) at test lengths: `d = [58, 59, 59, 59, 59, 59, 59, 59, 59]`
    /// (`3,111 B / 201 ops`, zero `[64..=73]` dead-zone hits, `~30k` tries / `< 1 ms` on CPU).
    pub fn tags_h256() -> TagsH256Layout {
        TagsH256Layout::test_layout()
    }
}

#[cfg(test)]
mod tests {
    use super::{LockKind, VaultLock};
    use crate::legacy::LegacyLock;
    use crate::pins::PinsLock;
    use crate::Network;

    #[test]
    fn a_lock_of_one_family_refuses_a_kind_of_the_other() {
        let s21 = [3; 32];
        assert!(LegacyLock::derive(&s21, Network::Regtest, LockKind::Pins80, 0).is_err());
        assert!(PinsLock::derive(&s21, Network::Regtest, LockKind::Legacy124, 0).is_err());
        assert!(VaultLock::derive(&s21, Network::Regtest, LockKind::Pins80, 1 << 31).is_err());
    }

    /// The keyless bound is every derived vault's own bound, at each kind's real layout.
    #[test]
    fn the_keyless_spend_bound_is_a_derived_vaults() {
        let p2wpkh = [0x00, 0x14]
            .iter()
            .copied()
            .chain([7; 20])
            .collect::<Vec<u8>>();
        let p2tr = [0x51, 0x20]
            .iter()
            .copied()
            .chain([9; 32])
            .collect::<Vec<u8>>();
        for kind in LockKind::ALL {
            for (index, root) in [(0, 1_u8), (5, 6)] {
                let lock = VaultLock::derive(&[root; 32], Network::Mainnet, kind, index).unwrap();
                for outputs in [vec![&p2wpkh[..]], vec![&p2tr[..], &p2wpkh[..]]] {
                    let derived = match &lock {
                        VaultLock::Legacy(l) => l.public().spend_size(&outputs),
                        VaultLock::Pins(p) => p.public().spend_vsize(&outputs),
                        VaultLock::TagsV2(v2) => v2.public().spend_vsize(&outputs),
                        VaultLock::Tags87(v) => v.public().spend_vsize(&outputs),
                        VaultLock::TagsH256(v) => v.public().spend_vsize(&outputs),
                    };
                    assert_eq!(
                        kind.spend_vsize_bound(&outputs).unwrap(),
                        derived,
                        "{kind} {index}"
                    );
                }
            }
        }
    }
}
