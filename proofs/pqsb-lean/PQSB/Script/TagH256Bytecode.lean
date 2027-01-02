/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Exact SegWit v0 bytecode emitter and certificates for Lygos's pure-SHA-256 (`0` RIPEMD-160 /
`0` SHA-1) `N = 91, g = 4, H = 9, m = 5` single-bank locks (`v0.5.0`), matching
`src/tags_h256.rs` and `src/proven.rs`:

* **`tags-79-h256-turbo`** (`W1a`: `P2ad(0,1) | F21a(2,3,4) | J4i(5,6,7) | F1(8) | POP×2`,
  `D = [58, 59×5, 58, 59×2]`, `μ_cap = 1`, SHA-256 `ee650b42...`);
* **`tags-85-h256`** (`W2-Opt9`: `F1(0) | P2ad(1,2) | F21a(3,4,5) | P2ad(6,7) | F1(8) | POP×3`,
  `D = [58, 59×5, 58, 59, 58]`, `μ_cap = 4`, SHA-256 `853a2eed...`);
* **`tags-87-h256`** (`W1a`: `P2ad(0,1) | F21a(2,3,4) | J4i(5,6,7) | F1(8) | POP×2`,
  `D = [58, 59×5, 58, 59, 58]`, `μ_cap = 1`, SHA-256 `bfbfd78c...`).

All three locks share:
* Single-bank commitment pool: `91` `PUSH(32)`s (`C_90` down to `C_0`), zero branching;
* `119`-byte `70`-op `OP_HASH256` (`0xaa`) + `OP_SHA256` (`0xa8`) pick phase with **`m = 5`
  deferred-tag stack margin** (`Tag(3..0)` placed 5 slots deeper than the pool boundary, below
  `A(4..8)`) — zero `OP_SHA1`, zero `OP_RIPEMD160`, zero `OP_HASH160`;
* `289`-byte constant body (pick phase + 9 star-topology `(D_i, D_9)` gates with interleaved
  `OP_2DROP`s and `OP_SIZE OP_PICK` + Hub `D_9`: `OP_15 OP_CHECKMULTISIGVERIFY 3× OP_CHECKSIGVERIFY`),
  plus trailing 17-byte truthy pad (`PUSH(17)` = `18` bytes) — exact **`3,345 B ≤ 3,600 B`**
  and **`201 ≤ 201`** consensus ops;
* `52`-item payload witness (`53` wire items including `witnessScript`);
* Zero `[64..=73]` DER dead-zone hits across all 9 gates and exact Dual-52 alignment
  (`D_6 = 244 B / D_9 = 180 B`, both `mod 64 = 52`).
-/
module

public import PQSB.MultiPins91
public import PQSB.Script.StarCore
public import ScriptConformance.Hash
-- Expose the conformance hasher for kernel reduction of body SHA-256 certificates.
import all ScriptConformance.Hash
import all ScriptConformance.Hex
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Basic

@[expose] public section

namespace PQSB.Script

/-! ### Derived `OP_HASH256` (`SHA256(SHA256(b))`) -/

/-- Derived `OP_HASH256` (`SHA256(SHA256(b))`), matching Bitcoin Script `0xaa`. -/
def CryptoOps.hash256 (ops : CryptoOps) (b : ByteArray) : ByteArray :=
  ops.sha256 (ops.sha256 b)

theorem CryptoSpec.hash256_size {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] {ops : CryptoOps} {C : CurveData q E}
    {dig : SigVersion → ByteArray → Fin 256 → ZMod q}
    {decodePt : ByteArray → Option E}
    (hspec : CryptoSpec ops C dig decodePt) (b : ByteArray) :
    (ops.hash256 b).size = 32 :=
  hspec.sha256_size (ops.sha256 b)

/-! ### Constants and window profiles (`tags-79-h256-turbo`, `tags-85-h256`, `tags-87-h256`) -/

/-- Single-bank active commitment pool size (`N = 91`). -/
def tagH256Pool : ℕ := 91

/-- Number of star-topology gates (`D_0 .. D_8` paired against hub `D_9`). -/
def tagH256Gates : ℕ := 9

/-- Number of post-tags (`g = 4`). -/
def tagH256Tags : ℕ := 4

/-- Payload byte length of the trailing truthy pad (`PUSH(17)` = `18` bytes). -/
def tagH256PadLen : ℕ := 17

/-- Production `tags-79-h256-turbo` window profile `[58, 59, 59, 59, 59, 59, 58, 59, 59]`. -/
def tag79TurboD : Fin 9 → ℕ := fun i =>
  match i.val with
  | 0 | 6 => 58
  | _ => 59

/-- Production `tags-87-h256` window profile `[58, 59, 59, 59, 59, 59, 58, 59, 58]`. -/
def tag87H256D : Fin 9 → ℕ := fun i =>
  match i.val with
  | 0 | 6 | 8 => 58
  | _ => 59

/-- Production `tags-85-h256` (`W2-Opt9`) window profile `[58, 59, 59, 59, 59, 59, 58, 59, 58]`. -/
def tag85H256D : Fin 9 → ℕ := tag87H256D

/-- Test-length window profile `[58, 59, 59, 59, 59, 59, 59, 59, 59]` (shared by `W1a` and
`W2-Opt9` test fixtures). -/
def tagH256DTest : Fin 9 → ℕ := fun i =>
  match i.val with
  | 0 => 58
  | _ => 59

/-! ### Symbolic stack layout (mirroring `src/tags_h256.rs::Lab`) -/

/-- Symbolic labels of the 51-item witness stack below the commitment pool (`W[0..50]`). -/
inductive TagH256Lab where
  | sigma (i : Fin 9)
  | a (i : Fin 9)
  | b (i : Fin 9)
  | t (i : Fin 9)
  | dummy
  | m15
  | tag (k : Fin 4)
  | idx (i : Fin 9)
  deriving DecidableEq, Repr

/-- Whether a witness stack label holds a public key (`A_i` or `B_i`). -/
def TagH256Lab.isPubkey : TagH256Lab → Bool
  | .a _ | .b _ => true
  | _ => false

/-- The initial 51-item stack `below` (`W[0..50]`, bottom-first) before the pick phase:
`Tag(3..0)` sit at indices `33..36`, **5 slots deeper** than the pool boundary under `A(4..8)`
at `37..41` (`m = 5` deferred-tag stack margin). -/
def tagH256BelowInitial : List TagH256Lab := [
  .sigma 8, .b 8, .sigma 7, .b 7, .sigma 6, .b 6, .dummy,
  .sigma 5, .sigma 4, .sigma 3, .sigma 2, .sigma 1, .sigma 0,
  .t 0, .t 1, .t 2, .t 3, .t 4, .t 5, .t 6, .t 7, .t 8, .m15,
  .b 5, .b 4, .b 3, .b 2, .b 1, .b 0,
  .a 0, .a 1, .a 2, .a 3,
  .tag 3, .tag 2, .tag 1, .tag 0,
  .a 4, .a 5, .a 6, .a 7, .a 8,
  .idx 8, .idx 7, .idx 6, .idx 5, .idx 4, .idx 3, .idx 2, .idx 1, .idx 0
]

theorem tagH256BelowInitial_length : tagH256BelowInitial.length = 51 := rfl

/-- The 38-item stack `below` remaining after the pick phase consumes `Idx(0..8)` and `Tag(0..3)`
(bottom-first order, matching `src/tags_h256.rs` after step 3). -/
def tagH256BelowAfterPick : List TagH256Lab := [
  .sigma 8, .b 8, .sigma 7, .b 7, .sigma 6, .b 6, .dummy,
  .sigma 5, .sigma 4, .sigma 3, .sigma 2, .sigma 1, .sigma 0,
  .t 0, .t 1, .t 2, .t 3, .t 4, .t 5, .t 6, .t 7, .t 8, .m15,
  .b 5, .b 4, .b 3, .b 2, .b 1, .b 0,
  .a 0, .a 1, .a 2, .a 3, .a 4, .a 5, .a 6, .a 7, .a 8
]

theorem tagH256BelowAfterPick_length : tagH256BelowAfterPick.length = 38 := rfl

/-- Bottom-indexed position of `Sigma(i)` in `tagH256BelowAfterPick` (same as in `W[0..50]`). -/
def tagH256PosSigma (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 12 | 1 => 11 | 2 => 10 | 3 => 9 | 4 => 8 | 5 => 7 | 6 => 4 | 7 => 2 | _ => 0

/-- Bottom-indexed position of `T(i)` in `tagH256BelowAfterPick` (same as in `W[0..50]`). -/
def tagH256PosT (i : Fin 9) : ℕ := 13 + i.val

/-- Bottom-indexed position of `A(i)` in `tagH256BelowAfterPick` (contiguous `29..37` after
`Tag(3..0)` are rolled out during the pick phase). -/
def tagH256PosA (i : Fin 9) : ℕ := 29 + i.val

/-- Bottom-indexed position of `A(i)` in the initial wire witness `W[0..50]` (`29..32` for
`i < 4` and `37..41` for `i ≥ 4`, separated by `Tag(3..0)` at `33..36`). -/
def tagH256WirePosA (i : Fin 9) : ℕ :=
  if i.val < 4 then 29 + i.val else 33 + i.val

/-- Bottom-indexed position of `B(i)` in `tagH256BelowAfterPick` (same as in `W[0..50]`). -/
def tagH256PosB (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 28 | 1 => 27 | 2 => 26 | 3 => 25 | 4 => 24 | 5 => 23 | 6 => 5 | 7 => 3 | _ => 1

theorem tagH256BelowAfterPick_positions :
    ∀ i : Fin 9,
      tagH256BelowAfterPick[tagH256PosSigma i]? = some (.sigma i) ∧
      tagH256BelowAfterPick[tagH256PosT i]? = some (.t i) ∧
      tagH256BelowAfterPick[tagH256PosA i]? = some (.a i) ∧
      tagH256BelowAfterPick[tagH256PosB i]? = some (.b i) := by
  decide

theorem tagH256BelowInitial_positions :
    (∀ i : Fin 9,
      tagH256BelowInitial[tagH256PosSigma i]? = some (.sigma i) ∧
      tagH256BelowInitial[tagH256PosT i]? = some (.t i) ∧
      tagH256BelowInitial[tagH256WirePosA i]? = some (.a i) ∧
      tagH256BelowInitial[tagH256PosB i]? = some (.b i)) ∧
    (∀ k : Fin 4, tagH256BelowInitial[36 - k.val]? = some (.tag k)) ∧
    (∀ i : Fin 9, tagH256BelowInitial[50 - i.val]? = some (.idx i)) := by
  decide

/-! ### `OP_HASH256` + `OP_SHA256` pick phases (`119` bytes, `70` ops, `m = 5` margin) -/

/-- One opening commitment lookup: `OP_ROLL <d> OP_PICK OP_HASH256 OP_EQUALVERIFY`. -/
def tagH256OpenCheck (d : ℕ) : ByteArray :=
  ByteArray.mk #[OP_ROLL] ++ encodeSmallInt d ++
  ByteArray.mk #[OP_PICK, OP_HASH256, OP_EQUALVERIFY]

/-- One tag commitment lookup: `OP_ROLL <d> OP_ROLL OP_SHA256 OP_EQUALVERIFY`. -/
def tagH256TagCheck (d : ℕ) : ByteArray :=
  ByteArray.mk #[OP_ROLL] ++ encodeSmallInt d ++
  ByteArray.mk #[OP_ROLL, OP_SHA256, OP_EQUALVERIFY]

/-! #### `W1a` pick phase (`P2ad(0,1) | F21a(2,3,4) | J4i(5,6,7) | F1(8) | POP×2`) -/

/-- `W1a` Group 1 — `P2ad(0, 1)`: roll `Idx(0)` (`91`), `Idx(1)` (`92`), `2DUP`, open 1 (`131`),
open 0 (`128`), `SUB ABS` (deferred `ta = |w_0 - w_1|`). -/
def tagH256W1aGroup1 : ByteArray :=
  encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 92 ++ ByteArray.mk #[OP_ROLL, OP_2DUP] ++
  tagH256OpenCheck 131 ++ tagH256OpenCheck 128 ++
  ByteArray.mk #[OP_SUB, OP_ABS]

/-- `W1a` Group 2 — `F21a(2, 3, 4)`: roll `Idx(2..4)` (`90, 91, 92`), `3DUP`, open 4 (`132`),
open 3 (`129`), open 2 (`126`), immediate `tag(0)` (`98`), `SUB ABS` (deferred `tb = |w_2 - w_3|`). -/
def tagH256W1aGroup2 : ByteArray :=
  encodeSmallInt 90 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 92 ++ ByteArray.mk #[OP_ROLL, OP_3DUP] ++
  tagH256OpenCheck 132 ++ tagH256OpenCheck 129 ++ tagH256OpenCheck 126 ++
  tagH256TagCheck 98 ++
  ByteArray.mk #[OP_SUB, OP_ABS]

/-- `W1a` Group 3 — `J4i(5, 6, 7)`: roll `Idx(5..7)` (`87, 88, 89`), `3DUP`, open 7 (`131`),
open 6 (`127`), open 5 (`122`), `SUB SUB` (`w_5 - w_6 + w_7`), immediate `tag(1)` (`90`). -/
def tagH256W1aGroup3 : ByteArray :=
  encodeSmallInt 87 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 88 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 89 ++ ByteArray.mk #[OP_ROLL, OP_3DUP] ++
  tagH256OpenCheck 131 ++ tagH256OpenCheck 127 ++ tagH256OpenCheck 122 ++
  ByteArray.mk #[OP_SUB, OP_SUB] ++
  tagH256TagCheck 90

/-- `W1a` Group 4 — `F1(8)`: roll `Idx(8)` (`83`), open 8 (`122`). -/
def tagH256W1aGroup4 : ByteArray :=
  encodeSmallInt 83 ++ ByteArray.mk #[OP_ROLL] ++ tagH256OpenCheck 122

/-- `W1a` deferred tags LIFO with `m = 5` margin: `tag(2)` (`86`), `tag(3)` (`84`). -/
def tagH256W1aDeferredTags : ByteArray :=
  tagH256TagCheck 86 ++ tagH256TagCheck 84

/-- Complete 119-byte `W1a` pick phase (`tags-79-h256-turbo` and `tags-87-h256`). -/
def tagH256W1aPickPhase : ByteArray :=
  concatBytes [tagH256W1aGroup1, tagH256W1aGroup2, tagH256W1aGroup3,
    tagH256W1aGroup4, tagH256W1aDeferredTags]

/-! #### `W2-Opt9` pick phase (`F1(0) | P2ad(1,2) | F21a(3,4,5) | P2ad(6,7) | F1(8) | POP×3`) -/

/-- `W2-Opt9` Group 1 — `F1(0)`: roll `Idx(0)` (`91`), open 0 (`128`). -/
def tagH256W2Group1 : ByteArray :=
  encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL] ++ tagH256OpenCheck 128

/-- `W2-Opt9` Group 2 — `P2ad(1, 2)`: roll `Idx(1)` (`90`), `Idx(2)` (`91`), `2DUP`,
open 2 (`130`), open 1 (`127`), `SUB ABS` (deferred `ta = |w_1 - w_2|`). -/
def tagH256W2Group2 : ByteArray :=
  encodeSmallInt 90 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL, OP_2DUP] ++
  tagH256OpenCheck 130 ++ tagH256OpenCheck 127 ++
  ByteArray.mk #[OP_SUB, OP_ABS]

/-- `W2-Opt9` Group 3 — `F21a(3, 4, 5)`: roll `Idx(3..5)` (`89, 90, 91`), `3DUP`,
open 5 (`131`), open 4 (`128`), open 3 (`125`), immediate `tag(0)` (`96`), `SUB ABS`
(deferred `tb = |w_3 - w_4|`). -/
def tagH256W2Group3 : ByteArray :=
  encodeSmallInt 89 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 90 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL, OP_3DUP] ++
  tagH256OpenCheck 131 ++ tagH256OpenCheck 128 ++ tagH256OpenCheck 125 ++
  tagH256TagCheck 96 ++
  ByteArray.mk #[OP_SUB, OP_ABS]

/-- `W2-Opt9` Group 4 — `P2ad(6, 7)`: roll `Idx(6)` (`86`), `Idx(7)` (`87`), `2DUP`,
open 7 (`128`), open 6 (`124`), `SUB ABS` (deferred `tc = |w_6 - w_7|`). -/
def tagH256W2Group4 : ByteArray :=
  encodeSmallInt 86 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 87 ++ ByteArray.mk #[OP_ROLL, OP_2DUP] ++
  tagH256OpenCheck 128 ++ tagH256OpenCheck 124 ++
  ByteArray.mk #[OP_SUB, OP_ABS]

/-- `W2-Opt9` Group 5 — `F1(8)`: roll `Idx(8)` (`85`), open 8 (`125`). -/
def tagH256W2Group5 : ByteArray :=
  encodeSmallInt 85 ++ ByteArray.mk #[OP_ROLL] ++ tagH256OpenCheck 125

/-- `W2-Opt9` deferred tags LIFO with `m = 5` margin: `tag(1)` (`88`), `tag(2)` (`86`),
`tag(3)` (`84`). -/
def tagH256W2DeferredTags : ByteArray :=
  tagH256TagCheck 88 ++ tagH256TagCheck 86 ++ tagH256TagCheck 84

/-- Complete 119-byte `W2-Opt9` pick phase (`tags-85-h256`). -/
def tagH256W2PickPhase : ByteArray :=
  concatBytes [tagH256W2Group1, tagH256W2Group2, tagH256W2Group3,
    tagH256W2Group4, tagH256W2Group5, tagH256W2DeferredTags]

/-- Unified 119-byte pick phase for `sched : PQSB.TagH256Schedule`. -/
def tagH256PickPhase : PQSB.TagH256Schedule → ByteArray
  | .w1a    => tagH256W1aPickPhase
  | .w2Opt9 => tagH256W2PickPhase

theorem tagH256PickPhase_size (sched : PQSB.TagH256Schedule) :
    (tagH256PickPhase sched).size = 119 := by
  cases sched <;> decide +kernel

/-! ### Tag-check stack geometry and `m = 5` pool-isolation theorem -/

/-- Exact fixed `OP_ROLL` depth emitted in `tagH256TagCheck` for each of the 4 tag checks:
- `w1a`: `[98, 90, 86, 84]`
- `w2Opt9`: `[96, 88, 86, 84]`. -/
def tagH256TagCheckDepth : PQSB.TagH256Schedule → Fin 4 → ℕ
  | .w1a, k => match k.val with | 0 => 98 | 1 => 90 | 2 => 86 | _ => 84
  | .w2Opt9, k => match k.val with | 0 => 96 | 1 => 88 | 2 => 86 | _ => 84

/-- Number of items on top of the pool (including the just-rolled item) immediately before the
fixed `OP_ROLL` of tag check `k` (`[4, 3, 2, 1]` for both schedules). -/
def tagH256TagCheckTop (_sched : PQSB.TagH256Schedule) (k : Fin 4) : ℕ :=
  match k.val with | 0 => 4 | 1 => 3 | 2 => 2 | _ => 1

/-- Honest remaining pool size immediately after tag check `k`'s variable `OP_ROLL`:
- `w1a`: `[85, 81, 79, 78]`
- `w2Opt9`: `[84, 80, 79, 78]`. -/
def tagH256TagCheckPoolAfter : PQSB.TagH256Schedule → Fin 4 → ℕ
  | .w1a, k => match k.val with | 0 => 85 | 1 => 81 | 2 => 79 | _ => 78
  | .w2Opt9, k => match k.val with | 0 => 84 | 1 => 80 | 2 => 79 | _ => 78

/-- Number of `below` items sitting strictly between the bottom of the pool and `Tag(k)` when
tag check `k` runs (`[9, 6, 5, 5]` for `w1a`, `[8, 5, 5, 5]` for `w2Opt9` — always `≥ 5`). -/
def tagH256TagCheckMargin : PQSB.TagH256Schedule → Fin 4 → ℕ
  | .w1a, k => match k.val with | 0 => 9 | 1 => 6 | 2 => 5 | _ => 5
  | .w2Opt9, k => match k.val with | 0 => 8 | 1 => 5 | 2 => 5 | _ => 5

theorem tagH256_tag_margin_ge_five (sched : PQSB.TagH256Schedule) (k : Fin 4) :
    5 ≤ tagH256TagCheckMargin sched k ∧
    tagH256TagCheckDepth sched k =
      tagH256TagCheckTop sched k + tagH256TagCheckPoolAfter sched k +
        tagH256TagCheckMargin sched k ∧
    tagH256TagCheckTop sched k + (tagH256TagCheckPoolAfter sched k + 1 + k.val) ≤
      tagH256TagCheckDepth sched k := by
  cases sched <;> fin_cases k <;> decide

/-- **Operational `m = 5` pool-isolation theorem for BOTH `W1a` and `W2-Opt9`:** on ANY stack of
shape `rolled :: topRest ++ poolCur ++ belowCur` where `topRest.length = tagH256TagCheckTop sched k - 1`
and `poolCur.length ≤ tagH256TagCheckPoolAfter sched k + 1 + k.val`, executing
`<tagH256TagCheckDepth sched k> OP_ROLL` ALWAYS extracts an item strictly from `belowCur` and
leaves `poolCur` completely untouched. -/
theorem tagH256_fixed_tag_roll_never_touches_pool {ops : CryptoOps} {ver : SigVersion}
    {script : ByteArray} (sched : PQSB.TagH256Schedule) (k : Fin 4) {rolled : ByteArray}
    {topRest poolCur belowCur : List ByteArray}
    (htop : topRest.length = tagH256TagCheckTop sched k - 1)
    (hpool : poolCur.length ≤ tagH256TagCheckPoolAfter sched k + 1 + k.val)
    {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script
      (encodeSmallInt (tagH256TagCheckDepth sched k) ++ ByteArray.mk #[OP_ROLL])
      (mkSt (rolled :: (topRest ++ (poolCur ++ belowCur))) n pc pb) st') :
    let idx := tagH256TagCheckDepth sched k - (1 + topRest.length + poolCur.length)
    ∃ tagItem,
      1 + topRest.length + poolCur.length ≤ tagH256TagCheckDepth sched k ∧
      belowCur[idx]? = some tagItem ∧
      st' = mkSt (tagItem :: rolled :: (topRest ++ (poolCur ++ belowCur.eraseIdx idx)))
        (n + 1) (pc + (encodeSmallInt (tagH256TagCheckDepth sched k)).size + 1) pb := by
  have hmargin := tagH256_tag_margin_ge_five sched k
  have htop_pos : 1 ≤ tagH256TagCheckTop sched k := by cases sched <;> fin_cases k <;> decide
  have hd_lt : tagH256TagCheckDepth sched k < 2 ^ 31 := by cases sched <;> fin_cases k <;> decide
  have hpref_le : 1 + topRest.length + poolCur.length ≤ tagH256TagCheckDepth sched k := by omega
  have hdec := decodeNum_encodeNum_nat hd_lt
  rw [runs_iff_of_parse (parse_append' (parse_num hd_lt) (parse_ops [OP_ROLL] (by decide)) rfl)]
    at hrun
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, evalOps_cons,
    evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right] at hrun
  obtain ⟨st1, h1, h2⟩ := hrun
  obtain ⟨-, -, rfl⟩ := (step_num_iff hd_lt).mp h1
  obtain ⟨y, R, d, x, hcons, hdec', hget, -, -, rfl⟩ := step_roll_iff.mp h2
  obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
  rw [hdec] at hdec'
  have hd_eq : d = tagH256TagCheckDepth sched k := by have := Option.some.inj hdec'; omega
  subst hd_eq
  set pref := rolled :: (topRest ++ poolCur)
  have hpref_len : pref.length = 1 + topRest.length + poolCur.length := by
    simp only [pref, List.length_cons, List.length_append]
    omega
  have hpref_le' : pref.length ≤ tagH256TagCheckDepth sched k := by
    rw [hpref_len]; exact hpref_le
  have hsplit : rolled :: (topRest ++ (poolCur ++ belowCur)) = pref ++ belowCur := by
    simp [pref, List.append_assoc]
  have herase : ∀ (l₁ l₂ : List ByteArray) (m : ℕ), l₁.length ≤ m →
      (l₁ ++ l₂).eraseIdx m = l₁ ++ l₂.eraseIdx (m - l₁.length) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ m _; simp
    | cons a l₁ ih =>
      intro l₂ m hm
      cases m with
      | zero => simp at hm
      | succ m' =>
        simp only [List.cons_append, List.eraseIdx_cons_succ, List.length_cons,
          Nat.succ_sub_succ]
        rw [ih l₂ m' (by simp at hm; omega)]
  rw [hsplit] at hget
  rw [List.getElem?_append_right hpref_le', hpref_len] at hget
  refine ⟨x, hpref_le, hget, ?_⟩
  rw [hsplit, herase pref belowCur (tagH256TagCheckDepth sched k) hpref_le', hpref_len]
  simp [pref, List.append_assoc]

/-! ### Parameterized star-topology gates (`0..8`), hub `D_9`, and full script -/

/-- Raw target pool parity indicator `limits i + b_pos i - 38` for gate `i`. -/
def tagH256GateRaw (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  limits i + tagH256PosB i - 38

/-- Whether gate `i` pushes `Sigma(i)` before `T(i)` (to adjust stack height by 1 for odd `raw`). -/
def tagH256GateSigmaFirst (limits : Fin 9 → ℕ) (i : Fin 9) : Bool :=
  (tagH256GateRaw limits i % 2) == 1

/-- Remaining pool size at gate `i` (always even). -/
def tagH256GatePool (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  tagH256GateRaw limits i - tagH256GateRaw limits i % 2

/-- Pool size entering gate `i` (`78 = 91 - 13` for gate `0`, `tagH256GatePool limits (i - 1)`
for `i > 0`). -/
def tagH256GatePrevPool (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  if h : i.val = 0 then 78
  else tagH256GatePool limits ⟨i.val - 1, by omega⟩

/-- Number of `OP_2DROP` instructions emitted immediately before gate `i`. -/
def tagH256GateDrops (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  (tagH256GatePrevPool limits i - tagH256GatePool limits i) / 2

/-- Depth of `Sigma(i)` at the start of gate `i` (top = 0). -/
def tagH256GateDepthSigma (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  tagH256GatePool limits i + 37 - tagH256PosSigma i

/-- Depth of `T(i)` right before `starSizePickCheck` in gate `i`. -/
def tagH256GateDepthT (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  (if tagH256GateSigmaFirst limits i then 1 else 0) + tagH256GatePool limits i + 37 - tagH256PosT i

/-- Depth of `A(i)` right before `<d_a> OP_PICK OP_CHECKSIGVERIFY` (with `Sigma(i)` on top). -/
def tagH256GateDepthA (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  1 + tagH256GatePool limits i + 37 - tagH256PosA i

/-- Gate `i` instructions up through its `OP_CODESEPARATOR` (for `i = 8`, includes the final
pool `OP_2DROP`s right before the hub separator). -/
def tagH256GateSegment (limits : Fin 9 → ℕ) (i : Fin 9) : ByteArray :=
  let core :=
    segwitDropPool (2 * tagH256GateDrops limits i) ++
    starGate (tagH256GateSigmaFirst limits i)
      (tagH256GateDepthSigma limits i)
      (tagH256GateDepthT limits i)
      (tagH256GateDepthA limits i)
  if i.val < 8 then
    core ++ ByteArray.mk #[OP_CODESEPARATOR]
  else
    core ++ segwitDropPool (tagH256GatePool limits i) ++ ByteArray.mk #[OP_CODESEPARATOR]

/-- Concatenation of gate segments `start ≤ i < stop`. -/
def tagH256GatesRange (limits : Fin 9 → ℕ) (start stop : ℕ) : ByteArray :=
  concatBytes (((List.finRange 9).filter fun i => start ≤ i.val && i.val < stop).map
    (tagH256GateSegment limits))

/-- Concatenation of gate segments `start .. 8`. -/
def tagH256GatesFrom (limits : Fin 9 → ℕ) (start : ℕ) : ByteArray :=
  tagH256GatesRange limits start 9

/-- Star Hub `D_9` check opcodes (immediately after the 9th `OP_CODESEPARATOR`, before `<pad>`):
`OP_15 OP_CHECKMULTISIGVERIFY OP_CHECKSIGVERIFY OP_CHECKSIGVERIFY OP_CHECKSIGVERIFY`. -/
def tagH256HubBody : ByteArray :=
  starNumCmsv 15 ++ starChecksigBatch 3

/-- Complete constant body between the 91 `PUSH(32)` pool pushes and trailing `<pad>` (`289` bytes
for `tags-79-h256-turbo`, `tags-85-h256`, `tags-87-h256`, and both test-length fixtures). -/
def tagH256Body (sched : PQSB.TagH256Schedule) (limits : Fin 9 → ℕ) : ByteArray :=
  tagH256PickPhase sched ++ tagH256GatesFrom limits 0 ++ tagH256HubBody

/-- Exact SegWit v0 witness script for `tags-79-h256-turbo`, `tags-85-h256`, and `tags-87-h256`
(`3,345 B ≤ 3,600 B`, `201 ≤ 201` consensus ops, zero `OP_SHA1` / `OP_RIPEMD160` / `OP_HASH160`). -/
def tagH256Script (sched : PQSB.TagH256Schedule) (coms : Fin 91 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 9 → ℕ) : ByteArray :=
  starOwnerPrefix pub ++ segwitPushComs coms ++ tagH256Body sched limits ++ encodePush pad

theorem tagH256HubBody_append_pad (pad : ByteArray) :
    tagH256HubBody ++ encodePush pad = starHub 0 15 3 pad := by
  unfold tagH256HubBody starHub starChecksigBatch
  apply byteArray_eq_of_data_eq
  simp [ByteArray.data_append]

/-! ### Post-`OP_CODESEPARATOR` script slices (`tagH256CodeAfterSep`) -/

/-- Exact BIP-143 `scriptCode` slice of `tagH256Script` after the `k`-th `OP_CODESEPARATOR`
(`k = 0`: full script `D_0`; `k = 1..8`: after gate `k - 1`'s separator `D_k`;
`k = 9`: after the hub separator `D_9`, i.e. `starHub 0 15 3 pad`). -/
def tagH256CodeAfterSep (sched : PQSB.TagH256Schedule) (coms : Fin 91 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 9 → ℕ) (k : Fin 10) : ByteArray :=
  if k.val = 0 then
    tagH256Script sched coms pub pad limits
  else
    tagH256GatesFrom limits k.val ++ starHub 0 15 3 pad

theorem tagH256CodeAfterSep_zero (sched : PQSB.TagH256Schedule) (coms : Fin 91 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 9 → ℕ) :
    tagH256CodeAfterSep sched coms pub pad limits 0 = tagH256Script sched coms pub pad limits := by
  simp [tagH256CodeAfterSep]

theorem tagH256CodeAfterSep_last (sched : PQSB.TagH256Schedule) (coms : Fin 91 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 9 → ℕ) :
    tagH256CodeAfterSep sched coms pub pad limits (Fin.last 9) = starHub 0 15 3 pad := by
  have hnil : tagH256GatesFrom limits 9 = ByteArray.empty := by
    unfold tagH256GatesFrom tagH256GatesRange
    have hfilt : (List.finRange 9).filter (fun i => decide (9 ≤ i.val) && decide (i.val < 9)) = [] := by
      decide
    rw [hfilt]; rfl
  simp only [tagH256CodeAfterSep, Fin.val_last, show (9 : ℕ) ≠ 0 by omega, ↓reduceIte, hnil]
  apply byteArray_eq_of_data_eq; simp

/-- Byte offset of the first byte immediately after the `k`-th `OP_CODESEPARATOR` in
`tagH256Script`. -/
def tagH256SepOffset (sched : PQSB.TagH256Schedule) (coms : Fin 91 → ByteArray)
    (pub : ByteArray) (limits : Fin 9 → ℕ) (k : Fin 10) : ℕ :=
  if k.val = 0 then 0
  else
    (starOwnerPrefix pub).size +
    (segwitPushComs coms).size +
    (tagH256PickPhase sched).size +
    (tagH256GatesRange limits 0 k.val).size

private theorem tagH256GatesFrom_split_at (limits : Fin 9 → ℕ) (k : ℕ) (hk : k ≤ 9) :
    tagH256GatesFrom limits 0 = tagH256GatesRange limits 0 k ++ tagH256GatesFrom limits k := by
  unfold tagH256GatesFrom tagH256GatesRange
  rw [← concatBytes_append, ← List.map_append]
  congr 2
  have hall : ∀ m ≤ 9,
      (List.finRange 9).filter (fun i => decide (0 ≤ i.val) && decide (i.val < 9)) =
        (List.finRange 9).filter (fun i => decide (0 ≤ i.val) && decide (i.val < m)) ++
        (List.finRange 9).filter (fun i => decide (m ≤ i.val) && decide (i.val < 9)) := by
    decide
  exact hall k hk

/-- Extracting `tagH256Script` starting at `tagH256SepOffset ... k` yields
`tagH256CodeAfterSep ... k`. -/
theorem tagH256Script_extract_sep (sched : PQSB.TagH256Schedule) (coms : Fin 91 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 9 → ℕ) (k : Fin 10) :
    (tagH256Script sched coms pub pad limits).extract
        (tagH256SepOffset sched coms pub limits k)
        (tagH256Script sched coms pub pad limits).size =
      tagH256CodeAfterSep sched coms pub pad limits k := by
  by_cases h0 : k.val = 0
  · simp [tagH256SepOffset, tagH256CodeAfterSep, h0]
  · have hk9 : k.val ≤ 9 := by omega
    have hsplit : tagH256Script sched coms pub pad limits =
        (starOwnerPrefix pub ++ segwitPushComs coms ++ tagH256PickPhase sched ++
          tagH256GatesRange limits 0 k.val) ++
        (tagH256GatesFrom limits k.val ++ starHub 0 15 3 pad) := by
      unfold tagH256Script tagH256Body
      rw [tagH256GatesFrom_split_at limits k.val hk9]
      rw [← tagH256HubBody_append_pad pad]
      apply byteArray_eq_of_data_eq
      simp [ByteArray.data_append]
    have hpref_sz :
        (starOwnerPrefix pub ++ segwitPushComs coms ++ tagH256PickPhase sched ++
          tagH256GatesRange limits 0 k.val).size =
        tagH256SepOffset sched coms pub limits k := by
      simp only [tagH256SepOffset, h0, ↓reduceIte, ByteArray.size_append]
    rw [tagH256CodeAfterSep, ite_eq_right h0, ← hpref_sz]
    conv_lhs => rw [hsplit]
    exact byteArray_extract_suffix_append _ _

theorem encodePush_size_17 {b : ByteArray} (hb : b.size = 17) : (encodePush b).size = 18 := by
  have he : encodePush b = ByteArray.mk #[UInt8.ofNat 17] ++ b := by simp [encodePush, hb]
  rw [he, ByteArray.size_append, hb]
  rfl

/-- Exact BIP-143 `D_6` (`244 B`) and `D_9` (`180 B`) SHA-256 preimage alignment (`% 64 = 52`)
for `tags-79-h256-turbo` (`W1a`), `tags-85-h256` (`W2-Opt9`), and `tags-87-h256` (`W1a`). -/
theorem tagH256_d6_d9_alignment (sched : PQSB.TagH256Schedule) (coms : Fin 91 → ByteArray)
    (pub pad : ByteArray) (hpad : pad.size = 17) (limits : Fin 9 → ℕ)
    (hlim : limits = tag87H256D ∨ limits = tag79TurboD) :
    ((tagH256CodeAfterSep sched coms pub pad limits ⟨6, by omega⟩).size = 87 ∧
     156 + 1 + (tagH256CodeAfterSep sched coms pub pad limits ⟨6, by omega⟩).size = 244 ∧
     (156 + 1 + (tagH256CodeAfterSep sched coms pub pad limits ⟨6, by omega⟩).size) % 64 = 52) ∧
    ((tagH256CodeAfterSep sched coms pub pad limits ⟨9, by omega⟩).size = 23 ∧
     156 + 1 + (tagH256CodeAfterSep sched coms pub pad limits ⟨9, by omega⟩).size = 180 ∧
     (156 + 1 + (tagH256CodeAfterSep sched coms pub pad limits ⟨9, by omega⟩).size) % 64 = 52) := by
  have h6 : (tagH256GatesFrom limits 6).size = 64 := by rcases hlim with rfl | rfl <;> decide +kernel
  have h9 : (tagH256GatesFrom limits 9).size = 0 := by rcases hlim with rfl | rfl <;> decide +kernel
  have hhub : (starHub 0 15 3 pad).size = 23 := by
    rw [starHub_size, encodePush_size_17 hpad]; decide +kernel
  simp only [tagH256CodeAfterSep, show (6 : ℕ) ≠ 0 by omega, show (9 : ℕ) ≠ 0 by omega, ↓reduceIte,
    ByteArray.size_append, h6, h9, hhub]
  decide

/-! ### Deterministic witness-stack layout (`52` payload items / `53` wire items)

Wire order (bottom-first, `W[0..52]` where `W[52] = witnessScript`):
* `W[0..5]`: `Sigma_8, B_8, Sigma_7, B_7, Sigma_6, B_6`
* `W[6]`: `Dummy` (`""`)
* `W[7..12]`: `Sigma_5, Sigma_4, Sigma_3, Sigma_2, Sigma_1, Sigma_0`
* `W[13..21]`: `T_0 .. T_8`
* `W[22]`: `M15` (`encodeNum 15`)
* `W[23..28]`: `B_5 .. B_0`
* `W[29..32]`: `A_0 .. A_3`
* `W[33..36]`: `Tag_3 .. Tag_0` (`m = 5` deferred-tag margin below `A_4..A_8`)
* `W[37..41]`: `A_4 .. A_8`
* `W[42..50]`: `Idx_8 .. Idx_0`
* `W[51]`: `owner_sig`
* `W[52]`: `witnessScript`

Top-first payload stack `w = wire.dropLast.reverse` (`w.length = 52`, `w[k] = W[51 - k]`). -/

/-- Build the bottom-first 52-item witness payload (matching `src/tags_h256.rs`). -/
def mkTagH256WirePayload (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) : List ByteArray :=
  [ Sigma 8, B 8, Sigma 7, B 7, Sigma 6, B 6, ByteArray.empty,
    Sigma 5, Sigma 4, Sigma 3, Sigma 2, Sigma 1, Sigma 0,
    T 0, T 1, T 2, T 3, T 4, T 5, T 6, T 7, T 8, encodeNum 15,
    B 5, B 4, B 3, B 2, B 1, B 0,
    A 0, A 1, A 2, A 3,
    tags 3, tags 2, tags 1, tags 0,
    A 4, A 5, A 6, A 7, A 8,
    encodeNum (wNums 8 : ℤ), encodeNum (wNums 7 : ℤ), encodeNum (wNums 6 : ℤ),
    encodeNum (wNums 5 : ℤ), encodeNum (wNums 4 : ℤ), encodeNum (wNums 3 : ℤ),
    encodeNum (wNums 2 : ℤ), encodeNum (wNums 1 : ℤ), encodeNum (wNums 0 : ℤ),
    ownerSig ]

/-- Top-first 52-item SegWit v0 evaluation stack `w` for `tags-79-h256-turbo`, `tags-85-h256`,
and `tags-87-h256`. -/
def mkTagH256Witness (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) : List ByteArray :=
  (mkTagH256WirePayload ownerSig wNums tags Sigma B A T).reverse

/-- Bottom-first 53-item wire witness (`52` payload items ++ `[witnessScript]`). -/
def mkTagH256WireWitness (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sc : ByteArray) : List ByteArray :=
  mkTagH256WirePayload ownerSig wNums tags Sigma B A T ++ [sc]

theorem mkTagH256WirePayload_length (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) :
    (mkTagH256WirePayload ownerSig wNums tags Sigma B A T).length = 52 := rfl

theorem mkTagH256Witness_length (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) :
    (mkTagH256Witness ownerSig wNums tags Sigma B A T).length = 52 := rfl

theorem mkTagH256WireWitness_length (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sc : ByteArray) :
    (mkTagH256WireWitness ownerSig wNums tags Sigma B A T sc).length = 53 := rfl

theorem tagH256Witness_counts (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sc : ByteArray) :
    (mkTagH256Witness ownerSig wNums tags Sigma B A T).length = 52 ∧
    (mkTagH256Witness ownerSig wNums tags Sigma B A T).length ≤ 100 ∧
    (mkTagH256WireWitness ownerSig wNums tags Sigma B A T sc).length = 53 ∧
    (mkTagH256WireWitness ownerSig wNums tags Sigma B A T sc).length ≤ 100 := by
  have h52 := mkTagH256Witness_length ownerSig wNums tags Sigma B A T
  have h53 := mkTagH256WireWitness_length ownerSig wNums tags Sigma B A T sc
  exact ⟨h52, by omega, h53, by omega⟩

/-- Top-first stack accessors for a 52-item `tags-h256` payload witness `w`. -/
def tagH256WitOwnerSig (w : List ByteArray) : ByteArray := w.getD 0 ByteArray.empty
def tagH256WitIdx (w : List ByteArray) (i : Fin 9) : ByteArray := w.getD (1 + i.val) ByteArray.empty
def tagH256WitTag (w : List ByteArray) (k : Fin 4) : ByteArray := w.getD (15 + k.val) ByteArray.empty
def tagH256WitA (w : List ByteArray) (i : Fin 9) : ByteArray :=
  w.getD (51 - tagH256WirePosA i) ByteArray.empty
def tagH256WitT (w : List ByteArray) (i : Fin 9) : ByteArray :=
  w.getD (51 - tagH256PosT i) ByteArray.empty
def tagH256WitB (w : List ByteArray) (i : Fin 9) : ByteArray :=
  w.getD (51 - tagH256PosB i) ByteArray.empty
def tagH256WitM15 (w : List ByteArray) : ByteArray := w.getD 29 ByteArray.empty
def tagH256WitSigma (w : List ByteArray) (i : Fin 9) : ByteArray :=
  w.getD (51 - tagH256PosSigma i) ByteArray.empty
def tagH256WitDummy (w : List ByteArray) : ByteArray := w.getD 45 ByteArray.empty

/-! ### Computable `[64..=73]` DER dead-zone audit across all 9 gates -/

/-- Stack length immediately before `OP_SIZE OP_PICK` at gate `i`. -/
def tagH256StLenAtSizePick (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  tagH256BelowAfterPick.length + tagH256GatePool limits i +
    (if tagH256GateSigmaFirst limits i then 2 else 1)

/-- Whether depth `d` at `OP_SIZE OP_PICK` in gate `i` lands on a pubkey (`A_j` or `B_j`)
in `tagH256BelowAfterPick`. -/
def tagH256IsPkDepth (limits : Fin 9 → ℕ) (i : Fin 9) (d : ℕ) : Bool :=
  let stLen := tagH256StLenAtSizePick limits i
  if d < stLen then
    let bottomIdx := stLen - 1 - d
    match tagH256BelowAfterPick[bottomIdx]? with
    | some lab => lab.isPubkey
    | none => false
  else false

/-- Number of pubkey (`A_j`/`B_j`) depths falling in the `[64..=73]` DER dead zone at gate `i`. -/
def tagH256GateDeadZoneHits (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  ((List.range 10).map (· + 64)).countP (tagH256IsPkDepth limits i)

/-- Complete computable gate/dead-zone audit for window profile `limits` across all 9 gates. -/
def tagH256DeadZoneFree (limits : Fin 9 → ℕ) : Bool :=
  (List.finRange 9).all (fun i =>
    let stLen := tagH256StLenAtSizePick limits i
    let bDep := stLen - 1 - tagH256PosB i
    tagH256GateDeadZoneHits limits i == 0 &&
    bDep == limits i &&
    tagH256GatePool limits i ≤ tagH256GatePrevPool limits i &&
    tagH256GatePool limits i % 2 == 0 &&
    38 ≤ limits i + tagH256PosB i) &&
  (tagH256GatePool limits 8 % 2 == 0)

theorem tagH256IsPkDepth_eq_false_in_deadZone {limits : Fin 9 → ℕ} {i : Fin 9}
    (h0 : tagH256GateDeadZoneHits limits i = 0) :
    ∀ d : ℕ, 64 ≤ d → d ≤ 73 → tagH256IsPkDepth limits i d = false := by
  intro d hlo hhi
  unfold tagH256GateDeadZoneHits at h0
  have hmem : d ∈ (List.range 10).map (· + 64) := by
    apply List.mem_map.mpr
    exact ⟨d - 64, List.mem_range.mpr (by omega), by omega⟩
  have hnone := List.countP_eq_zero.mp h0 d hmem
  cases h : tagH256IsPkDepth limits i d with
  | false => rfl
  | true => exact absurd h hnone

/-- `tags-79-h256-turbo` (`d = [58, 59×5, 58, 59, 59]`): **0 dead-zone hits in `[64..=73]`**. -/
theorem tag79TurboD_deadZone_zero_hits :
    ∀ i : Fin 9, tagH256GateDeadZoneHits tag79TurboD i = 0 := by decide

theorem tag79TurboD_deadZone_audit : tagH256DeadZoneFree tag79TurboD = true := by decide

/-- `tags-87-h256` & `tags-85-h256` (`d = [58, 59×5, 58, 59, 58]`): **0 dead-zone hits**. -/
theorem tag87H256D_deadZone_zero_hits :
    ∀ i : Fin 9, tagH256GateDeadZoneHits tag87H256D i = 0 := by decide

theorem tag87H256D_deadZone_audit : tagH256DeadZoneFree tag87H256D = true := by decide

theorem tag85H256D_deadZone_audit : tagH256DeadZoneFree tag85H256D = true := tag87H256D_deadZone_audit

theorem tagH256DTest_deadZone_zero_hits :
    ∀ i : Fin 9, tagH256GateDeadZoneHits tagH256DTest i = 0 := by decide

theorem tagH256DTest_deadZone_audit : tagH256DeadZoneFree tagH256DTest = true := by decide

/-! ### Exact 289-byte body fixture (`tags-79-h256-turbo`) and SHA-256 digests for all 3 locks -/

/-- Exact 289-byte constant body for `tags-79-h256-turbo` (`W1a`, `N = 91`,
`d = [58, 59×5, 58, 59×2]`, zero RIPEMD-160 / SHA-1,
SHA-256 `ee650b4234445a523145372966f434f97943c2c3f7edb8385e95c35bdf1fe91c`). -/
def tags79H256TurboBodyExpected : ByteArray := ByteArray.mk #[
  0x01, 0x5b, 0x7a, 0x01, 0x5c, 0x7a, 0x6e, 0x7a, 0x02, 0x83, 0x00, 0x79, 0xaa, 0x88, 0x7a, 0x02,
  0x80, 0x00, 0x79, 0xaa, 0x88, 0x94, 0x90, 0x01, 0x5a, 0x7a, 0x01, 0x5b, 0x7a, 0x01, 0x5c, 0x7a,
  0x6f, 0x7a, 0x02, 0x84, 0x00, 0x79, 0xaa, 0x88, 0x7a, 0x02, 0x81, 0x00, 0x79, 0xaa, 0x88, 0x7a,
  0x01, 0x7e, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x62, 0x7a, 0xa8, 0x88, 0x94, 0x90, 0x01, 0x57, 0x7a,
  0x01, 0x58, 0x7a, 0x01, 0x59, 0x7a, 0x6f, 0x7a, 0x02, 0x83, 0x00, 0x79, 0xaa, 0x88, 0x7a, 0x01,
  0x7f, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x7a, 0x79, 0xaa, 0x88, 0x94, 0x94, 0x7a, 0x01, 0x5a, 0x7a,
  0xa8, 0x88, 0x01, 0x53, 0x7a, 0x7a, 0x01, 0x7a, 0x79, 0xaa, 0x88, 0x7a, 0x01, 0x56, 0x7a, 0xa8,
  0x88, 0x7a, 0x01, 0x54, 0x7a, 0xa8, 0x88, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x48, 0x79, 0x82, 0x79, 0xad, 0x01, 0x49, 0x79, 0x01,
  0x39, 0x79, 0xad, 0xab, 0x01, 0x47, 0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x38, 0x79,
  0xad, 0xab, 0x6d, 0x01, 0x49, 0x79, 0x01, 0x45, 0x79, 0x82, 0x79, 0xad, 0x01, 0x35, 0x79, 0xad,
  0xab, 0x01, 0x43, 0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x34, 0x79, 0xad, 0xab, 0x6d,
  0x01, 0x49, 0x79, 0x01, 0x41, 0x79, 0x82, 0x79, 0xad, 0x01, 0x31, 0x79, 0xad, 0xab, 0x01, 0x3f,
  0x79, 0x82, 0x79, 0xad, 0x01, 0x4a, 0x79, 0x01, 0x30, 0x79, 0xad, 0xab, 0x6d, 0x6d, 0x6d, 0x6d,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x39, 0x79, 0x01, 0x2b, 0x79, 0x82, 0x79, 0xad, 0x01,
  0x1b, 0x79, 0xad, 0xab, 0x01, 0x29, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x1a, 0x79,
  0xad, 0xab, 0x6d, 0x01, 0x26, 0x79, 0x82, 0x79, 0xad, 0x01, 0x3b, 0x79, 0x01, 0x17, 0x79, 0xad,
  0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0xab, 0x5f, 0xaf, 0xad, 0xad,
  0xad
]

/-- Exact byte-for-byte equality of `tagH256Body .w1a tag79TurboD` with
`tags79H256TurboBodyExpected` (Rust `proven::TAGS79_H256_TURBO_BODY`). -/
theorem tagH256Body_d79_eq_expected :
    tagH256Body .w1a tag79TurboD = tags79H256TurboBodyExpected := by decide +kernel

set_option maxHeartbeats 20000000 in
/-- Kernel-checked SHA-256 digest of `tagH256Body .w1a tag79TurboD` (`ee650b42...`). -/
theorem tagH256Body_d79_sha256 :
    ScriptConformance.Hash.sha256 (tagH256Body .w1a tag79TurboD) = ByteArray.mk #[
      0xee, 0x65, 0x0b, 0x42, 0x34, 0x44, 0x5a, 0x52, 0x31, 0x45, 0x37, 0x29, 0x66, 0xf4, 0x34, 0xf9,
      0x79, 0x43, 0xc2, 0xc3, 0xf7, 0xed, 0xb8, 0x38, 0x5e, 0x95, 0xc3, 0x5b, 0xdf, 0x1f, 0xe9, 0x1c] := by
  rw [tagH256Body_d79_eq_expected]
  decide +kernel

set_option maxHeartbeats 20000000 in
/-- Kernel-checked SHA-256 digest of `tagH256Body .w2Opt9 tag85H256D` (`853a2eed...`). -/
theorem tagH256Body_d85_sha256 :
    ScriptConformance.Hash.sha256 (tagH256Body .w2Opt9 tag85H256D) = ByteArray.mk #[
      0x85, 0x3a, 0x2e, 0xed, 0xad, 0x3e, 0x63, 0xb5, 0x80, 0x14, 0x58, 0x45, 0x17, 0x28, 0x3d, 0x95,
      0xc9, 0x89, 0x6c, 0x2b, 0x14, 0x30, 0x6c, 0x5f, 0xe8, 0x8b, 0x0f, 0x42, 0x2b, 0xa8, 0x42, 0x36] := by
  decide +kernel

set_option maxHeartbeats 20000000 in
/-- Kernel-checked SHA-256 digest of `tagH256Body .w1a tag87H256D` (`bfbfd78c...`). -/
theorem tagH256Body_d87_sha256 :
    ScriptConformance.Hash.sha256 (tagH256Body .w1a tag87H256D) = ByteArray.mk #[
      0xbf, 0xbf, 0xd7, 0x8c, 0x11, 0xe7, 0x97, 0x9d, 0xd0, 0x78, 0x69, 0xe2, 0x2f, 0x47, 0x68, 0xe6,
      0xca, 0x21, 0xff, 0x01, 0xde, 0x51, 0x12, 0xdd, 0x18, 0x57, 0x79, 0x62, 0xcf, 0x01, 0x2a, 0xc2] := by
  decide +kernel

end PQSB.Script
