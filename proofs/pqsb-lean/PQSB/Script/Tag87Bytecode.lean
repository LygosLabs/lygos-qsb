/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Exact SegWit v0 bytecode emitter for Lygos's Standard+ Lock (`tags-87`, `opt-87-1b-n84-d6d0`),
matching `src/tags_87.rs` and `src/proven.rs`:

* Single-bank commitment pool: `84` `PUSH(20)`s (`C_83` down to `C_0`), zero branching.
* Asymmetric deferred post-tag `g = 5` schedule `[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]`
  (`120` bytes) with **`m = 5` deferred-tag stack margin** (`Tag(4..0)` placed 5 slots deeper
  than the pool boundary, below `A(4..8)`).
* Parameterized star-topology `(D_i, D_9)` gates (`0..8`) with interleaved `OP_2DROP`s and
  `OP_SIZE OP_PICK`, Hub `D_9` (`OP_15 OP_CHECKMULTISIGVERIFY 3× OP_CHECKSIGVERIFY`), and
  trailing 17-byte truthy pad (`PUSH(17)` = `18` bytes).
* Post-`OP_CODESEPARATOR` script slices (`tag87CodeAfterSep`, `tag87SepOffset`,
  `tag87Script_extract_sep`) for all 10 BIP-143 digests `D_0 .. D_9`.
* Deterministic witness-stack layout accessors (`53`-item payload / `54`-item wire witness).
* Computable `[64..=73]` DER dead-zone audit (`tag87GateDeadZoneHits`, `tag87DeadZoneFree`).
-/
module

public import PQSB.Script.StarCore
public import PQSB.Script.TagV2Bytecode

@[expose] public section

namespace PQSB.Script

/-! ### `tags-87` constants and window profiles -/

/-- Single-bank active commitment pool size (`N = 84`). -/
def tag87Pool : ℕ := 84

/-- Number of star-topology gates (`D_0 .. D_8` paired against hub `D_9`). -/
def tag87Gates : ℕ := 9

/-- Number of post-tags (`g = 5`: 2 immediate + 3 deferred). -/
def tag87Tags : ℕ := 5

/-- Payload byte length of the trailing truthy pad (`PUSH(17)` = `18` bytes). -/
def tag87PadLen : ℕ := 17

/-- Production `tags-87` (`opt-87-1b-n84-d6d0`) window profile
`[58, 59, 59, 59, 59, 59, 57, 59, 59]`. -/
def tag87D87 : Fin 9 → ℕ := fun i =>
  match i.val with
  | 0 => 58
  | 6 => 57
  | _ => 59

/-- Test-length `tags-87` window profile `[58, 59, 59, 59, 59, 59, 59, 59, 59]`. -/
def tag87DTest : Fin 9 → ℕ := fun i =>
  match i.val with
  | 0 => 58
  | _ => 59

/-! ### Symbolic stack layout (mirroring `src/tags_87.rs::Lab`) -/

/-- Symbolic labels of the witness stack below the commitment pool (`W[0..51]`). -/
inductive Tag87Lab where
  | sigma (i : Fin 9)
  | a (i : Fin 9)
  | b (i : Fin 9)
  | t (i : Fin 9)
  | dummy
  | m15
  | tag (k : Fin 5)
  | idx (i : Fin 9)
  deriving DecidableEq, Repr

/-- Whether a witness stack label holds a public key (`A_i` or `B_i`). -/
def Tag87Lab.isPubkey : Tag87Lab → Bool
  | .a _ | .b _ => true
  | _ => false

/-- The initial 52-item stack `below` (`W[0..51]`, bottom-first) before the pick phase:
`Tag(4..0)` sit at indices `33..37`, **5 slots deeper** than the pool boundary under `A(4..8)`
at `38..42` (`m = 5` deferred-tag stack margin). -/
def tag87BelowInitial : List Tag87Lab := [
  .sigma 8, .b 8, .sigma 7, .b 7, .sigma 6, .b 6, .dummy,
  .sigma 5, .sigma 4, .sigma 3, .sigma 2, .sigma 1, .sigma 0,
  .t 0, .t 1, .t 2, .t 3, .t 4, .t 5, .t 6, .t 7, .t 8, .m15,
  .b 5, .b 4, .b 3, .b 2, .b 1, .b 0,
  .a 0, .a 1, .a 2, .a 3,
  .tag 4, .tag 3, .tag 2, .tag 1, .tag 0,
  .a 4, .a 5, .a 6, .a 7, .a 8,
  .idx 8, .idx 7, .idx 6, .idx 5, .idx 4, .idx 3, .idx 2, .idx 1, .idx 0
]

theorem tag87BelowInitial_length : tag87BelowInitial.length = 52 := rfl

/-- The 38-item stack `below` remaining after the pick phase consumes `Idx(0..8)` and `Tag(0..4)`
(bottom-first order, matching `tags_87.rs` after step 3). -/
def tag87BelowAfterPick : List Tag87Lab := [
  .sigma 8, .b 8, .sigma 7, .b 7, .sigma 6, .b 6, .dummy,
  .sigma 5, .sigma 4, .sigma 3, .sigma 2, .sigma 1, .sigma 0,
  .t 0, .t 1, .t 2, .t 3, .t 4, .t 5, .t 6, .t 7, .t 8, .m15,
  .b 5, .b 4, .b 3, .b 2, .b 1, .b 0,
  .a 0, .a 1, .a 2, .a 3, .a 4, .a 5, .a 6, .a 7, .a 8
]

theorem tag87BelowAfterPick_length : tag87BelowAfterPick.length = 38 := rfl

/-- Bottom-indexed position of `Sigma(i)` in `tag87BelowAfterPick` (same as in `W[0..51]`). -/
def tag87PosSigma (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 12 | 1 => 11 | 2 => 10 | 3 => 9 | 4 => 8 | 5 => 7 | 6 => 4 | 7 => 2 | _ => 0

/-- Bottom-indexed position of `T(i)` in `tag87BelowAfterPick` (same as in `W[0..51]`). -/
def tag87PosT (i : Fin 9) : ℕ := 13 + i.val

/-- Bottom-indexed position of `A(i)` in `tag87BelowAfterPick` (contiguous `29..37` after
`Tag(4..0)` are rolled out during the pick phase). -/
def tag87PosA (i : Fin 9) : ℕ := 29 + i.val

/-- Bottom-indexed position of `A(i)` in the initial wire witness `W[0..51]` (`29..32` for
`i < 4` and `38..42` for `i ≥ 4`, separated by `Tag(4..0)` at `33..37`). -/
def tag87WirePosA (i : Fin 9) : ℕ :=
  if i.val < 4 then 29 + i.val else 34 + i.val

/-- Bottom-indexed position of `B(i)` in `tag87BelowAfterPick` (same as in `W[0..51]`). -/
def tag87PosB (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 28 | 1 => 27 | 2 => 26 | 3 => 25 | 4 => 24 | 5 => 23 | 6 => 5 | 7 => 3 | _ => 1

theorem tag87BelowAfterPick_positions :
    ∀ i : Fin 9,
      tag87BelowAfterPick[tag87PosSigma i]? = some (.sigma i) ∧
      tag87BelowAfterPick[tag87PosT i]? = some (.t i) ∧
      tag87BelowAfterPick[tag87PosA i]? = some (.a i) ∧
      tag87BelowAfterPick[tag87PosB i]? = some (.b i) := by
  decide

theorem tag87BelowInitial_positions :
    (∀ i : Fin 9,
      tag87BelowInitial[tag87PosSigma i]? = some (.sigma i) ∧
      tag87BelowInitial[tag87PosT i]? = some (.t i) ∧
      tag87BelowInitial[tag87WirePosA i]? = some (.a i) ∧
      tag87BelowInitial[tag87PosB i]? = some (.b i)) ∧
    (∀ k : Fin 5, tag87BelowInitial[37 - k.val]? = some (.tag k)) ∧
    (∀ i : Fin 9, tag87BelowInitial[51 - i.val]? = some (.idx i)) := by
  decide

/-! ### Pick phase for `[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]` (`120` bytes, `m = 5` margin) -/

/-- One opening commitment lookup: `OP_ROLL <d> OP_PICK OP_HASH160 OP_EQUALVERIFY`. -/
def tag87OpenCheck (d : ℕ) : ByteArray :=
  ByteArray.mk #[OP_ROLL] ++ encodeSmallInt d ++
  ByteArray.mk #[OP_PICK, OP_HASH160, OP_EQUALVERIFY]

/-- One tag commitment lookup: `OP_ROLL <d> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY`. -/
def tag87TagCheck (d : ℕ) : ByteArray :=
  ByteArray.mk #[OP_ROLL] ++ encodeSmallInt d ++
  ByteArray.mk #[OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY]

/-- Group 1 — `P2(0, 1)`: roll `Idx(0)` (`84`), `Idx(1)` (`85`), `2DUP`, open 1 (`125`),
open 0 (`122`), `SUB ABS` (deferred `ta = |w_0 - w_1|`). -/
def tag87Group1 : ByteArray :=
  encodeSmallInt 84 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 85 ++ ByteArray.mk #[OP_ROLL, OP_2DUP] ++
  tag87OpenCheck 125 ++ tag87OpenCheck 122 ++
  ByteArray.mk #[OP_SUB, OP_ABS]

/-- Group 2 — `F3sf(2, 3, 4)`: roll `Idx(2..4)` (`83, 84, 85`), `3DUP`, open 4 (`126`),
open 3 (`123`), open 2 (`120`), `SUB ABS`, immediate `tag(0)` (`90`), deferred `tb = w_2`. -/
def tag87Group2 : ByteArray :=
  encodeSmallInt 83 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 84 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 85 ++ ByteArray.mk #[OP_ROLL, OP_3DUP] ++
  tag87OpenCheck 126 ++ tag87OpenCheck 123 ++ tag87OpenCheck 120 ++
  ByteArray.mk #[OP_SUB, OP_ABS] ++
  tag87TagCheck 90

/-- Group 3 — `F21(5, 6, 7)`: roll `Idx(5..7)` (`80, 81, 82`), `3DUP`, open 7 (`125`),
open 6 (`121`), open 5 (`116`), immediate `tag(1)` (`85`), `SUB ABS` (deferred `tc = |w_5 - w_6|`). -/
def tag87Group3 : ByteArray :=
  encodeSmallInt 80 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 81 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 82 ++ ByteArray.mk #[OP_ROLL, OP_3DUP] ++
  tag87OpenCheck 125 ++ tag87OpenCheck 121 ++ tag87OpenCheck 116 ++
  tag87TagCheck 85 ++
  ByteArray.mk #[OP_SUB, OP_ABS]

/-- Group 4 — `F1(8)`: roll `Idx(8)` (`77`), open 8 (`117`). -/
def tag87Group4 : ByteArray :=
  encodeSmallInt 77 ++ ByteArray.mk #[OP_ROLL] ++ tag87OpenCheck 117

/-- Deferred tags LIFO with `m = 5` margin: `tag(2)` (`80`), `tag(3)` (`78`), `tag(4)` (`76`). -/
def tag87DeferredTags : ByteArray :=
  tag87TagCheck 80 ++ tag87TagCheck 78 ++ tag87TagCheck 76

/-- Complete 120-byte pick phase of `tags-87`. -/
def tag87PickPhase : ByteArray :=
  concatBytes [tag87Group1, tag87Group2, tag87Group3, tag87Group4, tag87DeferredTags]

/-! ### Tag-check stack geometry (`m = 5` deferred-tag margin) -/

/-- Exact fixed `OP_ROLL` depth emitted in `tag87TagCheck` for each of the 5 tag checks
(`k = 0..4`: `[90, 85, 80, 78, 76]`). -/
def tag87TagCheckDepth (k : Fin 5) : ℕ :=
  match k.val with
  | 0 => 90 | 1 => 85 | 2 => 80 | 3 => 78 | _ => 76

/-- Number of items on top of the pool (including the just-rolled item) immediately before the
fixed `OP_ROLL` of tag check `k` (`[3, 5, 3, 2, 1]`). -/
def tag87TagCheckTop (k : Fin 5) : ℕ :=
  match k.val with
  | 0 => 3 | 1 => 5 | 2 => 3 | 3 => 2 | _ => 1

/-- Honest remaining pool size immediately after tag check `k`'s variable `OP_ROLL`
(`[78, 74, 72, 71, 70]`). -/
def tag87TagCheckPoolAfter (k : Fin 5) : ℕ :=
  match k.val with
  | 0 => 78 | 1 => 74 | 2 => 72 | 3 => 71 | _ => 70

/-- Number of `below` items sitting strictly between the bottom of the pool and `Tag(k)` when
tag check `k` runs (`[9, 6, 5, 5, 5]` — always at least `m = 5`, formed by `A(4..8)` plus any
unconsumed `Idx` slots). -/
def tag87TagCheckMargin (k : Fin 5) : ℕ :=
  match k.val with
  | 0 => 9 | 1 => 6 | 2 => 5 | 3 => 5 | _ => 5

/-! ### Parameterized star-topology gates (`0..8`), hub `D_9`, and full script -/

/-- Raw target pool parity indicator `limits i + b_pos i - 38` for gate `i`. -/
def tag87GateRaw (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  limits i + tag87PosB i - 38

/-- Whether gate `i` pushes `Sigma(i)` before `T(i)` (to adjust stack height by 1 for odd `raw`). -/
def tag87GateSigmaFirst (limits : Fin 9 → ℕ) (i : Fin 9) : Bool :=
  (tag87GateRaw limits i % 2) == 1

/-- Remaining pool size at gate `i` (always even). -/
def tag87GatePool (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  tag87GateRaw limits i - tag87GateRaw limits i % 2

/-- Pool size entering gate `i` (`70` for gate `0`, `tag87GatePool limits (i - 1)` for `i > 0`). -/
def tag87GatePrevPool (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  if h : i.val = 0 then 70
  else tag87GatePool limits ⟨i.val - 1, by omega⟩

/-- Number of `OP_2DROP` instructions emitted immediately before gate `i`. -/
def tag87GateDrops (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  (tag87GatePrevPool limits i - tag87GatePool limits i) / 2

/-- Depth of `Sigma(i)` at the start of gate `i` (top = 0). -/
def tag87GateDepthSigma (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  tag87GatePool limits i + 37 - tag87PosSigma i

/-- Depth of `T(i)` right before `starSizePickCheck` in gate `i`. -/
def tag87GateDepthT (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  (if tag87GateSigmaFirst limits i then 1 else 0) + tag87GatePool limits i + 37 - tag87PosT i

/-- Depth of `A(i)` right before `<d_a> OP_PICK OP_CHECKSIGVERIFY` (with `Sigma(i)` on top). -/
def tag87GateDepthA (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  1 + tag87GatePool limits i + 37 - tag87PosA i

/-- Gate `i` instructions up through its `OP_CODESEPARATOR` (for `i = 8`, includes the final
pool `OP_2DROP`s right before the hub separator). -/
def tag87GateSegment (limits : Fin 9 → ℕ) (i : Fin 9) : ByteArray :=
  let core :=
    segwitDropPool (2 * tag87GateDrops limits i) ++
    starGate (tag87GateSigmaFirst limits i)
      (tag87GateDepthSigma limits i)
      (tag87GateDepthT limits i)
      (tag87GateDepthA limits i)
  if i.val < 8 then
    core ++ ByteArray.mk #[OP_CODESEPARATOR]
  else
    core ++ segwitDropPool (tag87GatePool limits i) ++ ByteArray.mk #[OP_CODESEPARATOR]

/-- Concatenation of gate segments `start ≤ i < stop`. -/
def tag87GatesRange (limits : Fin 9 → ℕ) (start stop : ℕ) : ByteArray :=
  concatBytes (((List.finRange 9).filter fun i => start ≤ i.val && i.val < stop).map
    (tag87GateSegment limits))

/-- Concatenation of gate segments `start .. 8`. -/
def tag87GatesFrom (limits : Fin 9 → ℕ) (start : ℕ) : ByteArray :=
  tag87GatesRange limits start 9

/-- Star Hub `D_9` check opcodes (immediately after the 9th `OP_CODESEPARATOR`, before `<pad>`):
`OP_15 OP_CHECKMULTISIGVERIFY OP_CHECKSIGVERIFY OP_CHECKSIGVERIFY OP_CHECKSIGVERIFY`. -/
def tag87HubBody : ByteArray :=
  starNumCmsv 15 ++ starChecksigBatch 3

/-- Complete constant body between the 84 pool pushes and trailing `<pad>` (`286` bytes for
both `tag87D87` and `tag87DTest`). -/
def tag87Body (limits : Fin 9 → ℕ) : ByteArray :=
  tag87PickPhase ++ tag87GatesFrom limits 0 ++ tag87HubBody

/-- Exact SegWit v0 witness script for `tags-87` (byte-for-byte identical to
`src/tags_87.rs::build_script` and `src/proven.rs::tags_87_script`). -/
def tag87Script (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ := tag87D87) : ByteArray :=
  starOwnerPrefix pub ++ segwitPushComs coms ++ tag87Body limits ++ encodePush pad

theorem tag87HubBody_append_pad (pad : ByteArray) :
    tag87HubBody ++ encodePush pad = starHub 0 15 3 pad := by
  unfold tag87HubBody starHub starChecksigBatch
  apply byteArray_eq_of_data_eq
  simp [ByteArray.data_append]

/-! ### Post-`OP_CODESEPARATOR` script slices (`tag87CodeAfterSep`) -/

/-- Exact BIP-143 `scriptCode` slice of `tag87Script` after the `k`-th `OP_CODESEPARATOR`
(`k = 0`: full script `D_0`; `k = 1..8`: after gate `k - 1`'s separator `D_k`;
`k = 9`: after the hub separator `D_9`, i.e. `starHub 0 15 3 pad`). -/
def tag87CodeAfterSep (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) (k : Fin 10) : ByteArray :=
  if k.val = 0 then
    tag87Script coms pub pad limits
  else
    tag87GatesFrom limits k.val ++ starHub 0 15 3 pad

theorem tag87CodeAfterSep_zero (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) :
    tag87CodeAfterSep coms pub pad limits 0 = tag87Script coms pub pad limits := by
  simp [tag87CodeAfterSep]

theorem tag87CodeAfterSep_last (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) :
    tag87CodeAfterSep coms pub pad limits (Fin.last 9) = starHub 0 15 3 pad := by
  have hnil : tag87GatesFrom limits 9 = ByteArray.empty := by
    unfold tag87GatesFrom tag87GatesRange
    have hfilt : (List.finRange 9).filter (fun i => decide (9 ≤ i.val) && decide (i.val < 9)) = [] := by
      decide
    rw [hfilt]; rfl
  simp only [tag87CodeAfterSep, Fin.val_last, show (9 : ℕ) ≠ 0 by omega, ↓reduceIte, hnil]
  apply byteArray_eq_of_data_eq; simp

/-- Byte offset of the first byte immediately after the `k`-th `OP_CODESEPARATOR` in `tag87Script`. -/
def tag87SepOffset (coms : Fin 84 → ByteArray) (pub : ByteArray)
    (limits : Fin 9 → ℕ) (k : Fin 10) : ℕ :=
  if k.val = 0 then 0
  else
    (starOwnerPrefix pub).size +
    (segwitPushComs coms).size +
    tag87PickPhase.size +
    (tag87GatesRange limits 0 k.val).size

private theorem tag87GatesFrom_split_at (limits : Fin 9 → ℕ) (k : ℕ) (hk : k ≤ 9) :
    tag87GatesFrom limits 0 = tag87GatesRange limits 0 k ++ tag87GatesFrom limits k := by
  unfold tag87GatesFrom tag87GatesRange
  rw [← concatBytes_append, ← List.map_append]
  congr 2
  have hall : ∀ m ≤ 9,
      (List.finRange 9).filter (fun i => decide (0 ≤ i.val) && decide (i.val < 9)) =
        (List.finRange 9).filter (fun i => decide (0 ≤ i.val) && decide (i.val < m)) ++
        (List.finRange 9).filter (fun i => decide (m ≤ i.val) && decide (i.val < 9)) := by
    decide
  exact hall k hk

/-- Extracting `tag87Script` starting at `tag87SepOffset ... k` yields `tag87CodeAfterSep ... k`. -/
theorem tag87Script_extract_sep (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) (k : Fin 10) :
    (tag87Script coms pub pad limits).extract
        (tag87SepOffset coms pub limits k)
        (tag87Script coms pub pad limits).size =
      tag87CodeAfterSep coms pub pad limits k := by
  by_cases h0 : k.val = 0
  · simp [tag87SepOffset, tag87CodeAfterSep, h0]
  · have hk9 : k.val ≤ 9 := by omega
    have hsplit : tag87Script coms pub pad limits =
        (starOwnerPrefix pub ++ segwitPushComs coms ++ tag87PickPhase ++
          tag87GatesRange limits 0 k.val) ++
        (tag87GatesFrom limits k.val ++ starHub 0 15 3 pad) := by
      unfold tag87Script tag87Body
      rw [tag87GatesFrom_split_at limits k.val hk9]
      rw [← tag87HubBody_append_pad pad]
      apply byteArray_eq_of_data_eq
      simp [ByteArray.data_append]
    have hpref_sz :
        (starOwnerPrefix pub ++ segwitPushComs coms ++ tag87PickPhase ++
          tag87GatesRange limits 0 k.val).size =
        tag87SepOffset coms pub limits k := by
      simp only [tag87SepOffset, h0, ↓reduceIte, ByteArray.size_append]
    rw [tag87CodeAfterSep, ite_eq_right h0, ← hpref_sz]
    conv_lhs => rw [hsplit]
    exact byteArray_extract_suffix_append _ _

/-! ### Deterministic witness-stack layout (`53` payload items / `54` wire items)

Wire order (bottom-first, `W[0..53]` where `W[53] = witnessScript`):
* `W[0..5]`: `Sigma_8, B_8, Sigma_7, B_7, Sigma_6, B_6`
* `W[6]`: `Dummy` (`""`)
* `W[7..12]`: `Sigma_5, Sigma_4, Sigma_3, Sigma_2, Sigma_1, Sigma_0`
* `W[13..21]`: `T_0 .. T_8`
* `W[22]`: `M15` (`encodeNum 15`)
* `W[23..28]`: `B_5 .. B_0`
* `W[29..32]`: `A_0 .. A_3`
* `W[33..37]`: `Tag_4 .. Tag_0` (`m = 5` deferred-tag margin below `A_4..A_8`)
* `W[38..42]`: `A_4 .. A_8`
* `W[43..51]`: `Idx_8 .. Idx_0`
* `W[52]`: `owner_sig`
* `W[53]`: `witnessScript`

Top-first payload stack `w = wire.dropLast.reverse` (`w.length = 53`, `w[k] = W[52 - k]`). -/

/-- Build the bottom-first 53-item witness payload (matching `tags_87.rs::assemble_witness`). -/
def mkTag87WirePayload (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) : List ByteArray :=
  [ Sigma 8, B 8, Sigma 7, B 7, Sigma 6, B 6, ByteArray.empty,
    Sigma 5, Sigma 4, Sigma 3, Sigma 2, Sigma 1, Sigma 0,
    T 0, T 1, T 2, T 3, T 4, T 5, T 6, T 7, T 8, encodeNum 15,
    B 5, B 4, B 3, B 2, B 1, B 0,
    A 0, A 1, A 2, A 3,
    tags 4, tags 3, tags 2, tags 1, tags 0,
    A 4, A 5, A 6, A 7, A 8,
    encodeNum (wNums 8 : ℤ), encodeNum (wNums 7 : ℤ), encodeNum (wNums 6 : ℤ),
    encodeNum (wNums 5 : ℤ), encodeNum (wNums 4 : ℤ), encodeNum (wNums 3 : ℤ),
    encodeNum (wNums 2 : ℤ), encodeNum (wNums 1 : ℤ), encodeNum (wNums 0 : ℤ),
    ownerSig ]

/-- Top-first 53-item SegWit v0 evaluation stack `w` for `tags-87`. -/
def mkTag87Witness (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) : List ByteArray :=
  (mkTag87WirePayload ownerSig wNums tags Sigma B A T).reverse

/-- Bottom-first 54-item wire witness (`53` payload items ++ `[witnessScript]`). -/
def mkTag87WireWitness (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sc : ByteArray) : List ByteArray :=
  mkTag87WirePayload ownerSig wNums tags Sigma B A T ++ [sc]

theorem mkTag87WirePayload_length (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) :
    (mkTag87WirePayload ownerSig wNums tags Sigma B A T).length = 53 := rfl

theorem mkTag87Witness_length (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) :
    (mkTag87Witness ownerSig wNums tags Sigma B A T).length = 53 := rfl

theorem mkTag87WireWitness_length (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sc : ByteArray) :
    (mkTag87WireWitness ownerSig wNums tags Sigma B A T sc).length = 54 := rfl

/-- Top-first stack accessors for a 53-item `tags-87` payload witness `w`. -/
def tag87WitOwnerSig (w : List ByteArray) : ByteArray := w.getD 0 ByteArray.empty
def tag87WitIdx (w : List ByteArray) (i : Fin 9) : ByteArray := w.getD (1 + i.val) ByteArray.empty
def tag87WitTag (w : List ByteArray) (k : Fin 5) : ByteArray := w.getD (15 + k.val) ByteArray.empty
def tag87WitA (w : List ByteArray) (i : Fin 9) : ByteArray :=
  w.getD (52 - tag87WirePosA i) ByteArray.empty
def tag87WitT (w : List ByteArray) (i : Fin 9) : ByteArray :=
  w.getD (52 - tag87PosT i) ByteArray.empty
def tag87WitB (w : List ByteArray) (i : Fin 9) : ByteArray :=
  w.getD (52 - tag87PosB i) ByteArray.empty
def tag87WitM15 (w : List ByteArray) : ByteArray := w.getD 30 ByteArray.empty
def tag87WitSigma (w : List ByteArray) (i : Fin 9) : ByteArray :=
  w.getD (52 - tag87PosSigma i) ByteArray.empty
def tag87WitDummy (w : List ByteArray) : ByteArray := w.getD 46 ByteArray.empty

/-! ### Computable `[64..=73]` DER dead-zone audit across all 9 gates -/

/-- Stack length immediately before `OP_SIZE OP_PICK` at gate `i`. -/
def tag87StLenAtSizePick (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  tag87BelowAfterPick.length + tag87GatePool limits i +
    (if tag87GateSigmaFirst limits i then 2 else 1)

/-- Whether depth `d` at `OP_SIZE OP_PICK` in gate `i` lands on a pubkey (`A_j` or `B_j`)
in `tag87BelowAfterPick`. -/
def tag87IsPkDepth (limits : Fin 9 → ℕ) (i : Fin 9) (d : ℕ) : Bool :=
  let stLen := tag87StLenAtSizePick limits i
  if d < stLen then
    let bottomIdx := stLen - 1 - d
    match tag87BelowAfterPick[bottomIdx]? with
    | some lab => lab.isPubkey
    | none => false
  else false

/-- Number of pubkey (`A_j`/`B_j`) depths falling in the `[64..=73]` DER dead zone at gate `i`. -/
def tag87GateDeadZoneHits (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  ((List.range 10).map (· + 64)).countP (tag87IsPkDepth limits i)

/-- Complete computable gate/dead-zone audit for window profile `limits` across all 9 gates:
1. `0` pubkey dead-zone hits in `[64..=73]`,
2. `B_i` sits at exact depth `limits i` at `OP_SIZE OP_PICK`,
3. `targetPool` is even and monotonically reachable via `OP_2DROP`s from `prevPool`,
4. remaining pool after gate `8` is even. -/
def tag87DeadZoneFree (limits : Fin 9 → ℕ) : Bool :=
  (List.finRange 9).all (fun i =>
    let stLen := tag87StLenAtSizePick limits i
    let bDep := stLen - 1 - tag87PosB i
    tag87GateDeadZoneHits limits i == 0 &&
    bDep == limits i &&
    tag87GatePool limits i ≤ tag87GatePrevPool limits i &&
    tag87GatePool limits i % 2 == 0 &&
    38 ≤ limits i + tag87PosB i) &&
  (tag87GatePool limits 8 % 2 == 0)

/-- Bridge from `tag87GateDeadZoneHits ... = 0` to the universal hypothesis required by
`StarCore.starSizePick_dead_zone_excluded_of_pkSet`. -/
theorem tag87IsPkDepth_eq_false_in_deadZone {limits : Fin 9 → ℕ} {i : Fin 9}
    (h0 : tag87GateDeadZoneHits limits i = 0) :
    ∀ d : ℕ, 64 ≤ d → d ≤ 73 → tag87IsPkDepth limits i d = false := by
  intro d hlo hhi
  unfold tag87GateDeadZoneHits at h0
  have hmem : d ∈ (List.range 10).map (· + 64) := by
    apply List.mem_map.mpr
    exact ⟨d - 64, List.mem_range.mpr (by omega), by omega⟩
  have hnone := List.countP_eq_zero.mp h0 d hmem
  cases h : tag87IsPkDepth limits i d with
  | false => rfl
  | true => exact absurd h hnone

end PQSB.Script
