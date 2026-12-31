/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Exact SegWit v0 bytecode emitter for Lygos's Standard Lock v2 (`tags-80-v2`,
`opt-v2-57-58-d5d6`, and `tags-88-v2`), matching `src/tags_v2.rs` and
`src/proven.rs`:

* Dual-bank commitment pool: `OP_IF <41 bank0> OP_ELSE <41 bank1> OP_ENDIF <73 shared>`
  (`N = 114` active commitments per branch, `155` total `PUSH(20)`s).
* Deferred post-tag `g = 4` schedule `Opt2212f`: `[Pair2(0,1), Fused2+1(2,3,4 -> tag_0),
  Pair2(5,6), Free(7), deferred tags 1..3]` (`113` bytes, `65` ops).
* Parameterized star-topology `(D_i, D_8)` gates (`0..7`) with interleaved `OP_2DROP`s and
  `OP_SIZE OP_PICK`, Hub `D_8` (`OP_CHECKSIGVERIFY OP_12 OP_CHECKMULTISIGVERIFY 3× OP_CHECKSIGVERIFY`),
  and trailing 16-byte truthy pad (`PUSH(16)` = `17` bytes).
* Post-`OP_CODESEPARATOR` script slices (`tagV2CodeAfterSep`, `tagV2SepOffset`,
  `tagV2Script_extract_sep`) for all 9 BIP-143 digests `D_0 .. D_8`.
* Deterministic witness-stack layout accessors (`48`-item payload / `49`-item wire witness).
* Static consensus op counter (`countOpsScript`) and computable `[64..=73]` DER dead-zone
  audit (`tagV2GateDeadZoneHits`, `tagV2DeadZoneFree`).
-/
module

public import PQSB.Script.StarCore

@[expose] public section

namespace PQSB.Script

/-! ### `tags-80-v2` / `tags-88-v2` constants and window profiles -/

/-- Shared commitments present in both banks (`N - K = 73`). -/
def tagV2Shared : ℕ := 73

/-- Private commitments per bank (`K = 41`). -/
def tagV2Priv : ℕ := 41

/-- Active pool size per bank (`73 + 41 = 114`). -/
def tagV2Pool : ℕ := tagV2Shared + tagV2Priv

/-- Number of star-topology gates (`D_0 .. D_7` paired against hub `D_8`). -/
def tagV2Gates : ℕ := 8

/-- Number of deferred post-tags (`g = 4`). -/
def tagV2Tags : ℕ := 4

/-- Payload byte length of the trailing truthy pad (`PUSH(16)` = `17` bytes). -/
def tagV2PadLen : ℕ := 16

/-- Active pool size selected by branch `branchIf` (`true` = `OP_IF`/Bank 0,
`false` = `OP_ELSE`/Bank 1): both branches produce an active pool of `73 + 41 = 114`. -/
def tagV2ActivePoolLen (branchIf : Bool) : ℕ :=
  tagV2Shared + (if branchIf then tagV2Priv else tagV2Priv)

/-- Production `tags-80-v2` (`opt-v2-57-58-d5d6`) window profile `[59, 59, 59, 59, 59, 57, 58, 59]`. -/
def tagV2D80 : Fin 8 → ℕ := fun i =>
  match i.val with
  | 5 => 57
  | 6 => 58
  | _ => 59

/-- Production `tags-88-v2` window profile `[58, 59, 59, 59, 59, 57, 58, 59]`. -/
def tagV2D88 : Fin 8 → ℕ := fun i =>
  match i.val with
  | 0 => 58
  | 5 => 57
  | 6 => 58
  | _ => 59

/-- Test-length `tags-80-v2` window profile `[59, 59, 59, 59, 59, 59, 59, 59]`. -/
def tagV2DTest : Fin 8 → ℕ := fun _ => 59

/-! ### Symbolic stack layout (mirroring `src/tags_v2.rs::Lab`) -/

/-- Symbolic labels of the witness stack below the commitment pool (`W[0..45]`). -/
inductive TagV2Lab where
  | sigma (i : Fin 8)
  | a (i : Fin 8)
  | b (i : Fin 8)
  | t (i : Fin 8)
  | dummy
  | m12
  | tag (k : Fin 4)
  | idx (i : Fin 8)
  deriving DecidableEq, Repr

/-- Whether a witness stack label holds a public key (`A_i` or `B_i`). -/
def TagV2Lab.isPubkey : TagV2Lab → Bool
  | .a _ | .b _ => true
  | _ => false

/-- The 34-item stack `below` remaining after the pick phase consumes `Idx(0..7)` and `Tag(0..3)`
(bottom-first order, matching `tags_v2.rs` after step 3). -/
def tagV2BelowAfterPick : List TagV2Lab := [
  .sigma 7, .b 7, .sigma 6, .b 6, .sigma 5, .b 5, .dummy,
  .sigma 4, .sigma 3, .sigma 2, .sigma 1, .sigma 0,
  .t 0, .t 1, .t 2, .t 3, .t 4, .t 5, .t 6, .m12,
  .b 4, .b 3, .b 2, .b 1, .b 0,
  .a 0, .a 1, .a 2, .a 3, .a 4, .a 5, .a 6, .t 7, .a 7
]

theorem tagV2BelowAfterPick_length : tagV2BelowAfterPick.length = 34 := rfl

/-- Bottom-indexed position of `Sigma(i)` in `tagV2BelowAfterPick`. -/
def tagV2PosSigma (i : Fin 8) : ℕ :=
  match i.val with
  | 0 => 11 | 1 => 10 | 2 => 9 | 3 => 8 | 4 => 7 | 5 => 4 | 6 => 2 | _ => 0

/-- Bottom-indexed position of `T(i)` in `tagV2BelowAfterPick`. -/
def tagV2PosT (i : Fin 8) : ℕ :=
  if i.val < 7 then 12 + i.val else 32

/-- Bottom-indexed position of `A(i)` in `tagV2BelowAfterPick`. -/
def tagV2PosA (i : Fin 8) : ℕ :=
  if i.val < 7 then 25 + i.val else 33

/-- Bottom-indexed position of `B(i)` in `tagV2BelowAfterPick`. -/
def tagV2PosB (i : Fin 8) : ℕ :=
  match i.val with
  | 0 => 24 | 1 => 23 | 2 => 22 | 3 => 21 | 4 => 20 | 5 => 5 | 6 => 3 | _ => 1

theorem tagV2BelowAfterPick_positions :
    ∀ i : Fin 8,
      tagV2BelowAfterPick[tagV2PosSigma i]? = some (.sigma i) ∧
      tagV2BelowAfterPick[tagV2PosT i]? = some (.t i) ∧
      tagV2BelowAfterPick[tagV2PosA i]? = some (.a i) ∧
      tagV2BelowAfterPick[tagV2PosB i]? = some (.b i) := by
  decide

/-! ### Dual-bank pool prefix and `Opt2212f` pick phase (113 bytes, 65 ops) -/

/-- Dual-bank commitment pool: `OP_IF <41 rev bank0> OP_ELSE <41 rev bank1> OP_ENDIF <73 rev shared>`. -/
def tagV2DualBankPool (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray) :
    ByteArray :=
  dualBankIfElse
    ((List.finRange 41).reverse.map bank0)
    ((List.finRange 41).reverse.map bank1) ++
  segwitPushComs shared

/-- One opening commitment lookup: `OP_ROLL <d> OP_PICK OP_HASH160 OP_EQUALVERIFY`. -/
def tagV2OpenCheck (d : ℕ) : ByteArray :=
  ByteArray.mk #[OP_ROLL] ++ encodeSmallInt d ++
  ByteArray.mk #[OP_PICK, OP_HASH160, OP_EQUALVERIFY]

/-- One tag commitment lookup: `OP_ROLL <d> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY`. -/
def tagV2TagCheck (d : ℕ) : ByteArray :=
  ByteArray.mk #[OP_ROLL] ++ encodeSmallInt d ++
  ByteArray.mk #[OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY]

/-- Pair 0 (`Idx(0)`, `Idx(1)`): `2DUP`, open 1 (`d=150`), open 0 (`d=147`), `SUB ABS`. -/
def tagV2Pair0 : ByteArray :=
  encodeSmallInt 114 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 115 ++ ByteArray.mk #[OP_ROLL, OP_2DUP] ++
  tagV2OpenCheck 150 ++ tagV2OpenCheck 147 ++
  ByteArray.mk #[OP_SUB, OP_ABS]

/-- Fused 2+1 (`Idx(2..4)`): `3DUP`, open 4 (`151`), open 3 (`148`), open 2 (`145`),
immediate `tag(0)` (`119`), `SUB ABS`. -/
def tagV2Fused21 : ByteArray :=
  encodeSmallInt 113 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 114 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 115 ++ ByteArray.mk #[OP_ROLL, OP_3DUP] ++
  tagV2OpenCheck 151 ++ tagV2OpenCheck 148 ++ tagV2OpenCheck 145 ++
  tagV2TagCheck 119 ++
  ByteArray.mk #[OP_SUB, OP_ABS]

/-- Pair 2 (`Idx(5)`, `Idx(6)`): `2DUP`, open 6 (`148`), open 5 (`144`), `SUB ABS`. -/
def tagV2Pair2 : ByteArray :=
  encodeSmallInt 110 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 111 ++ ByteArray.mk #[OP_ROLL, OP_2DUP] ++
  tagV2OpenCheck 148 ++ tagV2OpenCheck 144 ++
  ByteArray.mk #[OP_SUB, OP_ABS]

/-- Free position 7 (`Idx(7)`): open 7 (`145`). -/
def tagV2Free7 : ByteArray :=
  encodeSmallInt 109 ++ ByteArray.mk #[OP_ROLL] ++ tagV2OpenCheck 145

/-- Deferred tags `tag(1)` (`111`), `tag(2)` (`109`), `tag(3)` (`107`). -/
def tagV2DeferredTags : ByteArray :=
  tagV2TagCheck 111 ++ tagV2TagCheck 109 ++ tagV2TagCheck 107

/-- Complete 113-byte `Opt2212f` pick phase. -/
def tagV2PickPhase : ByteArray :=
  concatBytes [tagV2Pair0, tagV2Fused21, tagV2Pair2, tagV2Free7, tagV2DeferredTags]

/-! ### Parameterized star-topology gates (`0..7`), hub `D_8`, and full script -/

/-- Raw target pool parity indicator `limits i + b_pos i - 34` for gate `i`. -/
def tagV2GateRaw (limits : Fin 8 → ℕ) (i : Fin 8) : ℕ :=
  limits i + tagV2PosB i - 34

/-- Whether gate `i` pushes `Sigma(i)` before `T(i)` (to adjust stack height by 1 for odd `raw`). -/
def tagV2GateSigmaFirst (limits : Fin 8 → ℕ) (i : Fin 8) : Bool :=
  (tagV2GateRaw limits i % 2) == 1

/-- Remaining pool size at gate `i` (always even). -/
def tagV2GatePool (limits : Fin 8 → ℕ) (i : Fin 8) : ℕ :=
  tagV2GateRaw limits i - tagV2GateRaw limits i % 2

/-- Pool size entering gate `i` (`102` for gate `0`, `tagV2GatePool limits (i - 1)` for `i > 0`). -/
def tagV2GatePrevPool (limits : Fin 8 → ℕ) (i : Fin 8) : ℕ :=
  if h : i.val = 0 then 102
  else tagV2GatePool limits ⟨i.val - 1, by omega⟩

/-- Number of `OP_2DROP` instructions emitted immediately before gate `i`. -/
def tagV2GateDrops (limits : Fin 8 → ℕ) (i : Fin 8) : ℕ :=
  (tagV2GatePrevPool limits i - tagV2GatePool limits i) / 2

/-- Depth of `Sigma(i)` at the start of gate `i` (top = 0). -/
def tagV2GateDepthSigma (limits : Fin 8 → ℕ) (i : Fin 8) : ℕ :=
  tagV2GatePool limits i + 33 - tagV2PosSigma i

/-- Depth of `T(i)` right before `starSizePickCheck` in gate `i`. -/
def tagV2GateDepthT (limits : Fin 8 → ℕ) (i : Fin 8) : ℕ :=
  (if tagV2GateSigmaFirst limits i then 1 else 0) + tagV2GatePool limits i + 33 - tagV2PosT i

/-- Depth of `A(i)` right before `<d_a> OP_PICK OP_CHECKSIGVERIFY` (with `Sigma(i)` on top). -/
def tagV2GateDepthA (limits : Fin 8 → ℕ) (i : Fin 8) : ℕ :=
  1 + tagV2GatePool limits i + 33 - tagV2PosA i

/-- Gate `i` instructions strictly before its `OP_CODESEPARATOR` (for `i = 7`, includes the
final pool `OP_2DROP`s right before the hub separator). -/
def tagV2GateSegment (limits : Fin 8 → ℕ) (i : Fin 8) : ByteArray :=
  let core :=
    segwitDropPool (2 * tagV2GateDrops limits i) ++
    starGate (tagV2GateSigmaFirst limits i)
      (tagV2GateDepthSigma limits i)
      (tagV2GateDepthT limits i)
      (tagV2GateDepthA limits i)
  if i.val < 7 then
    core ++ ByteArray.mk #[OP_CODESEPARATOR]
  else
    core ++ segwitDropPool (tagV2GatePool limits i) ++ ByteArray.mk #[OP_CODESEPARATOR]

/-- Concatenation of gate segments `start ≤ i < stop`. -/
def tagV2GatesRange (limits : Fin 8 → ℕ) (start stop : ℕ) : ByteArray :=
  concatBytes (((List.finRange 8).filter fun i => start ≤ i.val && i.val < stop).map
    (tagV2GateSegment limits))

/-- Concatenation of gate segments `start .. 7`. -/
def tagV2GatesFrom (limits : Fin 8 → ℕ) (start : ℕ) : ByteArray :=
  tagV2GatesRange limits start 8

/-- Star Hub `D_8` check opcodes (immediately after the 8th `OP_CODESEPARATOR`, before `<pad>`):
`OP_CHECKSIGVERIFY OP_12 OP_CHECKMULTISIGVERIFY OP_CHECKSIGVERIFY OP_CHECKSIGVERIFY OP_CHECKSIGVERIFY`. -/
def tagV2HubBody : ByteArray :=
  starChecksigBatch 1 ++ starNumCmsv 12 ++ starChecksigBatch 3

/-- Complete constant body between the pool pushes and trailing `<pad>` (`282` bytes for
`tagV2D80`, `tagV2D88`, and `tagV2DTest`). -/
def tagV2Body (limits : Fin 8 → ℕ) : ByteArray :=
  tagV2PickPhase ++ tagV2GatesFrom limits 0 ++ tagV2HubBody

/-- Exact SegWit v0 witness script for `tags-80-v2` / `tags-88-v2` (byte-for-byte identical
to `src/tags_v2.rs::build_script` and `src/proven.rs::tags_v2_script`). -/
def tagV2Script (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ := tagV2D80) : ByteArray :=
  starOwnerPrefix pub ++ tagV2DualBankPool shared bank0 bank1 ++ tagV2Body limits ++ encodePush pad

theorem tagV2HubBody_append_pad (pad : ByteArray) :
    tagV2HubBody ++ encodePush pad = starHub 1 12 3 pad := rfl

/-! ### Post-`OP_CODESEPARATOR` script slices (`tagV2CodeAfterSep`) -/

/-- Exact BIP-143 `scriptCode` slice of `tagV2Script` after the `k`-th `OP_CODESEPARATOR`
(`k = 0`: full script `D_0`; `k = 1..7`: after gate `k - 1`'s separator `D_k`;
`k = 8`: after the hub separator `D_8`, i.e. `starHub 1 12 3 pad`). -/
def tagV2CodeAfterSep (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ) (k : Fin 9) : ByteArray :=
  if k.val = 0 then
    tagV2Script shared bank0 bank1 pub pad limits
  else
    tagV2GatesFrom limits k.val ++ starHub 1 12 3 pad

theorem tagV2CodeAfterSep_zero (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ) :
    tagV2CodeAfterSep shared bank0 bank1 pub pad limits 0 =
      tagV2Script shared bank0 bank1 pub pad limits := by
  simp [tagV2CodeAfterSep]

theorem tagV2CodeAfterSep_last (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ) :
    tagV2CodeAfterSep shared bank0 bank1 pub pad limits (Fin.last 8) =
      starHub 1 12 3 pad := by
  have hnil : tagV2GatesFrom limits 8 = ByteArray.empty := by
    unfold tagV2GatesFrom tagV2GatesRange
    have hfilt : (List.finRange 8).filter (fun i => decide (8 ≤ i.val) && decide (i.val < 8)) = [] := by
      decide
    rw [hfilt]; rfl
  simp only [tagV2CodeAfterSep, Fin.val_last, show (8 : ℕ) ≠ 0 by omega, ↓reduceIte, hnil]
  apply byteArray_eq_of_data_eq; simp

/-- Byte offset of the first byte immediately after the `k`-th `OP_CODESEPARATOR` in `tagV2Script`. -/
def tagV2SepOffset (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub : ByteArray) (limits : Fin 8 → ℕ) (k : Fin 9) : ℕ :=
  if k.val = 0 then 0
  else
    (starOwnerPrefix pub).size +
    (tagV2DualBankPool shared bank0 bank1).size +
    tagV2PickPhase.size +
    (tagV2GatesRange limits 0 k.val).size

private theorem tagV2GatesFrom_split_at (limits : Fin 8 → ℕ) (k : ℕ) (hk : k ≤ 8) :
    tagV2GatesFrom limits 0 = tagV2GatesRange limits 0 k ++ tagV2GatesFrom limits k := by
  unfold tagV2GatesFrom tagV2GatesRange
  rw [← concatBytes_append, ← List.map_append]
  congr 2
  have hall : ∀ m ≤ 8,
      (List.finRange 8).filter (fun i => decide (0 ≤ i.val) && decide (i.val < 8)) =
        (List.finRange 8).filter (fun i => decide (0 ≤ i.val) && decide (i.val < m)) ++
        (List.finRange 8).filter (fun i => decide (m ≤ i.val) && decide (i.val < 8)) := by
    decide
  exact hall k hk

/-- Extracting `tagV2Script` starting at `tagV2SepOffset ... k` yields `tagV2CodeAfterSep ... k`. -/
theorem tagV2Script_extract_sep (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ) (k : Fin 9) :
    (tagV2Script shared bank0 bank1 pub pad limits).extract
        (tagV2SepOffset shared bank0 bank1 pub limits k)
        (tagV2Script shared bank0 bank1 pub pad limits).size =
      tagV2CodeAfterSep shared bank0 bank1 pub pad limits k := by
  by_cases h0 : k.val = 0
  · simp [tagV2SepOffset, tagV2CodeAfterSep, h0]
  · have hk8 : k.val ≤ 8 := by omega
    have hsplit : tagV2Script shared bank0 bank1 pub pad limits =
        (starOwnerPrefix pub ++ tagV2DualBankPool shared bank0 bank1 ++ tagV2PickPhase ++
          tagV2GatesRange limits 0 k.val) ++
        (tagV2GatesFrom limits k.val ++ starHub 1 12 3 pad) := by
      unfold tagV2Script tagV2Body
      rw [tagV2GatesFrom_split_at limits k.val hk8]
      rw [← tagV2HubBody_append_pad pad]
      apply byteArray_eq_of_data_eq
      simp [ByteArray.data_append]
    have hpref_sz :
        (starOwnerPrefix pub ++ tagV2DualBankPool shared bank0 bank1 ++ tagV2PickPhase ++
          tagV2GatesRange limits 0 k.val).size =
        tagV2SepOffset shared bank0 bank1 pub limits k := by
      simp only [tagV2SepOffset, h0, ↓reduceIte, ByteArray.size_append]
    rw [tagV2CodeAfterSep, ite_eq_right h0, ← hpref_sz]
    conv_lhs => rw [hsplit]
    exact byteArray_extract_suffix_append _ _

/-! ### Deterministic witness-stack layout (`48` payload items / `49` wire items)

Wire order (bottom-first, `W[0..48]` where `W[48] = witnessScript`):
* `W[0..5]`: `Sigma_7, B_7, Sigma_6, B_6, Sigma_5, B_5`
* `W[6]`: `Dummy` (`""`)
* `W[7..11]`: `Sigma_4, Sigma_3, Sigma_2, Sigma_1, Sigma_0`
* `W[12..18]`: `T_0, T_1, T_2, T_3, T_4, T_5, T_6`
* `W[19]`: `M12` (`encodeNum 12`)
* `W[20..24]`: `B_4, B_3, B_2, B_1, B_0`
* `W[25..29]`: `A_0, A_1, A_2, A_3, A_4`
* `W[30..33]`: `Tag_3, Tag_2, Tag_1, Tag_0`
* `W[34..37]`: `A_5, A_6, T_7, A_7`
* `W[38..45]`: `Idx_7, Idx_6, Idx_5, Idx_4, Idx_3, Idx_2, Idx_1, Idx_0`
* `W[46]`: `branch_sel` (`[0x01]` for IF / Bank 0, `[]` for ELSE / Bank 1)
* `W[47]`: `owner_sig`
* `W[48]`: `witnessScript`

Top-first payload stack `w = wire.dropLast.reverse` (`w.length = 48`, `w[k] = W[47 - k]`). -/

/-- Build the bottom-first 48-item witness payload (matching `tags_v2.rs::assemble_witness`). -/
def mkTagV2WirePayload (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 8 → ByteArray) : List ByteArray :=
  [ Sigma 7, B 7, Sigma 6, B 6, Sigma 5, B 5, ByteArray.empty,
    Sigma 4, Sigma 3, Sigma 2, Sigma 1, Sigma 0,
    T 0, T 1, T 2, T 3, T 4, T 5, T 6, encodeNum 12,
    B 4, B 3, B 2, B 1, B 0,
    A 0, A 1, A 2, A 3, A 4,
    tags 3, tags 2, tags 1, tags 0,
    A 5, A 6, T 7, A 7,
    encodeNum (wNums 7 : ℤ), encodeNum (wNums 6 : ℤ), encodeNum (wNums 5 : ℤ),
    encodeNum (wNums 4 : ℤ), encodeNum (wNums 3 : ℤ), encodeNum (wNums 2 : ℤ),
    encodeNum (wNums 1 : ℤ), encodeNum (wNums 0 : ℤ),
    branchSel, ownerSig ]

/-- Top-first 48-item SegWit v0 evaluation stack `w` for `tags-80-v2` / `tags-88-v2`. -/
def mkTagV2Witness (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 8 → ByteArray) : List ByteArray :=
  (mkTagV2WirePayload ownerSig branchSel wNums tags Sigma B A T).reverse

/-- Bottom-first 49-item wire witness (`48` payload items ++ `[witnessScript]`). -/
def mkTagV2WireWitness (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 8 → ByteArray) (sc : ByteArray) : List ByteArray :=
  mkTagV2WirePayload ownerSig branchSel wNums tags Sigma B A T ++ [sc]

theorem mkTagV2WirePayload_length (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 8 → ByteArray) :
    (mkTagV2WirePayload ownerSig branchSel wNums tags Sigma B A T).length = 48 := rfl

theorem mkTagV2Witness_length (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 8 → ByteArray) :
    (mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T).length = 48 := rfl

theorem mkTagV2WireWitness_length (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 8 → ByteArray) (sc : ByteArray) :
    (mkTagV2WireWitness ownerSig branchSel wNums tags Sigma B A T sc).length = 49 := rfl

/-- Top-first stack accessors for a 48-item `tags-80-v2` payload witness `w`. -/
def tagV2WitOwnerSig (w : List ByteArray) : ByteArray := w.getD 0 ByteArray.empty
def tagV2WitBranch (w : List ByteArray) : ByteArray := w.getD 1 ByteArray.empty
def tagV2WitIdx (w : List ByteArray) (i : Fin 8) : ByteArray := w.getD (2 + i.val) ByteArray.empty
def tagV2WitTag (w : List ByteArray) (k : Fin 4) : ByteArray := w.getD (14 + k.val) ByteArray.empty
def tagV2WitA (w : List ByteArray) (i : Fin 8) : ByteArray :=
  w.getD (if i.val < 5 then 47 - tagV2PosA i else 43 - tagV2PosA i) ByteArray.empty
def tagV2WitT (w : List ByteArray) (i : Fin 8) : ByteArray :=
  w.getD (if i.val < 7 then 47 - tagV2PosT i else 11) ByteArray.empty
def tagV2WitB (w : List ByteArray) (i : Fin 8) : ByteArray :=
  w.getD (47 - tagV2PosB i) ByteArray.empty
def tagV2WitM12 (w : List ByteArray) : ByteArray := w.getD 28 ByteArray.empty
def tagV2WitSigma (w : List ByteArray) (i : Fin 8) : ByteArray :=
  w.getD (47 - tagV2PosSigma i) ByteArray.empty
def tagV2WitDummy (w : List ByteArray) : ByteArray := w.getD 41 ByteArray.empty

/-! ### Static consensus op counter (mirroring `src/script.rs::count_ops`) -/

/-- Count non-push ops (`op > 0x60`) plus multisig key counts (`OP_CHECKMULTISIG[VERIFY]`),
matching Bitcoin Core consensus counting and `src/script.rs::count_ops`. -/
def countOpsItemsAux : List ScriptItem → Option ℕ → ℕ
  | [], _ => 0
  | item :: rest, lastSmall =>
    let bare := item.pushData.isNone
    let opInc := if bare && item.opcode > 0x60 then 1 else 0
    let msInc :=
      if bare && (item.opcode == OP_CHECKMULTISIG || item.opcode == OP_CHECKMULTISIGVERIFY) then
        lastSmall.getD MAX_MULTISIG_KEYS
      else 0
    let nextSmall : Option ℕ :=
      if bare && OP_1 ≤ item.opcode && item.opcode ≤ OP_16 then
        some (item.opcode.toNat - 0x50)
      else none
    opInc + msInc + countOpsItemsAux rest nextSmall

/-- Final `lastSmall` state after scanning a list of parsed instructions. -/
def lastSmallAfter : List ScriptItem → Option ℕ → Option ℕ
  | [], lastSmall => lastSmall
  | item :: rest, _ =>
    let bare := item.pushData.isNone
    let nextSmall : Option ℕ :=
      if bare && OP_1 ≤ item.opcode && item.opcode ≤ OP_16 then
        some (item.opcode.toNat - 0x50)
      else none
    lastSmallAfter rest nextSmall

theorem countOpsItemsAux_append (xs ys : List ScriptItem) (s : Option ℕ) :
    countOpsItemsAux (xs ++ ys) s =
      countOpsItemsAux xs s + countOpsItemsAux ys (lastSmallAfter xs s) := by
  induction xs generalizing s with
  | nil => simp [countOpsItemsAux, lastSmallAfter]
  | cons x xs ih =>
    simp only [List.cons_append, countOpsItemsAux, lastSmallAfter, ih, Nat.add_assoc]

theorem lastSmallAfter_append (xs ys : List ScriptItem) (s : Option ℕ) :
    lastSmallAfter (xs ++ ys) s = lastSmallAfter ys (lastSmallAfter xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, lastSmallAfter, ih]

/-- Static consensus op count of a raw Bitcoin Script (`none` if unparseable). -/
def countOpsScript (script : ByteArray) : Option ℕ :=
  (parseScript script).map fun items => countOpsItemsAux items none

/-! ### Computable `[64..=73]` DER dead-zone audit for both branches -/

/-- Stack length immediately before `OP_SIZE OP_PICK` at gate `i` under branch `branchIf`. -/
def tagV2StLenAtSizePick (limits : Fin 8 → ℕ) (branchIf : Bool) (i : Fin 8) : ℕ :=
  let poolAfterPick := tagV2ActivePoolLen branchIf - tagV2Gates - tagV2Tags
  let poolAtGate := poolAfterPick - (102 - tagV2GatePool limits i)
  tagV2BelowAfterPick.length + poolAtGate + (if tagV2GateSigmaFirst limits i then 2 else 1)

/-- Whether depth `d` at `OP_SIZE OP_PICK` in gate `i` (under branch `branchIf`) lands on a
pubkey (`A_j` or `B_j`) in `tagV2BelowAfterPick`. -/
def tagV2IsPkDepth (limits : Fin 8 → ℕ) (branchIf : Bool) (i : Fin 8) (d : ℕ) : Bool :=
  let stLen := tagV2StLenAtSizePick limits branchIf i
  if d < stLen then
    let bottomIdx := stLen - 1 - d
    match tagV2BelowAfterPick[bottomIdx]? with
    | some lab => lab.isPubkey
    | none => false
  else false

/-- Number of pubkey (`A_j`/`B_j`) depths falling in the `[64..=73]` DER dead zone at gate `i`
under branch `branchIf`. -/
def tagV2GateDeadZoneHits (limits : Fin 8 → ℕ) (branchIf : Bool) (i : Fin 8) : ℕ :=
  ((List.range 10).map (· + 64)).countP (tagV2IsPkDepth limits branchIf i)

/-- Complete computable gate/dead-zone audit for window profile `limits` on branch `branchIf`:
at every gate `i : Fin 8`, verifies:
1. `0` pubkey dead-zone hits in `[64..=73]`,
2. `B_i` sits at exact depth `limits i` at `OP_SIZE OP_PICK`,
3. `targetPool` is even and monotonically reachable via `OP_2DROP`s from `prevPool`,
4. remaining pool after gate `7` is even. -/
def tagV2DeadZoneFree (limits : Fin 8 → ℕ) (branchIf : Bool) : Bool :=
  (List.finRange 8).all (fun i =>
    let stLen := tagV2StLenAtSizePick limits branchIf i
    let bDep := stLen - 1 - tagV2PosB i
    tagV2GateDeadZoneHits limits branchIf i == 0 &&
    bDep == limits i &&
    tagV2GatePool limits i ≤ tagV2GatePrevPool limits i &&
    tagV2GatePool limits i % 2 == 0 &&
    34 ≤ limits i + tagV2PosB i) &&
  (tagV2GatePool limits 7 % 2 == 0)

/-- Bridge from `tagV2GateDeadZoneHits ... = 0` to the universal hypothesis required by
`StarCore.starSizePick_dead_zone_excluded_of_pkSet`. -/
theorem tagV2IsPkDepth_eq_false_in_deadZone {limits : Fin 8 → ℕ} {branchIf : Bool} {i : Fin 8}
    (h0 : tagV2GateDeadZoneHits limits branchIf i = 0) :
    ∀ d : ℕ, 64 ≤ d → d ≤ 73 → tagV2IsPkDepth limits branchIf i d = false := by
  intro d hlo hhi
  unfold tagV2GateDeadZoneHits at h0
  have hmem : d ∈ (List.range 10).map (· + 64) := by
    apply List.mem_map.mpr
    exact ⟨d - 64, List.mem_range.mpr (by omega), by omega⟩
  have hnone := List.countP_eq_zero.mp h0 d hmem
  cases h : tagV2IsPkDepth limits branchIf i d with
  | false => rfl
  | true => exact absurd h hnone

end PQSB.Script
