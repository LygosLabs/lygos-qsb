/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Exact SegWit PQSB bytecode emitter for Lygos's `tags-80` lock (Espresso's 113-commitment
multi-position pin lock, `qsb2/p2wsh_tags.py` schedule `AllBlCllllf`, joins `422`,
`crates/lygos-qsb/src/tags.rs`), post-`OP_CODESEPARATOR` script slices (`tag113CodeAfterSep`),
deterministic witness-stack layout accessors (`tagWitNum`, `tagWitB`, `tagWitH`, `tagWitA`,
`tagWitT`, `tagWitTag`, `tagWitOrdSig`), and kernel-checked exact bytecode size/bytes theorems.
-/
module

public import PQSB.Script.SegwitBytecode

@[expose] public section

namespace PQSB.Script

/-! ### `tags-80` length vector and pick-phase bytecode (`AllBlCllllf`, joins `422`, `N = 113`) -/

/-- The 80-bit signature-length vector `D = [56, 59, 59, 59, 59, 59, 59, 59]`. -/
def tag113D80 : Fin 8 → ℕ := fun i => if i.val == 0 then 56 else 59

/-- Pin 1 (group A, positions `{0, 1, 6}`, join `w_6 - w_1 + w_0`):
`<143> OP_ROLL <119> OP_ROLL <115> OP_ROLL OP_3DUP OP_SUB OP_SUB OP_ROLL <155> OP_ROLL
OP_RIPEMD160 OP_EQUALVERIFY`. -/
def tag113Pin1 : ByteArray :=
  encodeSmallInt 143 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 119 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 115 ++ ByteArray.mk #[OP_ROLL, OP_3DUP, OP_SUB, OP_SUB, OP_ROLL] ++
  encodeSmallInt 155 ++ ByteArray.mk #[OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY]

/-- Pin 2 (group B, positions `{2, 5}`, join `|w_5 - w_2|`):
`<134> OP_ROLL <120> OP_ROLL OP_2DUP OP_SUB OP_ABS OP_ROLL <149> OP_ROLL OP_RIPEMD160
OP_EQUALVERIFY`. -/
def tag113Pin2 : ByteArray :=
  encodeSmallInt 134 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 120 ++ ByteArray.mk #[OP_ROLL, OP_2DUP, OP_SUB, OP_ABS, OP_ROLL] ++
  encodeSmallInt 149 ++ ByteArray.mk #[OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY]

/-- Pin 3 (group C, positions `{3, 4}`, join `|w_4 - w_3|`):
`<127> OP_ROLL <123> OP_ROLL OP_2DUP OP_SUB OP_ABS OP_ROLL <145> OP_ROLL OP_RIPEMD160
OP_EQUALVERIFY`. -/
def tag113Pin3 : ByteArray :=
  encodeSmallInt 127 ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt 123 ++ ByteArray.mk #[OP_ROLL, OP_2DUP, OP_SUB, OP_ABS, OP_ROLL] ++
  encodeSmallInt 145 ++ ByteArray.mk #[OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY]

/-- A pinned position lookup: `OP_ROLL <d> OP_PICK OP_HASH160 OP_EQUALVERIFY`. -/
def tag113Lookup (d : ℕ) : ByteArray :=
  ByteArray.mk #[OP_ROLL] ++ encodeSmallInt d ++
  ByteArray.mk #[OP_PICK, OP_HASH160, OP_EQUALVERIFY]

/-- The unpinned position 7 lookup: `<131> OP_ROLL OP_ROLL <132> OP_PICK OP_HASH160
OP_EQUALVERIFY`. -/
def tag113FreeLookup : ByteArray :=
  encodeSmallInt 131 ++ ByteArray.mk #[OP_ROLL, OP_ROLL] ++
  encodeSmallInt 132 ++ ByteArray.mk #[OP_PICK, OP_HASH160, OP_EQUALVERIFY]

/-- The complete 107-byte pick phase (`AllBlCllllf`, joins `422`, `N = 113`). -/
def tag113PickPhase : ByteArray :=
  concatBytes [
    tag113Pin1,
    tag113Lookup 115,
    tag113Lookup 117,
    tag113Pin2,
    tag113Lookup 120,
    tag113Pin3,
    tag113Lookup 123,
    tag113Lookup 125,
    tag113Lookup 127,
    tag113Lookup 129,
    tag113FreeLookup
  ]

/-- Prefix of `tag113Script` strictly before gate 0: 113 pushes, pick phase, 51 `OP_2DROP`s. -/
def tag113Prefix (coms : Fin 113 → ByteArray) : ByteArray :=
  segwitPushComs coms ++ tag113PickPhase ++ segwitDropPool 102

/-- Exact witness script for the 113-commitment `AllBlCllllf 422` lock (byte-for-byte identical
to `qsb2/p2wsh_tags.py:script_of` and `lygos-qsb/src/tags.rs:script_of`). -/
def tag113Script (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (limits : Fin 8 → ℕ := tag113D80) : ByteArray :=
  tag113Prefix coms ++ segwitGatesFrom limits 0 ++ segwitOrdTail pub

/-! ### Exact constant-segment byte certificates -/

/-- Exact 107 bytes emitted by `lygos-qsb/src/tags.rs:script_of` and
`qsb2/p2wsh_tags.py:script_of` for the pick phase. -/
def tag113PickPhaseExpected : ByteArray := ByteArray.mk #[
  0x02, 0x8f, 0x00, 0x7a, 0x01, 0x77, 0x7a, 0x01, 0x73, 0x7a, 0x6f, 0x94, 0x94, 0x7a, 0x02, 0x9b,
  0x00, 0x7a, 0xa6, 0x88, 0x7a, 0x01, 0x73, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x75, 0x79, 0xa9, 0x88,
  0x02, 0x86, 0x00, 0x7a, 0x01, 0x78, 0x7a, 0x6e, 0x94, 0x90, 0x7a, 0x02, 0x95, 0x00, 0x7a, 0xa6,
  0x88, 0x7a, 0x01, 0x78, 0x79, 0xa9, 0x88, 0x01, 0x7f, 0x7a, 0x01, 0x7b, 0x7a, 0x6e, 0x94, 0x90,
  0x7a, 0x02, 0x91, 0x00, 0x7a, 0xa6, 0x88, 0x7a, 0x01, 0x7b, 0x79, 0xa9, 0x88, 0x7a, 0x01, 0x7d,
  0x79, 0xa9, 0x88, 0x7a, 0x01, 0x7f, 0x79, 0xa9, 0x88, 0x7a, 0x02, 0x81, 0x00, 0x79, 0xa9, 0x88,
  0x02, 0x83, 0x00, 0x7a, 0x7a, 0x02, 0x84, 0x00, 0x79, 0xa9, 0x88
]

theorem tag113PickPhase_eq_expected : tag113PickPhase = tag113PickPhaseExpected := by
  decide +kernel

theorem tag113PickPhase_size : tag113PickPhase.size = 107 := by
  rw [tag113PickPhase_eq_expected]; decide +kernel

theorem tag113DropPool_size : (segwitDropPool 102).size = 51 := by
  decide +kernel

theorem tag113GatesD80_size : (segwitGatesFrom tag113D80 0).size = 120 := by
  decide +kernel

theorem encodePush_size_20 {b : ByteArray} (hb : b.size = 20) : (encodePush b).size = 21 := by
  have he : encodePush b = ByteArray.mk #[UInt8.ofNat 20] ++ b := by simp [encodePush, hb]
  rw [he, ByteArray.size_append, hb]
  rfl

theorem encodePush_size_33 {b : ByteArray} (hb : b.size = 33) : (encodePush b).size = 34 := by
  have he : encodePush b = ByteArray.mk #[UInt8.ofNat 33] ++ b := by simp [encodePush, hb]
  rw [he, ByteArray.size_append, hb]
  rfl

theorem concatBytes_size_sum (xs : List ByteArray) :
    (concatBytes xs).size = (xs.map ByteArray.size).sum := by
  induction xs with
  | nil => simp [concatBytes]
  | cons x xs ih =>
    rw [concatBytes_cons, ByteArray.size_append, List.map_cons, List.sum_cons, ih]

theorem segwitPushComs_size {N : ℕ} (coms : Fin N → ByteArray) (hcoms : ∀ j, (coms j).size = 20) :
    (segwitPushComs coms).size = 21 * N := by
  unfold segwitPushComs
  rw [concatBytes_size_sum, List.map_map]
  have hconst : ((List.finRange N).reverse.map (ByteArray.size ∘ fun j => encodePush (coms j))) =
      List.replicate N 21 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact encodePush_size_20 (hcoms j)
  rw [hconst, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

theorem tag113OrdTail_size {pub : ByteArray} (hpub : pub.size = 33) :
    (segwitOrdTail pub).size = 35 := by
  unfold segwitOrdTail
  rw [ByteArray.size_append, encodePush_size_33 hpub]
  rfl

/-- Every `tags-80` script built from 113 20-byte commitments and a 33-byte pubkey has exact
length 2,686 bytes (well within both the 3,600-byte standardness limit and 10,000-byte
consensus limit). -/
theorem tag113Script_size (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size = 33) :
    (tag113Script coms pub tag113D80).size = 2686 := by
  unfold tag113Script tag113Prefix
  simp only [ByteArray.size_append, segwitPushComs_size coms hcoms, tag113PickPhase_size,
    tag113DropPool_size, tag113GatesD80_size, tag113OrdTail_size hpub]

/-! ### Post-`OP_CODESEPARATOR` script slices (`tag113CodeAfterSep`) -/

/-- Exact BIP 143 `scriptCode` slice of `tag113Script` after the `k`-th `OP_CODESEPARATOR`. -/
def tag113CodeAfterSep (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (limits : Fin 8 → ℕ) (k : Fin 9) : ByteArray :=
  if k.val = 0 then
    tag113Script coms pub limits
  else
    segwitGateAfterSep ++ segwitGatesFrom limits k.val ++ segwitOrdTail pub

theorem tag113CodeAfterSep_zero (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (limits : Fin 8 → ℕ) :
    tag113CodeAfterSep coms pub limits 0 = tag113Script coms pub limits := by
  simp [tag113CodeAfterSep]

theorem tag113CodeAfterSep_succ (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (limits : Fin 8 → ℕ) (i : Fin 8) :
    tag113CodeAfterSep coms pub limits i.succ =
      segwitGateAfterSep ++ segwitGatesFrom limits (i.val + 1) ++ segwitOrdTail pub := by
  simp [tag113CodeAfterSep]

/-- Byte offset of the first byte immediately after the `k`-th `OP_CODESEPARATOR` in
`tag113Script`. -/
def tag113SepOffset (coms : Fin 113 → ByteArray) (limits : Fin 8 → ℕ) (k : Fin 9) : ℕ :=
  if h0 : k.val = 0 then 0
  else
    let i : Fin 8 := ⟨k.val - 1, by omega⟩
    (tag113Prefix coms).size +
    (segwitGatesRange limits 0 i.val).size +
    (segwitGateBeforeSep (limits i)).size + 1

/-- Extracting `tag113Script` starting at `tag113SepOffset ... k` yields
`tag113CodeAfterSep ... k`. -/
theorem tag113Script_extract_sep (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (limits : Fin 8 → ℕ) (k : Fin 9) :
    (tag113Script coms pub limits).extract (tag113SepOffset coms limits k)
        (tag113Script coms pub limits).size =
      tag113CodeAfterSep coms pub limits k := by
  by_cases h0 : k.val = 0
  · simp [tag113SepOffset, tag113CodeAfterSep, h0]
  · set i : Fin 8 := ⟨k.val - 1, by omega⟩
    have hk_eq : i.val + 1 = k.val := by simp [i]; omega
    have hsplit : tag113Script coms pub limits =
        (tag113Prefix coms ++ segwitGatesRange limits 0 i.val ++
          segwitGateBeforeSep (limits i) ++ ByteArray.mk #[OP_CODESEPARATOR]) ++
        (segwitGateAfterSep ++ segwitGatesFrom limits k.val ++ segwitOrdTail pub) := by
      unfold tag113Script
      rw [segwitGatesFrom_split limits i, hk_eq]
      unfold segwitGate
      apply byteArray_eq_of_data_eq
      simp
    have hpref_sz :
        (tag113Prefix coms ++ segwitGatesRange limits 0 i.val ++
          segwitGateBeforeSep (limits i) ++ ByteArray.mk #[OP_CODESEPARATOR]).size =
        tag113SepOffset coms limits k := by
      have hsep1 : (ByteArray.mk #[OP_CODESEPARATOR]).size = 1 := rfl
      simp only [tag113SepOffset, h0, ↓reduceDIte, ByteArray.size_append, hsep1]
      rfl
    rw [tag113CodeAfterSep, ite_eq_right h0, ← hpref_sz]
    conv_lhs => rw [hsplit]
    exact byteArray_extract_suffix_append _ _

/-! ### Deterministic witness-stack layout accessors (top-first `w : List ByteArray`, 44 items)

Wire order (bottom-first): `sig_ord, tag_0, tag_1, tag_2, [T_7, A_7, H_7, B_7, w_7], ...,
[T_0, A_0, H_0, B_0, w_0]`.
Top-first `Stack` (`w : List ByteArray`):
* Position `i : Fin 8` sits at indices `5*i .. 5*i + 4`: `[w_i, B_i, H_i, A_i, T_i]`.
* Tags sit at indices `40, 41, 42`: `tag_2` (pin 3) at `40`, `tag_1` (pin 2) at `41`,
  `tag_0` (pin 1) at `42` (`42 - k.val` for `k : Fin 3`).
* Ordinary signature `sig_ord` sits at index `43`. -/

def tagWitNum (w : List ByteArray) (i : Fin 8) : ByteArray :=
  w.getD (5 * i.val) ByteArray.empty

def tagWitB (w : List ByteArray) (i : Fin 8) : ByteArray :=
  w.getD (5 * i.val + 1) ByteArray.empty

def tagWitH (w : List ByteArray) (i : Fin 8) : ByteArray :=
  w.getD (5 * i.val + 2) ByteArray.empty

def tagWitA (w : List ByteArray) (i : Fin 8) : ByteArray :=
  w.getD (5 * i.val + 3) ByteArray.empty

def tagWitT (w : List ByteArray) (i : Fin 8) : ByteArray :=
  w.getD (5 * i.val + 4) ByteArray.empty

def tagWitTag (w : List ByteArray) (k : Fin 3) : ByteArray :=
  w.getD (42 - k.val) ByteArray.empty

def tagWitOrdSig (w : List ByteArray) : ByteArray :=
  w.getD 43 ByteArray.empty

end PQSB.Script
