/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Soundness and completeness of the 119-byte `70`-op `OP_HASH256` + `OP_SHA256` pick phases
(`N = 91, g = 4, H = 9, m = 5`) for BOTH schedules:
* **`W1a`** (`P2ad(0,1) | F21a(2,3,4) | J4i(5,6,7) | F1(8) | POP×2` — `tags-79-h256-turbo` and
  `tags-87-h256`), and
* **`W2-Opt9`** (`F1(0) | P2ad(1,2) | F21a(3,4,5) | P2ad(6,7) | F1(8) | POP×3` — `tags-85-h256`).

Proves:
* Exact block-level operational inversions and forward runs (`tagH256OpenCheck`, `tagH256TagCheck`,
  `OP_SUB OP_ABS`, `OP_SUB OP_SUB`);
* Stack-length conservation (`tagH256_pick_len : ∀ sched, TagH256PickLen sched`), gate drop/op
  accounting (`tagH256GatesFrom_len` dropping `78` pool items in `111` ops), and unconditional
  witness-length extraction (`tagH256_run_witness_len : w.length = 52`);
* Out-of-pool variable `OP_ROLL` exclusion via self-certifying `decodeNum` checkpoints,
  `m = 5` deferred-tag pool isolation (`tagH256_fixed_tag_roll_never_touches_pool`), and
  `starHub 0 15 3 pad` `CLEANSTACK` 32-byte commitment rejection (`tagH256_pick_sound`);
* Forward completeness (`tagH256_pick_run`) connecting SegWit v0 stack execution directly to
  `PQSB.tagH256PoolRun`.
-/
module

public import PQSB.Script.TagH256PickSpec
public import PQSB.Script.Tag113Pick

@[expose] public section

namespace PQSB.Script

variable {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}

local macro "th256_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident : tactic =>
  `(tactic| simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    evalOps_cons, evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_swap_and, List.cons.injEq,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ, Nat.cast_inj,
    step_roll_iff, step_pick_iff, step_hash256_h256_iff, step_sha256_h256_iff, step_equalverify_iff,
    step_2dup_iff, step_3dup_iff, step_sub_iff, step_abs_iff, $ts,*] at $h:ident)

local macro "th256_goal" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    evalOps_cons, evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_swap_and, List.cons.injEq,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ, Nat.cast_inj,
    step_roll_iff, step_pick_iff, step_hash256_h256_iff, step_sha256_h256_iff, step_equalverify_iff,
    step_2dup_iff, step_3dup_iff, step_sub_iff, step_abs_iff, $ts,*])

/-! ### Section 1: Explicit 51-item tail layout and snapshots (`W1a` & `W2-Opt9`) -/

/-- Explicit 51-item witness tail below `ownerSig` (`w.drop 1`, exact reverse of
`tagH256BelowInitial`). -/
def witH256T0 (w : List ByteArray) : List ByteArray :=
  [ tagH256WitIdx w 0, tagH256WitIdx w 1, tagH256WitIdx w 2, tagH256WitIdx w 3,
    tagH256WitIdx w 4, tagH256WitIdx w 5, tagH256WitIdx w 6, tagH256WitIdx w 7, tagH256WitIdx w 8,
    tagH256WitA w 8, tagH256WitA w 7, tagH256WitA w 6, tagH256WitA w 5, tagH256WitA w 4,
    tagH256WitTag w 0, tagH256WitTag w 1, tagH256WitTag w 2, tagH256WitTag w 3,
    tagH256WitA w 3, tagH256WitA w 2, tagH256WitA w 1, tagH256WitA w 0,
    tagH256WitB w 0, tagH256WitB w 1, tagH256WitB w 2, tagH256WitB w 3, tagH256WitB w 4,
    tagH256WitB w 5,
    tagH256WitM15 w,
    tagH256WitT w 8, tagH256WitT w 7, tagH256WitT w 6, tagH256WitT w 5, tagH256WitT w 4,
    tagH256WitT w 3, tagH256WitT w 2, tagH256WitT w 1, tagH256WitT w 0,
    tagH256WitSigma w 0, tagH256WitSigma w 1, tagH256WitSigma w 2, tagH256WitSigma w 3,
    tagH256WitSigma w 4, tagH256WitSigma w 5,
    tagH256WitDummy w,
    tagH256WitB w 6, tagH256WitSigma w 6,
    tagH256WitB w 7, tagH256WitSigma w 7,
    tagH256WitB w 8, tagH256WitSigma w 8 ]

-- `W1a` snapshots
def witW1aT1 (w : List ByteArray) : List ByteArray := (witH256T0 w).drop 2
def witW1aT2a (w : List ByteArray) : List ByteArray := (witH256T0 w).drop 5
def witW1aT2 (w : List ByteArray) : List ByteArray := (witW1aT2a w).eraseIdx 9
def witW1aT3a (w : List ByteArray) : List ByteArray := (witW1aT2 w).drop 3
def witW1aT3 (w : List ByteArray) : List ByteArray := (witW1aT3a w).eraseIdx 6
def witW1aT4 (w : List ByteArray) : List ByteArray := (witW1aT3 w).drop 1
def witW1aT5 (w : List ByteArray) : List ByteArray := (witW1aT4 w).eraseIdx 5

theorem witW1aT5_erase5 (w : List ByteArray) :
    (witW1aT5 w).eraseIdx 5 = tagH256WitAfterPick w := rfl

-- `W2-Opt9` snapshots
def witW2T1 (w : List ByteArray) : List ByteArray := (witH256T0 w).drop 1
def witW2T2 (w : List ByteArray) : List ByteArray := (witH256T0 w).drop 3
def witW2T3a (w : List ByteArray) : List ByteArray := (witH256T0 w).drop 6
def witW2T3 (w : List ByteArray) : List ByteArray := (witW2T3a w).eraseIdx 8
def witW2T4 (w : List ByteArray) : List ByteArray := (witW2T3 w).drop 2
def witW2T5 (w : List ByteArray) : List ByteArray := (witW2T4 w).drop 1
def witW2T6 (w : List ByteArray) : List ByteArray := (witW2T5 w).eraseIdx 5
def witW2T7 (w : List ByteArray) : List ByteArray := (witW2T6 w).eraseIdx 5

theorem witW2T7_erase5 (w : List ByteArray) :
    (witW2T7 w).eraseIdx 5 = tagH256WitAfterPick w := rfl

theorem list_eq_witH256 {w : List ByteArray} (hw : w.length = 52) :
    w = tagH256WitOwnerSig w :: witH256T0 w := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 52
  · have hget : w[i]? = some (w.getD i ByteArray.empty) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hget]
    interval_cases i <;> rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [witH256T0]; omega)]

theorem drop1_eq_witH256T0 {w : List ByteArray} (hw : w.length = 52) :
    w.drop 1 = witH256T0 w := by
  conv_lhs => rw [list_eq_witH256 hw]
  rfl

/-! ### Section 2: Atomic block parsing, inversions, and forward runs -/

theorem parse_tagH256OpenCheck {d : ℕ} (hd : d < 2 ^ 31) :
    parseScript (tagH256OpenCheck d) = some
      [opItem OP_ROLL, numItem d, opItem OP_PICK, opItem OP_HASH256, opItem OP_EQUALVERIFY] := by
  unfold tagH256OpenCheck
  exact parse_append' (parse_append' (parse_ops [OP_ROLL] (by decide)) (parse_num hd) rfl)
    (parse_ops [OP_PICK, OP_HASH256, OP_EQUALVERIFY] (by decide)) rfl

theorem parse_tagH256TagCheck {d : ℕ} (hd : d < 2 ^ 31) :
    parseScript (tagH256TagCheck d) = some
      [opItem OP_ROLL, numItem d, opItem OP_ROLL, opItem OP_SHA256, opItem OP_EQUALVERIFY] := by
  unfold tagH256TagCheck
  exact parse_append' (parse_append' (parse_ops [OP_ROLL] (by decide)) (parse_num hd) rfl)
    (parse_ops [OP_ROLL, OP_SHA256, OP_EQUALVERIFY] (by decide)) rfl

/-- Operational inversion for `tagH256OpenCheck dPick`. -/
theorem openCheckH256_inv {dPick : ℕ} (hlo : 1 ≤ dPick) (hhi : dPick < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tagH256OpenCheck dPick) (mkSt S n pc pb) st') :
    ∃ y R, ∃ d : ℕ, ∃ X H,
      S = y :: R ∧ decodeNum y = some (d : ℤ) ∧
      R[d]? = some X ∧ (R.eraseIdx d)[dPick - 1]? = some H ∧
      ops.hash256 H = X ∧ R.length ≤ MAX_STACK ∧
      st' = mkSt (R.eraseIdx d) (n + 4) (pc + (tagH256OpenCheck dPick).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_tagH256OpenCheck hhi)] at hrun
  obtain ⟨kP, rfl⟩ : ∃ kP, dPick = kP + 1 := ⟨dPick - 1, by omega⟩
  have hdec := decodeNum_encodeNum_nat hhi
  th256_simp [step_num_iff hhi, hdec] at hrun
  obtain ⟨y, R, rfl, d, hd, X, hX, -, hlen, -, -, H, hH, -, -, -, -, hHash, -, -, rfl⟩ := hrun
  have he := length_eraseIdx_of_getElem? hX
  simp only [Nat.add_sub_cancel]
  exact ⟨y, R, d, X, H, rfl, hd, hX, hH, hHash, by omega,
    mkSt_congr (by omega) hpc⟩

/-- Forward run for `tagH256OpenCheck dPick`. -/
theorem openCheckH256_run {dPick : ℕ} (hlo : 1 ≤ dPick) (hhi : dPick < 2 ^ 31)
    {y X H : ByteArray} {R : Stack} {n pc pb d : ℕ}
    (hd : decodeNum y = some (d : ℤ))
    (hX : R[d]? = some X) (hH : (R.eraseIdx d)[dPick - 1]? = some H)
    (hHash : ops.hash256 H = X)
    (hn : n + 4 ≤ MAX_OPS) (hlen : R.length + 1 ≤ MAX_STACK) :
    Runs ops ver script (tagH256OpenCheck dPick) (mkSt (y :: R) n pc pb)
      (mkSt (R.eraseIdx d) (n + 4) (pc + (tagH256OpenCheck dPick).size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + 1 + (encodeSmallInt dPick).size + 1 + 1 + 1, ?_⟩
  rw [runs_iff_of_parse (parse_tagH256OpenCheck hhi)]
  obtain ⟨kP, rfl⟩ : ∃ kP, dPick = kP + 1 := ⟨dPick - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hH
  have hdec := decodeNum_encodeNum_nat hhi
  have e1 := length_eraseIdx_of_getElem? hX
  th256_goal [step_num_iff hhi, hdec]
  refine ⟨d, hd, X, hX, by omega, by omega, by omega, by simp only [List.length_cons]; omega,
    H, hH, by omega, by simp only [List.length_cons]; omega, by omega,
    by simp only [List.length_cons]; omega, hHash, by omega, by omega, mkSt_congr (by omega) rfl⟩

/-- Operational inversion for `tagH256TagCheck dTag`. -/
theorem tagCheckH256_inv {dTag : ℕ} (hlo : 1 ≤ dTag) (hhi : dTag < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tagH256TagCheck dTag) (mkSt S n pc pb) st') :
    ∃ y R, ∃ d : ℕ, ∃ X tag,
      S = y :: R ∧ decodeNum y = some (d : ℤ) ∧
      R[d]? = some X ∧ (R.eraseIdx d)[dTag - 1]? = some tag ∧
      ops.sha256 tag = X ∧
      st' = mkSt ((R.eraseIdx d).eraseIdx (dTag - 1))
        (n + 4) (pc + (tagH256TagCheck dTag).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_tagH256TagCheck hhi)] at hrun
  obtain ⟨kT, rfl⟩ : ∃ kT, dTag = kT + 1 := ⟨dTag - 1, by omega⟩
  have hdec := decodeNum_encodeNum_nat hhi
  th256_simp [step_num_iff hhi, hdec] at hrun
  obtain ⟨y, R, rfl, d, hd, X, hX, -, -, -, -, tag, htag, -, -, -, -, hR, -, -, rfl⟩ := hrun
  simp only [Nat.add_sub_cancel]
  exact ⟨y, R, d, X, tag, rfl, hd, hX, htag, hR, mkSt_congr (by omega) hpc⟩

/-- Forward run for `tagH256TagCheck dTag`. -/
theorem tagCheckH256_run {dTag : ℕ} (hlo : 1 ≤ dTag) (hhi : dTag < 2 ^ 31)
    {y X tag : ByteArray} {R : Stack} {n pc pb d : ℕ}
    (hd : decodeNum y = some (d : ℤ))
    (hX : R[d]? = some X) (htag : (R.eraseIdx d)[dTag - 1]? = some tag)
    (hR : ops.sha256 tag = X)
    (hn : n + 4 ≤ MAX_OPS) (hlen : R.length + 1 ≤ MAX_STACK) :
    Runs ops ver script (tagH256TagCheck dTag) (mkSt (y :: R) n pc pb)
      (mkSt ((R.eraseIdx d).eraseIdx (dTag - 1))
        (n + 4) (pc + (tagH256TagCheck dTag).size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + 1 + (encodeSmallInt dTag).size + 1 + 1 + 1, ?_⟩
  rw [runs_iff_of_parse (parse_tagH256TagCheck hhi)]
  obtain ⟨kT, rfl⟩ : ∃ kT, dTag = kT + 1 := ⟨dTag - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at htag
  have hdec := decodeNum_encodeNum_nat hhi
  have e1 := length_eraseIdx_of_getElem? hX
  have e2 := length_eraseIdx_of_getElem? htag
  th256_goal [step_num_iff hhi, hdec]
  refine ⟨d, hd, X, hX, by omega, by omega, by omega, by simp only [List.length_cons]; omega,
    tag, htag, by omega, by simp only [List.length_cons]; omega, by omega,
    by simp only [List.length_cons]; omega, hR, by omega, by omega, mkSt_congr (by omega) rfl⟩

private theorem fixedRollH256_inv {d : ℕ} (hd : d < 2 ^ 31) {S : Stack} {n pc pb : ℕ}
    {st' : ExecState}
    (hrun : Runs ops ver script (encodeSmallInt d ++ ByteArray.mk #[OP_ROLL]) (mkSt S n pc pb) st') :
    ∃ x, S[d]? = some x ∧
      st' = mkSt (x :: S.eraseIdx d) (n + 1) (pc + (encodeSmallInt d).size + 1) pb := by
  rw [runs_iff_of_parse (parse_append' (parse_num hd) (parse_ops [OP_ROLL] (by decide)) rfl)] at hrun
  have hdec := decodeNum_encodeNum_nat hd
  th256_simp [step_num_iff hd, hdec] at hrun
  obtain ⟨-, -, x, hx, -, -, rfl⟩ := hrun
  exact ⟨x, hx, rfl⟩

private theorem fixedRollH256_run {d : ℕ} (hd : d < 2 ^ 31) {S : Stack} {x : ByteArray}
    {n pc pb : ℕ} (hx : S[d]? = some x) (hn : n + 1 ≤ MAX_OPS) (hlen : S.length + 1 ≤ MAX_STACK) :
    Runs ops ver script (encodeSmallInt d ++ ByteArray.mk #[OP_ROLL]) (mkSt S n pc pb)
      (mkSt (x :: S.eraseIdx d) (n + 1) (pc + (encodeSmallInt d).size + 1) pb) := by
  rw [show pc + (encodeSmallInt d).size + 1 =
      pc + (encodeSmallInt d ++ ByteArray.mk #[OP_ROLL]).size by
    rw [ByteArray.size_append]; change _ = _ + (_ + 1); omega]
  apply Runs.of_exists_pc
  refine ⟨pc + (encodeSmallInt d).size + 1, ?_⟩
  rw [runs_iff_of_parse (parse_append' (parse_num hd) (parse_ops [OP_ROLL] (by decide)) rfl)]
  have hdec := decodeNum_encodeNum_nat hd
  have e1 := length_eraseIdx_of_getElem? hx
  th256_goal [step_num_iff hd, hdec]
  exact ⟨by omega, hlen, x, hx, by omega, by omega, rfl⟩

private theorem subAbsH256_inv {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) (mkSt S n pc pb) st') :
    ∃ x0 x1 R a b, S = x0 :: x1 :: R ∧ decodeNum x0 = some a ∧ decodeNum x1 = some b ∧
      st' = mkSt (encodeNum (((b - a).natAbs : ℕ) : ℤ) :: R) (n + 2) (pc + 2) pb := by
  rw [runs_iff_of_parse (parse_ops [OP_SUB, OP_ABS] (by decide))] at hrun
  th256_simp [] at hrun
  obtain ⟨x0, x1, R, rfl, a, ha, b, hb, -, -, c, hc, -, -, rfl⟩ := hrun
  have hc_eq : c = b - a := decodeNum_encodeNum_eq_some hc
  subst hc_eq
  rw [int_abs_ite_eq_natAbs]
  exact ⟨x0, x1, R, a, b, rfl, ha, hb, mkSt_congr (by omega) (by omega)⟩

private theorem subAbsH256_run {x0 x1 : ByteArray} {R : Stack} {a b : ℤ} {n pc pb : ℕ}
    (ha : decodeNum x0 = some a) (hb : decodeNum x1 = some b)
    (hsub : (b - a).natAbs < 2 ^ 31)
    (hn : n + 2 ≤ MAX_OPS) (hlen : R.length + 1 ≤ MAX_STACK) :
    Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) (mkSt (x0 :: x1 :: R) n pc pb)
      (mkSt (encodeNum (((b - a).natAbs : ℕ) : ℤ) :: R) (n + 2) (pc + 2) pb) := by
  rw [runs_iff_of_parse (parse_ops [OP_SUB, OP_ABS] (by decide))]
  have hdec := decodeNum_encodeNum_int hsub
  th256_goal []
  refine ⟨a, ha, b, hb, by omega, hlen, b - a, hdec, by omega, hlen, ?_⟩
  rw [int_abs_ite_eq_natAbs]

/-- Operational inversion for `OP_SUB OP_SUB` (`W1a` Group 3 `J4i`: `[x0, x1, x2] ++ R`
→ `[encodeNum (c - b + a)] ++ R`, since `c - (b - a) = c - b + a`). -/
private theorem subSubH256_inv {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (ByteArray.mk #[OP_SUB, OP_SUB]) (mkSt S n pc pb) st') :
    ∃ x0 x1 x2 R a b c,
      S = x0 :: x1 :: x2 :: R ∧
      decodeNum x0 = some a ∧ decodeNum x1 = some b ∧ decodeNum x2 = some c ∧
      st' = mkSt (encodeNum (c - b + a) :: R) (n + 2) (pc + 2) pb := by
  rw [runs_iff_of_parse (parse_ops [OP_SUB, OP_SUB] (by decide))] at hrun
  th256_simp [] at hrun
  obtain ⟨x0, x1, R1, rfl, a, ha, b, hb, -, -, x2, R, hR1, d, hd, c, hc, -, -, rfl⟩ := hrun
  subst hR1
  have hd_eq : d = b - a := decodeNum_encodeNum_eq_some hd
  subst hd_eq
  have hcb : c - (b - a) = c - b + a := by omega
  rw [hcb]
  exact ⟨x0, x1, x2, R, a, b, c, rfl, ha, hb, hc, mkSt_congr (by omega) (by omega)⟩

/-- Forward run for `OP_SUB OP_SUB` (`W1a` Group 3 `J4i`). -/
private theorem subSubH256_run {x0 x1 x2 : ByteArray} {R : Stack} {a b c : ℤ} {n pc pb : ℕ}
    (ha : decodeNum x0 = some a) (hb : decodeNum x1 = some b) (hc : decodeNum x2 = some c)
    (hsub : (b - a).natAbs < 2 ^ 31)
    (hn : n + 2 ≤ MAX_OPS) (hlen : R.length + 2 ≤ MAX_STACK) :
    Runs ops ver script (ByteArray.mk #[OP_SUB, OP_SUB]) (mkSt (x0 :: x1 :: x2 :: R) n pc pb)
      (mkSt (encodeNum (c - b + a) :: R) (n + 2) (pc + 2) pb) := by
  rw [runs_iff_of_parse (parse_ops [OP_SUB, OP_SUB] (by decide))]
  have hdec := decodeNum_encodeNum_int hsub
  have hcb : c - (b - a) = c - b + a := by omega
  th256_goal []
  refine ⟨a, ha, b, hb, by omega, hlen, b - a, hdec, c, hc, by omega, by omega, ?_⟩
  rw [hcb]

/-! ### Section 3: Phase splitting, length conservation, and witness length `52` -/

section PhaseSplitW1a

private theorem split_w1a_g1 {st0 st : ExecState} :
    Runs ops ver script tagH256W1aGroup1 st0 st ↔
      ∃ st1 st2 st3 st4 st5,
        Runs ops ver script (encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (encodeSmallInt 92 ++ ByteArray.mk #[OP_ROLL]) st1 st2 ∧
        Runs ops ver script (ByteArray.mk #[OP_2DUP]) st2 st3 ∧
        Runs ops ver script (tagH256OpenCheck 131) st3 st4 ∧
        Runs ops ver script (tagH256OpenCheck 128) st4 st5 ∧
        Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) st5 st := by
  have hp1 : Parses (encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp2 : Parses (encodeSmallInt 92 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hpdup : Parses (ByteArray.mk #[OP_2DUP]) := parses_ops [OP_2DUP] (by decide)
  have hpo1 : Parses (tagH256OpenCheck 131) := parses_tagH256OpenCheck (by omega)
  have hpo0 : Parses (tagH256OpenCheck 128) := parses_tagH256OpenCheck (by omega)
  have hpsa : Parses (ByteArray.mk #[OP_SUB, OP_ABS]) :=
    parses_ops [OP_SUB, OP_ABS] (by decide)
  have hassoc : tagH256W1aGroup1 =
      (((((encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL]) ++
          (encodeSmallInt 92 ++ ByteArray.mk #[OP_ROLL])) ++
          ByteArray.mk #[OP_2DUP]) ++
          tagH256OpenCheck 131) ++ tagH256OpenCheck 128) ++
          ByteArray.mk #[OP_SUB, OP_ABS] := by
    unfold tagH256W1aGroup1
    apply byteArray_eq_of_data_eq
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
    rfl
  rw [hassoc, Runs.append_iff ((((hp1.append hp2).append hpdup).append hpo1).append hpo0) hpsa]
  constructor
  · rintro ⟨st5, h15, h6⟩
    rw [Runs.append_iff (((hp1.append hp2).append hpdup).append hpo1) hpo0] at h15
    obtain ⟨st4, h14, h5⟩ := h15
    rw [Runs.append_iff ((hp1.append hp2).append hpdup) hpo1] at h14
    obtain ⟨st3, h13, h4⟩ := h14
    rw [Runs.append_iff (hp1.append hp2) hpdup] at h13
    obtain ⟨st2, h12, h3⟩ := h13
    rw [Runs.append_iff hp1 hp2] at h12
    obtain ⟨st1, h1, h2⟩ := h12
    exact ⟨st1, st2, st3, st4, st5, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨st1, st2, st3, st4, st5, h1, h2, h3, h4, h5, h6⟩
    refine ⟨st5, ?_, h6⟩
    rw [Runs.append_iff (((hp1.append hp2).append hpdup).append hpo1) hpo0]
    refine ⟨st4, ?_, h5⟩
    rw [Runs.append_iff ((hp1.append hp2).append hpdup) hpo1]
    refine ⟨st3, ?_, h4⟩
    rw [Runs.append_iff (hp1.append hp2) hpdup]
    refine ⟨st2, ?_, h3⟩
    rw [Runs.append_iff hp1 hp2]
    exact ⟨st1, h1, h2⟩

private theorem split_w1a_g2 {st0 st : ExecState} :
    Runs ops ver script tagH256W1aGroup2 st0 st ↔
      ∃ st1 st2 st3 st4 st5 st6 st7 st8,
        Runs ops ver script (encodeSmallInt 90 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL]) st1 st2 ∧
        Runs ops ver script (encodeSmallInt 92 ++ ByteArray.mk #[OP_ROLL]) st2 st3 ∧
        Runs ops ver script (ByteArray.mk #[OP_3DUP]) st3 st4 ∧
        Runs ops ver script (tagH256OpenCheck 132) st4 st5 ∧
        Runs ops ver script (tagH256OpenCheck 129) st5 st6 ∧
        Runs ops ver script (tagH256OpenCheck 126) st6 st7 ∧
        Runs ops ver script (tagH256TagCheck 98) st7 st8 ∧
        Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) st8 st := by
  have hp1 : Parses (encodeSmallInt 90 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp2 : Parses (encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp3 : Parses (encodeSmallInt 92 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hpdup : Parses (ByteArray.mk #[OP_3DUP]) := parses_ops [OP_3DUP] (by decide)
  have hpo4 : Parses (tagH256OpenCheck 132) := parses_tagH256OpenCheck (by omega)
  have hpo3 : Parses (tagH256OpenCheck 129) := parses_tagH256OpenCheck (by omega)
  have hpo2 : Parses (tagH256OpenCheck 126) := parses_tagH256OpenCheck (by omega)
  have hpt0 : Parses (tagH256TagCheck 98) := parses_tagH256TagCheck (by omega)
  have hpsa : Parses (ByteArray.mk #[OP_SUB, OP_ABS]) :=
    parses_ops [OP_SUB, OP_ABS] (by decide)
  have hassoc : tagH256W1aGroup2 =
      ((((((((encodeSmallInt 90 ++ ByteArray.mk #[OP_ROLL]) ++
          (encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL])) ++
          (encodeSmallInt 92 ++ ByteArray.mk #[OP_ROLL])) ++
          ByteArray.mk #[OP_3DUP]) ++
          tagH256OpenCheck 132) ++ tagH256OpenCheck 129) ++ tagH256OpenCheck 126) ++
          tagH256TagCheck 98) ++ ByteArray.mk #[OP_SUB, OP_ABS] := by
    unfold tagH256W1aGroup2
    apply byteArray_eq_of_data_eq
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
    rfl
  rw [hassoc, Runs.append_iff
    (((((((hp1.append hp2).append hp3).append hpdup).append hpo4).append hpo3).append hpo2).append
      hpt0) hpsa]
  constructor
  · rintro ⟨st8, h18, h9⟩
    rw [Runs.append_iff
      ((((((hp1.append hp2).append hp3).append hpdup).append hpo4).append hpo3).append hpo2) hpt0]
      at h18
    obtain ⟨st7, h17, h8⟩ := h18
    rw [Runs.append_iff
      (((((hp1.append hp2).append hp3).append hpdup).append hpo4).append hpo3) hpo2] at h17
    obtain ⟨st6, h16, h7⟩ := h17
    rw [Runs.append_iff ((((hp1.append hp2).append hp3).append hpdup).append hpo4) hpo3] at h16
    obtain ⟨st5, h15, h6⟩ := h16
    rw [Runs.append_iff (((hp1.append hp2).append hp3).append hpdup) hpo4] at h15
    obtain ⟨st4, h14, h5⟩ := h15
    rw [Runs.append_iff ((hp1.append hp2).append hp3) hpdup] at h14
    obtain ⟨st3, h13, h4⟩ := h14
    rw [Runs.append_iff (hp1.append hp2) hp3] at h13
    obtain ⟨st2, h12, h3⟩ := h13
    rw [Runs.append_iff hp1 hp2] at h12
    obtain ⟨st1, h1, h2⟩ := h12
    exact ⟨st1, st2, st3, st4, st5, st6, st7, st8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨st1, st2, st3, st4, st5, st6, st7, st8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨st8, ?_, h9⟩
    rw [Runs.append_iff
      ((((((hp1.append hp2).append hp3).append hpdup).append hpo4).append hpo3).append hpo2) hpt0]
    refine ⟨st7, ?_, h8⟩
    rw [Runs.append_iff
      (((((hp1.append hp2).append hp3).append hpdup).append hpo4).append hpo3) hpo2]
    refine ⟨st6, ?_, h7⟩
    rw [Runs.append_iff ((((hp1.append hp2).append hp3).append hpdup).append hpo4) hpo3]
    refine ⟨st5, ?_, h6⟩
    rw [Runs.append_iff (((hp1.append hp2).append hp3).append hpdup) hpo4]
    refine ⟨st4, ?_, h5⟩
    rw [Runs.append_iff ((hp1.append hp2).append hp3) hpdup]
    refine ⟨st3, ?_, h4⟩
    rw [Runs.append_iff (hp1.append hp2) hp3]
    refine ⟨st2, ?_, h3⟩
    rw [Runs.append_iff hp1 hp2]
    exact ⟨st1, h1, h2⟩

private theorem split_w1a_g3 {st0 st : ExecState} :
    Runs ops ver script tagH256W1aGroup3 st0 st ↔
      ∃ st1 st2 st3 st4 st5 st6 st7 st8,
        Runs ops ver script (encodeSmallInt 87 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (encodeSmallInt 88 ++ ByteArray.mk #[OP_ROLL]) st1 st2 ∧
        Runs ops ver script (encodeSmallInt 89 ++ ByteArray.mk #[OP_ROLL]) st2 st3 ∧
        Runs ops ver script (ByteArray.mk #[OP_3DUP]) st3 st4 ∧
        Runs ops ver script (tagH256OpenCheck 131) st4 st5 ∧
        Runs ops ver script (tagH256OpenCheck 127) st5 st6 ∧
        Runs ops ver script (tagH256OpenCheck 122) st6 st7 ∧
        Runs ops ver script (ByteArray.mk #[OP_SUB, OP_SUB]) st7 st8 ∧
        Runs ops ver script (tagH256TagCheck 90) st8 st := by
  have hp1 : Parses (encodeSmallInt 87 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp2 : Parses (encodeSmallInt 88 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp3 : Parses (encodeSmallInt 89 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hpdup : Parses (ByteArray.mk #[OP_3DUP]) := parses_ops [OP_3DUP] (by decide)
  have hpo7 : Parses (tagH256OpenCheck 131) := parses_tagH256OpenCheck (by omega)
  have hpo6 : Parses (tagH256OpenCheck 127) := parses_tagH256OpenCheck (by omega)
  have hpo5 : Parses (tagH256OpenCheck 122) := parses_tagH256OpenCheck (by omega)
  have hpss : Parses (ByteArray.mk #[OP_SUB, OP_SUB]) :=
    parses_ops [OP_SUB, OP_SUB] (by decide)
  have hpt1 : Parses (tagH256TagCheck 90) := parses_tagH256TagCheck (by omega)
  have hassoc : tagH256W1aGroup3 =
      ((((((((encodeSmallInt 87 ++ ByteArray.mk #[OP_ROLL]) ++
          (encodeSmallInt 88 ++ ByteArray.mk #[OP_ROLL])) ++
          (encodeSmallInt 89 ++ ByteArray.mk #[OP_ROLL])) ++
          ByteArray.mk #[OP_3DUP]) ++
          tagH256OpenCheck 131) ++ tagH256OpenCheck 127) ++ tagH256OpenCheck 122) ++
          ByteArray.mk #[OP_SUB, OP_SUB]) ++ tagH256TagCheck 90 := by
    unfold tagH256W1aGroup3
    apply byteArray_eq_of_data_eq
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
    rfl
  rw [hassoc, Runs.append_iff
    (((((((hp1.append hp2).append hp3).append hpdup).append hpo7).append hpo6).append hpo5).append
      hpss) hpt1]
  constructor
  · rintro ⟨st8, h18, h9⟩
    rw [Runs.append_iff
      ((((((hp1.append hp2).append hp3).append hpdup).append hpo7).append hpo6).append hpo5) hpss]
      at h18
    obtain ⟨st7, h17, h8⟩ := h18
    rw [Runs.append_iff
      (((((hp1.append hp2).append hp3).append hpdup).append hpo7).append hpo6) hpo5] at h17
    obtain ⟨st6, h16, h7⟩ := h17
    rw [Runs.append_iff ((((hp1.append hp2).append hp3).append hpdup).append hpo7) hpo6] at h16
    obtain ⟨st5, h15, h6⟩ := h16
    rw [Runs.append_iff (((hp1.append hp2).append hp3).append hpdup) hpo7] at h15
    obtain ⟨st4, h14, h5⟩ := h15
    rw [Runs.append_iff ((hp1.append hp2).append hp3) hpdup] at h14
    obtain ⟨st3, h13, h4⟩ := h14
    rw [Runs.append_iff (hp1.append hp2) hp3] at h13
    obtain ⟨st2, h12, h3⟩ := h13
    rw [Runs.append_iff hp1 hp2] at h12
    obtain ⟨st1, h1, h2⟩ := h12
    exact ⟨st1, st2, st3, st4, st5, st6, st7, st8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨st1, st2, st3, st4, st5, st6, st7, st8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨st8, ?_, h9⟩
    rw [Runs.append_iff
      ((((((hp1.append hp2).append hp3).append hpdup).append hpo7).append hpo6).append hpo5) hpss]
    refine ⟨st7, ?_, h8⟩
    rw [Runs.append_iff
      (((((hp1.append hp2).append hp3).append hpdup).append hpo7).append hpo6) hpo5]
    refine ⟨st6, ?_, h7⟩
    rw [Runs.append_iff ((((hp1.append hp2).append hp3).append hpdup).append hpo7) hpo6]
    refine ⟨st5, ?_, h6⟩
    rw [Runs.append_iff (((hp1.append hp2).append hp3).append hpdup) hpo7]
    refine ⟨st4, ?_, h5⟩
    rw [Runs.append_iff ((hp1.append hp2).append hp3) hpdup]
    refine ⟨st3, ?_, h4⟩
    rw [Runs.append_iff (hp1.append hp2) hp3]
    refine ⟨st2, ?_, h3⟩
    rw [Runs.append_iff hp1 hp2]
    exact ⟨st1, h1, h2⟩

private theorem split_w1a_g4 {st0 st : ExecState} :
    Runs ops ver script tagH256W1aGroup4 st0 st ↔
      ∃ st1,
        Runs ops ver script (encodeSmallInt 83 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (tagH256OpenCheck 122) st1 st := by
  have hp1 : Parses (encodeSmallInt 83 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  unfold tagH256W1aGroup4
  exact Runs.append_iff hp1 (parses_tagH256OpenCheck (by omega))

private theorem split_w1a_def {st0 st : ExecState} :
    Runs ops ver script tagH256W1aDeferredTags st0 st ↔
      ∃ st1,
        Runs ops ver script (tagH256TagCheck 86) st0 st1 ∧
        Runs ops ver script (tagH256TagCheck 84) st1 st := by
  unfold tagH256W1aDeferredTags
  exact Runs.append_iff (parses_tagH256TagCheck (by omega)) (parses_tagH256TagCheck (by omega))

private theorem split_w1a_pick {st0 st : ExecState} :
    Runs ops ver script tagH256W1aPickPhase st0 st ↔
      ∃ st1 st2 st3 st4 st5,
        Runs ops ver script tagH256W1aGroup1 st0 st1 ∧
        Runs ops ver script tagH256W1aGroup2 st1 st2 ∧
        Runs ops ver script tagH256W1aGroup3 st2 st3 ∧
        Runs ops ver script tagH256W1aGroup4 st3 st4 ∧
        Runs ops ver script (tagH256TagCheck 86) st4 st5 ∧
        Runs ops ver script (tagH256TagCheck 84) st5 st := by
  have h1 := parses_tagH256W1aGroup1
  have h2 := parses_tagH256W1aGroup2
  have h3 := parses_tagH256W1aGroup3
  have h4 := parses_tagH256W1aGroup4
  have h5 := parses_tagH256W1aDeferredTags
  have hassoc : tagH256W1aPickPhase =
      (((tagH256W1aGroup1 ++ tagH256W1aGroup2) ++ tagH256W1aGroup3) ++ tagH256W1aGroup4) ++
        tagH256W1aDeferredTags := by
    unfold tagH256W1aPickPhase
    simp only [concatBytes_cons, concatBytes_nil, ByteArray.append_empty]
    apply byteArray_eq_of_data_eq
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
  rw [hassoc, Runs.append_iff (((h1.append h2).append h3).append h4) h5]
  constructor
  · rintro ⟨st4, h14, hdef⟩
    rw [Runs.append_iff ((h1.append h2).append h3) h4] at h14
    obtain ⟨st3, h13, hg4⟩ := h14
    rw [Runs.append_iff (h1.append h2) h3] at h13
    obtain ⟨st2, h12, hg3⟩ := h13
    rw [Runs.append_iff h1 h2] at h12
    obtain ⟨st1, hg1, hg2⟩ := h12
    obtain ⟨st5, ht2, ht3⟩ := split_w1a_def.mp hdef
    exact ⟨st1, st2, st3, st4, st5, hg1, hg2, hg3, hg4, ht2, ht3⟩
  · rintro ⟨st1, st2, st3, st4, st5, hg1, hg2, hg3, hg4, ht2, ht3⟩
    refine ⟨st4, ?_, split_w1a_def.mpr ⟨st5, ht2, ht3⟩⟩
    rw [Runs.append_iff ((h1.append h2).append h3) h4]
    refine ⟨st3, ?_, hg4⟩
    rw [Runs.append_iff (h1.append h2) h3]
    refine ⟨st2, ?_, hg3⟩
    rw [Runs.append_iff h1 h2]
    exact ⟨st1, hg1, hg2⟩

end PhaseSplitW1a

section PhaseSplitW2

private theorem split_w2_g1 {st0 st : ExecState} :
    Runs ops ver script tagH256W2Group1 st0 st ↔
      ∃ st1,
        Runs ops ver script (encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (tagH256OpenCheck 128) st1 st := by
  have hp1 : Parses (encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  unfold tagH256W2Group1
  exact Runs.append_iff hp1 (parses_tagH256OpenCheck (by omega))

private theorem split_w2_g2 {st0 st : ExecState} :
    Runs ops ver script tagH256W2Group2 st0 st ↔
      ∃ st1 st2 st3 st4 st5,
        Runs ops ver script (encodeSmallInt 90 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL]) st1 st2 ∧
        Runs ops ver script (ByteArray.mk #[OP_2DUP]) st2 st3 ∧
        Runs ops ver script (tagH256OpenCheck 130) st3 st4 ∧
        Runs ops ver script (tagH256OpenCheck 127) st4 st5 ∧
        Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) st5 st := by
  have hp1 : Parses (encodeSmallInt 90 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp2 : Parses (encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hpdup : Parses (ByteArray.mk #[OP_2DUP]) := parses_ops [OP_2DUP] (by decide)
  have hpo1 : Parses (tagH256OpenCheck 130) := parses_tagH256OpenCheck (by omega)
  have hpo0 : Parses (tagH256OpenCheck 127) := parses_tagH256OpenCheck (by omega)
  have hpsa : Parses (ByteArray.mk #[OP_SUB, OP_ABS]) :=
    parses_ops [OP_SUB, OP_ABS] (by decide)
  have hassoc : tagH256W2Group2 =
      (((((encodeSmallInt 90 ++ ByteArray.mk #[OP_ROLL]) ++
          (encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL])) ++
          ByteArray.mk #[OP_2DUP]) ++
          tagH256OpenCheck 130) ++ tagH256OpenCheck 127) ++
          ByteArray.mk #[OP_SUB, OP_ABS] := by
    unfold tagH256W2Group2
    apply byteArray_eq_of_data_eq
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
    rfl
  rw [hassoc, Runs.append_iff ((((hp1.append hp2).append hpdup).append hpo1).append hpo0) hpsa]
  constructor
  · rintro ⟨st5, h15, h6⟩
    rw [Runs.append_iff (((hp1.append hp2).append hpdup).append hpo1) hpo0] at h15
    obtain ⟨st4, h14, h5⟩ := h15
    rw [Runs.append_iff ((hp1.append hp2).append hpdup) hpo1] at h14
    obtain ⟨st3, h13, h4⟩ := h14
    rw [Runs.append_iff (hp1.append hp2) hpdup] at h13
    obtain ⟨st2, h12, h3⟩ := h13
    rw [Runs.append_iff hp1 hp2] at h12
    obtain ⟨st1, h1, h2⟩ := h12
    exact ⟨st1, st2, st3, st4, st5, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨st1, st2, st3, st4, st5, h1, h2, h3, h4, h5, h6⟩
    refine ⟨st5, ?_, h6⟩
    rw [Runs.append_iff (((hp1.append hp2).append hpdup).append hpo1) hpo0]
    refine ⟨st4, ?_, h5⟩
    rw [Runs.append_iff ((hp1.append hp2).append hpdup) hpo1]
    refine ⟨st3, ?_, h4⟩
    rw [Runs.append_iff (hp1.append hp2) hpdup]
    refine ⟨st2, ?_, h3⟩
    rw [Runs.append_iff hp1 hp2]
    exact ⟨st1, h1, h2⟩

private theorem split_w2_g3 {st0 st : ExecState} :
    Runs ops ver script tagH256W2Group3 st0 st ↔
      ∃ st1 st2 st3 st4 st5 st6 st7 st8,
        Runs ops ver script (encodeSmallInt 89 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (encodeSmallInt 90 ++ ByteArray.mk #[OP_ROLL]) st1 st2 ∧
        Runs ops ver script (encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL]) st2 st3 ∧
        Runs ops ver script (ByteArray.mk #[OP_3DUP]) st3 st4 ∧
        Runs ops ver script (tagH256OpenCheck 131) st4 st5 ∧
        Runs ops ver script (tagH256OpenCheck 128) st5 st6 ∧
        Runs ops ver script (tagH256OpenCheck 125) st6 st7 ∧
        Runs ops ver script (tagH256TagCheck 96) st7 st8 ∧
        Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) st8 st := by
  have hp1 : Parses (encodeSmallInt 89 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp2 : Parses (encodeSmallInt 90 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp3 : Parses (encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hpdup : Parses (ByteArray.mk #[OP_3DUP]) := parses_ops [OP_3DUP] (by decide)
  have hpo5 : Parses (tagH256OpenCheck 131) := parses_tagH256OpenCheck (by omega)
  have hpo4 : Parses (tagH256OpenCheck 128) := parses_tagH256OpenCheck (by omega)
  have hpo3 : Parses (tagH256OpenCheck 125) := parses_tagH256OpenCheck (by omega)
  have hpt0 : Parses (tagH256TagCheck 96) := parses_tagH256TagCheck (by omega)
  have hpsa : Parses (ByteArray.mk #[OP_SUB, OP_ABS]) :=
    parses_ops [OP_SUB, OP_ABS] (by decide)
  have hassoc : tagH256W2Group3 =
      ((((((((encodeSmallInt 89 ++ ByteArray.mk #[OP_ROLL]) ++
          (encodeSmallInt 90 ++ ByteArray.mk #[OP_ROLL])) ++
          (encodeSmallInt 91 ++ ByteArray.mk #[OP_ROLL])) ++
          ByteArray.mk #[OP_3DUP]) ++
          tagH256OpenCheck 131) ++ tagH256OpenCheck 128) ++ tagH256OpenCheck 125) ++
          tagH256TagCheck 96) ++ ByteArray.mk #[OP_SUB, OP_ABS] := by
    unfold tagH256W2Group3
    apply byteArray_eq_of_data_eq
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
    rfl
  rw [hassoc, Runs.append_iff
    (((((((hp1.append hp2).append hp3).append hpdup).append hpo5).append hpo4).append hpo3).append
      hpt0) hpsa]
  constructor
  · rintro ⟨st8, h18, h9⟩
    rw [Runs.append_iff
      ((((((hp1.append hp2).append hp3).append hpdup).append hpo5).append hpo4).append hpo3) hpt0]
      at h18
    obtain ⟨st7, h17, h8⟩ := h18
    rw [Runs.append_iff
      (((((hp1.append hp2).append hp3).append hpdup).append hpo5).append hpo4) hpo3] at h17
    obtain ⟨st6, h16, h7⟩ := h17
    rw [Runs.append_iff ((((hp1.append hp2).append hp3).append hpdup).append hpo5) hpo4] at h16
    obtain ⟨st5, h15, h6⟩ := h16
    rw [Runs.append_iff (((hp1.append hp2).append hp3).append hpdup) hpo5] at h15
    obtain ⟨st4, h14, h5⟩ := h15
    rw [Runs.append_iff ((hp1.append hp2).append hp3) hpdup] at h14
    obtain ⟨st3, h13, h4⟩ := h14
    rw [Runs.append_iff (hp1.append hp2) hp3] at h13
    obtain ⟨st2, h12, h3⟩ := h13
    rw [Runs.append_iff hp1 hp2] at h12
    obtain ⟨st1, h1, h2⟩ := h12
    exact ⟨st1, st2, st3, st4, st5, st6, st7, st8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨st1, st2, st3, st4, st5, st6, st7, st8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨st8, ?_, h9⟩
    rw [Runs.append_iff
      ((((((hp1.append hp2).append hp3).append hpdup).append hpo5).append hpo4).append hpo3) hpt0]
    refine ⟨st7, ?_, h8⟩
    rw [Runs.append_iff
      (((((hp1.append hp2).append hp3).append hpdup).append hpo5).append hpo4) hpo3]
    refine ⟨st6, ?_, h7⟩
    rw [Runs.append_iff ((((hp1.append hp2).append hp3).append hpdup).append hpo5) hpo4]
    refine ⟨st5, ?_, h6⟩
    rw [Runs.append_iff (((hp1.append hp2).append hp3).append hpdup) hpo5]
    refine ⟨st4, ?_, h5⟩
    rw [Runs.append_iff ((hp1.append hp2).append hp3) hpdup]
    refine ⟨st3, ?_, h4⟩
    rw [Runs.append_iff (hp1.append hp2) hp3]
    refine ⟨st2, ?_, h3⟩
    rw [Runs.append_iff hp1 hp2]
    exact ⟨st1, h1, h2⟩

private theorem split_w2_g4 {st0 st : ExecState} :
    Runs ops ver script tagH256W2Group4 st0 st ↔
      ∃ st1 st2 st3 st4 st5,
        Runs ops ver script (encodeSmallInt 86 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (encodeSmallInt 87 ++ ByteArray.mk #[OP_ROLL]) st1 st2 ∧
        Runs ops ver script (ByteArray.mk #[OP_2DUP]) st2 st3 ∧
        Runs ops ver script (tagH256OpenCheck 128) st3 st4 ∧
        Runs ops ver script (tagH256OpenCheck 124) st4 st5 ∧
        Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) st5 st := by
  have hp1 : Parses (encodeSmallInt 86 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp2 : Parses (encodeSmallInt 87 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hpdup : Parses (ByteArray.mk #[OP_2DUP]) := parses_ops [OP_2DUP] (by decide)
  have hpo7 : Parses (tagH256OpenCheck 128) := parses_tagH256OpenCheck (by omega)
  have hpo6 : Parses (tagH256OpenCheck 124) := parses_tagH256OpenCheck (by omega)
  have hpsa : Parses (ByteArray.mk #[OP_SUB, OP_ABS]) :=
    parses_ops [OP_SUB, OP_ABS] (by decide)
  have hassoc : tagH256W2Group4 =
      (((((encodeSmallInt 86 ++ ByteArray.mk #[OP_ROLL]) ++
          (encodeSmallInt 87 ++ ByteArray.mk #[OP_ROLL])) ++
          ByteArray.mk #[OP_2DUP]) ++
          tagH256OpenCheck 128) ++ tagH256OpenCheck 124) ++
          ByteArray.mk #[OP_SUB, OP_ABS] := by
    unfold tagH256W2Group4
    apply byteArray_eq_of_data_eq
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
    rfl
  rw [hassoc, Runs.append_iff ((((hp1.append hp2).append hpdup).append hpo7).append hpo6) hpsa]
  constructor
  · rintro ⟨st5, h15, h6⟩
    rw [Runs.append_iff (((hp1.append hp2).append hpdup).append hpo7) hpo6] at h15
    obtain ⟨st4, h14, h5⟩ := h15
    rw [Runs.append_iff ((hp1.append hp2).append hpdup) hpo7] at h14
    obtain ⟨st3, h13, h4⟩ := h14
    rw [Runs.append_iff (hp1.append hp2) hpdup] at h13
    obtain ⟨st2, h12, h3⟩ := h13
    rw [Runs.append_iff hp1 hp2] at h12
    obtain ⟨st1, h1, h2⟩ := h12
    exact ⟨st1, st2, st3, st4, st5, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨st1, st2, st3, st4, st5, h1, h2, h3, h4, h5, h6⟩
    refine ⟨st5, ?_, h6⟩
    rw [Runs.append_iff (((hp1.append hp2).append hpdup).append hpo7) hpo6]
    refine ⟨st4, ?_, h5⟩
    rw [Runs.append_iff ((hp1.append hp2).append hpdup) hpo7]
    refine ⟨st3, ?_, h4⟩
    rw [Runs.append_iff (hp1.append hp2) hpdup]
    refine ⟨st2, ?_, h3⟩
    rw [Runs.append_iff hp1 hp2]
    exact ⟨st1, h1, h2⟩

private theorem split_w2_g5 {st0 st : ExecState} :
    Runs ops ver script tagH256W2Group5 st0 st ↔
      ∃ st1,
        Runs ops ver script (encodeSmallInt 85 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (tagH256OpenCheck 125) st1 st := by
  have hp1 : Parses (encodeSmallInt 85 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  unfold tagH256W2Group5
  exact Runs.append_iff hp1 (parses_tagH256OpenCheck (by omega))

private theorem split_w2_def {st0 st : ExecState} :
    Runs ops ver script tagH256W2DeferredTags st0 st ↔
      ∃ st1 st2,
        Runs ops ver script (tagH256TagCheck 88) st0 st1 ∧
        Runs ops ver script (tagH256TagCheck 86) st1 st2 ∧
        Runs ops ver script (tagH256TagCheck 84) st2 st := by
  have h1 := parses_tagH256TagCheck (d := 88) (by omega)
  have h2 := parses_tagH256TagCheck (d := 86) (by omega)
  have h3 := parses_tagH256TagCheck (d := 84) (by omega)
  unfold tagH256W2DeferredTags
  rw [Runs.append_iff (h1.append h2) h3]
  constructor
  · rintro ⟨st2, h12, ht3⟩
    rw [Runs.append_iff h1 h2] at h12
    obtain ⟨st1, ht1, ht2⟩ := h12
    exact ⟨st1, st2, ht1, ht2, ht3⟩
  · rintro ⟨st1, st2, ht1, ht2, ht3⟩
    exact ⟨st2, (Runs.append_iff h1 h2).mpr ⟨st1, ht1, ht2⟩, ht3⟩

private theorem split_w2_pick {st0 st : ExecState} :
    Runs ops ver script tagH256W2PickPhase st0 st ↔
      ∃ st1 st2 st3 st4 st5 st6 st7,
        Runs ops ver script tagH256W2Group1 st0 st1 ∧
        Runs ops ver script tagH256W2Group2 st1 st2 ∧
        Runs ops ver script tagH256W2Group3 st2 st3 ∧
        Runs ops ver script tagH256W2Group4 st3 st4 ∧
        Runs ops ver script tagH256W2Group5 st4 st5 ∧
        Runs ops ver script (tagH256TagCheck 88) st5 st6 ∧
        Runs ops ver script (tagH256TagCheck 86) st6 st7 ∧
        Runs ops ver script (tagH256TagCheck 84) st7 st := by
  have h1 := parses_tagH256W2Group1
  have h2 := parses_tagH256W2Group2
  have h3 := parses_tagH256W2Group3
  have h4 := parses_tagH256W2Group4
  have h5 := parses_tagH256W2Group5
  have h6 := parses_tagH256W2DeferredTags
  have hassoc : tagH256W2PickPhase =
      ((((tagH256W2Group1 ++ tagH256W2Group2) ++ tagH256W2Group3) ++ tagH256W2Group4) ++
        tagH256W2Group5) ++ tagH256W2DeferredTags := by
    unfold tagH256W2PickPhase
    simp only [concatBytes_cons, concatBytes_nil, ByteArray.append_empty]
    apply byteArray_eq_of_data_eq
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
  rw [hassoc, Runs.append_iff ((((h1.append h2).append h3).append h4).append h5) h6]
  constructor
  · rintro ⟨st5, h15, hdef⟩
    rw [Runs.append_iff (((h1.append h2).append h3).append h4) h5] at h15
    obtain ⟨st4, h14, hg5⟩ := h15
    rw [Runs.append_iff ((h1.append h2).append h3) h4] at h14
    obtain ⟨st3, h13, hg4⟩ := h14
    rw [Runs.append_iff (h1.append h2) h3] at h13
    obtain ⟨st2, h12, hg3⟩ := h13
    rw [Runs.append_iff h1 h2] at h12
    obtain ⟨st1, hg1, hg2⟩ := h12
    obtain ⟨st6, st7, ht1, ht2, ht3⟩ := split_w2_def.mp hdef
    exact ⟨st1, st2, st3, st4, st5, st6, st7, hg1, hg2, hg3, hg4, hg5, ht1, ht2, ht3⟩
  · rintro ⟨st1, st2, st3, st4, st5, st6, st7, hg1, hg2, hg3, hg4, hg5, ht1, ht2, ht3⟩
    refine ⟨st5, ?_, split_w2_def.mpr ⟨st6, st7, ht1, ht2, ht3⟩⟩
    rw [Runs.append_iff (((h1.append h2).append h3).append h4) h5]
    refine ⟨st4, ?_, hg5⟩
    rw [Runs.append_iff ((h1.append h2).append h3) h4]
    refine ⟨st3, ?_, hg4⟩
    rw [Runs.append_iff (h1.append h2) h3]
    refine ⟨st2, ?_, hg3⟩
    rw [Runs.append_iff h1 h2]
    exact ⟨st1, hg1, hg2⟩

end PhaseSplitW2

/-! ### Stack-length conservation (`tagH256_pick_len`, `tagH256GatesFrom_len`, `tagH256_run_witness_len`) -/

private theorem p2ad_len {d1 d2 o1 o2 : ℕ}
    (hd1 : d1 < 2 ^ 31) (hd2 : d2 < 2 ^ 31)
    (ho1 : 1 ≤ o1) (ho1' : o1 < 2 ^ 31) (ho2 : 1 ≤ o2) (ho2' : o2 < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st1 st2 st3 st4 st5 st' : ExecState}
    (h1 : Runs ops ver script (encodeSmallInt d1 ++ ByteArray.mk #[OP_ROLL]) (mkSt S n pc pb) st1)
    (h2 : Runs ops ver script (encodeSmallInt d2 ++ ByteArray.mk #[OP_ROLL]) st1 st2)
    (h3 : Runs ops ver script (ByteArray.mk #[OP_2DUP]) st2 st3)
    (h4 : Runs ops ver script (tagH256OpenCheck o1) st3 st4)
    (h5 : Runs ops ver script (tagH256OpenCheck o2) st4 st5)
    (h6 : Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) st5 st') :
    ∃ S' pc', st' = mkSt S' (n + 13) pc' pb ∧ S'.length + 3 = S.length := by
  obtain ⟨x0, hx0, rfl⟩ := fixedRollH256_inv hd1 h1
  obtain ⟨x1, hx1, rfl⟩ := fixedRollH256_inv hd2 h2
  rw [runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))] at h3
  th256_simp [] at h3
  obtain ⟨w1, R2, hR2, -, -, rfl⟩ := h3
  obtain ⟨y1, R1, w1', X1, H1, hS3, -, hX1, -, -, -, rfl⟩ := openCheckH256_inv ho1 ho1' h4
  obtain ⟨y0, R0, w0, X0, H0, hS4, -, hX0, -, -, -, rfl⟩ := openCheckH256_inv ho2 ho2' h5
  obtain ⟨z0, z1, R5, _, _, hS5, -, -, rfl⟩ := subAbsH256_inv h6
  have e1 := length_eraseIdx_of_getElem? hx0
  have e2 := length_eraseIdx_of_getElem? hx1
  have e3 := length_eraseIdx_of_getElem? hX1
  have e4 := length_eraseIdx_of_getElem? hX0
  have hl2 := congrArg List.length hR2
  have hl3 := congrArg List.length hS3
  have hl4 := congrArg List.length hS4
  have hl5 := congrArg List.length hS5
  simp only [List.length_cons] at hl2 hl3 hl4 hl5 e2
  exact ⟨_, _, mkSt_congr (by omega) rfl, by simp only [List.length_cons]; omega⟩

private theorem f21a_len {d1 d2 d3 o1 o2 o3 dt : ℕ}
    (hd1 : d1 < 2 ^ 31) (hd2 : d2 < 2 ^ 31) (hd3 : d3 < 2 ^ 31)
    (ho1 : 1 ≤ o1) (ho1' : o1 < 2 ^ 31) (ho2 : 1 ≤ o2) (ho2' : o2 < 2 ^ 31)
    (ho3 : 1 ≤ o3) (ho3' : o3 < 2 ^ 31) (hdt : 1 ≤ dt) (hdt' : dt < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st1 st2 st3 st4 st5 st6 st7 st8 st' : ExecState}
    (h1 : Runs ops ver script (encodeSmallInt d1 ++ ByteArray.mk #[OP_ROLL]) (mkSt S n pc pb) st1)
    (h2 : Runs ops ver script (encodeSmallInt d2 ++ ByteArray.mk #[OP_ROLL]) st1 st2)
    (h3 : Runs ops ver script (encodeSmallInt d3 ++ ByteArray.mk #[OP_ROLL]) st2 st3)
    (h4 : Runs ops ver script (ByteArray.mk #[OP_3DUP]) st3 st4)
    (h5 : Runs ops ver script (tagH256OpenCheck o1) st4 st5)
    (h6 : Runs ops ver script (tagH256OpenCheck o2) st5 st6)
    (h7 : Runs ops ver script (tagH256OpenCheck o3) st6 st7)
    (h8 : Runs ops ver script (tagH256TagCheck dt) st7 st8)
    (h9 : Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) st8 st') :
    ∃ S' pc', st' = mkSt S' (n + 22) pc' pb ∧ S'.length + 7 = S.length := by
  obtain ⟨x2, hx2, rfl⟩ := fixedRollH256_inv hd1 h1
  obtain ⟨x3, hx3, rfl⟩ := fixedRollH256_inv hd2 h2
  obtain ⟨x4, hx4, rfl⟩ := fixedRollH256_inv hd3 h3
  rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
  th256_simp [] at h4
  obtain ⟨w1, w2, R3, hR3, -, -, rfl⟩ := h4
  obtain ⟨y4, R4, w4, X4, H4, hS4, -, hX4, -, -, -, rfl⟩ := openCheckH256_inv ho1 ho1' h5
  obtain ⟨y3, R5, w3, X3, H3, hS5, -, hX3, -, -, -, rfl⟩ := openCheckH256_inv ho2 ho2' h6
  obtain ⟨y2, R6, w2', X2, H2, hS6, -, hX2, -, -, -, rfl⟩ := openCheckH256_inv ho3 ho3' h7
  obtain ⟨yt, R7, wt, Xt, tag0, hS7, -, hXt, htag0, -, rfl⟩ := tagCheckH256_inv hdt hdt' h8
  obtain ⟨z0, z1, R8, _, _, hS8, -, -, rfl⟩ := subAbsH256_inv h9
  have e1 := length_eraseIdx_of_getElem? hx2
  have e2 := length_eraseIdx_of_getElem? hx3
  have e3 := length_eraseIdx_of_getElem? hx4
  have e4 := length_eraseIdx_of_getElem? hX4
  have e5 := length_eraseIdx_of_getElem? hX3
  have e6 := length_eraseIdx_of_getElem? hX2
  have e7 := length_eraseIdx_of_getElem? hXt
  have e8 := length_eraseIdx_of_getElem? htag0
  have hl3 := congrArg List.length hR3
  have hl4 := congrArg List.length hS4
  have hl5 := congrArg List.length hS5
  have hl6 := congrArg List.length hS6
  have hl7 := congrArg List.length hS7
  have hl8 := congrArg List.length hS8
  simp only [List.length_cons] at hl3 hl4 hl5 hl6 hl7 hl8 e2 e3
  exact ⟨_, _, mkSt_congr (by omega) rfl, by simp only [List.length_cons]; omega⟩

private theorem j4i_len {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script tagH256W1aGroup3 (mkSt S n pc pb) st') :
    ∃ S' pc', st' = mkSt S' (n + 22) pc' pb ∧ S'.length + 8 = S.length := by
  obtain ⟨st1, st2, st3, st4, st5, st6, st7, st8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    split_w1a_g3.mp hrun
  obtain ⟨x5, hx5, rfl⟩ := fixedRollH256_inv (by omega) h1
  obtain ⟨x6, hx6, rfl⟩ := fixedRollH256_inv (by omega) h2
  obtain ⟨x7, hx7, rfl⟩ := fixedRollH256_inv (by omega) h3
  rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
  th256_simp [] at h4
  obtain ⟨-, -, rfl⟩ := h4
  obtain ⟨y7, R4, w7, X7, H7, hS4, -, hX7, -, -, -, rfl⟩ := openCheckH256_inv (by omega) (by omega) h5
  obtain ⟨y6, R5, w6, X6, H6, hS5, -, hX6, -, -, -, rfl⟩ := openCheckH256_inv (by omega) (by omega) h6
  obtain ⟨y5, R6, w5, X5, H5, hS6, -, hX5, -, -, -, rfl⟩ := openCheckH256_inv (by omega) (by omega) h7
  obtain ⟨z0, z1, z2, R7, _, _, _, hS7, -, -, -, rfl⟩ := subSubH256_inv h8
  obtain ⟨yt, R8, wt, Xt, tag1, hS8, -, hXt, htag1, -, rfl⟩ := tagCheckH256_inv (by omega) (by omega) h9
  have e1 := length_eraseIdx_of_getElem? hx5
  have e2 := length_eraseIdx_of_getElem? hx6
  have e3 := length_eraseIdx_of_getElem? hx7
  have e4 := length_eraseIdx_of_getElem? hX7
  have e5 := length_eraseIdx_of_getElem? hX6
  have e6 := length_eraseIdx_of_getElem? hX5
  have e7 := length_eraseIdx_of_getElem? hXt
  have e8 := length_eraseIdx_of_getElem? htag1
  have hl4 := congrArg List.length hS4
  have hl5 := congrArg List.length hS5
  have hl6 := congrArg List.length hS6
  have hl7 := congrArg List.length hS7
  have hl8 := congrArg List.length hS8
  simp only [List.eraseIdx_cons_succ, List.length_cons] at hl4 hl5 hl6 hl7 hl8 e2 e3
  exact ⟨_, _, mkSt_congr (by omega) rfl, by omega⟩

private theorem f1_len {d1 o1 : ℕ} (hd1 : d1 < 2 ^ 31) (ho1 : 1 ≤ o1) (ho1' : o1 < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st1 st' : ExecState}
    (h1 : Runs ops ver script (encodeSmallInt d1 ++ ByteArray.mk #[OP_ROLL]) (mkSt S n pc pb) st1)
    (h2 : Runs ops ver script (tagH256OpenCheck o1) st1 st') :
    o1 + 2 ≤ S.length ∧ ∃ S' pc', st' = mkSt S' (n + 5) pc' pb ∧ S'.length + 2 = S.length := by
  obtain ⟨x, hx, rfl⟩ := fixedRollH256_inv hd1 h1
  obtain ⟨y, R, w, X, H, hS, -, hX, hH, -, -, rfl⟩ := openCheckH256_inv ho1 ho1' h2
  have e1 := length_eraseIdx_of_getElem? hx
  have e2 := length_eraseIdx_of_getElem? hX
  have hlt := (List.getElem?_eq_some_iff.mp hH).1
  have hl := congrArg List.length hS
  simp only [List.length_cons] at hl
  exact ⟨by omega, _, _, mkSt_congr (by omega) rfl, by omega⟩

private theorem tagCheckH256_len {dTag : ℕ} (hlo : 1 ≤ dTag) (hhi : dTag < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tagH256TagCheck dTag) (mkSt S n pc pb) st') :
    ∃ S' pc', st' = mkSt S' (n + 4) pc' pb ∧ S'.length + 3 = S.length := by
  obtain ⟨y, R, d, X, tag, rfl, -, hX, htag, -, rfl⟩ := tagCheckH256_inv hlo hhi hrun
  have e1 := length_eraseIdx_of_getElem? hX
  have e2 := length_eraseIdx_of_getElem? htag
  exact ⟨_, _, rfl, by simp only [List.length_cons]; omega⟩

theorem tagH256_pick_len (sched : PQSB.TagH256Schedule) : TagH256PickLen sched := by
  intro ops ver script S n pc pb st' hrun
  have hpc := hrun.pc
  cases sched with
  | w1a =>
    obtain ⟨st1, st2, st3, st4, st5, hg1, hg2, hg3, hg4, ht2, ht3⟩ := split_w1a_pick.mp hrun
    obtain ⟨a1, a2, a3, a4, a5, ha1, ha2, ha3, ha4, ha5, ha6⟩ := split_w1a_g1.mp hg1
    obtain ⟨S1, pc1, rfl, hl1⟩ :=
      p2ad_len (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ha1 ha2 ha3 ha4 ha5 ha6
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ :=
      split_w1a_g2.mp hg2
    obtain ⟨S2, pc2, rfl, hl2⟩ := f21a_len (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9
    obtain ⟨S3, pc3, rfl, hl3⟩ := j4i_len hg3
    obtain ⟨c1, hc1, hc2⟩ := split_w1a_g4.mp hg4
    obtain ⟨h124, S4, pc4, rfl, hl4⟩ := f1_len (by omega) (by omega) (by omega) hc1 hc2
    obtain ⟨S5, pc5, rfl, hl5⟩ := tagCheckH256_len (by omega) (by omega) ht2
    obtain ⟨S6, pc6, rfl, hl6⟩ := tagCheckH256_len (by omega) (by omega) ht3
    exact ⟨by omega, S6, mkSt_congr (by omega) hpc, by omega⟩
  | w2Opt9 =>
    obtain ⟨st1, st2, st3, st4, st5, st6, st7, hg1, hg2, hg3, hg4, hg5, ht1, ht2, ht3⟩ :=
      split_w2_pick.mp hrun
    obtain ⟨a1, ha1, ha2⟩ := split_w2_g1.mp hg1
    obtain ⟨-, S1, pc1, rfl, hl1⟩ := f1_len (by omega) (by omega) (by omega) ha1 ha2
    obtain ⟨b1, b2, b3, b4, b5, hb1, hb2, hb3, hb4, hb5, hb6⟩ := split_w2_g2.mp hg2
    obtain ⟨S2, pc2, rfl, hl2⟩ :=
      p2ad_len (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb1 hb2 hb3 hb4 hb5 hb6
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ :=
      split_w2_g3.mp hg3
    obtain ⟨S3, pc3, rfl, hl3⟩ := f21a_len (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9
    obtain ⟨d1, d2, d3, d4, d5, hd1, hd2, hd3, hd4, hd5, hd6⟩ := split_w2_g4.mp hg4
    obtain ⟨S4, pc4, rfl, hl4⟩ :=
      p2ad_len (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd1 hd2 hd3 hd4 hd5 hd6
    obtain ⟨e1, he1, he2⟩ := split_w2_g5.mp hg5
    obtain ⟨h127, S5, pc5, rfl, hl5⟩ := f1_len (by omega) (by omega) (by omega) he1 he2
    obtain ⟨S6, pc6, rfl, hl6⟩ := tagCheckH256_len (by omega) (by omega) ht1
    obtain ⟨S7, pc7, rfl, hl7⟩ := tagCheckH256_len (by omega) (by omega) ht2
    obtain ⟨S8, pc8, rfl, hl8⟩ := tagCheckH256_len (by omega) (by omega) ht3
    exact ⟨by omega, S8, mkSt_congr (by omega) hpc, by omega⟩

private theorem tagH256GateSegment_len {limits : Fin 9 → ℕ} (hlim : TagH256LimitsValid limits)
    (i : Fin 9) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tagH256GateSegment limits i) (mkSt S n pc pb) st') :
    let dDrop := 2 * tagH256GateDrops limits i + (if i.val < 8 then 0 else tagH256GatePool limits i)
    dDrop ≤ S.length ∧
    ∃ pb', st' = mkSt (S.drop dDrop)
      (n + tagH256GateDrops limits i + 7 + (if i.val < 8 then 0 else tagH256GatePool limits i / 2) + 1)
      (pc + (tagH256GateSegment limits i).size) pb' := by
  have hpc := hrun.pc
  have hi := hlim.1 i
  have hpDrop : Parses (segwitDropPool (2 * tagH256GateDrops limits i)) := ⟨_, parse_dropPool _⟩
  have hpGate : Parses (starGate (tagH256GateSigmaFirst limits i)
      (tagH256GateDepthSigma limits i) (tagH256GateDepthT limits i) (tagH256GateDepthA limits i)) :=
    parses_starGate hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have hpSep : Parses (ByteArray.mk #[OP_CODESEPARATOR]) :=
    parses_ops [OP_CODESEPARATOR] (by decide)
  unfold tagH256GateSegment at hrun
  by_cases hlt8 : i.val < 8
  · simp only [hlt8, ↓reduceIte, Nat.add_zero] at hrun ⊢
    rw [Runs.append_iff (hpDrop.append hpGate) hpSep] at hrun
    obtain ⟨st2, h12, hsep⟩ := hrun
    rw [Runs.append_iff hpDrop hpGate] at h12
    obtain ⟨st1, hd, hg⟩ := h12
    obtain ⟨hlen1, rfl⟩ := dropPool_inv hd
    obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩ :=
      (runs_starGate_iff hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2).mp hg
    rw [runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))] at hsep
    simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
      Option.some.injEq, exists_eq_right, step_codesep_iff] at hsep
    obtain ⟨-, -, rfl⟩ := hsep
    refine ⟨hlen1, _, mkSt_eq rfl (by omega) hpc rfl⟩
  · simp only [hlt8, ↓reduceIte] at hrun ⊢
    have hpDrop2 : Parses (segwitDropPool (tagH256GatePool limits i)) := ⟨_, parse_dropPool _⟩
    rw [Runs.append_iff ((hpDrop.append hpGate).append hpDrop2) hpSep] at hrun
    obtain ⟨st3, h13, hsep⟩ := hrun
    rw [Runs.append_iff (hpDrop.append hpGate) hpDrop2] at h13
    obtain ⟨st2, h12, hd2⟩ := h13
    rw [Runs.append_iff hpDrop hpGate] at h12
    obtain ⟨st1, hd1, hg⟩ := h12
    obtain ⟨hlen1, rfl⟩ := dropPool_inv hd1
    obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩ :=
      (runs_starGate_iff hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2).mp hg
    obtain ⟨hlen2, rfl⟩ := dropPool_inv hd2
    rw [runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))] at hsep
    simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
      Option.some.injEq, exists_eq_right, step_codesep_iff] at hsep
    obtain ⟨-, -, rfl⟩ := hsep
    have hrem : tagH256GatePool limits i % 2 = 0 := hi.2.1
    rw [List.length_drop] at hlen2
    refine ⟨by omega, _, by rw [List.drop_drop]; exact mkSt_eq rfl (by omega) hpc rfl⟩

/-- Running `tagH256GatesFrom limits 0` drops exactly `78` items from the top of the stack and
consumes `111` ops (`39` `OP_2DROP`s + `63` gate ops + `9` `OP_CODESEPARATOR`s). -/
theorem tagH256GatesFrom_len {limits : Fin 9 → ℕ} (hlim : TagH256LimitsValid limits)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tagH256GatesFrom limits 0) (mkSt S n pc pb) st') :
    78 ≤ S.length ∧
    ∃ pb', st' = mkSt (S.drop 78) (n + 111) (pc + (tagH256GatesFrom limits 0).size) pb' := by
  have hpc := hrun.pc
  have hfilt : (List.finRange 9).filter (fun i => decide (0 ≤ i.val) && decide (i.val < 9)) =
      List.finRange 9 := by decide
  have hpar : ∀ s ∈ (List.finRange 9).map (tagH256GateSegment limits), Parses s := by
    intro s hs; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs; exact parses_tagH256GateSegment hlim i
  have h0 : tagH256GatesFrom limits 0 = concatBytes ((List.finRange 9).map (tagH256GateSegment limits)) := by
    unfold tagH256GatesFrom tagH256GatesRange; rw [hfilt]
  rw [h0] at hrun
  let remPool : ℕ → ℕ := fun k =>
    if h : k = 0 then 78
    else if h8 : k < 9 then tagH256GatePool limits ⟨k - 1, by omega⟩
    else 0
  have hrem_even : ∀ k ≤ 9, remPool k % 2 = 0 ∧ remPool k ≤ 78 := by
    intro k hk
    dsimp only [remPool]
    split_ifs with h0' h8'
    · exact ⟨by decide, le_rfl⟩
    · have := hlim.1 ⟨k - 1, by omega⟩
      have hle : tagH256GatePool limits ⟨k - 1, by omega⟩ ≤ 78 := by
        have hmono : ∀ m (hm : m < 9), tagH256GatePool limits ⟨m, hm⟩ ≤ 78 := by
          intro m
          induction m with
          | zero => intro hm; exact (hlim.1 ⟨0, hm⟩).1
          | succ m ih =>
            intro hm
            have hstep := (hlim.1 ⟨m + 1, hm⟩).1
            simp only [tagH256GatePrevPool, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceDIte, Nat.add_sub_cancel] at hstep
            exact le_trans hstep (ih (by omega))
        exact hmono (k - 1) (by omega)
      exact ⟨this.2.1, hle⟩
    · exact ⟨by decide, by decide⟩
  have key := runs_concat_inv (ops := ops) (ver := ver) (script := script) hpar
    (fun k st => ∃ (hk : k ≤ 9) (pc' pb' : ℕ),
      78 - remPool k ≤ S.length ∧
      st = mkSt (S.drop (78 - remPool k)) (n + (78 - remPool k) / 2 + 8 * k) pc' pb')
    (by
      intro k hk st1 st2 ⟨_, pc1, pb1, hlen1, hst1⟩ hr
      subst hst1
      have hk' : k < 9 := by simpa using hk
      rw [List.getElem_map, getElem_finRange' hk'] at hr
      obtain ⟨hlen2, pb2, rfl⟩ := tagH256GateSegment_len hlim ⟨k, hk'⟩ hr
      have hprev : tagH256GatePrevPool limits ⟨k, hk'⟩ = remPool k := by
        unfold tagH256GatePrevPool remPool; split_ifs <;> rfl
      have hi := hlim.1 ⟨k, hk'⟩
      obtain ⟨hprev_even, hprev_le⟩ := hrem_even k (by omega)
      have hpool_even := hi.2.1
      have hpool_le : tagH256GatePool limits ⟨k, hk'⟩ ≤ remPool k := hprev ▸ hi.1
      have hdrops : 2 * tagH256GateDrops limits ⟨k, hk'⟩ = remPool k - tagH256GatePool limits ⟨k, hk'⟩ := by
        unfold tagH256GateDrops; rw [hprev]; omega
      have hdrops' : tagH256GateDrops limits ⟨k, hk'⟩ = (remPool k - tagH256GatePool limits ⟨k, hk'⟩) / 2 := by
        unfold tagH256GateDrops; rw [hprev]
      rw [List.length_drop] at hlen2
      dsimp only at hlen2
      have hnext : remPool (k + 1) =
          if k < 8 then tagH256GatePool limits ⟨k, hk'⟩ else 0 := by
        dsimp only [remPool]
        by_cases hk8 : k < 8
        · simp [hk8, show k + 1 < 9 by omega]
        · simp [hk8, show ¬ (k + 1 < 9) by omega]
      have htotDrop :
          (78 - remPool k) + (2 * tagH256GateDrops limits ⟨k, hk'⟩ +
            if k < 8 then 0 else tagH256GatePool limits ⟨k, hk'⟩) =
          78 - remPool (k + 1) := by
        rw [hdrops, hnext]
        by_cases hk8 : k < 8 <;> simp only [hk8, ↓reduceIte] <;> omega
      have htotOps :
          (78 - remPool k) / 2 + 8 * k + tagH256GateDrops limits ⟨k, hk'⟩ + 7 +
            (if k < 8 then 0 else tagH256GatePool limits ⟨k, hk'⟩ / 2) + 1 =
          (78 - remPool (k + 1)) / 2 + 8 * (k + 1) := by
        rw [hdrops', hnext]
        by_cases hk8 : k < 8 <;> simp only [hk8, ↓reduceIte] <;> omega
      refine ⟨by omega, pc1 + (tagH256GateSegment limits ⟨k, hk'⟩).size, pb2,
        by rw [← htotDrop]; omega, ?_⟩
      dsimp only
      rw [List.drop_drop, htotDrop]
      exact mkSt_eq rfl (by omega) rfl rfl)
    (mkSt S n pc pb) st'
    ⟨Nat.zero_le _, pc, pb, by simp [remPool], by simp [remPool]⟩ hrun
  simp only [List.length_map, List.length_finRange] at key
  obtain ⟨_, pc', pb', hlen, hst⟩ := key
  have hrem9 : remPool 9 = 0 := rfl
  rw [hrem9] at hlen hst
  exact ⟨by omega, pb', hst.trans (mkSt_eq rfl (by omega) (by rw [hst] at hpc; exact hpc) rfl)⟩

/-- Any accepting run of `tagH256Script sched` leaving a single stack item `[top]` forces
`w.length = 52` unconditionally (for both `W1a` and `W2-Opt9`). -/
theorem tagH256_run_witness_len {sched : PQSB.TagH256Schedule}
    {coms : Fin 91 → ByteArray} {pub pad : ByteArray} {limits : Fin 9 → ℕ}
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagH256LimitsValid limits)
    {w : List ByteArray} {n pc pb : ℕ} {st : ExecState} {top : ByteArray}
    (hrun : Runs ops ver script (tagH256Script sched coms pub pad limits) (mkSt w n pc pb) st)
    (hstk : st.stack = [top]) :
    w.length = 52 := by
  rw [tagH256_run_phases hc hpub hpad hlim] at hrun
  obtain ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩ := hrun
  obtain ⟨ownerSig, R1, rfl, -, -, -, rfl⟩ := (runs_starOwnerPrefix_iff hpub).mp hA
  obtain ⟨-, -, rfl⟩ := (runs_tagH256PushComs_iff hc).mp hB
  obtain ⟨h142, S3, rfl, hlen3⟩ := tagH256_pick_len sched ops ver script _ _ _ _ _ hC
  obtain ⟨h78, pb4, rfl⟩ := tagH256GatesFrom_len hlim hD
  have hp1 := parses_starChecksigBatch 0
  have hp2 := parses_starNumCmsv (nk := 15) (by decide)
  have hp3 := parses_starChecksigBatch 3
  have hp4 := parses_push hpad
  unfold starHub at hE
  rw [Runs.append_iff ((hp1.append hp2).append hp3) hp4] at hE
  obtain ⟨stE3, hE13, hE4⟩ := hE
  rw [Runs.append_iff (hp1.append hp2) hp3] at hE13
  obtain ⟨stE2, hE12, hE3⟩ := hE13
  rw [Runs.append_iff hp1 hp2] at hE12
  obtain ⟨stE1, hE1, hE2⟩ := hE12
  obtain ⟨preP, S_e1, hpreLen, hS4eq, -, -, rfl⟩ := runs_starChecksigBatch_iff.mp hE1
  obtain ⟨keys, nsBytes, ns, sigs, dummy, S_e2, hkeysLen, -, hnsLe, hsigsLen, -, hS_e1eq, -, -, -,
    rfl⟩ := (runs_starNumCmsv_iff (by decide)).mp hE2
  obtain ⟨postP, S_e3, hpostLen, hS_e2eq, -, -, rfl⟩ := runs_starChecksigBatch_iff.mp hE3
  obtain ⟨-, -, rfl⟩ := (runs_push_iff hpad).mp hE4
  have hSe3_nil : S_e3 = [] := (List.cons.inj hstk).2
  subst hSe3_nil
  have hS4len : (S3.drop 78).length = 23 + ns := by
    rw [hS4eq, hS_e1eq, hS_e2eq]
    simp only [List.append_nil, List.length_append, List.length_cons, hpreLen, hkeysLen, hsigsLen,
      hpostLen]
    omega
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_drop,
    List.length_cons] at h142 hlen3 hS4len ⊢
  omega

/-! ### Section 4: Shared ghost-pool helpers (`N = 91`) and `goodCnt91` accounting -/

private theorem ghost_var_roll_91 {coms : Fin 91 → ByteArray} {U T : List ByteArray}
    {pool : List (Fin 91)} {d : ℕ} {X : ByteArray}
    (hU : ∀ u ∈ U, u.size ≤ 4)
    (hX : (U ++ pool.map coms ++ T)[d]? = some X)
    (hXsz : X.size = 32) :
    U.length ≤ d ∧
    ((∃ k : ℕ, ∃ hk : k < pool.length, d = U.length + k ∧ X = coms pool[k] ∧
        (U ++ pool.map coms ++ T).eraseIdx d = U ++ (pool.eraseIdx k).map coms ++ T) ∨
     (U.length + pool.length ≤ d ∧
        T[d - (U.length + pool.length)]? = some X ∧
        (U ++ pool.map coms ++ T).eraseIdx d =
          U ++ pool.map coms ++ T.eraseIdx (d - (U.length + pool.length)))) := by
  have hlo : U.length ≤ d := by
    by_contra hlt
    have hlt' : d < U.length := by omega
    rw [List.append_assoc, List.getElem?_append_left hlt', List.getElem?_eq_getElem hlt'] at hX
    have hXeq : U[d] = X := Option.some.inj hX
    have hle4 := hU U[d] (List.getElem_mem hlt')
    rw [hXeq] at hle4
    omega
  refine ⟨hlo, ?_⟩
  by_cases hhi : d < U.length + pool.length
  · left
    have hk : d - U.length < pool.length := by omega
    have hhi' : d < U.length + (pool.map coms).length := by simp; omega
    have hget := getElem?_app3_mid (U := U) (M := pool.map coms) (T := T) hlo hhi'
    rw [hget, List.getElem?_map, List.getElem?_eq_getElem hk] at hX
    have hXeq : coms pool[d - U.length] = X := Option.some.inj hX
    have her := eraseIdx_app3_mid (U := U) (M := pool.map coms) (T := T) hlo hhi'
    rw [List.eraseIdx_map] at her
    exact ⟨d - U.length, hk, by omega, hXeq.symm, her⟩
  · right
    have hge : U.length + (pool.map coms).length ≤ d := by simp; omega
    have hget := getElem?_app3_right (U := U) (M := pool.map coms) (T := T) hge
    have her := eraseIdx_app3_right (U := U) (M := pool.map coms) (T := T) hge
    simp only [List.length_map] at hget her
    rw [hget] at hX
    exact ⟨by omega, hX, her⟩

private theorem var_roll_three_way91 {coms : Fin 91 → ByteArray} {P T : List ByteArray}
    {pool : List (Fin 91)} {d : ℕ} {X : ByteArray}
    (hX : (P ++ pool.map coms ++ T)[d]? = some X) :
    (d < P.length ∧
      (P ++ pool.map coms ++ T).eraseIdx d = P.eraseIdx d ++ pool.map coms ++ T) ∨
    (∃ k : ℕ, ∃ hk : k < pool.length, d = P.length + k ∧ X = coms pool[k] ∧
      (P ++ pool.map coms ++ T).eraseIdx d = P ++ (pool.eraseIdx k).map coms ++ T) ∨
    (P.length + pool.length ≤ d ∧
      (P ++ pool.map coms ++ T).eraseIdx d =
        P ++ pool.map coms ++ T.eraseIdx (d - (P.length + pool.length))) := by
  by_cases h1 : d < P.length
  · left
    refine ⟨h1, ?_⟩
    rw [List.append_assoc, List.eraseIdx_append_of_lt_length h1, ← List.append_assoc]
  · by_cases h2 : d < P.length + pool.length
    · right; left
      have hk : d - P.length < pool.length := by omega
      have hhi' : d < P.length + (pool.map coms).length := by simp; omega
      have hm := getElem?_app3_mid (U := P) (M := pool.map coms) (T := T) (by omega) hhi'
      rw [hm, List.getElem?_map, List.getElem?_eq_getElem hk] at hX
      have hXeq : coms pool[d - P.length] = X := Option.some.inj hX
      have her := eraseIdx_app3_mid (U := P) (M := pool.map coms) (T := T) (by omega) hhi'
      rw [List.eraseIdx_map] at her
      exact ⟨d - P.length, hk, by omega, hXeq.symm, her⟩
    · right; right
      have hge : P.length + (pool.map coms).length ≤ d := by simp; omega
      have her := eraseIdx_app3_right (U := P) (M := pool.map coms) (T := T) hge
      simp only [List.length_map] at her
      exact ⟨by omega, her⟩

private theorem decodeNum_pool_head_ne91 {coms : Fin 91 → ByteArray} {pool : List (Fin 91)}
    {T : List ByteArray} {y : ByteArray} {a : ℤ}
    (hcoms : ∀ j, (coms j).size = 32)
    (hy : (pool.map coms ++ T)[0]? = some y) (hpos : 0 < pool.length)
    (hd : decodeNum y = some a) : False := by
  have h0 : 0 < (pool.map coms).length := by simp; omega
  rw [List.getElem?_append_left h0, List.getElem?_map, List.getElem?_eq_getElem hpos] at hy
  have hyeq : coms pool[0] = y := Option.some.inj hy
  have h4 := decodeNum_size_le_four hd
  have h32 := hcoms pool[0]
  rw [hyeq] at h32
  omega

private theorem squeeze3_91 {a b c d : ℕ}
    (ha : a - 1 ≤ b) (hb : b ≤ a) (hc : b - 1 ≤ c) (hd : c ≤ b)
    (he : c - 1 ≤ d) (hf : d ≤ c) (hstart : a = d + 3) :
    b = d + 2 ∧ c = d + 1 := by omega

private theorem bounds3_91 {a b c d : ℕ}
    (ha : a - 1 ≤ b) (hb : b ≤ a) (hc : b - 1 ≤ c) (hd : c ≤ b)
    (he : c - 1 ≤ d) (hf : d ≤ c) :
    a - 3 ≤ d ∧ d ≤ a := by omega

private theorem squeeze4_91 {a b c d e : ℕ}
    (ha : a - 1 ≤ b) (hb : b ≤ a) (hc : b - 1 ≤ c) (hd : c ≤ b)
    (he : c - 1 ≤ d) (hf : d ≤ c) (hg : d - 1 ≤ e) (hh : e ≤ d)
    (hstart : a = e + 4) :
    b = e + 3 ∧ c = e + 2 ∧ d = e + 1 := by omega

private theorem bounds4_91 {a b c d e : ℕ}
    (ha : a - 1 ≤ b) (hb : b ≤ a) (hc : b - 1 ≤ c) (hd : c ≤ b)
    (he : c - 1 ≤ d) (hf : d ≤ c) (hg : d - 1 ≤ e) (hh : e ≤ d) :
    a - 4 ≤ e ∧ e ≤ a := by omega

private theorem starHubH256_top_not_size32 {pad : ByteArray} (hpad : pad.size ≤ MAX_PUSH)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState} {top c : ByteArray}
    (hSlen : S.length = 38)
    (hrun : Runs ops ver script (starHub 0 15 3 pad) (mkSt S n pc pb) st')
    (hclean : st'.stack = [top]) (htrue : castToBool top = true)
    (htop : S[0]? = some c) (hc : c.size = 32) : False := by
  obtain ⟨prePairs, keys, nsBytes, ns, sigs, dummy, postPairs, -, hpreLen, hkeysLen, -, -, -,
    -, hSeq, -, hmsOk, -⟩ :=
    cmsv_cleanstack_forces_m_eq_n (kPre := 0) (nk := 15) (kPost := 3) (by decide) hpad
      hSlen hrun hclean htrue
  have hpreNil : prePairs = [] := List.eq_nil_of_length_eq_zero (by simpa using hpreLen)
  subst hpreNil
  rcases keys with _ | ⟨k0, ks⟩
  · simp at hkeysLen
  rw [hSeq] at htop
  simp only [List.nil_append, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at htop
  subst htop
  have hchk := hmsOk ⟨0, by decide⟩
  simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hchk
  have hvalid := (checkSig_true_parse hchk).2
  rw [isValidPubkey_eq_false_of_size_ne (by omega : k0.size ≠ 33) (by omega : k0.size ≠ 65)] at hvalid
  cases hvalid

private theorem encodeNum_absDiff_size_le_four91 {a b : ℕ}
    (ha : a ≤ MAX_STACK) (hb : b ≤ MAX_STACK) :
    (encodeNum (((a : ℤ) - b).natAbs : ℤ)).size ≤ 4 ∧
    decodeNum (encodeNum (((a : ℤ) - b).natAbs : ℤ)) = some (((a : ℤ) - b).natAbs : ℤ) := by
  have hlt : ((a : ℤ) - b).natAbs < 2 ^ 31 := by
    have : MAX_STACK = 1000 := rfl; omega
  have hdec := decodeNum_encodeNum_nat hlt
  exact ⟨decodeNum_size_le_four hdec, hdec⟩

private theorem encodeNum_j4_size_le_four91 {a b c : ℕ}
    (ha : a ≤ MAX_STACK) (hb : b ≤ MAX_STACK) (hc : c ≤ MAX_STACK) :
    (encodeNum ((c : ℤ) - b + a)).size ≤ 4 ∧
    decodeNum (encodeNum ((c : ℤ) - b + a)) = some ((c : ℤ) - b + a) := by
  have hlt : ((c : ℤ) - b + a).natAbs < 2 ^ 31 := by
    have : MAX_STACK = 1000 := rfl; omega
  have hdec := decodeNum_encodeNum_int hlt
  exact ⟨decodeNum_size_le_four hdec, hdec⟩

private def goodCnt91 (L : List ByteArray) : ℕ :=
  (L.filter fun b => decide (b.size ≤ 4)).length

private theorem goodCnt91_cons_le4 {y : ByteArray} {L : List ByteArray} (hy : y.size ≤ 4) :
    goodCnt91 (y :: L) = goodCnt91 L + 1 := by simp [goodCnt91, hy]

private theorem goodCnt91_cons_le (y : ByteArray) (L : List ByteArray) :
    goodCnt91 (y :: L) ≤ goodCnt91 L + 1 := by
  simp only [goodCnt91, List.filter_cons]; split_ifs <;> simp

private theorem goodCnt91_eraseIdx_le (L : List ByteArray) (i : ℕ) :
    goodCnt91 (L.eraseIdx i) ≤ goodCnt91 L := by
  induction L generalizing i with
  | nil => simp [goodCnt91]
  | cons a as ih =>
    cases i with
    | zero => simp only [List.eraseIdx_cons_zero, goodCnt91, List.filter_cons]; split_ifs <;> simp
    | succ j =>
      simp only [List.eraseIdx_cons_succ, goodCnt91, List.filter_cons]
      have hrec := ih j; dsimp only [goodCnt91] at hrec
      split_ifs <;> simp <;> omega

private theorem goodCnt91_open_step {coms : Fin 91 → ByteArray} (hcoms : ∀ j, (coms j).size = 32)
    {dP : ℕ} (hlo : 1 ≤ dP) (hhi : dP < 2 ^ 31)
    {P T : List ByteArray} {p : List (Fin 91)} {n pc pb : ℕ} {stN : ExecState}
    (hpos : 0 < p.length)
    (hr : Runs ops ver script (tagH256OpenCheck dP) (mkSt (P ++ p.map coms ++ T) n pc pb) stN) :
    ∃ (y : ByteArray) (P' P'' : List ByteArray) (p' : List (Fin 91)) (T' : List ByteArray),
      P = y :: P' ∧ y.size ≤ 4 ∧
      goodCnt91 P'' ≤ goodCnt91 P' ∧ P''.length ≤ P'.length ∧
      p.length - 1 ≤ p'.length ∧ p'.length ≤ p.length ∧
      stN = mkSt (P'' ++ p'.map coms ++ T') (n + 4) (pc + (tagH256OpenCheck dP).size) pb := by
  obtain ⟨y, R, d, X, H, hSeq, hd, hX, -, -, -, rfl⟩ := openCheckH256_inv hlo hhi hr
  cases P with
  | nil => exfalso; exact decodeNum_pool_head_ne91 hcoms (by rw [List.nil_append] at hSeq; rw [hSeq]; rfl) hpos hd
  | cons y0 P' =>
    simp only [List.cons_append, List.cons.injEq] at hSeq
    obtain ⟨rfl, rfl⟩ := hSeq
    have hy : y0.size ≤ 4 := decodeNum_size_le_four hd
    rcases var_roll_three_way91 hX with ⟨hlt, her⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
    · exact ⟨y0, P', P'.eraseIdx d, p, T, rfl, hy, goodCnt91_eraseIdx_le P' d,
        List.length_eraseIdx_le _ _, by omega, le_rfl, by rw [her]⟩
    · have hl : (p.eraseIdx k).length = p.length - 1 := by simp [List.length_eraseIdx, hk]
      exact ⟨y0, P', P', p.eraseIdx k, T, rfl, hy, le_rfl, le_rfl, by omega, by omega, by rw [her]⟩
    · exact ⟨y0, P', P', p, _, rfl, hy, le_rfl, le_rfl, by omega, le_rfl, by rw [her]⟩

private theorem goodCnt91_tag_step {coms : Fin 91 → ByteArray} (hcoms : ∀ j, (coms j).size = 32)
    {dT : ℕ} (hlo : 1 ≤ dT) (hhi : dT < 2 ^ 31)
    {P T : List ByteArray} {p : List (Fin 91)} {n pc pb : ℕ} {stN : ExecState}
    (hpos : 2 ≤ p.length) (hP : P.length ≤ dT)
    (hr : Runs ops ver script (tagH256TagCheck dT) (mkSt (P ++ p.map coms ++ T) n pc pb) stN) :
    ∃ (y : ByteArray) (P' P'' : List ByteArray) (p' : List (Fin 91)) (T' : List ByteArray),
      P = y :: P' ∧ y.size ≤ 4 ∧
      goodCnt91 P'' ≤ goodCnt91 P' ∧ P''.length ≤ P'.length ∧
      p.length - 2 ≤ p'.length ∧ p'.length ≤ p.length ∧
      stN = mkSt (P'' ++ p'.map coms ++ T') (n + 4) (pc + (tagH256TagCheck dT).size) pb := by
  obtain ⟨y, R, d, X, tag, hSeq, hd, hX, htag, -, rfl⟩ := tagCheckH256_inv hlo hhi hr
  cases P with
  | nil => exfalso; exact decodeNum_pool_head_ne91 hcoms (by rw [List.nil_append] at hSeq; rw [hSeq]; rfl) (by omega) hd
  | cons y0 P' =>
    simp only [List.cons_append, List.cons.injEq] at hSeq
    obtain ⟨rfl, rfl⟩ := hSeq
    have hy : y0.size ≤ 4 := decodeNum_size_le_four hd
    have hP' : P'.length ≤ dT - 1 := by simp at hP; omega
    have hfinish_tag : ∀ {Pa Ta : List ByteArray} {pa : List (Fin 91)},
        Pa.length ≤ dT - 1 → pa.length ≤ p.length → p.length - 1 ≤ pa.length →
        (Pa ++ pa.map coms ++ Ta)[dT - 1]? = some tag →
        ∃ (pb' : List (Fin 91)) (Tb' : List ByteArray), p.length - 2 ≤ pb'.length ∧ pb'.length ≤ p.length ∧
          (Pa ++ pa.map coms ++ Ta).eraseIdx (dT - 1) = Pa ++ pb'.map coms ++ Tb' := by
      intro Pa Ta pa hPa hpa_hi hpa_lo hgt
      rcases var_roll_three_way91 hgt with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · omega
      · have hl : (pa.eraseIdx k).length = pa.length - 1 := by simp [List.length_eraseIdx, hk]
        exact ⟨pa.eraseIdx k, Ta, by omega, by omega, her⟩
      · exact ⟨pa, _, by omega, by omega, her⟩
    rcases var_roll_three_way91 hX with ⟨hlt, her⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
    · rw [her] at htag ⊢
      have hPa : (P'.eraseIdx d).length ≤ dT - 1 := le_trans (List.length_eraseIdx_le _ _) hP'
      obtain ⟨pb', Tb', hlo', hhi', her2⟩ := hfinish_tag hPa le_rfl (by omega) htag
      rw [her2]
      exact ⟨y0, P', P'.eraseIdx d, pb', Tb', rfl, hy, goodCnt91_eraseIdx_le P' d,
        List.length_eraseIdx_le _ _, hlo', hhi', rfl⟩
    · rw [her] at htag ⊢
      have hl : (p.eraseIdx k).length = p.length - 1 := by simp [List.length_eraseIdx, hk]
      obtain ⟨pb', Tb', hlo', hhi', her2⟩ := hfinish_tag hP' (by omega) (by omega) htag
      rw [her2]
      exact ⟨y0, P', P', pb', Tb', rfl, hy, le_rfl, le_rfl, hlo', hhi', rfl⟩
    · rw [her] at htag ⊢
      obtain ⟨pb', Tb', hlo', hhi', her2⟩ := hfinish_tag hP' le_rfl (by omega) htag
      rw [her2]
      exact ⟨y0, P', P', pb', Tb', rfl, hy, le_rfl, le_rfl, hlo', hhi', rfl⟩

private theorem ghost_open91_clean {coms : Fin 91 → ByteArray}
    (hsha : ∀ b, (ops.sha256 b).size = 32)
    {dPick : ℕ} (hlo : 1 ≤ dPick) (hhi : dPick < 2 ^ 31)
    {y : ByteArray} {U T : List ByteArray} {pool : List (Fin 91)} {n pc pb : ℕ} {st' : ExecState}
    (hU : ∀ u ∈ U, u.size ≤ 4)
    (hrun : Runs ops ver script (tagH256OpenCheck dPick)
      (mkSt ((y :: U) ++ pool.map coms ++ T) n pc pb) st') :
    ∃ d : ℕ, ∃ H, ∃ pool' : List (Fin 91), ∃ T' : List ByteArray,
      decodeNum y = some (d : ℤ) ∧ d ≤ MAX_STACK ∧
      pool.length - 1 ≤ pool'.length ∧ pool'.length ≤ pool.length ∧
      st' = mkSt (U ++ pool'.map coms ++ T') (n + 4) (pc + (tagH256OpenCheck dPick).size) pb ∧
      (pool'.length = pool.length - 1 → 0 < pool.length →
        ∃ idx : ℕ, ∃ hk : idx < pool.length,
          d = U.length + idx ∧ pool' = pool.eraseIdx idx ∧ T' = T ∧
          (U.length + (pool.length - 1) ≤ dPick - 1 →
            T[dPick - 1 - (U.length + (pool.length - 1))]? = some H) ∧
          ops.hash256 H = coms pool[idx]) := by
  obtain ⟨y0, R, d, X, H, hSeq, hd, hX, hH, hHash, hRlen, rfl⟩ := openCheckH256_inv hlo hhi hrun
  simp only [List.cons_append, List.cons.injEq] at hSeq
  obtain ⟨rfl, rfl⟩ := hSeq
  have hXsz : X.size = 32 := by rw [← hHash]; exact hsha (ops.sha256 H)
  have hd_lt : d ≤ MAX_STACK := by have := (List.getElem?_eq_some_iff.mp hX).1; omega
  obtain ⟨-, hvar⟩ := ghost_var_roll_91 hU hX hXsz
  rcases hvar with ⟨idx, hk, hd_eq, hX_eq, her⟩ | ⟨-, -, her⟩
  · rw [her] at hH ⊢
    have hl : (pool.eraseIdx idx).length = pool.length - 1 := by simp [List.length_eraseIdx, hk]
    refine ⟨d, H, pool.eraseIdx idx, T, hd, hd_lt, by omega, by omega, rfl, fun _ _ => ?_⟩
    refine ⟨idx, hk, hd_eq, rfl, rfl, fun hm => ?_, by rw [hHash, hX_eq]⟩
    have hge : U.length + ((pool.eraseIdx idx).map coms).length ≤ dPick - 1 := by simp [hl]; omega
    have hg := getElem?_app3_right (U := U) (M := (pool.eraseIdx idx).map coms) (T := T) hge
    simp only [List.length_map, hl] at hg
    rw [hg] at hH; exact hH
  · rw [her]
    exact ⟨d, H, pool, _, hd, hd_lt, by omega, le_rfl, rfl, fun heq hpos => by omega⟩

private theorem ghost_tag91_clean {coms : Fin 91 → ByteArray}
    (hsha : ∀ b, (ops.sha256 b).size = 32)
    {dTag : ℕ} (hlo : 1 ≤ dTag) (hhi : dTag < 2 ^ 31)
    {y : ByteArray} {U T : List ByteArray} {pool : List (Fin 91)} {n pc pb : ℕ} {st' : ExecState}
    (hU : ∀ u ∈ U, u.size ≤ 4)
    (hm : U.length + pool.length ≤ dTag - 1)
    (hrun : Runs ops ver script (tagH256TagCheck dTag)
      (mkSt ((y :: U) ++ pool.map coms ++ T) n pc pb) st') :
    ∃ d : ℕ, ∃ tag, ∃ pool' : List (Fin 91), ∃ T' : List ByteArray,
      decodeNum y = some (d : ℤ) ∧
      pool.length - 1 ≤ pool'.length ∧ pool'.length ≤ pool.length ∧
      st' = mkSt (U ++ pool'.map coms ++ T') (n + 4) (pc + (tagH256TagCheck dTag).size) pb ∧
      (pool'.length = pool.length - 1 → 0 < pool.length →
        ∃ idx : ℕ, ∃ hk : idx < pool.length,
          d = U.length + idx ∧ pool' = pool.eraseIdx idx ∧
          T[dTag - 1 - (U.length + (pool.length - 1))]? = some tag ∧
          T' = T.eraseIdx (dTag - 1 - (U.length + (pool.length - 1))) ∧
          ops.sha256 tag = coms pool[idx]) := by
  obtain ⟨y0, R, d, X, tag, hSeq, hd, hX, htag, hR, rfl⟩ := tagCheckH256_inv hlo hhi hrun
  simp only [List.cons_append, List.cons.injEq] at hSeq
  obtain ⟨rfl, rfl⟩ := hSeq
  have hXsz : X.size = 32 := by rw [← hR]; exact hsha tag
  obtain ⟨-, hvar⟩ := ghost_var_roll_91 hU hX hXsz
  rcases hvar with ⟨idx, hk, hd_eq, hX_eq, her⟩ | ⟨-, -, her⟩
  · rw [her] at htag ⊢
    have hl : (pool.eraseIdx idx).length = pool.length - 1 := by simp [List.length_eraseIdx, hk]
    have hge : U.length + ((pool.eraseIdx idx).map coms).length ≤ dTag - 1 := by simp [hl]; omega
    have hg := getElem?_app3_right (U := U) (M := (pool.eraseIdx idx).map coms) (T := T) hge
    have he := eraseIdx_app3_right (U := U) (M := (pool.eraseIdx idx).map coms) (T := T) hge
    simp only [List.length_map, hl] at hg he
    rw [hg] at htag
    rw [he]
    exact ⟨d, tag, pool.eraseIdx idx, T.eraseIdx (dTag - 1 - (U.length + (pool.length - 1))),
      hd, by omega, by omega, rfl, fun _ _ => ⟨idx, hk, hd_eq, rfl, htag, rfl, by rw [hR, hX_eq]⟩⟩
  · rw [her]
    have hge : U.length + (pool.map coms).length ≤ dTag - 1 := by simp; omega
    rw [eraseIdx_app3_right hge]
    exact ⟨d, tag, pool, _, hd, by omega, le_rfl, rfl, fun heq hpos => by omega⟩

/-- Deferred-tag clean step backed directly by `tagH256_fixed_tag_roll_never_touches_pool`
(the `m = 5` deferred-tag stack-margin certificate) for BOTH `W1a` and `W2-Opt9`. -/
private theorem ghost_tag91_margin {coms : Fin 91 → ByteArray}
    (hsha : ∀ b, (ops.sha256 b).size = 32)
    (sched : PQSB.TagH256Schedule) (k : Fin 4)
    {y : ByteArray} {U T : List ByteArray} {pool : List (Fin 91)} {n pc pb : ℕ} {st' : ExecState}
    (hU : ∀ u ∈ U, u.size ≤ 4)
    (htop : U.length = tagH256TagCheckTop sched k - 1)
    (hpool : pool.length ≤ tagH256TagCheckPoolAfter sched k + 1 + k.val)
    (hrun : Runs ops ver script (tagH256TagCheck (tagH256TagCheckDepth sched k))
      (mkSt ((y :: U) ++ pool.map coms ++ T) n pc pb) st') :
    ∃ d : ℕ, ∃ tag, ∃ pool' : List (Fin 91), ∃ T' : List ByteArray,
      decodeNum y = some (d : ℤ) ∧
      pool.length - 1 ≤ pool'.length ∧ pool'.length ≤ pool.length ∧
      st' = mkSt (U ++ pool'.map coms ++ T') (n + 4)
        (pc + (tagH256TagCheck (tagH256TagCheckDepth sched k)).size) pb ∧
      (pool'.length = pool.length - 1 → 0 < pool.length →
        ∃ idx : ℕ, ∃ hk : idx < pool.length,
          d = U.length + idx ∧ pool' = pool.eraseIdx idx ∧
          T[tagH256TagCheckDepth sched k - 1 - (U.length + (pool.length - 1))]? = some tag ∧
          T' = T.eraseIdx (tagH256TagCheckDepth sched k - 1 - (U.length + (pool.length - 1))) ∧
          ops.sha256 tag = coms pool[idx]) := by
  have hpc := hrun.pc
  have hd_lt : tagH256TagCheckDepth sched k < 2 ^ 31 := by cases sched <;> fin_cases k <;> decide
  have hd_pos : 1 ≤ tagH256TagCheckDepth sched k := by cases sched <;> fin_cases k <;> decide
  have hpar1 : Parses (ByteArray.mk #[OP_ROLL]) := parses_ops [OP_ROLL] (by decide)
  have hpar2 : Parses (encodeSmallInt (tagH256TagCheckDepth sched k) ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num hd_lt).append (parses_ops [OP_ROLL] (by decide))
  have hpar3 : Parses (ByteArray.mk #[OP_SHA256, OP_EQUALVERIFY]) :=
    parses_ops [OP_SHA256, OP_EQUALVERIFY] (by decide)
  have hsplit : tagH256TagCheck (tagH256TagCheckDepth sched k) =
      (ByteArray.mk #[OP_ROLL] ++
        (encodeSmallInt (tagH256TagCheckDepth sched k) ++ ByteArray.mk #[OP_ROLL])) ++
      ByteArray.mk #[OP_SHA256, OP_EQUALVERIFY] := by
    unfold tagH256TagCheck
    apply byteArray_eq_of_data_eq
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
    rfl
  rw [hsplit, Runs.append_iff (hpar1.append hpar2) hpar3] at hrun
  obtain ⟨st2, h12, h3⟩ := hrun
  rw [Runs.append_iff hpar1 hpar2] at h12
  obtain ⟨st1, h1, h2⟩ := h12
  rw [runs_iff_of_parse (parse_ops [OP_ROLL] (by decide))] at h1
  th256_simp [] at h1
  obtain ⟨d, hd, X, hX, -, -, rfl⟩ := h1
  obtain ⟨tag0, -, rfl⟩ := fixedRollH256_inv hd_lt h2
  obtain ⟨dT', hdT'⟩ : ∃ dT', tagH256TagCheckDepth sched k = dT' + 1 :=
    ⟨tagH256TagCheckDepth sched k - 1, by omega⟩
  rw [runs_iff_of_parse (parse_ops [OP_SHA256, OP_EQUALVERIFY] (by decide))] at h3
  th256_simp [] at h3
  obtain ⟨-, -, X', restS, hconsX, hR, -, -, hst'⟩ := h3
  have hconsX' : X :: ((U ++ pool.map coms ++ T).eraseIdx d).eraseIdx dT' = X' :: restS := by
    rw [← List.eraseIdx_cons_succ, ← hdT']; exact hconsX
  obtain ⟨rfl, hrestS⟩ := List.cons.inj hconsX'
  have hXsz : X.size = 32 := by rw [← hR]; exact hsha tag0
  obtain ⟨-, hvar⟩ := ghost_var_roll_91 hU hX hXsz
  rcases hvar with ⟨idx, hk, hd_eq, hX_eq, her⟩ | ⟨-, -, her⟩
  · have hl : (pool.eraseIdx idx).length = pool.length - 1 := by simp [List.length_eraseIdx, hk]
    rw [her, List.append_assoc] at h2
    obtain ⟨tagItem, hpref_le, hgetT, hst2⟩ :=
      tagH256_fixed_tag_roll_never_touches_pool sched k
        (rolled := X) (topRest := U) (poolCur := (pool.eraseIdx idx).map coms) (belowCur := T)
        htop (by simp [hl]; omega) h2
    have hst2' := congrArg ExecState.stack hst2
    simp only [List.cons.injEq] at hst2'
    obtain ⟨htag_eq, hstack_eq⟩ := hst2'
    conv_lhs at hstack_eq => rw [hdT', List.eraseIdx_cons_succ]
    have hrest_eq : restS = U ++ (pool.eraseIdx idx).map coms ++
        T.eraseIdx (tagH256TagCheckDepth sched k - 1 - (U.length + (pool.length - 1))) := by
      rw [← hrestS, her, List.append_assoc]
      have htail := (List.cons.inj hstack_eq).2
      rw [htail, List.length_map, hl, ← List.append_assoc]
      congr 2; omega
    have hidx_eq : tagH256TagCheckDepth sched k - (1 + U.length + ((pool.eraseIdx idx).map coms).length) =
        tagH256TagCheckDepth sched k - 1 - (U.length + (pool.length - 1)) := by
      rw [List.length_map, hl]; omega
    rw [hidx_eq] at hgetT
    refine ⟨d, tag0, pool.eraseIdx idx,
      T.eraseIdx (tagH256TagCheckDepth sched k - 1 - (U.length + (pool.length - 1))),
      hd, by omega, by omega, ?_,
      fun _ _ => ⟨idx, hk, hd_eq, rfl, htag_eq ▸ hgetT, rfl, by rw [hR, hX_eq]⟩⟩
    rw [← hst', hrest_eq]
    exact mkSt_eq rfl (by omega) (by rw [← hst'] at hpc; exact hpc) rfl
  · rw [her, List.append_assoc] at h2
    obtain ⟨tagItem, -, -, hst2⟩ :=
      tagH256_fixed_tag_roll_never_touches_pool sched k
        (rolled := X) (topRest := U) (poolCur := pool.map coms)
        (belowCur := T.eraseIdx (d - (U.length + pool.length)))
        htop (by simp; omega) h2
    have hst2' := congrArg ExecState.stack hst2
    simp only [List.cons.injEq] at hst2'
    have hstack_eq := hst2'.2
    conv_lhs at hstack_eq => rw [hdT', List.eraseIdx_cons_succ]
    have hrest_eq : restS = U ++ pool.map coms ++
        (T.eraseIdx (d - (U.length + pool.length))).eraseIdx
          (tagH256TagCheckDepth sched k - (1 + U.length + (pool.map coms).length)) := by
      rw [← hrestS, her, List.append_assoc]
      have htail := (List.cons.inj hstack_eq).2
      rw [htail, List.append_assoc]
    rw [← hst', hrest_eq]
    exact ⟨d, tag0, pool, _, hd, by omega, le_rfl,
      mkSt_eq rfl (by omega) (by rw [← hst'] at hpc; exact hpc) rfl,
      fun heq hpos => by omega⟩

/-- Shared `F21a` inner-size lemma (used by BOTH `W1a` Group 2 and `W2-Opt9` Group 3):
running 3 opens + 1 tag + `SUB ABS` on `[xC, xB, xA, xC, xB, xA, ta] ++ pool ++ T` IMMEDIATELY
forces `xC.size ≤ 4 ∧ xB.size ≤ 4 ∧ xA.size ≤ 4` with zero suffix needed! -/
private theorem f21a_inner_sizes {coms : Fin 91 → ByteArray}
    (hcoms : ∀ j, (coms j).size = 32)
    {o1 o2 o3 dt : ℕ}
    (ho1 : 1 ≤ o1) (ho1' : o1 < 2 ^ 31) (ho2 : 1 ≤ o2) (ho2' : o2 < 2 ^ 31)
    (ho3 : 1 ≤ o3) (ho3' : o3 < 2 ^ 31) (hdt : 1 ≤ dt) (hdt' : dt < 2 ^ 31) (hdt_ge : 10 ≤ dt)
    {xC xB xA ta : ByteArray} {pool : List (Fin 91)} {T : List ByteArray}
    {n pc pb : ℕ} {s5 s6 s7 s8 stOut : ExecState}
    (hpool_lo : 70 ≤ pool.length) (hta : ta.size ≤ 4)
    (h5 : Runs ops ver script (tagH256OpenCheck o1)
      (mkSt ([xC, xB, xA, xC, xB, xA, ta] ++ pool.map coms ++ T) n pc pb) s5)
    (h6 : Runs ops ver script (tagH256OpenCheck o2) s5 s6)
    (h7 : Runs ops ver script (tagH256OpenCheck o3) s6 s7)
    (h8 : Runs ops ver script (tagH256TagCheck dt) s7 s8)
    (h9 : Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) s8 stOut) :
    xC.size ≤ 4 ∧ xB.size ≤ 4 ∧ xA.size ≤ 4 := by
  obtain ⟨y1, P1', P1, p1, T1, hP0, hy1, hg1, hl1, hp1_lo, -, rfl⟩ :=
    goodCnt91_open_step hcoms ho1 ho1' (by omega) h5
  simp only [List.cons.injEq] at hP0
  obtain ⟨rfl, rfl⟩ := hP0
  obtain ⟨y2, P2', P2, p2, T2, hP1, hy2, hg2, hl2, hp2_lo, -, rfl⟩ :=
    goodCnt91_open_step hcoms ho2 ho2' (by omega) h6
  obtain ⟨y3, P3', P3, p3, T3, hP2, hy3, hg3', hl3, hp3_lo, -, rfl⟩ :=
    goodCnt91_open_step hcoms ho3 ho3' (by omega) h7
  have hP3_len : P3.length ≤ dt := by
    have h1' : P1.length ≤ 6 := by simpa using hl1
    rw [hP1] at h1'; simp only [List.length_cons] at h1'
    have h2' : P2.length ≤ 5 := by omega
    rw [hP2] at h2'; simp only [List.length_cons] at h2'
    omega
  obtain ⟨y4, P4', P4, p4, T4, hP3, hy4, hg4', hl4, hp4_lo, -, rfl⟩ :=
    goodCnt91_tag_step hcoms hdt hdt' (by omega) hP3_len h8
  obtain ⟨z0, z1, Rsa, a, b, hSsa, hz0, hz1, rfl⟩ := subAbsH256_inv h9
  rcases P4 with _ | ⟨a0, _ | ⟨a1, restP4⟩⟩
  · exfalso; exact decodeNum_pool_head_ne91 hcoms (by rw [List.nil_append] at hSsa; rw [hSsa]; rfl) (by omega) hz0
  · exfalso
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
    exact decodeNum_pool_head_ne91 hcoms (by rw [hSsa.2]; rfl) (by omega) hz1
  · simp only [List.cons_append, List.cons.injEq] at hSsa
    obtain ⟨rfl, rfl, rfl⟩ := hSsa
    have hcontra : goodCnt91 [xB, xA, xC, xB, xA, ta] ≤ 4 → False := by
      intro hle4
      rw [hP1, goodCnt91_cons_le4 hy2] at hg1
      rw [hP2, goodCnt91_cons_le4 hy3] at hg2
      rw [hP3, goodCnt91_cons_le4 hy4] at hg3'
      rw [goodCnt91_cons_le4 (decodeNum_size_le_four hz0),
        goodCnt91_cons_le4 (decodeNum_size_le_four hz1)] at hg4'
      omega
    refine ⟨hy1, ?_, ?_⟩
    · by_contra hxB
      apply hcontra
      simp only [goodCnt91, List.filter_cons, List.filter_nil,
        decide_eq_false (show ¬ xB.size ≤ 4 from hxB), decide_eq_true hy1, decide_eq_true hta]
      split_ifs <;> simp_all
    · by_contra hxA
      apply hcontra
      simp only [goodCnt91, List.filter_cons, List.filter_nil,
        decide_eq_false (show ¬ xA.size ≤ 4 from hxA), decide_eq_true hy1, decide_eq_true hta]
      split_ifs <;> simp_all

/-! ### Section 5A: `W1a` soundness (`tagH256_pick_sound_w1a`) -/

section SoundW1a

/-- `W1a` suffix contradiction from Group 4 (`F1(8)` + `tag 86` + `tag 84`). -/
private theorem goodCnt91_w1a_suffix_from_g4 {coms : Fin 91 → ByteArray}
    (hcoms : ∀ j, (coms j).size = 32)
    {P T : List ByteArray} {p : List (Fin 91)} {n pc pb : ℕ} {s4 s5 s6 : ExecState}
    (hgood : goodCnt91 P ≤ 1) (hPlen : P.length ≤ 2) (hp : 65 ≤ p.length)
    (hg4 : Runs ops ver script tagH256W1aGroup4 (mkSt (P ++ p.map coms ++ T) n pc pb) s4)
    (ht2 : Runs ops ver script (tagH256TagCheck 86) s4 s5)
    (ht3 : Runs ops ver script (tagH256TagCheck 84) s5 s6) : False := by
  obtain ⟨sf1, hfr1, hfr2⟩ := split_w1a_g4.mp hg4
  obtain ⟨x8, hx8, rfl⟩ := fixedRollH256_inv (by omega) hfr1
  have hfr1_res : ∃ p1 : List (Fin 91), ∃ T1 : List ByteArray,
      p.length - 1 ≤ p1.length ∧
      (P ++ p.map coms ++ T).eraseIdx 83 = P ++ p1.map coms ++ T1 := by
    rcases var_roll_three_way91 hx8 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
    · omega
    · exact ⟨p.eraseIdx k, T, by simp [List.length_eraseIdx, hk], her⟩
    · exact ⟨p, _, by omega, her⟩
  obtain ⟨p1, T1, hp1_lo, her8⟩ := hfr1_res
  rw [her8] at hfr2
  have hsf1_eq : x8 :: (P ++ p1.map coms ++ T1) = (x8 :: P) ++ p1.map coms ++ T1 := rfl
  rw [hsf1_eq] at hfr2
  obtain ⟨y8, P1', P1, p2, T2, hP1, hy8, hg1, hl1, hp2_lo, -, rfl⟩ :=
    goodCnt91_open_step hcoms (by omega) (by omega) (by omega) hfr2
  simp only [List.cons.injEq] at hP1
  obtain ⟨rfl, rfl⟩ := hP1
  obtain ⟨yt2, Pt2', Pt2, p3, T3, hPt2, hyt2, hgt2, hlt2, hp3_lo, -, rfl⟩ :=
    goodCnt91_tag_step hcoms (by omega) (by omega) (by omega) (by omega) ht2
  rw [hPt2, goodCnt91_cons_le4 hyt2] at hg1
  have hPt2_good : goodCnt91 Pt2 = 0 := by omega
  have hPt2_len : Pt2.length ≤ 84 := by
    rw [hPt2] at hl1; simp only [List.length_cons] at hl1; omega
  obtain ⟨yt3, Pt3', _, _, _, hPt3, hyt3, -, -, -, -, -⟩ :=
    goodCnt91_tag_step hcoms (by omega) (by omega) (by omega) hPt2_len ht3
  rw [hPt3, goodCnt91_cons_le4 hyt3] at hPt2_good
  omega

/-- `W1a` Group 1 (`P2ad(0, 1)`) analysis on `pool.map coms ++ T0` (`pool.length = 91`). -/
private theorem analyze_w1a_g1 {coms : Fin 91 → ByteArray}
    (hsha : ∀ b, (ops.sha256 b).size = 32) (hcoms : ∀ j, (coms j).size = 32)
    {pool : List (Fin 91)} (hpool : pool.length = 91) {T0 : List ByteArray}
    {n pc pb : ℕ} {st1 : ExecState}
    (hrun : Runs ops ver script tagH256W1aGroup1 (mkSt (pool.map coms ++ T0) n pc pb) st1) :
    ∃ x0 x1, ∃ w1 w0 : ℕ, ∃ ta : ByteArray, ∃ pool' : List (Fin 91), ∃ T' : List ByteArray,
      T0[0]? = some x0 ∧
      (T0.eraseIdx 0)[0]? = some x1 ∧
      decodeNum x1 = some (w1 : ℤ) ∧
      decodeNum x0 = some (w0 : ℤ) ∧
      ta = encodeNum (((w0 : ℤ) - w1).natAbs : ℤ) ∧
      ta.size ≤ 4 ∧
      decodeNum ta = some (((w0 : ℤ) - w1).natAbs : ℤ) ∧
      89 ≤ pool'.length ∧ pool'.length ≤ 91 ∧
      st1 = mkSt ([ta] ++ pool'.map coms ++ T') (n + 13) (pc + tagH256W1aGroup1.size) pb ∧
      (pool'.length = 89 →
        ∃ idx1 : ℕ, ∃ hk1 : idx1 < pool.length,
        ∃ idx0 : ℕ, ∃ hk0 : idx0 < (pool.eraseIdx idx1).length,
        ∃ H1 H0,
          w1 = 3 + idx1 ∧ w0 = 2 + idx0 ∧
          pool' = (pool.eraseIdx idx1).eraseIdx idx0 ∧
          T' = (T0.eraseIdx 0).eraseIdx 0 ∧
          ((T0.eraseIdx 0).eraseIdx 0)[37]? = some H1 ∧
          ((T0.eraseIdx 0).eraseIdx 0)[36]? = some H0 ∧
          ops.hash256 H1 = coms pool[idx1] ∧
          ops.hash256 H0 = coms (pool.eraseIdx idx1)[idx0]) := by
  have hpc := hrun.pc
  obtain ⟨s1, s2, s3, s4, s5, h1, h2, h3, h4, h5, h6⟩ := split_w1a_g1.mp hrun
  obtain ⟨x0, hx0, rfl⟩ := fixedRollH256_inv (by omega) h1
  have hget0 : T0[0]? = some x0 ∧
      (pool.map coms ++ T0).eraseIdx 91 = pool.map coms ++ T0.eraseIdx 0 := by
    have hg : (pool.map coms ++ T0)[91]? = T0[91 - (pool.map coms).length]? :=
      List.getElem?_append_right (by simp [hpool])
    have he : (pool.map coms ++ T0).eraseIdx 91 =
        pool.map coms ++ T0.eraseIdx (91 - (pool.map coms).length) :=
      List.eraseIdx_append_of_length_le (by simp [hpool]) T0
    simp only [List.length_map, hpool, Nat.sub_self] at hg he
    rw [hg] at hx0; exact ⟨hx0, he⟩
  rw [hget0.2] at h2
  obtain ⟨x1, hx1, rfl⟩ := fixedRollH256_inv (by omega) h2
  have hget1 : (T0.eraseIdx 0)[0]? = some x1 ∧
      (x0 :: (pool.map coms ++ T0.eraseIdx 0)).eraseIdx 92 =
        x0 :: (pool.map coms ++ (T0.eraseIdx 0).eraseIdx 0) := by
    simp only [List.getElem?_cons_succ, List.eraseIdx_cons_succ] at hx1 ⊢
    have hg : (pool.map coms ++ T0.eraseIdx 0)[91]? =
        (T0.eraseIdx 0)[91 - (pool.map coms).length]? :=
      List.getElem?_append_right (by simp [hpool])
    have he : (pool.map coms ++ T0.eraseIdx 0).eraseIdx 91 =
        pool.map coms ++ (T0.eraseIdx 0).eraseIdx (91 - (pool.map coms).length) :=
      List.eraseIdx_append_of_length_le (by simp [hpool]) (T0.eraseIdx 0)
    simp only [List.length_map, hpool, Nat.sub_self] at hg he
    rw [hg] at hx1; exact ⟨hx1, by rw [he]⟩
  rw [hget1.2] at h3
  set T1 := (T0.eraseIdx 0).eraseIdx 0
  rw [runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))] at h3
  th256_simp [] at h3
  obtain ⟨-, -, rfl⟩ := h3
  obtain ⟨y1', R1, w1, X1, H1, hS1, hw1, hX1, hH1, hHash1, hR1len, rfl⟩ :=
    openCheckH256_inv (by omega) (by omega) h4
  obtain ⟨rfl, rfl⟩ := List.cons.inj hS1
  have hX1sz : X1.size = 32 := by rw [← hHash1]; exact hsha (ops.sha256 H1)
  have hx1_le4 : x1.size ≤ 4 := decodeNum_size_le_four hw1
  have hw1_lt : w1 ≤ MAX_STACK := by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hX1; omega
  have hw1_ge3 : 3 ≤ w1 := by
    by_contra hlt
    have hcases : w1 = 0 ∨ w1 = 1 ∨ w1 = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hX1
      subst hX1
      simp only [List.eraseIdx_cons_zero] at h5
      obtain ⟨y0', R0, w0, X0, H0, hS0, -, hX0, -, -, -, rfl⟩ :=
        openCheckH256_inv (by omega) (by omega) h5
      obtain ⟨rfl, rfl⟩ := List.cons.inj hS0
      obtain ⟨za, zb, Rsa, a, b, hSsa, ha, -, -⟩ := subAbsH256_inv h6
      rcases w0 with _ | w0'
      · simp only [List.eraseIdx_cons_zero] at hSsa
        exact decodeNum_pool_head_ne91 hcoms (by rw [hSsa]; rfl) (by omega) ha
      · simp only [List.eraseIdx_cons_succ, List.cons.injEq] at hSsa
        have h4 := decodeNum_size_le_four (hSsa.1 ▸ ha); omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hX1
      rw [hX1] at hx1_le4; omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hX1
      subst hX1
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h5
      obtain ⟨y0', R0, w0, X0, H0, hS0, hw0, -, -, -, -, -⟩ :=
        openCheckH256_inv (by omega) (by omega) h5
      have h4 := decodeNum_size_le_four ((List.cons.inj hS0).1 ▸ hw0); omega
  have hS1_eq : x0 :: x1 :: x0 :: (pool.map coms ++ T1) = [x0, x1, x0] ++ pool.map coms ++ T1 := rfl
  rw [hS1_eq] at hX1 hH1 h5
  have hstep1 : (∃ k1 : ℕ, ∃ hk1 : k1 < pool.length, w1 = 3 + k1 ∧ X1 = coms pool[k1] ∧
        ([x0, x1, x0] ++ pool.map coms ++ T1).eraseIdx w1 =
          [x0, x1, x0] ++ (pool.eraseIdx k1).map coms ++ T1) ∨
      (3 + pool.length ≤ w1 ∧
        ([x0, x1, x0] ++ pool.map coms ++ T1).eraseIdx w1 =
          [x0, x1, x0] ++ pool.map coms ++ T1.eraseIdx (w1 - (3 + pool.length))) := by
    rcases var_roll_three_way91 hX1 with ⟨hlt, _⟩ | hmid | hrt
    · simp only [List.length_cons, List.length_nil] at hlt; omega
    · left; simpa only [List.length_cons, List.length_nil] using hmid
    · right; simpa only [List.length_cons, List.length_nil] using hrt
  have hfinish : ∀ (p1 : List (Fin 91)) (T1' : List ByteArray) (hp1_lo : 90 ≤ p1.length)
      (hp1_hi : p1.length ≤ 91)
      (her1 : ([x0, x1, x0] ++ pool.map coms ++ T1).eraseIdx w1 = [x0, x1, x0] ++ p1.map coms ++ T1'),
      ∃ w0 : ℕ, ∃ ta : ByteArray, ∃ p2 : List (Fin 91), ∃ T2' : List ByteArray,
        decodeNum x0 = some (w0 : ℤ) ∧
        ta = encodeNum (((w0 : ℤ) - w1).natAbs : ℤ) ∧
        ta.size ≤ 4 ∧
        decodeNum ta = some (((w0 : ℤ) - w1).natAbs : ℤ) ∧
        p1.length - 1 ≤ p2.length ∧ p2.length ≤ p1.length ∧
        st1 = mkSt ([ta] ++ p2.map coms ++ T2') (n + 13) (pc + tagH256W1aGroup1.size) pb ∧
        (p2.length = p1.length - 1 →
          ∃ idx0 : ℕ, ∃ hk0 : idx0 < p1.length, ∃ H0,
            w0 = 2 + idx0 ∧ p2 = p1.eraseIdx idx0 ∧ T2' = T1' ∧
            (p1.length = 90 → T1'[36]? = some H0) ∧
            ops.hash256 H0 = coms p1[idx0]) := by
    intro p1 T1' hp1_lo hp1_hi her1
    rw [her1] at h5
    obtain ⟨y0', R0, w0, X0, H0, hS0, hw0, hX0, hH0, hHash0, hR0len, rfl⟩ :=
      openCheckH256_inv (by omega) (by omega) h5
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hS0
    obtain ⟨rfl, rfl⟩ := hS0
    have hx0_le4 : x0.size ≤ 4 := decodeNum_size_le_four hw0
    have hX0sz : X0.size = 32 := by rw [← hHash0]; exact hsha (ops.sha256 H0)
    have hw0_lt : w0 ≤ MAX_STACK := by
      have := (List.getElem?_eq_some_iff.mp hX0).1; omega
    have hR0_eq : x1 :: x0 :: (p1.map coms ++ T1') = [x1, x0] ++ p1.map coms ++ T1' := rfl
    rw [hR0_eq] at hX0 hH0 h6
    have hU2 : ∀ u ∈ ([x1, x0] : List ByteArray), u.size ≤ 4 := by
      intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> assumption
    obtain ⟨-, hvar0⟩ := ghost_var_roll_91 hU2 hX0 hX0sz
    have hta := encodeNum_absDiff_size_le_four91 hw0_lt hw1_lt
    rcases hvar0 with ⟨idx0, hk0, hw0_eq, hX0_eq, her0⟩ | ⟨-, -, her0⟩
    · rw [her0] at hH0 h6
      obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbsH256_inv h6
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
      obtain ⟨rfl, rfl, rfl⟩ := hSsa
      have ha_eq : a = (w1 : ℤ) := Option.some.inj (ha.symm.trans hw1)
      have hb_eq : b = (w0 : ℤ) := Option.some.inj (hb.symm.trans hw0)
      subst ha_eq hb_eq
      have hp2_len : (p1.eraseIdx idx0).length = p1.length - 1 := by simp [List.length_eraseIdx, hk0]
      refine ⟨w0, encodeNum (((w0 : ℤ) - w1).natAbs : ℤ), p1.eraseIdx idx0, T1', hw0, rfl,
        hta.1, hta.2, by omega, by omega, mkSt_congr (by omega) hpc, fun _ => ?_⟩
      refine ⟨idx0, hk0, H0, by simpa using hw0_eq, rfl, rfl, fun hp90 => ?_, by rw [hHash0, hX0_eq]⟩
      have hge : ([x1, x0] : List ByteArray).length + ((p1.eraseIdx idx0).map coms).length ≤ 127 := by
        simp [hp2_len, hp90]
      have hget := getElem?_app3_right (U := [x1, x0]) (M := (p1.eraseIdx idx0).map coms) (T := T1') hge
      simp only [List.length_cons, List.length_nil, List.length_map, hp2_len, hp90] at hget
      rw [hget] at hH0; exact hH0
    · rw [her0] at h6
      obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbsH256_inv h6
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
      obtain ⟨rfl, rfl, rfl⟩ := hSsa
      have ha_eq : a = (w1 : ℤ) := Option.some.inj (ha.symm.trans hw1)
      have hb_eq : b = (w0 : ℤ) := Option.some.inj (hb.symm.trans hw0)
      subst ha_eq hb_eq
      exact ⟨w0, encodeNum (((w0 : ℤ) - w1).natAbs : ℤ), p1,
        T1'.eraseIdx (w0 - ([x1, x0].length + p1.length)), hw0, rfl,
        hta.1, hta.2, by omega, le_rfl, mkSt_congr (by omega) hpc, fun hcontra => by omega⟩
  rcases hstep1 with ⟨k1, hk1, hw1_eq, hX1_eq, her1⟩ | ⟨-, her1⟩
  · have hp1_len : (pool.eraseIdx k1).length = 90 := by
      rw [List.length_eraseIdx_of_lt hk1, hpool]
    obtain ⟨w0, ta, p2, T2', hw0, hta_eq, hta_sz, hta_dec, hp2_lo, hp2_hi, hst1, hclean0⟩ :=
      hfinish (pool.eraseIdx k1) T1 (by omega) (by omega) her1
    refine ⟨x0, x1, w1, w0, ta, p2, T2', hget0.1, hget1.1, hw1, hw0, hta_eq, hta_sz, hta_dec,
      by omega, by omega, hst1, fun hp89 => ?_⟩
    obtain ⟨idx0, hk0, H0, hw0_eq, rfl, rfl, hH0_get, hH0_hash⟩ := hclean0 (by omega)
    rw [her1] at hH1
    have hge1 : ([x0, x1, x0] : List ByteArray).length +
        ((pool.eraseIdx k1).map coms).length ≤ 130 := by simp [hp1_len]
    have hgetH1 := getElem?_app3_right (U := [x0, x1, x0]) (M := (pool.eraseIdx k1).map coms)
      (T := T1) hge1
    simp only [List.length_cons, List.length_nil, List.length_map, hp1_len] at hgetH1
    rw [hgetH1] at hH1
    exact ⟨k1, hk1, idx0, hk0, H1, H0, hw1_eq, hw0_eq, rfl, rfl, hH1, hH0_get hp1_len,
      by rw [hHash1, hX1_eq], hH0_hash⟩
  · obtain ⟨w0, ta, p2, T2', hw0, hta_eq, hta_sz, hta_dec, hp2_lo, hp2_hi, hst1, _⟩ :=
      hfinish pool _ (by omega) (by omega) her1
    exact ⟨x0, x1, w1, w0, ta, p2, T2', hget0.1, hget1.1, hw1, hw0, hta_eq, hta_sz, hta_dec,
      by omega, by omega, hst1, fun hp89 => by omega⟩

/-- `W1a` Group 2 (`F21a(2,3,4)`) analysis on `[ta] ++ pool1.map coms ++ T1`
(`89 ≤ pool1.length ≤ 91`). Forces `pool1.length = 89` directly via `f21a_inner_sizes`. -/
private theorem analyze_w1a_g2 {coms : Fin 91 → ByteArray}
    (hsha : ∀ b, (ops.sha256 b).size = 32) (hcoms : ∀ j, (coms j).size = 32)
    {ta : ByteArray} (hta : ta.size ≤ 4)
    {pool1 : List (Fin 91)} (hp1_lo : 89 ≤ pool1.length) (hp1_hi : pool1.length ≤ 91)
    {T1 : List ByteArray} {n pc pb : ℕ} {st2 : ExecState}
    (hrun : Runs ops ver script tagH256W1aGroup2 (mkSt ([ta] ++ pool1.map coms ++ T1) n pc pb) st2) :
    pool1.length = 89 ∧
    ∃ x2 x3 x4, ∃ w4 w3 w2 : ℕ, ∃ tb : ByteArray, ∃ pool2 : List (Fin 91), ∃ T2' : List ByteArray,
      T1[0]? = some x2 ∧
      (T1.eraseIdx 0)[0]? = some x3 ∧
      ((T1.eraseIdx 0).eraseIdx 0)[0]? = some x4 ∧
      decodeNum x4 = some (w4 : ℤ) ∧
      decodeNum x3 = some (w3 : ℤ) ∧
      decodeNum x2 = some (w2 : ℤ) ∧
      tb = encodeNum (((w2 : ℤ) - w3).natAbs : ℤ) ∧
      tb.size ≤ 4 ∧
      decodeNum tb = some (((w2 : ℤ) - w3).natAbs : ℤ) ∧
      85 ≤ pool2.length ∧ pool2.length ≤ 89 ∧
      st2 = mkSt ([tb, ta] ++ pool2.map coms ++ T2') (n + 22) (pc + tagH256W1aGroup2.size) pb ∧
      (pool2.length = 85 →
        ∃ idx4 : ℕ, ∃ hk4 : idx4 < pool1.length,
        ∃ idx3 : ℕ, ∃ hk3 : idx3 < (pool1.eraseIdx idx4).length,
        ∃ idx2 : ℕ, ∃ hk2 : idx2 < ((pool1.eraseIdx idx4).eraseIdx idx3).length,
        ∃ idxt0 : ℕ, ∃ hkt0 : idxt0 < (((pool1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2).length,
        ∃ H4 H3 H2 tag0,
          w4 = 6 + idx4 ∧ w3 = 5 + idx3 ∧ w2 = 4 + idx2 ∧ w4 = 3 + idxt0 ∧
          pool2 = (((pool1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2).eraseIdx idxt0 ∧
          let T2a := ((T1.eraseIdx 0).eraseIdx 0).eraseIdx 0
          T2' = T2a.eraseIdx 9 ∧
          T2a[37]? = some H4 ∧ T2a[36]? = some H3 ∧ T2a[35]? = some H2 ∧ T2a[9]? = some tag0 ∧
          ops.hash256 H4 = coms pool1[idx4] ∧
          ops.hash256 H3 = coms (pool1.eraseIdx idx4)[idx3] ∧
          ops.hash256 H2 = coms ((pool1.eraseIdx idx4).eraseIdx idx3)[idx2] ∧
          ops.sha256 tag0 = coms (((pool1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2)[idxt0]) := by
  have hpc := hrun.pc
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    split_w1a_g2.mp hrun
  obtain ⟨x2, hx2, rfl⟩ := fixedRollH256_inv (by omega) h1
  have hp1_89 : pool1.length = 89 := by
    by_contra hne
    have hp1_ge : 90 ≤ pool1.length := by omega
    have hx2_mid := getElem?_app3_mid (U := [ta]) (M := pool1.map coms) (T := T1) (d := 90)
      (by simp) (by simp; omega)
    have her2 := eraseIdx_app3_mid (U := [ta]) (M := pool1.map coms) (T := T1) (d := 90)
      (by simp) (by simp; omega)
    rw [hx2_mid, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)] at hx2
    have hx2_32 : x2.size = 32 := (Option.some.inj hx2) ▸ hcoms _
    rw [List.eraseIdx_map] at her2
    simp only [List.length_cons, List.length_nil] at her2
    rw [her2] at h2
    set pa := pool1.eraseIdx 89
    have hpa_len : pa.length = pool1.length - 1 := by
      simp [pa, List.length_eraseIdx, show 89 < pool1.length by omega]
    obtain ⟨x3, hx3, rfl⟩ := fixedRollH256_inv (by omega) h2
    have hS1_eq : x2 :: ([ta] ++ pa.map coms ++ T1) = [x2, ta] ++ pa.map coms ++ T1 := rfl
    rw [hS1_eq] at hx3 h3
    have hstep3 : ∃ pb' : List (Fin 91), ∃ T1b : List ByteArray, 88 ≤ pb'.length ∧
        ([x2, ta] ++ pa.map coms ++ T1).eraseIdx 91 = [x2, ta] ++ pb'.map coms ++ T1b := by
      rcases var_roll_three_way91 hx3 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pa.eraseIdx k, T1, by simp [List.length_eraseIdx, hk]; omega, her⟩
      · exact ⟨pa, _, by omega, her⟩
    obtain ⟨pb', T1b, hpb_lo, her3⟩ := hstep3
    rw [her3] at h3
    obtain ⟨x4, hx4, rfl⟩ := fixedRollH256_inv (by omega) h3
    have hS2_eq : x3 :: ([x2, ta] ++ pb'.map coms ++ T1b) = [x3, x2, ta] ++ pb'.map coms ++ T1b := rfl
    rw [hS2_eq] at hx4 h4
    have hstep4 : ∃ pc' : List (Fin 91), ∃ T1c : List ByteArray, 87 ≤ pc'.length ∧
        ([x3, x2, ta] ++ pb'.map coms ++ T1b).eraseIdx 92 = [x3, x2, ta] ++ pc'.map coms ++ T1c := by
      rcases var_roll_three_way91 hx4 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pb'.eraseIdx k, T1b, by simp [List.length_eraseIdx, hk]; omega, her⟩
      · exact ⟨pb', _, by omega, her⟩
    obtain ⟨pc', T1c, hpc_lo, her4⟩ := hstep4
    rw [her4] at h4
    rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
    th256_simp [] at h4
    obtain ⟨-, -, rfl⟩ := h4
    have hS4_eq : x4 :: x3 :: x2 :: x4 :: x3 :: x2 :: ta :: (pc'.map coms ++ T1c) =
        [x4, x3, x2, x4, x3, x2, ta] ++ pc'.map coms ++ T1c := rfl
    rw [hS4_eq] at h5
    have ⟨_, _, hx2_le4⟩ := f21a_inner_sizes hcoms
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hta h5 h6 h7 h8 h9
    omega
  refine ⟨hp1_89, ?_⟩
  have hg2 := getElem?_app3_right (U := [ta]) (M := pool1.map coms) (T := T1) (d := 90) (by simp [hp1_89])
  have he2 := eraseIdx_app3_right (U := [ta]) (M := pool1.map coms) (T := T1) (d := 90) (by simp [hp1_89])
  simp only [List.length_cons, List.length_nil, List.length_map, hp1_89] at hg2 he2
  rw [hg2] at hx2; rw [he2] at h2
  obtain ⟨x3, hx3, rfl⟩ := fixedRollH256_inv (by omega) h2
  have hS1_eq : x2 :: ([ta] ++ pool1.map coms ++ T1.eraseIdx 0) =
      [x2, ta] ++ pool1.map coms ++ T1.eraseIdx 0 := rfl
  rw [hS1_eq] at hx3 h3
  have hg3' := getElem?_app3_right (U := [x2, ta]) (M := pool1.map coms) (T := T1.eraseIdx 0)
    (d := 91) (by simp [hp1_89])
  have he3' := eraseIdx_app3_right (U := [x2, ta]) (M := pool1.map coms) (T := T1.eraseIdx 0)
    (d := 91) (by simp [hp1_89])
  simp only [List.length_cons, List.length_nil, List.length_map, hp1_89] at hg3' he3'
  rw [hg3'] at hx3; rw [he3'] at h3
  obtain ⟨x4, hx4, rfl⟩ := fixedRollH256_inv (by omega) h3
  have hS2_eq : x3 :: ([x2, ta] ++ pool1.map coms ++ (T1.eraseIdx 0).eraseIdx 0) =
      [x3, x2, ta] ++ pool1.map coms ++ (T1.eraseIdx 0).eraseIdx 0 := rfl
  rw [hS2_eq] at hx4 h4
  have hg4' := getElem?_app3_right (U := [x3, x2, ta]) (M := pool1.map coms)
    (T := (T1.eraseIdx 0).eraseIdx 0) (d := 92) (by simp [hp1_89])
  have he4' := eraseIdx_app3_right (U := [x3, x2, ta]) (M := pool1.map coms)
    (T := (T1.eraseIdx 0).eraseIdx 0) (d := 92) (by simp [hp1_89])
  simp only [List.length_cons, List.length_nil, List.length_map, hp1_89] at hg4' he4'
  rw [hg4'] at hx4; rw [he4'] at h4
  set T2a := ((T1.eraseIdx 0).eraseIdx 0).eraseIdx 0
  rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
  th256_simp [] at h4
  obtain ⟨-, -, rfl⟩ := h4
  have hS4_eq : x4 :: x3 :: x2 :: x4 :: x3 :: x2 :: ta :: (pool1.map coms ++ T2a) =
      [x4, x3, x2, x4, x3, x2, ta] ++ pool1.map coms ++ T2a := rfl
  rw [hS4_eq] at h5
  have ⟨hx4_le4, hx3_le4, hx2_le4⟩ := f21a_inner_sizes hcoms
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hta h5 h6 h7 h8 h9
  have hU6 : ∀ u ∈ ([x3, x2, x4, x3, x2, ta] : List ByteArray), u.size ≤ 4 := by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hU5 : ∀ u ∈ ([x2, x4, x3, x2, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU6 u (List.mem_cons_of_mem _ hu)
  have hU4 : ∀ u ∈ ([x4, x3, x2, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU5 u (List.mem_cons_of_mem _ hu)
  have hU3 : ∀ u ∈ ([x3, x2, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU4 u (List.mem_cons_of_mem _ hu)
  obtain ⟨w4, H4, pA, TA, hw4, hw4_lt, hpA_lo, hpA_hi, rfl, hclean4⟩ :=
    ghost_open91_clean hsha (by omega) (by omega) hU6 h5
  obtain ⟨w3, H3, pB, TB, hw3, hw3_lt, hpB_lo, hpB_hi, rfl, hclean3⟩ :=
    ghost_open91_clean hsha (by omega) (by omega) hU5 h6
  obtain ⟨w2, H2, pC, TC, hw2, hw2_lt, hpC_lo, hpC_hi, rfl, hclean2⟩ :=
    ghost_open91_clean hsha (by omega) (by omega) hU4 h7
  obtain ⟨wt0, tag0, pD, TD, hwt0, hpD_lo, hpD_hi, rfl, hcleant0⟩ :=
    ghost_tag91_clean hsha (by omega) (by omega) hU3 (by simp; omega) h8
  obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbsH256_inv h9
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
  obtain ⟨rfl, rfl, rfl⟩ := hSsa
  have ha_eq : a = (w3 : ℤ) := Option.some.inj (ha.symm.trans hw3)
  have hb_eq : b = (w2 : ℤ) := Option.some.inj (hb.symm.trans hw2)
  have hwt0_eq : wt0 = w4 := by have := Option.some.inj (hwt0.symm.trans hw4); omega
  subst ha_eq hb_eq wt0
  have htb := encodeNum_absDiff_size_le_four91 hw2_lt hw3_lt
  have hpb := bounds4_91 hpA_lo hpA_hi hpB_lo hpB_hi hpC_lo hpC_hi hpD_lo hpD_hi
  rw [hp1_89] at hpb
  refine ⟨x2, x3, x4, w4, w3, w2, encodeNum (((w2 : ℤ) - w3).natAbs : ℤ), pD, TD,
    hx2, hx3, hx4, hw4, hw3, hw2, rfl, htb.1, htb.2, hpb.1, hpb.2,
    mkSt_congr (by omega) hpc, fun hp85 => ?_⟩
  have ⟨hpA_88, hpB_87, hpC_86⟩ : pA.length = 88 ∧ pB.length = 87 ∧ pC.length = 86 := by
    have h := squeeze4_91 hpA_lo hpA_hi hpB_lo hpB_hi hpC_lo hpC_hi hpD_lo hpD_hi (by rw [hp1_89, hp85])
    rw [hp85] at h; exact h
  obtain ⟨idx4, hk4, hw4_eq, rfl, rfl, hH4_get, hH4_hash⟩ :=
    hclean4 (by rw [hpA_88, hp1_89]) (by rw [hp1_89]; decide)
  obtain ⟨idx3, hk3, hw3_eq, rfl, rfl, hH3_get, hH3_hash⟩ :=
    hclean3 (by rw [hpB_87, hpA_88]) (by rw [hpA_88]; decide)
  obtain ⟨idx2, hk2, hw2_eq, rfl, rfl, hH2_get, hH2_hash⟩ :=
    hclean2 (by rw [hpC_86, hpB_87]) (by rw [hpB_87]; decide)
  obtain ⟨idxt0, hkt0, hwt0_eq', rfl, htag0_get, rfl, htag0_hash⟩ :=
    hcleant0 (by rw [hp85, hpC_86]) (by rw [hpC_86]; decide)
  have hlA : (pool1.eraseIdx idx4).length = 88 := by rw [List.length_eraseIdx_of_lt hk4, hp1_89]
  have hlB : ((pool1.eraseIdx idx4).eraseIdx idx3).length = 87 := by
    rw [List.length_eraseIdx_of_lt hk3, hlA]
  have hlC : (((pool1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2).length = 86 := by
    rw [List.length_eraseIdx_of_lt hk2, hlB]
  simp only [List.length_cons, List.length_nil, hp1_89, hlA, hlB, hlC]
    at hw4_eq hw3_eq hw2_eq hwt0_eq' hH4_get hH3_get hH2_get htag0_get
  exact ⟨idx4, hk4, idx3, hk3, idx2, hk2, idxt0, hkt0, H4, H3, H2, tag0,
    hw4_eq, hw3_eq, hw2_eq, hwt0_eq', rfl, by simp only [List.length_cons, List.length_nil, hlC],
    hH4_get (by decide), hH3_get (by decide), hH2_get (by decide), htag0_get,
    hH4_hash, hH3_hash, hH2_hash, htag0_hash⟩

/-- Inside `W1a` Group 3 (`J4i(5,6,7)`), running `open(131), open(127), open(122), SUB, SUB,
tag(90)` followed by `Group4 + tag(86) + tag(84)` forces `x7.size ≤ 4 ∧ x6.size ≤ 4 ∧ x5.size ≤ 4`. -/
private theorem w1a_g3_inner_sizes {coms : Fin 91 → ByteArray}
    (hcoms : ∀ j, (coms j).size = 32)
    {x7 x6 x5 tb ta : ByteArray} {pool : List (Fin 91)} {T : List ByteArray}
    {n pc pb : ℕ} {s5 s6 s7 s8 st3 st4 st5 st6 : ExecState}
    (hpool_lo : 78 ≤ pool.length) (htb : tb.size ≤ 4) (hta : ta.size ≤ 4)
    (h5 : Runs ops ver script (tagH256OpenCheck 131)
      (mkSt ([x7, x6, x5, x7, x6, x5, tb, ta] ++ pool.map coms ++ T) n pc pb) s5)
    (h6 : Runs ops ver script (tagH256OpenCheck 127) s5 s6)
    (h7 : Runs ops ver script (tagH256OpenCheck 122) s6 s7)
    (h8 : Runs ops ver script (ByteArray.mk #[OP_SUB, OP_SUB]) s7 s8)
    (h9 : Runs ops ver script (tagH256TagCheck 90) s8 st3)
    (hg4 : Runs ops ver script tagH256W1aGroup4 st3 st4)
    (ht2 : Runs ops ver script (tagH256TagCheck 86) st4 st5)
    (ht3 : Runs ops ver script (tagH256TagCheck 84) st5 st6) :
    x7.size ≤ 4 ∧ x6.size ≤ 4 ∧ x5.size ≤ 4 := by
  obtain ⟨y1, P1', P1, p1, T1, hP0, hy1, hg1, hl1, hp1_lo, -, rfl⟩ :=
    goodCnt91_open_step hcoms (by omega) (by omega) (by omega) h5
  simp only [List.cons.injEq] at hP0
  obtain ⟨rfl, rfl⟩ := hP0
  obtain ⟨y2, P2', P2, p2, T2, hP1, hy2, hg2, hl2, hp2_lo, -, rfl⟩ :=
    goodCnt91_open_step hcoms (by omega) (by omega) (by omega) h6
  obtain ⟨y3, P3', P3, p3, T3, hP2, hy3, hg3', hl3, hp3_lo, -, rfl⟩ :=
    goodCnt91_open_step hcoms (by omega) (by omega) (by omega) h7
  obtain ⟨z0, z1, z2, Rss, a, b, c, hSss, hz0, hz1, hz2, rfl⟩ := subSubH256_inv h8
  rcases P3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, restP3⟩⟩⟩
  · exfalso; exact decodeNum_pool_head_ne91 hcoms (by rw [List.nil_append] at hSss; rw [hSss]; rfl) (by omega) hz0
  · exfalso
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSss
    exact decodeNum_pool_head_ne91 hcoms (by rw [hSss.2]; rfl) (by omega) hz1
  · exfalso
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSss
    exact decodeNum_pool_head_ne91 hcoms (by rw [hSss.2.2]; rfl) (by omega) hz2
  · simp only [List.cons_append, List.cons.injEq] at hSss
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hSss
    have hrest_len : restP3.length ≤ 2 := by
      have h1' : P1.length ≤ 7 := by simpa using hl1
      rw [hP1] at h1'; simp only [List.length_cons] at h1'
      have h2' : P2.length ≤ 6 := by omega
      rw [hP2] at h2'; simp only [List.length_cons] at h2'
      simp only [List.length_cons] at hl3; omega
    set U3 := encodeNum (c - b + a) :: restP3
    have hU3_eq : encodeNum (c - b + a) :: (restP3 ++ p3.map coms ++ T3) =
        U3 ++ p3.map coms ++ T3 := rfl
    rw [hU3_eq] at h9
    obtain ⟨yt1, Pt1', Pt1, p4, T4, hPt1, hyt1, hgt1, hlt1, hp4_lo, -, rfl⟩ :=
      goodCnt91_tag_step hcoms (by omega) (by omega) (by omega) (by dsimp [U3]; simp; omega) h9
    have hPt1_len : Pt1.length ≤ 2 := by
      have hUlen : U3.length ≤ 3 := by dsimp [U3]; simp; omega
      rw [hPt1] at hUlen; simp only [List.length_cons] at hUlen; omega
    have hcontra : goodCnt91 [x6, x5, x7, x6, x5, tb, ta] ≤ 5 → False := by
      intro hle5
      rw [hP1, goodCnt91_cons_le4 hy2] at hg1
      rw [hP2, goodCnt91_cons_le4 hy3] at hg2
      rw [goodCnt91_cons_le4 (decodeNum_size_le_four hz0),
        goodCnt91_cons_le4 (decodeNum_size_le_four hz1),
        goodCnt91_cons_le4 (decodeNum_size_le_four hz2)] at hg3'
      have hrg : goodCnt91 restP3 = 0 := by omega
      have hU3g : goodCnt91 U3 ≤ 1 := by
        dsimp only [U3]
        have := goodCnt91_cons_le (encodeNum (c - b + a)) restP3; omega
      rw [hPt1, goodCnt91_cons_le4 hyt1] at hU3g
      have hPt1g : goodCnt91 Pt1 = 0 := by omega
      exact goodCnt91_w1a_suffix_from_g4 hcoms (by omega) hPt1_len (by omega) hg4 ht2 ht3
    refine ⟨hy1, ?_, ?_⟩
    · by_contra hx6
      apply hcontra
      simp only [goodCnt91, List.filter_cons, List.filter_nil,
        decide_eq_false (show ¬ x6.size ≤ 4 from hx6), decide_eq_true hy1,
        decide_eq_true htb, decide_eq_true hta]
      split_ifs <;> simp_all
    · by_contra hx5
      apply hcontra
      simp only [goodCnt91, List.filter_cons, List.filter_nil,
        decide_eq_false (show ¬ x5.size ≤ 4 from hx5), decide_eq_true hy1,
        decide_eq_true htb, decide_eq_true hta]
      split_ifs <;> simp_all

/-- `W1a` Group 3 (`J4i(5,6,7)`) analysis on `[tb, ta] ++ pool2.map coms ++ T2`
(`85 ≤ pool2.length ≤ 89`). Forces `pool2.length = 85`. -/
private theorem analyze_w1a_g3 {coms : Fin 91 → ByteArray}
    (hsha : ∀ b, (ops.sha256 b).size = 32) (hcoms : ∀ j, (coms j).size = 32)
    {tb ta : ByteArray} (htb : tb.size ≤ 4) (hta : ta.size ≤ 4)
    {pool2 : List (Fin 91)} (hp2_lo : 85 ≤ pool2.length) (hp2_hi : pool2.length ≤ 89)
    {T2 : List ByteArray} {n pc pb : ℕ} {st3 st4 st5 st6 : ExecState}
    (hrun : Runs ops ver script tagH256W1aGroup3 (mkSt ([tb, ta] ++ pool2.map coms ++ T2) n pc pb) st3)
    (hg4 : Runs ops ver script tagH256W1aGroup4 st3 st4)
    (ht2 : Runs ops ver script (tagH256TagCheck 86) st4 st5)
    (ht3 : Runs ops ver script (tagH256TagCheck 84) st5 st6) :
    pool2.length = 85 ∧
    ∃ x5 x6 x7, ∃ w7 w6 w5 : ℕ, ∃ pool3 : List (Fin 91), ∃ T3' : List ByteArray,
      T2[0]? = some x5 ∧
      (T2.eraseIdx 0)[0]? = some x6 ∧
      ((T2.eraseIdx 0).eraseIdx 0)[0]? = some x7 ∧
      decodeNum x7 = some (w7 : ℤ) ∧
      decodeNum x6 = some (w6 : ℤ) ∧
      decodeNum x5 = some (w5 : ℤ) ∧
      81 ≤ pool3.length ∧ pool3.length ≤ 85 ∧
      st3 = mkSt ([tb, ta] ++ pool3.map coms ++ T3') (n + 22) (pc + tagH256W1aGroup3.size) pb ∧
      (pool3.length = 81 →
        ∃ idx7 : ℕ, ∃ hk7 : idx7 < pool2.length,
        ∃ idx6 : ℕ, ∃ hk6 : idx6 < (pool2.eraseIdx idx7).length,
        ∃ idx5 : ℕ, ∃ hk5 : idx5 < ((pool2.eraseIdx idx7).eraseIdx idx6).length,
        ∃ idxt1 : ℕ, ∃ hkt1 : idxt1 < (((pool2.eraseIdx idx7).eraseIdx idx6).eraseIdx idx5).length,
        ∃ H7 H6 H5 tag1,
          w7 = 7 + idx7 ∧ w6 = 6 + idx6 ∧ w5 = 5 + idx5 ∧
          (w5 : ℤ) - (w6 : ℤ) + (w7 : ℤ) = (2 + idxt1 : ℕ) ∧
          pool3 = (((pool2.eraseIdx idx7).eraseIdx idx6).eraseIdx idx5).eraseIdx idxt1 ∧
          let T3a := ((T2.eraseIdx 0).eraseIdx 0).eraseIdx 0
          T3' = T3a.eraseIdx 6 ∧
          T3a[39]? = some H7 ∧ T3a[37]? = some H6 ∧ T3a[34]? = some H5 ∧ T3a[6]? = some tag1 ∧
          ops.hash256 H7 = coms pool2[idx7] ∧
          ops.hash256 H6 = coms (pool2.eraseIdx idx7)[idx6] ∧
          ops.hash256 H5 = coms ((pool2.eraseIdx idx7).eraseIdx idx6)[idx5] ∧
          ops.sha256 tag1 = coms (((pool2.eraseIdx idx7).eraseIdx idx6).eraseIdx idx5)[idxt1]) := by
  have hpc := hrun.pc
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    split_w1a_g3.mp hrun
  obtain ⟨x5, hx5, rfl⟩ := fixedRollH256_inv (by omega) h1
  have hp2_85 : pool2.length = 85 := by
    by_contra hne
    have hp2_ge : 86 ≤ pool2.length := by omega
    have hx5_mid := getElem?_app3_mid (U := [tb, ta]) (M := pool2.map coms) (T := T2) (d := 87)
      (by simp) (by simp; omega)
    have her5 := eraseIdx_app3_mid (U := [tb, ta]) (M := pool2.map coms) (T := T2) (d := 87)
      (by simp) (by simp; omega)
    rw [hx5_mid, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)] at hx5
    have hx5_32 : x5.size = 32 := (Option.some.inj hx5) ▸ hcoms _
    rw [List.eraseIdx_map] at her5
    simp only [List.length_cons, List.length_nil] at her5
    rw [her5] at h2
    set pa := pool2.eraseIdx 85
    have hpa_len : pa.length = pool2.length - 1 := by
      simp [pa, List.length_eraseIdx, show 85 < pool2.length by omega]
    obtain ⟨x6, hx6, rfl⟩ := fixedRollH256_inv (by omega) h2
    have hS1_eq : x5 :: ([tb, ta] ++ pa.map coms ++ T2) = [x5, tb, ta] ++ pa.map coms ++ T2 := rfl
    rw [hS1_eq] at hx6 h3
    have hstep6 : ∃ pb' : List (Fin 91), ∃ T2b : List ByteArray, 84 ≤ pb'.length ∧
        ([x5, tb, ta] ++ pa.map coms ++ T2).eraseIdx 88 = [x5, tb, ta] ++ pb'.map coms ++ T2b := by
      rcases var_roll_three_way91 hx6 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pa.eraseIdx k, T2, by simp [List.length_eraseIdx, hk]; omega, her⟩
      · exact ⟨pa, _, by omega, her⟩
    obtain ⟨pb', T2b, hpb_lo, her6⟩ := hstep6
    rw [her6] at h3
    obtain ⟨x7, hx7, rfl⟩ := fixedRollH256_inv (by omega) h3
    have hS2_eq : x6 :: ([x5, tb, ta] ++ pb'.map coms ++ T2b) =
        [x6, x5, tb, ta] ++ pb'.map coms ++ T2b := rfl
    rw [hS2_eq] at hx7 h4
    have hstep7 : ∃ pc' : List (Fin 91), ∃ T2c : List ByteArray, 83 ≤ pc'.length ∧
        ([x6, x5, tb, ta] ++ pb'.map coms ++ T2b).eraseIdx 89 =
          [x6, x5, tb, ta] ++ pc'.map coms ++ T2c := by
      rcases var_roll_three_way91 hx7 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pb'.eraseIdx k, T2b, by simp [List.length_eraseIdx, hk]; omega, her⟩
      · exact ⟨pb', _, by omega, her⟩
    obtain ⟨pc', T2c, hpc_lo, her7⟩ := hstep7
    rw [her7] at h4
    rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
    th256_simp [] at h4
    obtain ⟨-, -, rfl⟩ := h4
    have hS4_eq : x7 :: x6 :: x5 :: x7 :: x6 :: x5 :: tb :: ta :: (pc'.map coms ++ T2c) =
        [x7, x6, x5, x7, x6, x5, tb, ta] ++ pc'.map coms ++ T2c := rfl
    rw [hS4_eq] at h5
    have ⟨_, _, hx5_le4⟩ := w1a_g3_inner_sizes hcoms (by omega) htb hta h5 h6 h7 h8 h9 hg4 ht2 ht3
    omega
  refine ⟨hp2_85, ?_⟩
  have hg5 := getElem?_app3_right (U := [tb, ta]) (M := pool2.map coms) (T := T2) (d := 87) (by simp [hp2_85])
  have he5 := eraseIdx_app3_right (U := [tb, ta]) (M := pool2.map coms) (T := T2) (d := 87) (by simp [hp2_85])
  simp only [List.length_cons, List.length_nil, List.length_map, hp2_85] at hg5 he5
  rw [hg5] at hx5; rw [he5] at h2
  obtain ⟨x6, hx6, rfl⟩ := fixedRollH256_inv (by omega) h2
  have hS1_eq : x5 :: ([tb, ta] ++ pool2.map coms ++ T2.eraseIdx 0) =
      [x5, tb, ta] ++ pool2.map coms ++ T2.eraseIdx 0 := rfl
  rw [hS1_eq] at hx6 h3
  have hg6 := getElem?_app3_right (U := [x5, tb, ta]) (M := pool2.map coms) (T := T2.eraseIdx 0)
    (d := 88) (by simp [hp2_85])
  have he6 := eraseIdx_app3_right (U := [x5, tb, ta]) (M := pool2.map coms) (T := T2.eraseIdx 0)
    (d := 88) (by simp [hp2_85])
  simp only [List.length_cons, List.length_nil, List.length_map, hp2_85] at hg6 he6
  rw [hg6] at hx6; rw [he6] at h3
  obtain ⟨x7, hx7, rfl⟩ := fixedRollH256_inv (by omega) h3
  have hS2_eq : x6 :: ([x5, tb, ta] ++ pool2.map coms ++ (T2.eraseIdx 0).eraseIdx 0) =
      [x6, x5, tb, ta] ++ pool2.map coms ++ (T2.eraseIdx 0).eraseIdx 0 := rfl
  rw [hS2_eq] at hx7 h4
  have hg7 := getElem?_app3_right (U := [x6, x5, tb, ta]) (M := pool2.map coms)
    (T := (T2.eraseIdx 0).eraseIdx 0) (d := 89) (by simp [hp2_85])
  have he7 := eraseIdx_app3_right (U := [x6, x5, tb, ta]) (M := pool2.map coms)
    (T := (T2.eraseIdx 0).eraseIdx 0) (d := 89) (by simp [hp2_85])
  simp only [List.length_cons, List.length_nil, List.length_map, hp2_85] at hg7 he7
  rw [hg7] at hx7; rw [he7] at h4
  set T3a := ((T2.eraseIdx 0).eraseIdx 0).eraseIdx 0
  rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
  th256_simp [] at h4
  obtain ⟨-, -, rfl⟩ := h4
  have hS4_eq : x7 :: x6 :: x5 :: x7 :: x6 :: x5 :: tb :: ta :: (pool2.map coms ++ T3a) =
      [x7, x6, x5, x7, x6, x5, tb, ta] ++ pool2.map coms ++ T3a := rfl
  rw [hS4_eq] at h5
  have ⟨hx7_le4, hx6_le4, hx5_le4⟩ :=
    w1a_g3_inner_sizes hcoms (by omega) htb hta h5 h6 h7 h8 h9 hg4 ht2 ht3
  have hU7 : ∀ u ∈ ([x6, x5, x7, x6, x5, tb, ta] : List ByteArray), u.size ≤ 4 := by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hU6 : ∀ u ∈ ([x5, x7, x6, x5, tb, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU7 u (List.mem_cons_of_mem _ hu)
  have hU5 : ∀ u ∈ ([x7, x6, x5, tb, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU6 u (List.mem_cons_of_mem _ hu)
  have hU2 : ∀ u ∈ ([tb, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU5 u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
  obtain ⟨w7, H7, pA, TA, hw7, hw7_lt, hpA_lo, hpA_hi, rfl, hclean7⟩ :=
    ghost_open91_clean hsha (by omega) (by omega) hU7 h5
  obtain ⟨w6, H6, pB, TB, hw6, hw6_lt, hpB_lo, hpB_hi, rfl, hclean6⟩ :=
    ghost_open91_clean hsha (by omega) (by omega) hU6 h6
  obtain ⟨w5, H5, pC, TC, hw5, hw5_lt, hpC_lo, hpC_hi, rfl, hclean5⟩ :=
    ghost_open91_clean hsha (by omega) (by omega) hU5 h7
  obtain ⟨z0, z1, z2, Rss, a, b, c, hSss, ha, hb, hc, rfl⟩ := subSubH256_inv h8
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSss
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hSss
  have ha_eq : a = (w7 : ℤ) := Option.some.inj (ha.symm.trans hw7)
  have hb_eq : b = (w6 : ℤ) := Option.some.inj (hb.symm.trans hw6)
  have hc_eq : c = (w5 : ℤ) := Option.some.inj (hc.symm.trans hw5)
  subst ha_eq hb_eq hc_eq
  have hj4 := encodeNum_j4_size_le_four91 hw7_lt hw6_lt hw5_lt
  have h9' : Runs ops ver script (tagH256TagCheck 90)
      (mkSt ((encodeNum ((w5 : ℤ) - w6 + w7) :: [tb, ta]) ++ pC.map coms ++ TC) _ _ pb) st3 := h9
  obtain ⟨wt1, tag1, pD, TD, hwt1, hpD_lo, hpD_hi, rfl, hcleant1⟩ :=
    ghost_tag91_clean hsha (by omega) (by omega) hU2 (by simp; omega) h9'
  have hwt1_val : (wt1 : ℤ) = (w5 : ℤ) - w6 + w7 := Option.some.inj (hwt1.symm.trans hj4.2)
  have hpb := bounds4_91 hpA_lo hpA_hi hpB_lo hpB_hi hpC_lo hpC_hi hpD_lo hpD_hi
  rw [hp2_85] at hpb
  refine ⟨x5, x6, x7, w7, w6, w5, pD, TD, hx5, hx6, hx7, hw7, hw6, hw5, hpb.1, hpb.2,
    mkSt_congr (by omega) hpc, fun hp81 => ?_⟩
  have ⟨hpA_84, hpB_83, hpC_82⟩ : pA.length = 84 ∧ pB.length = 83 ∧ pC.length = 82 := by
    have h := squeeze4_91 hpA_lo hpA_hi hpB_lo hpB_hi hpC_lo hpC_hi hpD_lo hpD_hi (by rw [hp2_85, hp81])
    rw [hp81] at h; exact h
  obtain ⟨idx7, hk7, hw7_eq, rfl, rfl, hH7_get, hH7_hash⟩ :=
    hclean7 (by rw [hpA_84, hp2_85]) (by rw [hp2_85]; decide)
  obtain ⟨idx6, hk6, hw6_eq, rfl, rfl, hH6_get, hH6_hash⟩ :=
    hclean6 (by rw [hpB_83, hpA_84]) (by rw [hpA_84]; decide)
  obtain ⟨idx5, hk5, hw5_eq, rfl, rfl, hH5_get, hH5_hash⟩ :=
    hclean5 (by rw [hpC_82, hpB_83]) (by rw [hpB_83]; decide)
  obtain ⟨idxt1, hkt1, hwt1_eq', rfl, htag1_get, rfl, htag1_hash⟩ :=
    hcleant1 (by rw [hp81, hpC_82]) (by rw [hpC_82]; decide)
  have hlA : (pool2.eraseIdx idx7).length = 84 := by rw [List.length_eraseIdx_of_lt hk7, hp2_85]
  have hlB : ((pool2.eraseIdx idx7).eraseIdx idx6).length = 83 := by
    rw [List.length_eraseIdx_of_lt hk6, hlA]
  have hlC : (((pool2.eraseIdx idx7).eraseIdx idx6).eraseIdx idx5).length = 82 := by
    rw [List.length_eraseIdx_of_lt hk5, hlB]
  simp only [List.length_cons, List.length_nil, hp2_85, hlA, hlB, hlC]
    at hw7_eq hw6_eq hw5_eq hwt1_eq' hH7_get hH6_get hH5_get htag1_get
  exact ⟨idx7, hk7, idx6, hk6, idx5, hk5, idxt1, hkt1, H7, H6, H5, tag1,
    hw7_eq, hw6_eq, hw5_eq, by omega, rfl, by simp only [List.length_cons, List.length_nil, hlC],
    hH7_get (by decide), hH6_get (by decide), hH5_get (by decide), htag1_get,
    hH7_hash, hH6_hash, hH5_hash, htag1_hash⟩

theorem tagH256_pick_sound_w1a : TagH256PickSound .w1a := by
  intro ops coms pub pad limits w hsha hcoms hpub hpad hlim hacc
  dsimp only
  set sc := tagH256Script .w1a coms pub pad limits
  rw [evalSegwitV0_true_iff] at hacc
  obtain ⟨-, -, -, st5, top, hrun, -, hstk, htop⟩ := hacc
  have hwlen : w.length = 52 := tagH256_run_witness_len hcoms hpub hpad hlim hrun hstk
  rw [tagH256_run_phases hcoms hpub hpad hlim] at hrun
  obtain ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩ := hrun
  have hpcC := hC.pc
  obtain ⟨ownerSig, R1, hw1, hownerOk, -, -, rfl⟩ := (runs_starOwnerPrefix_iff hpub).mp hA
  obtain ⟨-, -, rfl⟩ := (runs_tagH256PushComs_iff hcoms).mp hB
  have hw_eq := hw1.symm.trans (list_eq_witH256 hwlen)
  obtain ⟨rfl, rfl⟩ := List.cons.inj hw_eq
  refine ⟨hwlen, hownerOk, ?_⟩
  obtain ⟨sp1, sp2, sp3, sp4, sp5, hg1, hg2, hg3, hg4, ht2, ht3⟩ := split_w1a_pick.mp hC
  -- Group 1: P2ad(0, 1)
  obtain ⟨x0, x1, w1, w0, ta, p1, T1, hx0, hx1, hw1d, hw0d, hta_eq, hta_sz, hta_dec,
    hp1_lo, hp1_hi, rfl, hcleanG1⟩ :=
    analyze_w1a_g1 hsha hcoms (by simp) hg1
  -- Group 2: F21a(2, 3, 4) (forces p1.length = 89!)
  obtain ⟨hp1_89, x2, x3, x4, w4, w3, w2, tb, p2, T2, hx2, hx3, hx4, hw4d, hw3d, hw2d,
    htb_eq, htb_sz, htb_dec, hp2_lo, hp2_hi, rfl, hcleanG2⟩ :=
    analyze_w1a_g2 hsha hcoms hta_sz hp1_lo hp1_hi hg2
  obtain ⟨idx1, hk1, idx0, hk0, H1, H0, hw1_eq, hw0_eq, hp1_eq, hT1_eq, hH1, hH0, hHash1, hHash0⟩ :=
    hcleanG1 hp1_89
  -- Group 3: J4i(5, 6, 7) (forces p2.length = 85!)
  obtain ⟨hp2_85, x5, x6, x7, w7, w6, w5, p3, T3, hx5, hx6, hx7, hw7d, hw6d, hw5d,
    hp3_lo, hp3_hi, rfl, hcleanG3⟩ :=
    analyze_w1a_g3 hsha hcoms htb_sz hta_sz hp2_lo hp2_hi hg3 hg4 ht2 ht3
  obtain ⟨idx4, hk4, idx3, hk3, idx2, hk2, idxt0, hkt0, H4, H3, H2, tag0,
    hw4_eq, hw3_eq, hw2_eq, hwt0_eq, hp2_eq, hT2_eq, hH4, hH3, hH2, htag0,
    hHash4, hHash3, hHash2, hR0⟩ := hcleanG2 hp2_85
  -- Group 4: F1(8) (forces p3.length = 81!)
  obtain ⟨sf1, hfr1, hfr2⟩ := split_w1a_g4.mp hg4
  obtain ⟨x8, hx8, rfl⟩ := fixedRollH256_inv (by omega) hfr1
  have hx8_le4 : x8.size ≤ 4 := by
    obtain ⟨y8, _, _, _, _, hS, hd, -, -, -, -, -⟩ := openCheckH256_inv (by omega) (by omega) hfr2
    exact decodeNum_size_le_four ((List.cons.inj hS).1 ▸ hd)
  have hp3_81 : p3.length = 81 := by
    by_contra hne
    have hge : 82 ≤ p3.length := by omega
    have hmid := getElem?_app3_mid (U := [tb, ta]) (M := p3.map coms) (T := T3) (d := 83)
      (by simp) (by simp; omega)
    rw [hmid, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)] at hx8
    have h32 : x8.size = 32 := (Option.some.inj hx8) ▸ hcoms _
    omega
  obtain ⟨idx7, hk7, idx6, hk6, idx5, hk5, idxt1, hkt1, H7, H6, H5, tag1,
    hw7_eq, hw6_eq, hw5_eq, hwt1_eq, hp3_eq, hT3_eq, hH7, hH6, hH5, htag1,
    hHash7, hHash6, hHash5, hR1⟩ := hcleanG3 hp3_81
  have hg8 := getElem?_app3_right (U := [tb, ta]) (M := p3.map coms) (T := T3) (d := 83)
    (by simp [hp3_81])
  have he8 := eraseIdx_app3_right (U := [tb, ta]) (M := p3.map coms) (T := T3) (d := 83)
    (by simp [hp3_81])
  simp only [List.length_cons, List.length_nil, List.length_map, hp3_81] at hg8 he8
  rw [hg8] at hx8; rw [he8] at hfr2
  have hU2 : ∀ u ∈ ([tb, ta] : List ByteArray), u.size ≤ 4 := by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> assumption
  have hU1 : ∀ u ∈ ([ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU2 u (List.mem_cons_of_mem _ hu)
  have hfr2' : Runs ops .witnessV0 sc (tagH256OpenCheck 122)
      (mkSt ((x8 :: [tb, ta]) ++ p3.map coms ++ T3.eraseIdx 0) _ _ 0) sp4 := hfr2
  obtain ⟨w8, H8, p4, T4, hw8d, -, hp4_lo, hp4_hi, rfl, hcleanG4⟩ :=
    ghost_open91_clean hsha (by omega) (by omega) hU2 hfr2'
  -- Deferred tags LIFO (`m = 5` margin via `tagH256_fixed_tag_roll_never_touches_pool .w1a`!)
  obtain ⟨wt2, tag2, p5, T5, hwt2d, hp5_lo, hp5_hi, rfl, hcleanT2⟩ :=
    ghost_tag91_margin hsha .w1a 2 hU1 rfl (by simp [tagH256TagCheckPoolAfter]; omega) ht2
  obtain ⟨wt3, tag3, p6, T6, hwt3d, hp6_lo, hp6_hi, rfl, hcleanT3⟩ :=
    ghost_tag91_margin hsha .w1a 3 (by simp) rfl (by simp [tagH256TagCheckPoolAfter]; omega) ht3
  -- Force p6.length = 78 via tagH256GatesFrom_len + starHubH256_top_not_size32!
  have hp6_bounds := bounds3_91 hp4_lo hp4_hi hp5_lo hp5_hi hp6_lo hp6_hi
  rw [hp3_81] at hp6_bounds
  have hp6_78 : p6.length = 78 := by
    by_contra hne
    have hge79 : 79 ≤ p6.length := Nat.lt_of_le_of_ne hp6_bounds.1 (Ne.symm hne)
    obtain ⟨-, S3', hCeq, hC_len⟩ := tagH256_pick_len .w1a ops .witnessV0 sc _ _ _ _ _ hC
    have hS3'_eq : S3' = [] ++ p6.map coms ++ T6 := (congrArg ExecState.stack hCeq).symm
    obtain ⟨-, pb4, hst4⟩ := tagH256GatesFrom_len hlim hD
    rw [hst4] at hE
    have hlen_drop : (([] ++ p6.map coms ++ T6).drop 78).length = 38 := by
      rw [← hS3'_eq, List.length_drop]
      simp only [List.length_append, List.length_map, List.length_finRange, witH256T0,
        List.length_cons, List.length_nil] at hC_len
      omega
    have hgetTop : (([] ++ p6.map coms ++ T6).drop 78)[0]? =
        some (coms (p6[78]'(Nat.lt_of_lt_of_le (by decide) hge79))) := by
      simp only [List.nil_append, List.getElem?_drop, Nat.add_zero]
      rw [List.getElem?_append_left (by simp; exact Nat.lt_of_lt_of_le (by decide) hge79),
        List.getElem?_map, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) hge79)]
      rfl
    exact starHubH256_top_not_size32 hpad hlen_drop hE hstk htop hgetTop (hcoms _)
  have ⟨hp4_80, hp5_79⟩ : p4.length = 80 ∧ p5.length = 79 := by
    have h := squeeze3_91 hp4_lo hp4_hi hp5_lo hp5_hi hp6_lo hp6_hi (by rw [hp3_81, hp6_78])
    rw [hp6_78] at h; exact h
  obtain ⟨idx8, hk8, hw8_eq, hp4_eq, hT4_eq, hH8_get, hHash8⟩ :=
    hcleanG4 (by rw [hp4_80, hp3_81]) (by rw [hp3_81]; decide)
  obtain ⟨idxt2, hkt2, hwt2_eq, hp5_eq, htag2, hT5_eq, hR2⟩ :=
    hcleanT2 (by rw [hp5_79, hp4_80]) (by rw [hp4_80]; decide)
  obtain ⟨idxt3, hkt3, hwt3_eq, hp6_eq, htag3, hT6_eq, hR3⟩ :=
    hcleanT3 (by rw [hp6_78, hp5_79]) (by rw [hp5_79]; decide)
  subst hT1_eq hT2_eq hT3_eq hT4_eq hT5_eq hT6_eq
  have hT1_def : ((witH256T0 w).eraseIdx 0).eraseIdx 0 = witW1aT1 w := rfl
  have hT2a_def : (((witW1aT1 w).eraseIdx 0).eraseIdx 0).eraseIdx 0 = witW1aT2a w := rfl
  have hT2_def : (witW1aT2a w).eraseIdx 9 = witW1aT2 w := rfl
  have hT3a_def : (((witW1aT2 w).eraseIdx 0).eraseIdx 0).eraseIdx 0 = witW1aT3a w := rfl
  have hT3_def : (witW1aT3a w).eraseIdx 6 = witW1aT3 w := rfl
  have hT4_def : (witW1aT3 w).eraseIdx 0 = witW1aT4 w := rfl
  simp only [List.length_cons, List.length_nil, hp3_81, hp4_80, hp5_79, tagH256TagCheckDepth]
    at hw8_eq hH8_get hwt2_eq htag2 hwt3_eq htag3 hD
  have hH8 := hH8_get (by decide)
  rw [hT1_def] at hx2 hx3 hx4 hH1 hH0 hH4 hH3 hH2 htag0 hx5 hx6 hx7 hH7 hH6 hH5 htag1 hx8 hH8 htag2 htag3 hD
  rw [hT2a_def] at hH4 hH3 hH2 htag0 hx5 hx6 hx7 hH7 hH6 hH5 htag1 hx8 hH8 htag2 htag3 hD
  rw [hT2_def] at hx5 hx6 hx7 hH7 hH6 hH5 htag1 hx8 hH8 htag2 htag3 hD
  rw [hT3a_def] at hH7 hH6 hH5 htag1 hx8 hH8 htag2 htag3 hD
  rw [hT3_def] at hx8 hH8 htag2 htag3 hD
  rw [hT4_def] at hH8 htag2 htag3 hD
  change (witW1aT5 w)[5]? = some tag3 at htag3
  have hx0_eq : x0 = tagH256WitIdx w 0 := (Option.some.inj hx0).symm
  have hx1_eq : x1 = tagH256WitIdx w 1 := (Option.some.inj hx1).symm
  have hx2_eq : x2 = tagH256WitIdx w 2 := (Option.some.inj hx2).symm
  have hx3_eq : x3 = tagH256WitIdx w 3 := (Option.some.inj hx3).symm
  have hx4_eq : x4 = tagH256WitIdx w 4 := (Option.some.inj hx4).symm
  have hx5_eq : x5 = tagH256WitIdx w 5 := (Option.some.inj hx5).symm
  have hx6_eq : x6 = tagH256WitIdx w 6 := (Option.some.inj hx6).symm
  have hx7_eq : x7 = tagH256WitIdx w 7 := (Option.some.inj hx7).symm
  have hx8_eq : x8 = tagH256WitIdx w 8 := (Option.some.inj hx8).symm
  have hH0_eq : H0 = tagH256WitSigma w 0 := (Option.some.inj hH0).symm
  have hH1_eq : H1 = tagH256WitSigma w 1 := (Option.some.inj hH1).symm
  have hH2_eq : H2 = tagH256WitSigma w 2 := (Option.some.inj hH2).symm
  have hH3_eq : H3 = tagH256WitSigma w 3 := (Option.some.inj hH3).symm
  have hH4_eq : H4 = tagH256WitSigma w 4 := (Option.some.inj hH4).symm
  have hH5_eq : H5 = tagH256WitSigma w 5 := (Option.some.inj hH5).symm
  have hH6_eq : H6 = tagH256WitSigma w 6 := (Option.some.inj hH6).symm
  have hH7_eq : H7 = tagH256WitSigma w 7 := (Option.some.inj hH7).symm
  have hH8_eq : H8 = tagH256WitSigma w 8 := (Option.some.inj hH8).symm
  have ht0_eq : tag0 = tagH256WitTag w 0 := (Option.some.inj htag0).symm
  have ht1_eq : tag1 = tagH256WitTag w 1 := (Option.some.inj htag1).symm
  have ht2_eq : tag2 = tagH256WitTag w 2 := (Option.some.inj htag2).symm
  have ht3_eq : tag3 = tagH256WitTag w 3 := (Option.some.inj htag3).symm
  have hwt2_val : (wt2 : ℤ) = (((w2 : ℤ) - w3).natAbs : ℤ) := Option.some.inj (hwt2d.symm.trans htb_dec)
  have hwt3_val : (wt3 : ℤ) = (((w0 : ℤ) - w1).natAbs : ℤ) := Option.some.inj (hwt3d.symm.trans hta_dec)
  let P0 := List.finRange 91
  let P1 := P0.eraseIdx idx1
  let e1 := P0[idx1]'hk1
  let e0 := P1[idx0]'hk0
  let e4 := p1[idx4]'hk4
  let e3 := (p1.eraseIdx idx4)[idx3]'hk3
  let e2 := ((p1.eraseIdx idx4).eraseIdx idx3)[idx2]'hk2
  let t0 := (((p1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2)[idxt0]'hkt0
  let e7 := p2[idx7]'hk7
  let e6 := (p2.eraseIdx idx7)[idx6]'hk6
  let e5 := ((p2.eraseIdx idx7).eraseIdx idx6)[idx5]'hk5
  let t1 := (((p2.eraseIdx idx7).eraseIdx idx6).eraseIdx idx5)[idxt1]'hkt1
  let e8 := p3[idx8]'hk8
  let t2 := p4[idxt2]'hkt2
  let t3 := p5[idxt3]'hkt3
  let es : Fin 9 → Fin 91 := ![e0, e1, e2, e3, e4, e5, e6, e7, e8]
  let tags : Fin 4 → Fin 91 := ![t0, t1, t2, t3]
  let nums : Fin 9 → ℕ := ![w0, w1, w2, w3, w4, w5, w6, w7, w8]
  have hdepth : PQSB.tagH256PoolRunDepth .w1a P0 nums = some (es, tags, p6) := by
    unfold PQSB.tagH256PoolRunDepth
    have r1 : PQSB.takeAtIdx P0 (PQSB.tagH256Depth .w1a nums 1) = some (e1, P1) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx1, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk1, rfl⟩
    have r0 : PQSB.takeAtIdx P1 (PQSB.tagH256Depth .w1a nums 0) = some (e0, p1) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx0, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk0, hp1_eq⟩
    have r4 : PQSB.takeAtIdx p1 (PQSB.tagH256Depth .w1a nums 4) = some (e4, p1.eraseIdx idx4) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx4, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk4, rfl⟩
    have r3 : PQSB.takeAtIdx (p1.eraseIdx idx4) (PQSB.tagH256Depth .w1a nums 3) =
        some (e3, (p1.eraseIdx idx4).eraseIdx idx3) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx3, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk3, rfl⟩
    have r2 : PQSB.takeAtIdx ((p1.eraseIdx idx4).eraseIdx idx3) (PQSB.tagH256Depth .w1a nums 2) =
        some (e2, ((p1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx2, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk2, rfl⟩
    have rt0 : PQSB.takeAtIdx (((p1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2)
        (PQSB.tagH256Join0 .w1a nums) = some (t0, p2) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt0, by simp [PQSB.tagH256Join0, nums]; omega,
        List.getElem?_eq_getElem hkt0, hp2_eq⟩
    have r7 : PQSB.takeAtIdx p2 (PQSB.tagH256Depth .w1a nums 7) = some (e7, p2.eraseIdx idx7) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx7, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk7, rfl⟩
    have r6 : PQSB.takeAtIdx (p2.eraseIdx idx7) (PQSB.tagH256Depth .w1a nums 6) =
        some (e6, (p2.eraseIdx idx7).eraseIdx idx6) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx6, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk6, rfl⟩
    have r5 : PQSB.takeAtIdx ((p2.eraseIdx idx7).eraseIdx idx6) (PQSB.tagH256Depth .w1a nums 5) =
        some (e5, ((p2.eraseIdx idx7).eraseIdx idx6).eraseIdx idx5) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx5, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk5, rfl⟩
    have rt1 : PQSB.takeAtIdx (((p2.eraseIdx idx7).eraseIdx idx6).eraseIdx idx5)
        (PQSB.tagH256Join1 .w1a nums) = some (t1, p3) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt1, by
          unfold PQSB.tagH256Join1; change (w5 : ℤ) - w6 + w7 - 2 = (idxt1 : ℤ); omega,
        List.getElem?_eq_getElem hkt1, hp3_eq⟩
    have r8 : PQSB.takeAtIdx p3 (PQSB.tagH256Depth .w1a nums 8) = some (e8, p4) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx8, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk8, hp4_eq⟩
    have rt2 : PQSB.takeAtIdx p4 (PQSB.tagH256Join2 .w1a nums) = some (t2, p5) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt2, by
          unfold PQSB.tagH256Join2; change (((w2 : ℤ) - w3).natAbs : ℤ) - 1 = (idxt2 : ℤ); omega,
        List.getElem?_eq_getElem hkt2, hp5_eq⟩
    have rt3 : PQSB.takeAtIdx p5 (PQSB.tagH256Join3 .w1a nums) = some (t3, p6) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt3, by
          unfold PQSB.tagH256Join3; change (((w0 : ℤ) - w1).natAbs : ℤ) = (idxt3 : ℤ); omega,
        List.getElem?_eq_getElem hkt3, hp6_eq⟩
    rw [r1, Option.bind_some, r0, Option.bind_some, r4, Option.bind_some, r3, Option.bind_some,
      r2, Option.bind_some, rt0, Option.bind_some, r7, Option.bind_some, r6, Option.bind_some,
      r5, Option.bind_some, rt1, Option.bind_some, r8, Option.bind_some, rt2, Option.bind_some,
      rt3, Option.map_some]
  have hpoolRun : PQSB.tagH256PoolRun .w1a (List.finRange 91) es tags = some (nums, p6) :=
    PQSB.tagH256PoolRun_of_depth (List.nodup_finRange 91) hdepth
  have hD' : Runs ops .witnessV0 sc (tagH256GatesFrom limits 0)
      (mkSt (p6.map coms ++ tagH256WitAfterPick w) 71
        ((starOwnerPrefix pub).size + (segwitPushComs coms).size +
          (tagH256PickPhase .w1a).size) 0) st4 := by
    have heq_st :
        mkSt ([] ++ p6.map coms ++ ((witW1aT4 w).eraseIdx 5).eraseIdx 5)
          (0 + 1 + 13 + 22 + 22 + 1 + 4 + 4 + 4)
          (0 + (starOwnerPrefix pub).size + (segwitPushComs coms).size +
            tagH256W1aGroup1.size + tagH256W1aGroup2.size + tagH256W1aGroup3.size +
            (encodeSmallInt 83).size + 1 + (tagH256OpenCheck 122).size +
            (tagH256TagCheck 86).size + (tagH256TagCheck 84).size) 0 =
        mkSt (p6.map coms ++ tagH256WitAfterPick w) 71
          ((starOwnerPrefix pub).size + (segwitPushComs coms).size +
            (tagH256PickPhase .w1a).size) 0 := by
      have hpc_eq :
          0 + (starOwnerPrefix pub).size + (segwitPushComs coms).size +
            tagH256W1aGroup1.size + tagH256W1aGroup2.size + tagH256W1aGroup3.size +
            (encodeSmallInt 83).size + 1 + (tagH256OpenCheck 122).size +
            (tagH256TagCheck 86).size + (tagH256TagCheck 84).size =
          (starOwnerPrefix pub).size + (segwitPushComs coms).size +
            (tagH256PickPhase .w1a).size := by
        simpa [tagH256TagCheckDepth, Nat.add_assoc] using hpcC
      exact mkSt_eq (by rw [List.nil_append]; rfl) (by decide) hpc_eq rfl
    rw [← heq_st]; exact hD
  refine ⟨es, tags, nums, p6, st4, st5, top, hpoolRun, hp6_78, ?_, ?_, ?_, hD', hE, hstk, htop⟩
  · intro i; fin_cases i
    · change decodeNum (tagH256WitIdx w 0) = _; rw [← hx0_eq]; exact hw0d
    · change decodeNum (tagH256WitIdx w 1) = _; rw [← hx1_eq]; exact hw1d
    · change decodeNum (tagH256WitIdx w 2) = _; rw [← hx2_eq]; exact hw2d
    · change decodeNum (tagH256WitIdx w 3) = _; rw [← hx3_eq]; exact hw3d
    · change decodeNum (tagH256WitIdx w 4) = _; rw [← hx4_eq]; exact hw4d
    · change decodeNum (tagH256WitIdx w 5) = _; rw [← hx5_eq]; exact hw5d
    · change decodeNum (tagH256WitIdx w 6) = _; rw [← hx6_eq]; exact hw6d
    · change decodeNum (tagH256WitIdx w 7) = _; rw [← hx7_eq]; exact hw7d
    · change decodeNum (tagH256WitIdx w 8) = _; rw [← hx8_eq]; exact hw8d
  · intro i; fin_cases i
    · change ops.hash256 (tagH256WitSigma w 0) = _; rw [← hH0_eq]; exact hHash0
    · change ops.hash256 (tagH256WitSigma w 1) = _; rw [← hH1_eq]; exact hHash1
    · change ops.hash256 (tagH256WitSigma w 2) = _; rw [← hH2_eq]; exact hHash2
    · change ops.hash256 (tagH256WitSigma w 3) = _; rw [← hH3_eq]; exact hHash3
    · change ops.hash256 (tagH256WitSigma w 4) = _; rw [← hH4_eq]; exact hHash4
    · change ops.hash256 (tagH256WitSigma w 5) = _; rw [← hH5_eq]; exact hHash5
    · change ops.hash256 (tagH256WitSigma w 6) = _; rw [← hH6_eq]; exact hHash6
    · change ops.hash256 (tagH256WitSigma w 7) = _; rw [← hH7_eq]; exact hHash7
    · change ops.hash256 (tagH256WitSigma w 8) = _; rw [← hH8_eq]; exact hHash8
  · intro k; fin_cases k
    · change ops.sha256 (tagH256WitTag w 0) = _; rw [← ht0_eq]; exact hR0
    · change ops.sha256 (tagH256WitTag w 1) = _; rw [← ht1_eq]; exact hR1
    · change ops.sha256 (tagH256WitTag w 2) = _; rw [← ht2_eq]; exact hR2
    · change ops.sha256 (tagH256WitTag w 3) = _; rw [← ht3_eq]; exact hR3

end SoundW1a

/-! ### Section 5B: `W2-Opt9` soundness (`tagH256_pick_sound_w2`) -/

section SoundW2

/-- `W2-Opt9` suffix contradiction from Group 5 (`F1(8)` + `tag 88` + `tag 86` + `tag 84`). -/
private theorem goodCnt91_w2_suffix_from_g5 {coms : Fin 91 → ByteArray}
    (hcoms : ∀ j, (coms j).size = 32)
    {P T : List ByteArray} {p : List (Fin 91)} {n pc pb : ℕ} {s5 s6 s7 s8 : ExecState}
    (hgood : goodCnt91 P ≤ 2) (hPlen : P.length ≤ 3) (hp : 65 ≤ p.length)
    (hg5 : Runs ops ver script tagH256W2Group5 (mkSt (P ++ p.map coms ++ T) n pc pb) s5)
    (ht1 : Runs ops ver script (tagH256TagCheck 88) s5 s6)
    (ht2 : Runs ops ver script (tagH256TagCheck 86) s6 s7)
    (ht3 : Runs ops ver script (tagH256TagCheck 84) s7 s8) : False := by
  obtain ⟨sf1, hfr1, hfr2⟩ := split_w2_g5.mp hg5
  obtain ⟨x8, hx8, rfl⟩ := fixedRollH256_inv (by omega) hfr1
  have hfr1_res : ∃ p1 : List (Fin 91), ∃ T1 : List ByteArray,
      p.length - 1 ≤ p1.length ∧
      (P ++ p.map coms ++ T).eraseIdx 85 = P ++ p1.map coms ++ T1 := by
    rcases var_roll_three_way91 hx8 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
    · omega
    · exact ⟨p.eraseIdx k, T, by simp [List.length_eraseIdx, hk], her⟩
    · exact ⟨p, _, by omega, her⟩
  obtain ⟨p1, T1, hp1_lo, her8⟩ := hfr1_res
  rw [her8] at hfr2
  have hsf1_eq : x8 :: (P ++ p1.map coms ++ T1) = (x8 :: P) ++ p1.map coms ++ T1 := rfl
  rw [hsf1_eq] at hfr2
  obtain ⟨y8, P1', P1, p2, T2, hP1, hy8, hg1, hl1, hp2_lo, -, rfl⟩ :=
    goodCnt91_open_step hcoms (by omega) (by omega) (by omega) hfr2
  simp only [List.cons.injEq] at hP1
  obtain ⟨rfl, rfl⟩ := hP1
  obtain ⟨yt1, Pt1', Pt1, p3, T3, hPt1, hyt1, hgt1, hlt1, hp3_lo, -, rfl⟩ :=
    goodCnt91_tag_step hcoms (by omega) (by omega) (by omega) (by omega) ht1
  rw [hPt1, goodCnt91_cons_le4 hyt1] at hg1
  have hPt1_len : Pt1.length ≤ 86 := by
    rw [hPt1] at hl1; simp only [List.length_cons] at hl1; omega
  obtain ⟨yt2, Pt2', Pt2, p4, T4, hPt2, hyt2, hgt2, hlt2, hp4_lo, -, rfl⟩ :=
    goodCnt91_tag_step hcoms (by omega) (by omega) (by omega) hPt1_len ht2
  rw [hPt2, goodCnt91_cons_le4 hyt2] at hgt1
  have hPt2_good : goodCnt91 Pt2 = 0 := by omega
  have hPt2_len : Pt2.length ≤ 84 := by
    have h1' : Pt1.length ≤ 2 := by rw [hPt1] at hl1; simp only [List.length_cons] at hl1; omega
    rw [hPt2] at h1'; simp only [List.length_cons] at h1'; omega
  obtain ⟨yt3, Pt3', _, _, _, hPt3, hyt3, -, -, -, -, -⟩ :=
    goodCnt91_tag_step hcoms (by omega) (by omega) (by omega) hPt2_len ht3
  rw [hPt3, goodCnt91_cons_le4 hyt3] at hPt2_good
  omega

/-- `W2-Opt9` Group 1 (`F1(0)`) analysis on `pool.map coms ++ T0` (`pool.length = 91`). -/
private theorem analyze_w2_g1 {coms : Fin 91 → ByteArray}
    (hsha : ∀ b, (ops.sha256 b).size = 32)
    {pool : List (Fin 91)} (hpool : pool.length = 91) {T0 : List ByteArray}
    {n pc pb : ℕ} {st1 : ExecState}
    (hrun : Runs ops ver script tagH256W2Group1 (mkSt (pool.map coms ++ T0) n pc pb) st1) :
    ∃ x0, ∃ w0 : ℕ, ∃ pool1 : List (Fin 91), ∃ T1 : List ByteArray,
      T0[0]? = some x0 ∧
      decodeNum x0 = some (w0 : ℤ) ∧
      90 ≤ pool1.length ∧ pool1.length ≤ 91 ∧
      st1 = mkSt (pool1.map coms ++ T1) (n + 5) (pc + tagH256W2Group1.size) pb ∧
      (pool1.length = 90 →
        ∃ idx0 : ℕ, ∃ hk0 : idx0 < pool.length, ∃ H0,
          w0 = idx0 ∧ pool1 = pool.eraseIdx idx0 ∧ T1 = T0.eraseIdx 0 ∧
          (T0.eraseIdx 0)[37]? = some H0 ∧
          ops.hash256 H0 = coms pool[idx0]) := by
  have hpc := hrun.pc
  obtain ⟨s1, h1, h2⟩ := split_w2_g1.mp hrun
  obtain ⟨x0, hx0, rfl⟩ := fixedRollH256_inv (by omega) h1
  have hget0 : T0[0]? = some x0 ∧
      (pool.map coms ++ T0).eraseIdx 91 = pool.map coms ++ T0.eraseIdx 0 := by
    have hg : (pool.map coms ++ T0)[91]? = T0[91 - (pool.map coms).length]? :=
      List.getElem?_append_right (by simp [hpool])
    have he : (pool.map coms ++ T0).eraseIdx 91 =
        pool.map coms ++ T0.eraseIdx (91 - (pool.map coms).length) :=
      List.eraseIdx_append_of_length_le (by simp [hpool]) T0
    simp only [List.length_map, hpool, Nat.sub_self] at hg he
    rw [hg] at hx0; exact ⟨hx0, he⟩
  rw [hget0.2] at h2
  have h2' : Runs ops ver script (tagH256OpenCheck 128)
      (mkSt ((x0 :: []) ++ pool.map coms ++ T0.eraseIdx 0) _ _ pb) st1 := h2
  obtain ⟨w0, H0, pool1, T1, hw0, -, hp1_lo, hp1_hi, rfl, hclean0⟩ :=
    ghost_open91_clean hsha (by omega) (by omega) (by simp) h2'
  refine ⟨x0, w0, pool1, T1, hget0.1, hw0, by omega, by omega,
    mkSt_eq (by simp) (by omega) hpc rfl, fun hp90 => ?_⟩
  obtain ⟨idx0, hk0, hw0_eq, rfl, rfl, hH0_get, hH0_hash⟩ :=
    hclean0 (by rw [hp90, hpool]) (by rw [hpool]; decide)
  simp only [List.length_nil, Nat.zero_add, hpool] at hw0_eq hH0_get
  exact ⟨idx0, hk0, H0, hw0_eq, rfl, rfl, hH0_get (by decide), hH0_hash⟩

/-- `W2-Opt9` Group 2 (`P2ad(1, 2)`) analysis on `pool1.map coms ++ T1` (`90 ≤ pool1.length ≤ 91`).
Forces `pool1.length = 90` directly inside Group 2 via `goodCnt91` accounting. -/
private theorem analyze_w2_g2 {coms : Fin 91 → ByteArray}
    (hsha : ∀ b, (ops.sha256 b).size = 32) (hcoms : ∀ j, (coms j).size = 32)
    {pool1 : List (Fin 91)} (hp1_lo : 90 ≤ pool1.length) (hp1_hi : pool1.length ≤ 91)
    {T1 : List ByteArray} {n pc pb : ℕ} {st2 : ExecState}
    (hrun : Runs ops ver script tagH256W2Group2 (mkSt (pool1.map coms ++ T1) n pc pb) st2) :
    pool1.length = 90 ∧
    ∃ x1 x2, ∃ w2 w1 : ℕ, ∃ ta : ByteArray, ∃ pool2 : List (Fin 91), ∃ T2' : List ByteArray,
      T1[0]? = some x1 ∧
      (T1.eraseIdx 0)[0]? = some x2 ∧
      decodeNum x2 = some (w2 : ℤ) ∧
      decodeNum x1 = some (w1 : ℤ) ∧
      ta = encodeNum (((w1 : ℤ) - w2).natAbs : ℤ) ∧
      ta.size ≤ 4 ∧
      decodeNum ta = some (((w1 : ℤ) - w2).natAbs : ℤ) ∧
      88 ≤ pool2.length ∧ pool2.length ≤ 90 ∧
      st2 = mkSt ([ta] ++ pool2.map coms ++ T2') (n + 13) (pc + tagH256W2Group2.size) pb ∧
      (pool2.length = 88 →
        ∃ idx2 : ℕ, ∃ hk2 : idx2 < pool1.length,
        ∃ idx1 : ℕ, ∃ hk1 : idx1 < (pool1.eraseIdx idx2).length,
        ∃ H2 H1,
          w2 = 3 + idx2 ∧ w1 = 2 + idx1 ∧
          pool2 = (pool1.eraseIdx idx2).eraseIdx idx1 ∧
          T2' = (T1.eraseIdx 0).eraseIdx 0 ∧
          ((T1.eraseIdx 0).eraseIdx 0)[37]? = some H2 ∧
          ((T1.eraseIdx 0).eraseIdx 0)[36]? = some H1 ∧
          ops.hash256 H2 = coms pool1[idx2] ∧
          ops.hash256 H1 = coms (pool1.eraseIdx idx2)[idx1]) := by
  have hpc := hrun.pc
  obtain ⟨s1, s2, s3, s4, s5, h1, h2, h3, h4, h5, h6⟩ := split_w2_g2.mp hrun
  obtain ⟨x1, hx1, rfl⟩ := fixedRollH256_inv (by omega) h1
  have hp1_90 : pool1.length = 90 := by
    by_contra hne
    have hp1_91 : pool1.length = 91 := by omega
    have hx1_lt : 90 < (pool1.map coms).length := by simp [hp1_91]
    rw [List.getElem?_append_left hx1_lt, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : 90 < pool1.length)] at hx1
    have hx1_32 : x1.size = 32 := (Option.some.inj hx1) ▸ hcoms _
    rw [List.eraseIdx_append_of_lt_length hx1_lt, List.eraseIdx_map] at h2
    set pa := pool1.eraseIdx 90
    have hpa_len : pa.length = 90 := by simp [pa, List.length_eraseIdx, hp1_91]
    obtain ⟨x2, hx2, rfl⟩ := fixedRollH256_inv (by omega) h2
    have hS1_eq : x1 :: (pa.map coms ++ T1) = [x1] ++ pa.map coms ++ T1 := rfl
    rw [hS1_eq] at hx2 h3
    have hstep2 : ∃ pb' : List (Fin 91), ∃ T1b : List ByteArray, 89 ≤ pb'.length ∧
        ([x1] ++ pa.map coms ++ T1).eraseIdx 91 = [x1] ++ pb'.map coms ++ T1b := by
      rcases var_roll_three_way91 hx2 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pa.eraseIdx k, T1, by rw [List.length_eraseIdx_of_lt hk, hpa_len], her⟩
      · exact ⟨pa, _, by omega, her⟩
    obtain ⟨pb', T1b, hpb_lo, her2⟩ := hstep2
    rw [her2] at h3
    rw [runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))] at h3
    th256_simp [] at h3
    obtain ⟨-, -, rfl⟩ := h3
    have hS3_eq : x2 :: x1 :: x2 :: x1 :: (pb'.map coms ++ T1b) =
        [x2, x1, x2, x1] ++ pb'.map coms ++ T1b := rfl
    rw [hS3_eq] at h4
    obtain ⟨y1, P1', P1, p1, T1', hP0, hy1, hg1, hl1, hp1'_lo, -, rfl⟩ :=
      goodCnt91_open_step hcoms (by omega) (by omega) (by omega) h4
    simp only [List.cons.injEq] at hP0
    obtain ⟨rfl, rfl⟩ := hP0
    obtain ⟨y2, P2', P2, p2, T2', hP1, hy2, hg2, hl2, hp2'_lo, -, rfl⟩ :=
      goodCnt91_open_step hcoms (by omega) (by omega) (by omega) h5
    obtain ⟨z0, z1, Rsa, a, b, hSsa, hz0, hz1, -⟩ := subAbsH256_inv h6
    rcases P2 with _ | ⟨a0, _ | ⟨a1, restP2⟩⟩
    · exact decodeNum_pool_head_ne91 hcoms (by rw [List.nil_append] at hSsa; rw [hSsa]; rfl) (by omega) hz0
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
      exact decodeNum_pool_head_ne91 hcoms (by rw [hSsa.2]; rfl) (by omega) hz1
    · simp only [List.cons_append, List.cons.injEq] at hSsa
      obtain ⟨rfl, rfl, rfl⟩ := hSsa
      have hg0 : goodCnt91 [x1, x2, x1] ≤ 1 := by
        simp only [goodCnt91, List.filter_cons, List.filter_nil,
          decide_eq_false (show ¬ x1.size ≤ 4 by omega), decide_eq_true hy1]
        simp
      rw [hP1, goodCnt91_cons_le4 hy2] at hg1
      rw [goodCnt91_cons_le4 (decodeNum_size_le_four hz0),
        goodCnt91_cons_le4 (decodeNum_size_le_four hz1)] at hg2
      omega
  refine ⟨hp1_90, ?_⟩
  have hget1 : T1[0]? = some x1 ∧
      (pool1.map coms ++ T1).eraseIdx 90 = pool1.map coms ++ T1.eraseIdx 0 := by
    have hg : (pool1.map coms ++ T1)[90]? = T1[90 - (pool1.map coms).length]? :=
      List.getElem?_append_right (by simp [hp1_90])
    have he : (pool1.map coms ++ T1).eraseIdx 90 =
        pool1.map coms ++ T1.eraseIdx (90 - (pool1.map coms).length) :=
      List.eraseIdx_append_of_length_le (by simp [hp1_90]) T1
    simp only [List.length_map, hp1_90, Nat.sub_self] at hg he
    rw [hg] at hx1; exact ⟨hx1, he⟩
  rw [hget1.2] at h2
  obtain ⟨x2, hx2, rfl⟩ := fixedRollH256_inv (by omega) h2
  have hget2 : (T1.eraseIdx 0)[0]? = some x2 ∧
      (x1 :: (pool1.map coms ++ T1.eraseIdx 0)).eraseIdx 91 =
        x1 :: (pool1.map coms ++ (T1.eraseIdx 0).eraseIdx 0) := by
    simp only [List.getElem?_cons_succ, List.eraseIdx_cons_succ] at hx2 ⊢
    have hg : (pool1.map coms ++ T1.eraseIdx 0)[90]? =
        (T1.eraseIdx 0)[90 - (pool1.map coms).length]? :=
      List.getElem?_append_right (by simp [hp1_90])
    have he : (pool1.map coms ++ T1.eraseIdx 0).eraseIdx 90 =
        pool1.map coms ++ (T1.eraseIdx 0).eraseIdx (90 - (pool1.map coms).length) :=
      List.eraseIdx_append_of_length_le (by simp [hp1_90]) (T1.eraseIdx 0)
    simp only [List.length_map, hp1_90, Nat.sub_self] at hg he
    rw [hg] at hx2; exact ⟨hx2, by rw [he]⟩
  rw [hget2.2] at h3
  set T2 := (T1.eraseIdx 0).eraseIdx 0
  rw [runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))] at h3
  th256_simp [] at h3
  obtain ⟨-, -, rfl⟩ := h3
  obtain ⟨y2', R2, w2, X2, H2, hS2, hw2, hX2, hH2, hHash2, hR2len, rfl⟩ :=
    openCheckH256_inv (by omega) (by omega) h4
  obtain ⟨rfl, rfl⟩ := List.cons.inj hS2
  have hX2sz : X2.size = 32 := by rw [← hHash2]; exact hsha (ops.sha256 H2)
  have hx2_le4 : x2.size ≤ 4 := decodeNum_size_le_four hw2
  have hw2_lt : w2 ≤ MAX_STACK := by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hX2; omega
  have hw2_ge3 : 3 ≤ w2 := by
    by_contra hlt
    have hcases : w2 = 0 ∨ w2 = 1 ∨ w2 = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hX2
      subst hX2
      simp only [List.eraseIdx_cons_zero] at h5
      obtain ⟨y1', R1, w1, X1, H1, hS1, -, hX1, -, -, -, rfl⟩ :=
        openCheckH256_inv (by omega) (by omega) h5
      obtain ⟨rfl, rfl⟩ := List.cons.inj hS1
      obtain ⟨za, zb, Rsa, a, b, hSsa, ha, -, -⟩ := subAbsH256_inv h6
      rcases w1 with _ | w1'
      · simp only [List.eraseIdx_cons_zero] at hSsa
        exact decodeNum_pool_head_ne91 hcoms (by rw [hSsa]; rfl) (by omega) ha
      · simp only [List.eraseIdx_cons_succ, List.cons.injEq] at hSsa
        have h4 := decodeNum_size_le_four (hSsa.1 ▸ ha); omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hX2
      rw [hX2] at hx2_le4; omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hX2
      subst hX2
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h5
      obtain ⟨y1', R1, w1, X1, H1, hS1, hw1, -, -, -, -, -⟩ :=
        openCheckH256_inv (by omega) (by omega) h5
      have h4 := decodeNum_size_le_four ((List.cons.inj hS1).1 ▸ hw1); omega
  have hS2_eq : x1 :: x2 :: x1 :: (pool1.map coms ++ T2) = [x1, x2, x1] ++ pool1.map coms ++ T2 := rfl
  rw [hS2_eq] at hX2 hH2 h5
  have hstep1 : (∃ k2 : ℕ, ∃ hk2 : k2 < pool1.length, w2 = 3 + k2 ∧ X2 = coms pool1[k2] ∧
        ([x1, x2, x1] ++ pool1.map coms ++ T2).eraseIdx w2 =
          [x1, x2, x1] ++ (pool1.eraseIdx k2).map coms ++ T2) ∨
      (3 + pool1.length ≤ w2 ∧
        ([x1, x2, x1] ++ pool1.map coms ++ T2).eraseIdx w2 =
          [x1, x2, x1] ++ pool1.map coms ++ T2.eraseIdx (w2 - (3 + pool1.length))) := by
    rcases var_roll_three_way91 hX2 with ⟨hlt, _⟩ | hmid | hrt
    · simp only [List.length_cons, List.length_nil] at hlt; omega
    · left; simpa only [List.length_cons, List.length_nil] using hmid
    · right; simpa only [List.length_cons, List.length_nil] using hrt
  have hfinish : ∀ (pA : List (Fin 91)) (TA : List ByteArray) (hpA_lo : 89 ≤ pA.length)
      (hpA_hi : pA.length ≤ 90)
      (her1 : ([x1, x2, x1] ++ pool1.map coms ++ T2).eraseIdx w2 = [x1, x2, x1] ++ pA.map coms ++ TA),
      ∃ w1 : ℕ, ∃ ta : ByteArray, ∃ pB : List (Fin 91), ∃ TB : List ByteArray,
        decodeNum x1 = some (w1 : ℤ) ∧
        ta = encodeNum (((w1 : ℤ) - w2).natAbs : ℤ) ∧
        ta.size ≤ 4 ∧
        decodeNum ta = some (((w1 : ℤ) - w2).natAbs : ℤ) ∧
        pA.length - 1 ≤ pB.length ∧ pB.length ≤ pA.length ∧
        st2 = mkSt ([ta] ++ pB.map coms ++ TB) (n + 13) (pc + tagH256W2Group2.size) pb ∧
        (pB.length = pA.length - 1 →
          ∃ idx1 : ℕ, ∃ hk1 : idx1 < pA.length, ∃ H1,
            w1 = 2 + idx1 ∧ pB = pA.eraseIdx idx1 ∧ TB = TA ∧
            (pA.length = 89 → TA[36]? = some H1) ∧
            ops.hash256 H1 = coms pA[idx1]) := by
    intro pA TA hpA_lo hpA_hi her1
    rw [her1] at h5
    obtain ⟨y1', R1, w1, X1, H1, hS1, hw1, hX1, hH1, hHash1, hR1len, rfl⟩ :=
      openCheckH256_inv (by omega) (by omega) h5
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hS1
    obtain ⟨rfl, rfl⟩ := hS1
    have hx1_le4 : x1.size ≤ 4 := decodeNum_size_le_four hw1
    have hX1sz : X1.size = 32 := by rw [← hHash1]; exact hsha (ops.sha256 H1)
    have hw1_lt : w1 ≤ MAX_STACK := by
      have := (List.getElem?_eq_some_iff.mp hX1).1; omega
    have hR1_eq : x2 :: x1 :: (pA.map coms ++ TA) = [x2, x1] ++ pA.map coms ++ TA := rfl
    rw [hR1_eq] at hX1 hH1 h6
    have hU2 : ∀ u ∈ ([x2, x1] : List ByteArray), u.size ≤ 4 := by
      intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> assumption
    obtain ⟨-, hvar1⟩ := ghost_var_roll_91 hU2 hX1 hX1sz
    have hta := encodeNum_absDiff_size_le_four91 hw1_lt hw2_lt
    rcases hvar1 with ⟨idx1, hk1, hw1_eq, hX1_eq, her0⟩ | ⟨-, -, her0⟩
    · rw [her0] at hH1 h6
      obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbsH256_inv h6
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
      obtain ⟨rfl, rfl, rfl⟩ := hSsa
      have ha_eq : a = (w2 : ℤ) := Option.some.inj (ha.symm.trans hw2)
      have hb_eq : b = (w1 : ℤ) := Option.some.inj (hb.symm.trans hw1)
      subst ha_eq hb_eq
      have hpB_len : (pA.eraseIdx idx1).length = pA.length - 1 := by simp [List.length_eraseIdx, hk1]
      refine ⟨w1, encodeNum (((w1 : ℤ) - w2).natAbs : ℤ), pA.eraseIdx idx1, TA, hw1, rfl,
        hta.1, hta.2, by omega, by omega, mkSt_congr (by omega) hpc, fun _ => ?_⟩
      refine ⟨idx1, hk1, H1, by simpa using hw1_eq, rfl, rfl, fun hp89 => ?_, by rw [hHash1, hX1_eq]⟩
      have hge : ([x2, x1] : List ByteArray).length + ((pA.eraseIdx idx1).map coms).length ≤ 126 := by
        simp [hpB_len, hp89]
      have hget := getElem?_app3_right (U := [x2, x1]) (M := (pA.eraseIdx idx1).map coms) (T := TA) hge
      simp only [List.length_cons, List.length_nil, List.length_map, hpB_len, hp89] at hget
      rw [hget] at hH1; exact hH1
    · rw [her0] at h6
      obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbsH256_inv h6
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
      obtain ⟨rfl, rfl, rfl⟩ := hSsa
      have ha_eq : a = (w2 : ℤ) := Option.some.inj (ha.symm.trans hw2)
      have hb_eq : b = (w1 : ℤ) := Option.some.inj (hb.symm.trans hw1)
      subst ha_eq hb_eq
      exact ⟨w1, encodeNum (((w1 : ℤ) - w2).natAbs : ℤ), pA,
        TA.eraseIdx (w1 - ([x2, x1].length + pA.length)), hw1, rfl,
        hta.1, hta.2, by omega, le_rfl, mkSt_congr (by omega) hpc, fun hcontra => by omega⟩
  rcases hstep1 with ⟨k2, hk2, hw2_eq, hX2_eq, her1⟩ | ⟨-, her1⟩
  · have hpA_len : (pool1.eraseIdx k2).length = 89 := by
      rw [List.length_eraseIdx_of_lt hk2, hp1_90]
    obtain ⟨w1, ta, p2, T2', hw1, hta_eq, hta_sz, hta_dec, hp2_lo, hp2_hi, hst2, hclean1⟩ :=
      hfinish (pool1.eraseIdx k2) T2 (by omega) (by omega) her1
    refine ⟨x1, x2, w2, w1, ta, p2, T2', hget1.1, hget2.1, hw2, hw1, hta_eq, hta_sz, hta_dec,
      by omega, by omega, hst2, fun hp88 => ?_⟩
    obtain ⟨idx1, hk1, H1, hw1_eq, rfl, rfl, hH1_get, hH1_hash⟩ := hclean1 (by omega)
    rw [her1] at hH2
    have hge2 : ([x1, x2, x1] : List ByteArray).length +
        ((pool1.eraseIdx k2).map coms).length ≤ 129 := by simp [hpA_len]
    have hgetH2 := getElem?_app3_right (U := [x1, x2, x1]) (M := (pool1.eraseIdx k2).map coms)
      (T := T2) hge2
    simp only [List.length_cons, List.length_nil, List.length_map, hpA_len] at hgetH2
    rw [hgetH2] at hH2
    exact ⟨k2, hk2, idx1, hk1, H2, H1, hw2_eq, hw1_eq, rfl, rfl, hH2, hH1_get hpA_len,
      by rw [hHash2, hX2_eq], hH1_hash⟩
  · obtain ⟨w1, ta, p2, T2', hw1, hta_eq, hta_sz, hta_dec, hp2_lo, hp2_hi, hst2, _⟩ :=
      hfinish pool1 _ (by omega) (by omega) her1
    exact ⟨x1, x2, w2, w1, ta, p2, T2', hget1.1, hget2.1, hw2, hw1, hta_eq, hta_sz, hta_dec,
      by omega, by omega, hst2, fun hp88 => by omega⟩

/-- `W2-Opt9` Group 3 (`F21a(3,4,5)`) analysis on `[ta] ++ pool2.map coms ++ T2`
(`88 ≤ pool2.length ≤ 90`). Forces `pool2.length = 88` directly via `f21a_inner_sizes`. -/
private theorem analyze_w2_g3 {coms : Fin 91 → ByteArray}
    (hsha : ∀ b, (ops.sha256 b).size = 32) (hcoms : ∀ j, (coms j).size = 32)
    {ta : ByteArray} (hta : ta.size ≤ 4)
    {pool2 : List (Fin 91)} (hp2_lo : 88 ≤ pool2.length) (hp2_hi : pool2.length ≤ 90)
    {T2 : List ByteArray} {n pc pb : ℕ} {st3 : ExecState}
    (hrun : Runs ops ver script tagH256W2Group3 (mkSt ([ta] ++ pool2.map coms ++ T2) n pc pb) st3) :
    pool2.length = 88 ∧
    ∃ x3 x4 x5, ∃ w5 w4 w3 : ℕ, ∃ tb : ByteArray, ∃ pool3 : List (Fin 91), ∃ T3' : List ByteArray,
      T2[0]? = some x3 ∧
      (T2.eraseIdx 0)[0]? = some x4 ∧
      ((T2.eraseIdx 0).eraseIdx 0)[0]? = some x5 ∧
      decodeNum x5 = some (w5 : ℤ) ∧
      decodeNum x4 = some (w4 : ℤ) ∧
      decodeNum x3 = some (w3 : ℤ) ∧
      tb = encodeNum (((w3 : ℤ) - w4).natAbs : ℤ) ∧
      tb.size ≤ 4 ∧
      decodeNum tb = some (((w3 : ℤ) - w4).natAbs : ℤ) ∧
      84 ≤ pool3.length ∧ pool3.length ≤ 88 ∧
      st3 = mkSt ([tb, ta] ++ pool3.map coms ++ T3') (n + 22) (pc + tagH256W2Group3.size) pb ∧
      (pool3.length = 84 →
        ∃ idx5 : ℕ, ∃ hk5 : idx5 < pool2.length,
        ∃ idx4 : ℕ, ∃ hk4 : idx4 < (pool2.eraseIdx idx5).length,
        ∃ idx3 : ℕ, ∃ hk3 : idx3 < ((pool2.eraseIdx idx5).eraseIdx idx4).length,
        ∃ idxt0 : ℕ, ∃ hkt0 : idxt0 < (((pool2.eraseIdx idx5).eraseIdx idx4).eraseIdx idx3).length,
        ∃ H5 H4 H3 tag0,
          w5 = 6 + idx5 ∧ w4 = 5 + idx4 ∧ w3 = 4 + idx3 ∧ w5 = 3 + idxt0 ∧
          pool3 = (((pool2.eraseIdx idx5).eraseIdx idx4).eraseIdx idx3).eraseIdx idxt0 ∧
          let T3a := ((T2.eraseIdx 0).eraseIdx 0).eraseIdx 0
          T3' = T3a.eraseIdx 8 ∧
          T3a[37]? = some H5 ∧ T3a[36]? = some H4 ∧ T3a[35]? = some H3 ∧ T3a[8]? = some tag0 ∧
          ops.hash256 H5 = coms pool2[idx5] ∧
          ops.hash256 H4 = coms (pool2.eraseIdx idx5)[idx4] ∧
          ops.hash256 H3 = coms ((pool2.eraseIdx idx5).eraseIdx idx4)[idx3] ∧
          ops.sha256 tag0 = coms (((pool2.eraseIdx idx5).eraseIdx idx4).eraseIdx idx3)[idxt0]) := by
  have hpc := hrun.pc
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    split_w2_g3.mp hrun
  obtain ⟨x3, hx3, rfl⟩ := fixedRollH256_inv (by omega) h1
  have hp2_88 : pool2.length = 88 := by
    by_contra hne
    have hp2_ge : 89 ≤ pool2.length := by omega
    have hx3_mid := getElem?_app3_mid (U := [ta]) (M := pool2.map coms) (T := T2) (d := 89)
      (by simp) (by simp; omega)
    have her3 := eraseIdx_app3_mid (U := [ta]) (M := pool2.map coms) (T := T2) (d := 89)
      (by simp) (by simp; omega)
    rw [hx3_mid, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)] at hx3
    have hx3_32 : x3.size = 32 := (Option.some.inj hx3) ▸ hcoms _
    rw [List.eraseIdx_map] at her3
    simp only [List.length_cons, List.length_nil] at her3
    rw [her3] at h2
    set pa := pool2.eraseIdx 88
    have hpa_len : pa.length = pool2.length - 1 := by
      simp [pa, List.length_eraseIdx, show 88 < pool2.length by omega]
    obtain ⟨x4, hx4, rfl⟩ := fixedRollH256_inv (by omega) h2
    have hS1_eq : x3 :: ([ta] ++ pa.map coms ++ T2) = [x3, ta] ++ pa.map coms ++ T2 := rfl
    rw [hS1_eq] at hx4 h3
    have hstep4 : ∃ pb' : List (Fin 91), ∃ T2b : List ByteArray, 87 ≤ pb'.length ∧
        ([x3, ta] ++ pa.map coms ++ T2).eraseIdx 90 = [x3, ta] ++ pb'.map coms ++ T2b := by
      rcases var_roll_three_way91 hx4 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pa.eraseIdx k, T2, by simp [List.length_eraseIdx, hk]; omega, her⟩
      · exact ⟨pa, _, by omega, her⟩
    obtain ⟨pb', T2b, hpb_lo, her4⟩ := hstep4
    rw [her4] at h3
    obtain ⟨x5, hx5, rfl⟩ := fixedRollH256_inv (by omega) h3
    have hS2_eq : x4 :: ([x3, ta] ++ pb'.map coms ++ T2b) = [x4, x3, ta] ++ pb'.map coms ++ T2b := rfl
    rw [hS2_eq] at hx5 h4
    have hstep5 : ∃ pc' : List (Fin 91), ∃ T2c : List ByteArray, 86 ≤ pc'.length ∧
        ([x4, x3, ta] ++ pb'.map coms ++ T2b).eraseIdx 91 = [x4, x3, ta] ++ pc'.map coms ++ T2c := by
      rcases var_roll_three_way91 hx5 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pb'.eraseIdx k, T2b, by simp [List.length_eraseIdx, hk]; omega, her⟩
      · exact ⟨pb', _, by omega, her⟩
    obtain ⟨pc', T2c, hpc_lo, her5⟩ := hstep5
    rw [her5] at h4
    rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
    th256_simp [] at h4
    obtain ⟨-, -, rfl⟩ := h4
    have hS4_eq : x5 :: x4 :: x3 :: x5 :: x4 :: x3 :: ta :: (pc'.map coms ++ T2c) =
        [x5, x4, x3, x5, x4, x3, ta] ++ pc'.map coms ++ T2c := rfl
    rw [hS4_eq] at h5
    have ⟨_, _, hx3_le4⟩ := f21a_inner_sizes hcoms
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hta h5 h6 h7 h8 h9
    omega
  refine ⟨hp2_88, ?_⟩
  have hg3 := getElem?_app3_right (U := [ta]) (M := pool2.map coms) (T := T2) (d := 89) (by simp [hp2_88])
  have he3 := eraseIdx_app3_right (U := [ta]) (M := pool2.map coms) (T := T2) (d := 89) (by simp [hp2_88])
  simp only [List.length_cons, List.length_nil, List.length_map, hp2_88] at hg3 he3
  rw [hg3] at hx3; rw [he3] at h2
  obtain ⟨x4, hx4, rfl⟩ := fixedRollH256_inv (by omega) h2
  have hS1_eq : x3 :: ([ta] ++ pool2.map coms ++ T2.eraseIdx 0) =
      [x3, ta] ++ pool2.map coms ++ T2.eraseIdx 0 := rfl
  rw [hS1_eq] at hx4 h3
  have hg4' := getElem?_app3_right (U := [x3, ta]) (M := pool2.map coms) (T := T2.eraseIdx 0)
    (d := 90) (by simp [hp2_88])
  have he4' := eraseIdx_app3_right (U := [x3, ta]) (M := pool2.map coms) (T := T2.eraseIdx 0)
    (d := 90) (by simp [hp2_88])
  simp only [List.length_cons, List.length_nil, List.length_map, hp2_88] at hg4' he4'
  rw [hg4'] at hx4; rw [he4'] at h3
  obtain ⟨x5, hx5, rfl⟩ := fixedRollH256_inv (by omega) h3
  have hS2_eq : x4 :: ([x3, ta] ++ pool2.map coms ++ (T2.eraseIdx 0).eraseIdx 0) =
      [x4, x3, ta] ++ pool2.map coms ++ (T2.eraseIdx 0).eraseIdx 0 := rfl
  rw [hS2_eq] at hx5 h4
  have hg5' := getElem?_app3_right (U := [x4, x3, ta]) (M := pool2.map coms)
    (T := (T2.eraseIdx 0).eraseIdx 0) (d := 91) (by simp [hp2_88])
  have he5' := eraseIdx_app3_right (U := [x4, x3, ta]) (M := pool2.map coms)
    (T := (T2.eraseIdx 0).eraseIdx 0) (d := 91) (by simp [hp2_88])
  simp only [List.length_cons, List.length_nil, List.length_map, hp2_88] at hg5' he5'
  rw [hg5'] at hx5; rw [he5'] at h4
  set T3a := ((T2.eraseIdx 0).eraseIdx 0).eraseIdx 0
  rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
  th256_simp [] at h4
  obtain ⟨-, -, rfl⟩ := h4
  have hS4_eq : x5 :: x4 :: x3 :: x5 :: x4 :: x3 :: ta :: (pool2.map coms ++ T3a) =
      [x5, x4, x3, x5, x4, x3, ta] ++ pool2.map coms ++ T3a := rfl
  rw [hS4_eq] at h5
  have ⟨hx5_le4, hx4_le4, hx3_le4⟩ := f21a_inner_sizes hcoms
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hta h5 h6 h7 h8 h9
  have hU6 : ∀ u ∈ ([x4, x3, x5, x4, x3, ta] : List ByteArray), u.size ≤ 4 := by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hU5 : ∀ u ∈ ([x3, x5, x4, x3, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU6 u (List.mem_cons_of_mem _ hu)
  have hU4 : ∀ u ∈ ([x5, x4, x3, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU5 u (List.mem_cons_of_mem _ hu)
  have hU3 : ∀ u ∈ ([x4, x3, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU4 u (List.mem_cons_of_mem _ hu)
  obtain ⟨w5, H5, pA, TA, hw5, hw5_lt, hpA_lo, hpA_hi, rfl, hclean5⟩ :=
    ghost_open91_clean hsha (by omega) (by omega) hU6 h5
  obtain ⟨w4, H4, pB, TB, hw4, hw4_lt, hpB_lo, hpB_hi, rfl, hclean4⟩ :=
    ghost_open91_clean hsha (by omega) (by omega) hU5 h6
  obtain ⟨w3, H3, pC, TC, hw3, hw3_lt, hpC_lo, hpC_hi, rfl, hclean3⟩ :=
    ghost_open91_clean hsha (by omega) (by omega) hU4 h7
  obtain ⟨wt0, tag0, pD, TD, hwt0, hpD_lo, hpD_hi, rfl, hcleant0⟩ :=
    ghost_tag91_clean hsha (by omega) (by omega) hU3 (by simp; omega) h8
  obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbsH256_inv h9
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
  obtain ⟨rfl, rfl, rfl⟩ := hSsa
  have ha_eq : a = (w4 : ℤ) := Option.some.inj (ha.symm.trans hw4)
  have hb_eq : b = (w3 : ℤ) := Option.some.inj (hb.symm.trans hw3)
  have hwt0_eq : wt0 = w5 := by have := Option.some.inj (hwt0.symm.trans hw5); omega
  subst ha_eq hb_eq wt0
  have htb := encodeNum_absDiff_size_le_four91 hw3_lt hw4_lt
  have hpb := bounds4_91 hpA_lo hpA_hi hpB_lo hpB_hi hpC_lo hpC_hi hpD_lo hpD_hi
  rw [hp2_88] at hpb
  refine ⟨x3, x4, x5, w5, w4, w3, encodeNum (((w3 : ℤ) - w4).natAbs : ℤ), pD, TD,
    hx3, hx4, hx5, hw5, hw4, hw3, rfl, htb.1, htb.2, hpb.1, hpb.2,
    mkSt_congr (by omega) hpc, fun hp84 => ?_⟩
  have ⟨hpA_87, hpB_86, hpC_85⟩ : pA.length = 87 ∧ pB.length = 86 ∧ pC.length = 85 := by
    have h := squeeze4_91 hpA_lo hpA_hi hpB_lo hpB_hi hpC_lo hpC_hi hpD_lo hpD_hi (by rw [hp2_88, hp84])
    rw [hp84] at h; exact h
  obtain ⟨idx5, hk5, hw5_eq, rfl, rfl, hH5_get, hH5_hash⟩ :=
    hclean5 (by rw [hpA_87, hp2_88]) (by rw [hp2_88]; decide)
  obtain ⟨idx4, hk4, hw4_eq, rfl, rfl, hH4_get, hH4_hash⟩ :=
    hclean4 (by rw [hpB_86, hpA_87]) (by rw [hpA_87]; decide)
  obtain ⟨idx3, hk3, hw3_eq, rfl, rfl, hH3_get, hH3_hash⟩ :=
    hclean3 (by rw [hpC_85, hpB_86]) (by rw [hpB_86]; decide)
  obtain ⟨idxt0, hkt0, hwt0_eq', rfl, htag0_get, rfl, htag0_hash⟩ :=
    hcleant0 (by rw [hp84, hpC_85]) (by rw [hpC_85]; decide)
  have hlA : (pool2.eraseIdx idx5).length = 87 := by rw [List.length_eraseIdx_of_lt hk5, hp2_88]
  have hlB : ((pool2.eraseIdx idx5).eraseIdx idx4).length = 86 := by
    rw [List.length_eraseIdx_of_lt hk4, hlA]
  have hlC : (((pool2.eraseIdx idx5).eraseIdx idx4).eraseIdx idx3).length = 85 := by
    rw [List.length_eraseIdx_of_lt hk3, hlB]
  simp only [List.length_cons, List.length_nil, hp2_88, hlA, hlB, hlC]
    at hw5_eq hw4_eq hw3_eq hwt0_eq' hH5_get hH4_get hH3_get htag0_get
  exact ⟨idx5, hk5, idx4, hk4, idx3, hk3, idxt0, hkt0, H5, H4, H3, tag0,
    hw5_eq, hw4_eq, hw3_eq, hwt0_eq', rfl, by simp only [List.length_cons, List.length_nil, hlC],
    hH5_get (by decide), hH4_get (by decide), hH3_get (by decide), htag0_get,
    hH5_hash, hH4_hash, hH3_hash, htag0_hash⟩

/-- Inside `W2-Opt9` Group 4 (`P2ad(6,7)`), running `open(128), open(124), SUB ABS` followed by
`Group5 + tag(88) + tag(86) + tag(84)` forces `x7.size ≤ 4 ∧ x6.size ≤ 4`. -/
private theorem w2_g4_inner_sizes {coms : Fin 91 → ByteArray}
    (hcoms : ∀ j, (coms j).size = 32)
    {x7 x6 tb ta : ByteArray} {pool : List (Fin 91)} {T : List ByteArray}
    {n pc pb : ℕ} {s4 s5 st4 st5 st6 st7 st8 : ExecState}
    (hpool_lo : 78 ≤ pool.length) (htb : tb.size ≤ 4) (hta : ta.size ≤ 4)
    (h4 : Runs ops ver script (tagH256OpenCheck 128)
      (mkSt ([x7, x6, x7, x6, tb, ta] ++ pool.map coms ++ T) n pc pb) s4)
    (h5 : Runs ops ver script (tagH256OpenCheck 124) s4 s5)
    (h6 : Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) s5 st4)
    (hg5 : Runs ops ver script tagH256W2Group5 st4 st5)
    (ht1 : Runs ops ver script (tagH256TagCheck 88) st5 st6)
    (ht2 : Runs ops ver script (tagH256TagCheck 86) st6 st7)
    (ht3 : Runs ops ver script (tagH256TagCheck 84) st7 st8) :
    x7.size ≤ 4 ∧ x6.size ≤ 4 := by
  obtain ⟨y1, P1', P1, p1, T1, hP0, hy1, hg1, hl1, hp1_lo, -, rfl⟩ :=
    goodCnt91_open_step hcoms (by omega) (by omega) (by omega) h4
  simp only [List.cons.injEq] at hP0
  obtain ⟨rfl, rfl⟩ := hP0
  obtain ⟨y2, P2', P2, p2, T2, hP1, hy2, hg2, hl2, hp2_lo, -, rfl⟩ :=
    goodCnt91_open_step hcoms (by omega) (by omega) (by omega) h5
  obtain ⟨z0, z1, Rsa, a, b, hSsa, hz0, hz1, rfl⟩ := subAbsH256_inv h6
  rcases P2 with _ | ⟨a0, _ | ⟨a1, restP2⟩⟩
  · exfalso; exact decodeNum_pool_head_ne91 hcoms (by rw [List.nil_append] at hSsa; rw [hSsa]; rfl) (by omega) hz0
  · exfalso
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
    exact decodeNum_pool_head_ne91 hcoms (by rw [hSsa.2]; rfl) (by omega) hz1
  · simp only [List.cons_append, List.cons.injEq] at hSsa
    obtain ⟨rfl, rfl, rfl⟩ := hSsa
    have hrest_len : restP2.length ≤ 2 := by
      have h1' : P1.length ≤ 5 := by simpa using hl1
      rw [hP1] at h1'; simp only [List.length_cons] at h1'
      simp only [List.length_cons] at hl2; omega
    refine ⟨hy1, ?_⟩
    by_contra hx6
    have hg0 : goodCnt91 [x6, x7, x6, tb, ta] ≤ 3 := by
      simp only [goodCnt91, List.filter_cons, List.filter_nil,
        decide_eq_false (show ¬ x6.size ≤ 4 from hx6), decide_eq_true hy1,
        decide_eq_true htb, decide_eq_true hta]
      simp
    rw [hP1, goodCnt91_cons_le4 hy2] at hg1
    rw [goodCnt91_cons_le4 (decodeNum_size_le_four hz0),
      goodCnt91_cons_le4 (decodeNum_size_le_four hz1)] at hg2
    set U3 := encodeNum (((b - a).natAbs : ℕ) : ℤ) :: restP2
    have hU3g : goodCnt91 U3 ≤ 2 := by
      dsimp only [U3]
      have := goodCnt91_cons_le (encodeNum (((b - a).natAbs : ℕ) : ℤ)) restP2; omega
    have hU3_eq : encodeNum (((b - a).natAbs : ℕ) : ℤ) :: (restP2 ++ p2.map coms ++ T2) =
        U3 ++ p2.map coms ++ T2 := rfl
    rw [hU3_eq] at hg5
    exact goodCnt91_w2_suffix_from_g5 hcoms hU3g (by dsimp [U3]; simp; omega) (by omega)
      hg5 ht1 ht2 ht3

/-- `W2-Opt9` Group 4 (`P2ad(6,7)`) analysis on `[tb, ta] ++ pool3.map coms ++ T3`
(`84 ≤ pool3.length ≤ 88`). Forces `pool3.length = 84`. -/
private theorem analyze_w2_g4 {coms : Fin 91 → ByteArray}
    (hsha : ∀ b, (ops.sha256 b).size = 32) (hcoms : ∀ j, (coms j).size = 32)
    {tb ta : ByteArray} (htb : tb.size ≤ 4) (hta : ta.size ≤ 4)
    {pool3 : List (Fin 91)} (hp3_lo : 84 ≤ pool3.length) (hp3_hi : pool3.length ≤ 88)
    {T3 : List ByteArray} {n pc pb : ℕ} {st4 st5 st6 st7 st8 : ExecState}
    (hrun : Runs ops ver script tagH256W2Group4 (mkSt ([tb, ta] ++ pool3.map coms ++ T3) n pc pb) st4)
    (hg5 : Runs ops ver script tagH256W2Group5 st4 st5)
    (ht1 : Runs ops ver script (tagH256TagCheck 88) st5 st6)
    (ht2 : Runs ops ver script (tagH256TagCheck 86) st6 st7)
    (ht3 : Runs ops ver script (tagH256TagCheck 84) st7 st8) :
    pool3.length = 84 ∧
    ∃ x6 x7, ∃ w7 w6 : ℕ, ∃ tc : ByteArray, ∃ pool4 : List (Fin 91), ∃ T4' : List ByteArray,
      T3[0]? = some x6 ∧
      (T3.eraseIdx 0)[0]? = some x7 ∧
      decodeNum x7 = some (w7 : ℤ) ∧
      decodeNum x6 = some (w6 : ℤ) ∧
      tc = encodeNum (((w6 : ℤ) - w7).natAbs : ℤ) ∧
      tc.size ≤ 4 ∧
      decodeNum tc = some (((w6 : ℤ) - w7).natAbs : ℤ) ∧
      82 ≤ pool4.length ∧ pool4.length ≤ 84 ∧
      st4 = mkSt ([tc, tb, ta] ++ pool4.map coms ++ T4') (n + 13) (pc + tagH256W2Group4.size) pb ∧
      (pool4.length = 82 →
        ∃ idx7 : ℕ, ∃ hk7 : idx7 < pool3.length,
        ∃ idx6 : ℕ, ∃ hk6 : idx6 < (pool3.eraseIdx idx7).length,
        ∃ H7 H6,
          w7 = 5 + idx7 ∧ w6 = 4 + idx6 ∧
          pool4 = (pool3.eraseIdx idx7).eraseIdx idx6 ∧
          T4' = (T3.eraseIdx 0).eraseIdx 0 ∧
          ((T3.eraseIdx 0).eraseIdx 0)[39]? = some H7 ∧
          ((T3.eraseIdx 0).eraseIdx 0)[37]? = some H6 ∧
          ops.hash256 H7 = coms pool3[idx7] ∧
          ops.hash256 H6 = coms (pool3.eraseIdx idx7)[idx6]) := by
  have hpc := hrun.pc
  obtain ⟨s1, s2, s3, s4, s5, h1, h2, h3, h4, h5, h6⟩ := split_w2_g4.mp hrun
  obtain ⟨x6, hx6, rfl⟩ := fixedRollH256_inv (by omega) h1
  have hp3_84 : pool3.length = 84 := by
    by_contra hne
    have hp3_ge : 85 ≤ pool3.length := by omega
    have hx6_mid := getElem?_app3_mid (U := [tb, ta]) (M := pool3.map coms) (T := T3) (d := 86)
      (by simp) (by simp; omega)
    have her6 := eraseIdx_app3_mid (U := [tb, ta]) (M := pool3.map coms) (T := T3) (d := 86)
      (by simp) (by simp; omega)
    rw [hx6_mid, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)] at hx6
    have hx6_32 : x6.size = 32 := (Option.some.inj hx6) ▸ hcoms _
    rw [List.eraseIdx_map] at her6
    simp only [List.length_cons, List.length_nil] at her6
    rw [her6] at h2
    set pa := pool3.eraseIdx 84
    have hpa_len : pa.length = pool3.length - 1 := by
      simp [pa, List.length_eraseIdx, show 84 < pool3.length by omega]
    obtain ⟨x7, hx7, rfl⟩ := fixedRollH256_inv (by omega) h2
    have hS1_eq : x6 :: ([tb, ta] ++ pa.map coms ++ T3) = [x6, tb, ta] ++ pa.map coms ++ T3 := rfl
    rw [hS1_eq] at hx7 h3
    have hstep7 : ∃ pb' : List (Fin 91), ∃ T3b : List ByteArray, 83 ≤ pb'.length ∧
        ([x6, tb, ta] ++ pa.map coms ++ T3).eraseIdx 87 = [x6, tb, ta] ++ pb'.map coms ++ T3b := by
      rcases var_roll_three_way91 hx7 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pa.eraseIdx k, T3, by simp [List.length_eraseIdx, hk]; omega, her⟩
      · exact ⟨pa, _, by omega, her⟩
    obtain ⟨pb', T3b, hpb_lo, her7⟩ := hstep7
    rw [her7] at h3
    rw [runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))] at h3
    th256_simp [] at h3
    obtain ⟨-, -, rfl⟩ := h3
    have hS3_eq : x7 :: x6 :: x7 :: x6 :: tb :: ta :: (pb'.map coms ++ T3b) =
        [x7, x6, x7, x6, tb, ta] ++ pb'.map coms ++ T3b := rfl
    rw [hS3_eq] at h4
    have ⟨_, hx6_le4⟩ := w2_g4_inner_sizes hcoms (by omega) htb hta h4 h5 h6 hg5 ht1 ht2 ht3
    omega
  refine ⟨hp3_84, ?_⟩
  have hg6 := getElem?_app3_right (U := [tb, ta]) (M := pool3.map coms) (T := T3) (d := 86) (by simp [hp3_84])
  have he6 := eraseIdx_app3_right (U := [tb, ta]) (M := pool3.map coms) (T := T3) (d := 86) (by simp [hp3_84])
  simp only [List.length_cons, List.length_nil, List.length_map, hp3_84] at hg6 he6
  rw [hg6] at hx6; rw [he6] at h2
  obtain ⟨x7, hx7, rfl⟩ := fixedRollH256_inv (by omega) h2
  have hS1_eq : x6 :: ([tb, ta] ++ pool3.map coms ++ T3.eraseIdx 0) =
      [x6, tb, ta] ++ pool3.map coms ++ T3.eraseIdx 0 := rfl
  rw [hS1_eq] at hx7 h3
  have hg7 := getElem?_app3_right (U := [x6, tb, ta]) (M := pool3.map coms) (T := T3.eraseIdx 0)
    (d := 87) (by simp [hp3_84])
  have he7 := eraseIdx_app3_right (U := [x6, tb, ta]) (M := pool3.map coms) (T := T3.eraseIdx 0)
    (d := 87) (by simp [hp3_84])
  simp only [List.length_cons, List.length_nil, List.length_map, hp3_84] at hg7 he7
  rw [hg7] at hx7; rw [he7] at h3
  set T4 := (T3.eraseIdx 0).eraseIdx 0
  rw [runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))] at h3
  th256_simp [] at h3
  obtain ⟨-, -, rfl⟩ := h3
  have hS3_eq : x7 :: x6 :: x7 :: x6 :: tb :: ta :: (pool3.map coms ++ T4) =
      [x7, x6, x7, x6, tb, ta] ++ pool3.map coms ++ T4 := rfl
  rw [hS3_eq] at h4
  have ⟨hx7_le4, hx6_le4⟩ := w2_g4_inner_sizes hcoms (by omega) htb hta h4 h5 h6 hg5 ht1 ht2 ht3
  have hU5 : ∀ u ∈ ([x6, x7, x6, tb, ta] : List ByteArray), u.size ≤ 4 := by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hU4 : ∀ u ∈ ([x7, x6, tb, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU5 u (List.mem_cons_of_mem _ hu)
  obtain ⟨w7, H7, pA, TA, hw7, hw7_lt, hpA_lo, hpA_hi, rfl, hclean7⟩ :=
    ghost_open91_clean hsha (by omega) (by omega) hU5 h4
  obtain ⟨w6, H6, pB, TB, hw6, hw6_lt, hpB_lo, hpB_hi, rfl, hclean6⟩ :=
    ghost_open91_clean hsha (by omega) (by omega) hU4 h5
  obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbsH256_inv h6
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
  obtain ⟨rfl, rfl, rfl⟩ := hSsa
  have ha_eq : a = (w7 : ℤ) := Option.some.inj (ha.symm.trans hw7)
  have hb_eq : b = (w6 : ℤ) := Option.some.inj (hb.symm.trans hw6)
  subst ha_eq hb_eq
  have htc := encodeNum_absDiff_size_le_four91 hw6_lt hw7_lt
  have hpB_lo' : 82 ≤ pB.length := by clear hclean7 hclean6; omega
  have hpB_hi' : pB.length ≤ 84 := by clear hclean7 hclean6; omega
  refine ⟨x6, x7, w7, w6, encodeNum (((w6 : ℤ) - w7).natAbs : ℤ), pB, TB,
    hx6, hx7, hw7, hw6, rfl, htc.1, htc.2, hpB_lo', hpB_hi',
    mkSt_congr (by omega) hpc, fun hp82 => ?_⟩
  have hpA_83 : pA.length = 83 := by clear hclean7 hclean6; omega
  obtain ⟨idx7, hk7, hw7_eq, rfl, rfl, hH7_get, hH7_hash⟩ :=
    hclean7 (by rw [hpA_83, hp3_84]) (by rw [hp3_84]; decide)
  obtain ⟨idx6, hk6, hw6_eq, rfl, rfl, hH6_get, hH6_hash⟩ :=
    hclean6 (by rw [hp82, hpA_83]) (by rw [hpA_83]; decide)
  have hlA : (pool3.eraseIdx idx7).length = 83 := by rw [List.length_eraseIdx_of_lt hk7, hp3_84]
  simp only [List.length_cons, List.length_nil, hp3_84, hlA] at hw7_eq hw6_eq hH7_get hH6_get
  exact ⟨idx7, hk7, idx6, hk6, H7, H6, hw7_eq, hw6_eq, rfl, rfl,
    hH7_get (by decide), hH6_get (by decide), hH7_hash, hH6_hash⟩

theorem tagH256_pick_sound_w2 : TagH256PickSound .w2Opt9 := by
  intro ops coms pub pad limits w hsha hcoms hpub hpad hlim hacc
  dsimp only
  set sc := tagH256Script .w2Opt9 coms pub pad limits
  rw [evalSegwitV0_true_iff] at hacc
  obtain ⟨-, -, -, st5, top, hrun, -, hstk, htop⟩ := hacc
  have hwlen : w.length = 52 := tagH256_run_witness_len hcoms hpub hpad hlim hrun hstk
  rw [tagH256_run_phases hcoms hpub hpad hlim] at hrun
  obtain ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩ := hrun
  have hpcC := hC.pc
  obtain ⟨ownerSig, R1, hw1, hownerOk, -, -, rfl⟩ := (runs_starOwnerPrefix_iff hpub).mp hA
  obtain ⟨-, -, rfl⟩ := (runs_tagH256PushComs_iff hcoms).mp hB
  have hw_eq := hw1.symm.trans (list_eq_witH256 hwlen)
  obtain ⟨rfl, rfl⟩ := List.cons.inj hw_eq
  refine ⟨hwlen, hownerOk, ?_⟩
  obtain ⟨sp1, sp2, sp3, sp4, sp5, sp6, sp7, hg1, hg2, hg3, hg4, hg5, ht1, ht2, ht3⟩ :=
    split_w2_pick.mp hC
  -- Group 1: F1(0)
  obtain ⟨x0, w0, p1, T1, hx0, hw0d, hp1_lo, hp1_hi, rfl, hcleanG1⟩ :=
    analyze_w2_g1 hsha (by simp) hg1
  -- Group 2: P2ad(1, 2) (forces p1.length = 90!)
  obtain ⟨hp1_90, x1, x2, w2, w1, ta, p2, T2, hx1, hx2, hw2d, hw1d, hta_eq, hta_sz, hta_dec,
    hp2_lo, hp2_hi, rfl, hcleanG2⟩ :=
    analyze_w2_g2 hsha hcoms hp1_lo hp1_hi hg2
  obtain ⟨idx0, hk0, H0, hw0_eq, hp1_eq, hT1_eq, hH0, hHash0⟩ := hcleanG1 hp1_90
  -- Group 3: F21a(3, 4, 5) (forces p2.length = 88!)
  obtain ⟨hp2_88, x3, x4, x5, w5, w4, w3, tb, p3, T3, hx3, hx4, hx5, hw5d, hw4d, hw3d,
    htb_eq, htb_sz, htb_dec, hp3_lo, hp3_hi, rfl, hcleanG3⟩ :=
    analyze_w2_g3 hsha hcoms hta_sz hp2_lo hp2_hi hg3
  obtain ⟨idx2, hk2, idx1, hk1, H2, H1, hw2_eq, hw1_eq, hp2_eq, hT2_eq, hH2, hH1, hHash2, hHash1⟩ :=
    hcleanG2 hp2_88
  -- Group 4: P2ad(6, 7) (forces p3.length = 84!)
  obtain ⟨hp3_84, x6, x7, w7, w6, tc, p4, T4, hx6, hx7, hw7d, hw6d, htc_eq, htc_sz, htc_dec,
    hp4_lo, hp4_hi, rfl, hcleanG4⟩ :=
    analyze_w2_g4 hsha hcoms htb_sz hta_sz hp3_lo hp3_hi hg4 hg5 ht1 ht2 ht3
  obtain ⟨idx5, hk5, idx4, hk4, idx3, hk3, idxt0, hkt0, H5, H4, H3, tag0,
    hw5_eq, hw4_eq, hw3_eq, hwt0_eq, hp3_eq, hT3_eq, hH5, hH4, hH3, htag0,
    hHash5, hHash4, hHash3, hR0⟩ := hcleanG3 hp3_84
  -- Group 5: F1(8) (forces p4.length = 82!)
  obtain ⟨sf1, hfr1, hfr2⟩ := split_w2_g5.mp hg5
  obtain ⟨x8, hx8, rfl⟩ := fixedRollH256_inv (by omega) hfr1
  have hx8_le4 : x8.size ≤ 4 := by
    obtain ⟨y8, _, _, _, _, hS, hd, -, -, -, -, -⟩ := openCheckH256_inv (by omega) (by omega) hfr2
    exact decodeNum_size_le_four ((List.cons.inj hS).1 ▸ hd)
  have hp4_82 : p4.length = 82 := by
    by_contra hne
    have hge : 83 ≤ p4.length := by omega
    have hmid := getElem?_app3_mid (U := [tc, tb, ta]) (M := p4.map coms) (T := T4) (d := 85)
      (by simp) (by simp; omega)
    rw [hmid, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)] at hx8
    have h32 : x8.size = 32 := (Option.some.inj hx8) ▸ hcoms _
    omega
  obtain ⟨idx7, hk7, idx6, hk6, H7, H6, hw7_eq, hw6_eq, hp4_eq, hT4_eq, hH7, hH6, hHash7, hHash6⟩ :=
    hcleanG4 hp4_82
  have hg8 := getElem?_app3_right (U := [tc, tb, ta]) (M := p4.map coms) (T := T4) (d := 85)
    (by simp [hp4_82])
  have he8 := eraseIdx_app3_right (U := [tc, tb, ta]) (M := p4.map coms) (T := T4) (d := 85)
    (by simp [hp4_82])
  simp only [List.length_cons, List.length_nil, List.length_map, hp4_82] at hg8 he8
  rw [hg8] at hx8; rw [he8] at hfr2
  have hU3 : ∀ u ∈ ([tc, tb, ta] : List ByteArray), u.size ≤ 4 := by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hU2 : ∀ u ∈ ([tb, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU3 u (List.mem_cons_of_mem _ hu)
  have hU1 : ∀ u ∈ ([ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU2 u (List.mem_cons_of_mem _ hu)
  have hfr2' : Runs ops .witnessV0 sc (tagH256OpenCheck 125)
      (mkSt ((x8 :: [tc, tb, ta]) ++ p4.map coms ++ T4.eraseIdx 0) _ _ 0) sp5 := hfr2
  obtain ⟨w8, H8, p5, T5, hw8d, -, hp5_lo, hp5_hi, rfl, hcleanG5⟩ :=
    ghost_open91_clean hsha (by omega) (by omega) hU3 hfr2'
  -- Deferred tags LIFO (`m = 5` margin via `tagH256_fixed_tag_roll_never_touches_pool .w2Opt9`!)
  obtain ⟨wt1, tag1, p6, T6, hwt1d, hp6_lo, hp6_hi, rfl, hcleanT1⟩ :=
    ghost_tag91_margin hsha .w2Opt9 1 hU2 rfl (by simp [tagH256TagCheckPoolAfter]; omega) ht1
  obtain ⟨wt2, tag2, p7, T7, hwt2d, hp7_lo, hp7_hi, rfl, hcleanT2⟩ :=
    ghost_tag91_margin hsha .w2Opt9 2 hU1 rfl (by simp [tagH256TagCheckPoolAfter]; omega) ht2
  obtain ⟨wt3, tag3, p8, T8, hwt3d, hp8_lo, hp8_hi, rfl, hcleanT3⟩ :=
    ghost_tag91_margin hsha .w2Opt9 3 (by simp) rfl (by simp [tagH256TagCheckPoolAfter]; omega) ht3
  have hp8_bounds := bounds4_91 hp5_lo hp5_hi hp6_lo hp6_hi hp7_lo hp7_hi hp8_lo hp8_hi
  rw [hp4_82] at hp8_bounds
  have hp8_78 : p8.length = 78 := by
    by_contra hne
    have hge79 : 79 ≤ p8.length := Nat.lt_of_le_of_ne hp8_bounds.1 (Ne.symm hne)
    obtain ⟨-, S3', hCeq, hC_len⟩ := tagH256_pick_len .w2Opt9 ops .witnessV0 sc _ _ _ _ _ hC
    have hS3'_eq : S3' = [] ++ p8.map coms ++ T8 := (congrArg ExecState.stack hCeq).symm
    obtain ⟨-, pb4, hst4⟩ := tagH256GatesFrom_len hlim hD
    rw [hst4] at hE
    have hlen_drop : (([] ++ p8.map coms ++ T8).drop 78).length = 38 := by
      rw [← hS3'_eq, List.length_drop]
      simp only [List.length_append, List.length_map, List.length_finRange, witH256T0,
        List.length_cons, List.length_nil] at hC_len
      omega
    have hgetTop : (([] ++ p8.map coms ++ T8).drop 78)[0]? =
        some (coms (p8[78]'(Nat.lt_of_lt_of_le (by decide) hge79))) := by
      simp only [List.nil_append, List.getElem?_drop, Nat.add_zero]
      rw [List.getElem?_append_left (by simp; exact Nat.lt_of_lt_of_le (by decide) hge79),
        List.getElem?_map, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) hge79)]
      rfl
    exact starHubH256_top_not_size32 hpad hlen_drop hE hstk htop hgetTop (hcoms _)
  have ⟨hp5_81, hp6_80, hp7_79⟩ : p5.length = 81 ∧ p6.length = 80 ∧ p7.length = 79 := by
    have h := squeeze4_91 hp5_lo hp5_hi hp6_lo hp6_hi hp7_lo hp7_hi hp8_lo hp8_hi (by rw [hp4_82, hp8_78])
    rw [hp8_78] at h; exact h
  obtain ⟨idx8, hk8, hw8_eq, hp5_eq, hT5_eq, hH8_get, hHash8⟩ :=
    hcleanG5 (by rw [hp5_81, hp4_82]) (by rw [hp4_82]; decide)
  obtain ⟨idxt1, hkt1, hwt1_eq, hp6_eq, htag1, hT6_eq, hR1⟩ :=
    hcleanT1 (by rw [hp6_80, hp5_81]) (by rw [hp5_81]; decide)
  obtain ⟨idxt2, hkt2, hwt2_eq, hp7_eq, htag2, hT7_eq, hR2⟩ :=
    hcleanT2 (by rw [hp7_79, hp6_80]) (by rw [hp6_80]; decide)
  obtain ⟨idxt3, hkt3, hwt3_eq, hp8_eq, htag3, hT8_eq, hR3⟩ :=
    hcleanT3 (by rw [hp8_78, hp7_79]) (by rw [hp7_79]; decide)
  subst hT1_eq hT2_eq hT3_eq hT4_eq hT5_eq hT6_eq hT7_eq hT8_eq
  have hT1_def : (witH256T0 w).eraseIdx 0 = witW2T1 w := rfl
  have hT2_def : ((witW2T1 w).eraseIdx 0).eraseIdx 0 = witW2T2 w := rfl
  have hT3a_def : (((witW2T2 w).eraseIdx 0).eraseIdx 0).eraseIdx 0 = witW2T3a w := rfl
  have hT3_def : (witW2T3a w).eraseIdx 8 = witW2T3 w := rfl
  have hT4_def : ((witW2T3 w).eraseIdx 0).eraseIdx 0 = witW2T4 w := rfl
  have hT5_def : (witW2T4 w).eraseIdx 0 = witW2T5 w := rfl
  simp only [List.length_cons, List.length_nil, hp4_82, hp5_81, hp6_80, hp7_79, tagH256TagCheckDepth]
    at hw8_eq hH8_get hwt1_eq htag1 hwt2_eq htag2 hwt3_eq htag3 hD
  have hH8 := hH8_get (by decide)
  rw [hT1_def] at hH0 hx1 hx2 hH2 hH1 hx3 hx4 hx5 hH5 hH4 hH3 htag0 hx6 hx7 hH7 hH6 hx8 hH8 htag1 htag2 htag3 hD
  rw [hT2_def] at hH2 hH1 hx3 hx4 hx5 hH5 hH4 hH3 htag0 hx6 hx7 hH7 hH6 hx8 hH8 htag1 htag2 htag3 hD
  rw [hT3a_def] at hH5 hH4 hH3 htag0 hx6 hx7 hH7 hH6 hx8 hH8 htag1 htag2 htag3 hD
  rw [hT3_def] at hx6 hx7 hH7 hH6 hx8 hH8 htag1 htag2 htag3 hD
  rw [hT4_def] at hH7 hH6 hx8 hH8 htag1 htag2 htag3 hD
  rw [hT5_def] at hH8 htag1 htag2 htag3 hD
  change (witW2T6 w)[5]? = some tag2 at htag2
  change (witW2T7 w)[5]? = some tag3 at htag3
  have hx0_eq : x0 = tagH256WitIdx w 0 := (Option.some.inj hx0).symm
  have hx1_eq : x1 = tagH256WitIdx w 1 := (Option.some.inj hx1).symm
  have hx2_eq : x2 = tagH256WitIdx w 2 := (Option.some.inj hx2).symm
  have hx3_eq : x3 = tagH256WitIdx w 3 := (Option.some.inj hx3).symm
  have hx4_eq : x4 = tagH256WitIdx w 4 := (Option.some.inj hx4).symm
  have hx5_eq : x5 = tagH256WitIdx w 5 := (Option.some.inj hx5).symm
  have hx6_eq : x6 = tagH256WitIdx w 6 := (Option.some.inj hx6).symm
  have hx7_eq : x7 = tagH256WitIdx w 7 := (Option.some.inj hx7).symm
  have hx8_eq : x8 = tagH256WitIdx w 8 := (Option.some.inj hx8).symm
  have hH0_eq : H0 = tagH256WitSigma w 0 := (Option.some.inj hH0).symm
  have hH1_eq : H1 = tagH256WitSigma w 1 := (Option.some.inj hH1).symm
  have hH2_eq : H2 = tagH256WitSigma w 2 := (Option.some.inj hH2).symm
  have hH3_eq : H3 = tagH256WitSigma w 3 := (Option.some.inj hH3).symm
  have hH4_eq : H4 = tagH256WitSigma w 4 := (Option.some.inj hH4).symm
  have hH5_eq : H5 = tagH256WitSigma w 5 := (Option.some.inj hH5).symm
  have hH6_eq : H6 = tagH256WitSigma w 6 := (Option.some.inj hH6).symm
  have hH7_eq : H7 = tagH256WitSigma w 7 := (Option.some.inj hH7).symm
  have hH8_eq : H8 = tagH256WitSigma w 8 := (Option.some.inj hH8).symm
  have ht0_eq : tag0 = tagH256WitTag w 0 := (Option.some.inj htag0).symm
  have ht1_eq : tag1 = tagH256WitTag w 1 := (Option.some.inj htag1).symm
  have ht2_eq : tag2 = tagH256WitTag w 2 := (Option.some.inj htag2).symm
  have ht3_eq : tag3 = tagH256WitTag w 3 := (Option.some.inj htag3).symm
  have hwt1_val : (wt1 : ℤ) = (((w6 : ℤ) - w7).natAbs : ℤ) := Option.some.inj (hwt1d.symm.trans htc_dec)
  have hwt2_val : (wt2 : ℤ) = (((w3 : ℤ) - w4).natAbs : ℤ) := Option.some.inj (hwt2d.symm.trans htb_dec)
  have hwt3_val : (wt3 : ℤ) = (((w1 : ℤ) - w2).natAbs : ℤ) := Option.some.inj (hwt3d.symm.trans hta_dec)
  let P0 := List.finRange 91
  let e0 := P0[idx0]'hk0
  let e2 := p1[idx2]'hk2
  let e1 := (p1.eraseIdx idx2)[idx1]'hk1
  let e5 := p2[idx5]'hk5
  let e4 := (p2.eraseIdx idx5)[idx4]'hk4
  let e3 := ((p2.eraseIdx idx5).eraseIdx idx4)[idx3]'hk3
  let t0 := (((p2.eraseIdx idx5).eraseIdx idx4).eraseIdx idx3)[idxt0]'hkt0
  let e7 := p3[idx7]'hk7
  let e6 := (p3.eraseIdx idx7)[idx6]'hk6
  let e8 := p4[idx8]'hk8
  let t1 := p5[idxt1]'hkt1
  let t2 := p6[idxt2]'hkt2
  let t3 := p7[idxt3]'hkt3
  let es : Fin 9 → Fin 91 := ![e0, e1, e2, e3, e4, e5, e6, e7, e8]
  let tags : Fin 4 → Fin 91 := ![t0, t1, t2, t3]
  let nums : Fin 9 → ℕ := ![w0, w1, w2, w3, w4, w5, w6, w7, w8]
  have hdepth : PQSB.tagH256PoolRunDepth .w2Opt9 P0 nums = some (es, tags, p8) := by
    unfold PQSB.tagH256PoolRunDepth
    have r0 : PQSB.takeAtIdx P0 (PQSB.tagH256Depth .w2Opt9 nums 0) = some (e0, p1) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx0, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk0, hp1_eq⟩
    have r2 : PQSB.takeAtIdx p1 (PQSB.tagH256Depth .w2Opt9 nums 2) = some (e2, p1.eraseIdx idx2) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx2, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk2, rfl⟩
    have r1 : PQSB.takeAtIdx (p1.eraseIdx idx2) (PQSB.tagH256Depth .w2Opt9 nums 1) = some (e1, p2) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx1, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk1, hp2_eq⟩
    have r5 : PQSB.takeAtIdx p2 (PQSB.tagH256Depth .w2Opt9 nums 5) = some (e5, p2.eraseIdx idx5) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx5, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk5, rfl⟩
    have r4 : PQSB.takeAtIdx (p2.eraseIdx idx5) (PQSB.tagH256Depth .w2Opt9 nums 4) =
        some (e4, (p2.eraseIdx idx5).eraseIdx idx4) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx4, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk4, rfl⟩
    have r3 : PQSB.takeAtIdx ((p2.eraseIdx idx5).eraseIdx idx4) (PQSB.tagH256Depth .w2Opt9 nums 3) =
        some (e3, ((p2.eraseIdx idx5).eraseIdx idx4).eraseIdx idx3) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx3, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk3, rfl⟩
    have rt0 : PQSB.takeAtIdx (((p2.eraseIdx idx5).eraseIdx idx4).eraseIdx idx3)
        (PQSB.tagH256Join0 .w2Opt9 nums) = some (t0, p3) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt0, by simp [PQSB.tagH256Join0, nums]; omega,
        List.getElem?_eq_getElem hkt0, hp3_eq⟩
    have r7 : PQSB.takeAtIdx p3 (PQSB.tagH256Depth .w2Opt9 nums 7) = some (e7, p3.eraseIdx idx7) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx7, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk7, rfl⟩
    have r6 : PQSB.takeAtIdx (p3.eraseIdx idx7) (PQSB.tagH256Depth .w2Opt9 nums 6) = some (e6, p4) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx6, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk6, hp4_eq⟩
    have r8 : PQSB.takeAtIdx p4 (PQSB.tagH256Depth .w2Opt9 nums 8) = some (e8, p5) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx8, by simp [PQSB.tagH256Depth, PQSB.tagH256Above, nums]; omega,
        List.getElem?_eq_getElem hk8, hp5_eq⟩
    have rt1 : PQSB.takeAtIdx p5 (PQSB.tagH256Join1 .w2Opt9 nums) = some (t1, p6) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt1, by
          unfold PQSB.tagH256Join1; change (((w6 : ℤ) - w7).natAbs : ℤ) - 2 = (idxt1 : ℤ); omega,
        List.getElem?_eq_getElem hkt1, hp6_eq⟩
    have rt2 : PQSB.takeAtIdx p6 (PQSB.tagH256Join2 .w2Opt9 nums) = some (t2, p7) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt2, by
          unfold PQSB.tagH256Join2; change (((w3 : ℤ) - w4).natAbs : ℤ) - 1 = (idxt2 : ℤ); omega,
        List.getElem?_eq_getElem hkt2, hp7_eq⟩
    have rt3 : PQSB.takeAtIdx p7 (PQSB.tagH256Join3 .w2Opt9 nums) = some (t3, p8) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt3, by
          unfold PQSB.tagH256Join3; change (((w1 : ℤ) - w2).natAbs : ℤ) = (idxt3 : ℤ); omega,
        List.getElem?_eq_getElem hkt3, hp8_eq⟩
    rw [r0, Option.bind_some, r2, Option.bind_some, r1, Option.bind_some, r5, Option.bind_some,
      r4, Option.bind_some, r3, Option.bind_some, rt0, Option.bind_some, r7, Option.bind_some,
      r6, Option.bind_some, r8, Option.bind_some, rt1, Option.bind_some, rt2, Option.bind_some,
      rt3, Option.map_some]
  have hpoolRun : PQSB.tagH256PoolRun .w2Opt9 (List.finRange 91) es tags = some (nums, p8) :=
    PQSB.tagH256PoolRun_of_depth (List.nodup_finRange 91) hdepth
  have hD' : Runs ops .witnessV0 sc (tagH256GatesFrom limits 0)
      (mkSt (p8.map coms ++ tagH256WitAfterPick w) 71
        ((starOwnerPrefix pub).size + (segwitPushComs coms).size +
          (tagH256PickPhase .w2Opt9).size) 0) st4 := by
    have heq_st :
        mkSt ([] ++ p8.map coms ++ (((witW2T5 w).eraseIdx 5).eraseIdx 5).eraseIdx 5)
          (0 + 1 + 5 + 13 + 22 + 13 + 1 + 4 + 4 + 4 + 4)
          (0 + (starOwnerPrefix pub).size + (segwitPushComs coms).size +
            tagH256W2Group1.size + tagH256W2Group2.size + tagH256W2Group3.size +
            tagH256W2Group4.size + (encodeSmallInt 85).size + 1 + (tagH256OpenCheck 125).size +
            (tagH256TagCheck 88).size + (tagH256TagCheck 86).size + (tagH256TagCheck 84).size) 0 =
        mkSt (p8.map coms ++ tagH256WitAfterPick w) 71
          ((starOwnerPrefix pub).size + (segwitPushComs coms).size +
            (tagH256PickPhase .w2Opt9).size) 0 := by
      have hpc_eq :
          0 + (starOwnerPrefix pub).size + (segwitPushComs coms).size +
            tagH256W2Group1.size + tagH256W2Group2.size + tagH256W2Group3.size +
            tagH256W2Group4.size + (encodeSmallInt 85).size + 1 + (tagH256OpenCheck 125).size +
            (tagH256TagCheck 88).size + (tagH256TagCheck 86).size + (tagH256TagCheck 84).size =
          (starOwnerPrefix pub).size + (segwitPushComs coms).size +
            (tagH256PickPhase .w2Opt9).size := by
        simpa [tagH256TagCheckDepth, Nat.add_assoc] using hpcC
      exact mkSt_eq (by rw [List.nil_append]; rfl) (by decide) hpc_eq rfl
    rw [← heq_st]; exact hD
  refine ⟨es, tags, nums, p8, st4, st5, top, hpoolRun, hp8_78, ?_, ?_, ?_, hD', hE, hstk, htop⟩
  · intro i; fin_cases i
    · change decodeNum (tagH256WitIdx w 0) = _; rw [← hx0_eq]; exact hw0d
    · change decodeNum (tagH256WitIdx w 1) = _; rw [← hx1_eq]; exact hw1d
    · change decodeNum (tagH256WitIdx w 2) = _; rw [← hx2_eq]; exact hw2d
    · change decodeNum (tagH256WitIdx w 3) = _; rw [← hx3_eq]; exact hw3d
    · change decodeNum (tagH256WitIdx w 4) = _; rw [← hx4_eq]; exact hw4d
    · change decodeNum (tagH256WitIdx w 5) = _; rw [← hx5_eq]; exact hw5d
    · change decodeNum (tagH256WitIdx w 6) = _; rw [← hx6_eq]; exact hw6d
    · change decodeNum (tagH256WitIdx w 7) = _; rw [← hx7_eq]; exact hw7d
    · change decodeNum (tagH256WitIdx w 8) = _; rw [← hx8_eq]; exact hw8d
  · intro i; fin_cases i
    · change ops.hash256 (tagH256WitSigma w 0) = _; rw [← hH0_eq]; exact hHash0
    · change ops.hash256 (tagH256WitSigma w 1) = _; rw [← hH1_eq]; exact hHash1
    · change ops.hash256 (tagH256WitSigma w 2) = _; rw [← hH2_eq]; exact hHash2
    · change ops.hash256 (tagH256WitSigma w 3) = _; rw [← hH3_eq]; exact hHash3
    · change ops.hash256 (tagH256WitSigma w 4) = _; rw [← hH4_eq]; exact hHash4
    · change ops.hash256 (tagH256WitSigma w 5) = _; rw [← hH5_eq]; exact hHash5
    · change ops.hash256 (tagH256WitSigma w 6) = _; rw [← hH6_eq]; exact hHash6
    · change ops.hash256 (tagH256WitSigma w 7) = _; rw [← hH7_eq]; exact hHash7
    · change ops.hash256 (tagH256WitSigma w 8) = _; rw [← hH8_eq]; exact hHash8
  · intro k; fin_cases k
    · change ops.sha256 (tagH256WitTag w 0) = _; rw [← ht0_eq]; exact hR0
    · change ops.sha256 (tagH256WitTag w 1) = _; rw [← ht1_eq]; exact hR1
    · change ops.sha256 (tagH256WitTag w 2) = _; rw [← ht2_eq]; exact hR2
    · change ops.sha256 (tagH256WitTag w 3) = _; rw [← ht3_eq]; exact hR3

end SoundW2

/-- **Unified pick-phase soundness for BOTH `W1a` and `W2-Opt9` (`TagH256PickSound`).** -/
theorem tagH256_pick_sound (sched : PQSB.TagH256Schedule) : TagH256PickSound sched := by
  cases sched with
  | w1a => exact tagH256_pick_sound_w1a
  | w2Opt9 => exact tagH256_pick_sound_w2

/-! ### Section 6: Forward completeness for BOTH `W1a` and `W2-Opt9` (`tagH256_pick_run`) -/

private theorem getElem?_app3_pool91 {coms : Fin 91 → ByteArray} {U T : List ByteArray}
    {pool : List (Fin 91)} {idx : ℕ} {e : Fin 91} (hget : pool[idx]? = some e) :
    (U ++ pool.map coms ++ T)[U.length + idx]? = some (coms e) := by
  have hk : idx < pool.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [getElem?_app3_mid (by omega) (by simp; omega), Nat.add_sub_cancel_left,
    List.getElem?_map, hget]
  rfl

private theorem eraseIdx_app3_pool91 {coms : Fin 91 → ByteArray} {U T : List ByteArray}
    {pool pool' : List (Fin 91)} {idx : ℕ} {e : Fin 91} (hget : pool[idx]? = some e)
    (hpeq : pool' = pool.eraseIdx idx) :
    (U ++ pool.map coms ++ T).eraseIdx (U.length + idx) = U ++ pool'.map coms ++ T := by
  subst hpeq
  have hk : idx < pool.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [eraseIdx_app3_mid (by omega) (by simp; omega), Nat.add_sub_cancel_left, List.eraseIdx_map]

theorem tagH256_pick_run_w1a : TagH256PickRun .w1a := by
  intro ops ver script coms w es ts nums rest n pc pb hwlen hrun hnums hH hT hn
  have hmax : MAX_OPS = 201 := rfl
  have hle : ∀ ℓ : Fin 9, nums ℓ < 128 := fun ℓ => (PQSB.tagH256_91_numbers_le hrun ℓ).2
  have hdepth := PQSB.tagH256PoolRunDepth_of_tagH256PoolRun hrun
  unfold PQSB.tagH256PoolRunDepth at hdepth
  obtain ⟨⟨e1, P1⟩, he1, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e0, P2⟩, he0, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e4, P3⟩, he4, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e3, P4⟩, he3, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e2, P5⟩, he2, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨t0, P6⟩, ht0, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e7, P7⟩, he7, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e6, P8⟩, he6, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e5, P9⟩, he5, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨t1, P10⟩, ht1, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e8, P11⟩, he8, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨t2, P12⟩, ht2, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨t3, P13⟩, ht3, hres⟩ := Option.map_eq_some_iff.mp hdepth
  obtain ⟨hesEq, hres2⟩ := Prod.mk.inj hres
  obtain ⟨htsEq, rfl⟩ := Prod.mk.inj hres2
  dsimp only at he0 he4 he3 he2 ht0 he7 he6 he5 ht1 he8 ht2 ht3 hesEq htsEq
  have hes' : ∀ i : Fin 9, ![e0, e1, e2, e3, e4, e5, e6, e7, e8] i = es i := fun i => congrFun hesEq i
  have hts' : ∀ k : Fin 4, ![t0, t1, t2, t3] k = ts k := fun k => congrFun htsEq k
  obtain ⟨ke1, hke1, hget_e1, hP1⟩ := takeAtIdx_eq_some_iff.mp he1
  obtain ⟨ke0, hke0, hget_e0, hP2⟩ := takeAtIdx_eq_some_iff.mp he0
  obtain ⟨ke4, hke4, hget_e4, hP3⟩ := takeAtIdx_eq_some_iff.mp he4
  obtain ⟨ke3, hke3, hget_e3, hP4⟩ := takeAtIdx_eq_some_iff.mp he3
  obtain ⟨ke2, hke2, hget_e2, hP5⟩ := takeAtIdx_eq_some_iff.mp he2
  obtain ⟨kt0, hkt0, hget_t0, hP6⟩ := takeAtIdx_eq_some_iff.mp ht0
  obtain ⟨ke7, hke7, hget_e7, hP7⟩ := takeAtIdx_eq_some_iff.mp he7
  obtain ⟨ke6, hke6, hget_e6, hP8⟩ := takeAtIdx_eq_some_iff.mp he6
  obtain ⟨ke5, hke5, hget_e5, hP9⟩ := takeAtIdx_eq_some_iff.mp he5
  obtain ⟨kt1, hkt1, hget_t1, hP10⟩ := takeAtIdx_eq_some_iff.mp ht1
  obtain ⟨ke8, hke8, hget_e8, hP11⟩ := takeAtIdx_eq_some_iff.mp he8
  obtain ⟨kt2, hkt2, hget_t2, hP12⟩ := takeAtIdx_eq_some_iff.mp ht2
  obtain ⟨kt3, hkt3, hget_t3, hP13⟩ := takeAtIdx_eq_some_iff.mp ht3
  let P0 := List.finRange 91
  have hp0 : P0.length = 91 := List.length_finRange
  have hp1 : P1.length = 90 := by have := length_eraseIdx_of_getElem? hget_e1; rw [List.length_finRange] at this; rw [hP1]; omega
  have hp2 : P2.length = 89 := by have := length_eraseIdx_of_getElem? hget_e0; rw [hP2]; omega
  have hp3 : P3.length = 88 := by have := length_eraseIdx_of_getElem? hget_e4; rw [hP3]; omega
  have hp4 : P4.length = 87 := by have := length_eraseIdx_of_getElem? hget_e3; rw [hP4]; omega
  have hp5 : P5.length = 86 := by have := length_eraseIdx_of_getElem? hget_e2; rw [hP5]; omega
  have hp6 : P6.length = 85 := by have := length_eraseIdx_of_getElem? hget_t0; rw [hP6]; omega
  have hp7 : P7.length = 84 := by have := length_eraseIdx_of_getElem? hget_e7; rw [hP7]; omega
  have hp8 : P8.length = 83 := by have := length_eraseIdx_of_getElem? hget_e6; rw [hP8]; omega
  have hp9 : P9.length = 82 := by have := length_eraseIdx_of_getElem? hget_e5; rw [hP9]; omega
  have hp10 : P10.length = 81 := by have := length_eraseIdx_of_getElem? hget_t1; rw [hP10]; omega
  have hp11 : P11.length = 80 := by have := length_eraseIdx_of_getElem? hget_e8; rw [hP11]; omega
  have hp12 : P12.length = 79 := by have := length_eraseIdx_of_getElem? hget_t2; rw [hP12]; omega
  have hp13 : P13.length = 78 := by have := length_eraseIdx_of_getElem? hget_t3; rw [hP13]; omega
  have hnums' : ∀ i : Fin 9, decodeNum (tagH256WitIdx w i) = some (nums i : ℤ) :=
    fun i => by simpa using hnums i
  let T0 := witH256T0 w; let T1 := witW1aT1 w; let T2a := witW1aT2a w; let T2 := witW1aT2 w
  let T3a := witW1aT3a w; let T3 := witW1aT3 w; let T4 := witW1aT4 w; let T5 := witW1aT5 w
  let ta := encodeNum ((((nums 0 : ℤ) - nums 1).natAbs : ℕ) : ℤ)
  let tb := encodeNum ((((nums 2 : ℤ) - nums 3).natAbs : ℕ) : ℤ)
  let j4 := encodeNum ((nums 5 : ℤ) - nums 6 + nums 7)
  have hta_lt : ((nums 0 : ℤ) - nums 1).natAbs < 2 ^ 31 := by have := hle 0; have := hle 1; omega
  have htb_lt : ((nums 2 : ℤ) - nums 3).natAbs < 2 ^ 31 := by have := hle 2; have := hle 3; omega
  have h67_lt : ((nums 6 : ℤ) - nums 7).natAbs < 2 ^ 31 := by have := hle 6; have := hle 7; omega
  have hj4_lt : ((nums 5 : ℤ) - nums 6 + nums 7).natAbs < 2 ^ 31 := by
    have := hle 5; have := hle 6; have := hle 7; omega
  rw [drop1_eq_witH256T0 hwlen]
  apply Runs.of_exists_pc
  -- Group 1: P2ad(0, 1)
  have hb1 : ∃ pc1, Runs ops ver script tagH256W1aGroup1 (mkSt (P0.map coms ++ T0) n pc pb)
      (mkSt ([ta] ++ P2.map coms ++ T1) (n + 13) pc1 pb) := by
    have hr1 : (P0.map coms ++ T0)[91]? = some (tagH256WitIdx w 0) := by
      rw [List.getElem?_append_right (by simp [hp0])]; simp [hp0]; rfl
    have he1' : (P0.map coms ++ T0).eraseIdx 91 = P0.map coms ++ T0.eraseIdx 0 := by
      rw [List.eraseIdx_append_of_length_le (by simp [hp0])]; simp [hp0]
    have hr2 : (tagH256WitIdx w 0 :: (P0.map coms ++ T0.eraseIdx 0))[92]? = some (tagH256WitIdx w 1) := by
      simp only [List.getElem?_cons_succ]; rw [List.getElem?_append_right (by simp [hp0])]; simp [hp0]; rfl
    have he2' : (tagH256WitIdx w 0 :: (P0.map coms ++ T0.eraseIdx 0)).eraseIdx 92 =
        tagH256WitIdx w 0 :: (P0.map coms ++ T1) := by
      simp only [List.eraseIdx_cons_succ]; rw [List.eraseIdx_append_of_length_le (by simp [hp0])]; simp [hp0]; rfl
    have hX1 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 0, tagH256WitIdx w 1, tagH256WitIdx w 0]) (T := T1) hget_e1
    have heX1 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 0, tagH256WitIdx w 1, tagH256WitIdx w 0]) (T := T1) hget_e1 hP1
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX1 heX1
    have hH1 : (([tagH256WitIdx w 0, tagH256WitIdx w 1, tagH256WitIdx w 0] ++ P0.map coms ++ T1).eraseIdx (3 + ke1))[130]? =
        some (tagH256WitSigma w 1) := by
      rw [heX1, getElem?_app3_right (by simp [hp1])]; simp [hp1]; rfl
    have hX0 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 1, tagH256WitIdx w 0]) (T := T1) hget_e0
    have heX0 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 1, tagH256WitIdx w 0]) (T := T1) hget_e0 hP2
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX0 heX0
    have hH0 : (([tagH256WitIdx w 1, tagH256WitIdx w 0] ++ P1.map coms ++ T1).eraseIdx (2 + ke0))[127]? =
        some (tagH256WitSigma w 0) := by
      rw [heX0, getElem?_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have hw1_eq : nums 1 = 3 + ke1 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke1; omega
    have hw0_eq : nums 0 = 2 + ke0 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke0; omega
    refine ⟨_, split_w1a_g1.mpr
      ⟨_, _, _, _, _,
       fixedRollH256_run (by omega) hr1 (by omega) (by simp [hp0, T0, witH256T0, MAX_STACK]),
       by rw [he1']; exact fixedRollH256_run (by omega) hr2 (by omega) (by simp [hp0, T0, witH256T0, MAX_STACK]),
       by
         rw [he2', runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))]
         th256_goal []
         exact ⟨by omega, by simp [hp0, T1, witW1aT1, witH256T0, MAX_STACK], rfl⟩,
       openCheckH256_run (by omega) (by omega) (by rw [hnums' 1, hw1_eq]) hX1 hH1
         (by rw [hH 1, ← hes' 1]; rfl) (by omega) (by simp [T1, witW1aT1, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 0, tagH256WitIdx w 1, tagH256WitIdx w 0] ++ P0.map coms ++ T1).eraseIdx (3 + ke1))) _ _ _) _
         rw [heX1]
         exact openCheckH256_run (by omega) (by omega) (by rw [hnums' 0, hw0_eq]) hX0 hH0
           (by rw [hH 0, ← hes' 0]; rfl) (by omega) (by simp [hp1, T1, witW1aT1, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 1, tagH256WitIdx w 0] ++ P1.map coms ++ T1).eraseIdx (2 + ke0))) _ _ _) _
         rw [heX0]
         exact subAbsH256_run (hnums' 1) (hnums' 0) hta_lt (by omega)
           (by simp [hp2, T1, witW1aT1, witH256T0, MAX_STACK])⟩⟩
  obtain ⟨pc1, hrun1⟩ := hb1
  -- Group 2: F21a(2, 3, 4)
  have hb2 : ∃ pc2, Runs ops ver script tagH256W1aGroup2 (mkSt ([ta] ++ P2.map coms ++ T1) (n + 13) pc1 pb)
      (mkSt ([tb, ta] ++ P6.map coms ++ T2) (n + 35) pc2 pb) := by
    have hr2 : ([ta] ++ P2.map coms ++ T1)[90]? = some (tagH256WitIdx w 2) := by
      rw [getElem?_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have he2' : ([ta] ++ P2.map coms ++ T1).eraseIdx 90 = [ta] ++ P2.map coms ++ T1.eraseIdx 0 := by
      rw [eraseIdx_app3_right (by simp [hp2])]; simp [hp2]
    have hr3 : (tagH256WitIdx w 2 :: ([ta] ++ P2.map coms ++ T1.eraseIdx 0))[91]? = some (tagH256WitIdx w 3) := by
      change ([tagH256WitIdx w 2, ta] ++ P2.map coms ++ T1.eraseIdx 0)[91]? = _
      rw [getElem?_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have he3' : (tagH256WitIdx w 2 :: ([ta] ++ P2.map coms ++ T1.eraseIdx 0)).eraseIdx 91 =
        [tagH256WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0 := by
      change ([tagH256WitIdx w 2, ta] ++ P2.map coms ++ T1.eraseIdx 0).eraseIdx 91 = _
      rw [eraseIdx_app3_right (by simp [hp2])]; simp [hp2]
    have hr4 : (tagH256WitIdx w 3 :: ([tagH256WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0))[92]? =
        some (tagH256WitIdx w 4) := by
      change ([tagH256WitIdx w 3, tagH256WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0)[92]? = _
      rw [getElem?_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have he4' : (tagH256WitIdx w 3 :: ([tagH256WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0)).eraseIdx 92 =
        [tagH256WitIdx w 3, tagH256WitIdx w 2, ta] ++ P2.map coms ++ T2a := by
      change ([tagH256WitIdx w 3, tagH256WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0).eraseIdx 92 = _
      rw [eraseIdx_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have hX4 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 3, tagH256WitIdx w 2, tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 2, ta]) (T := T2a) hget_e4
    have heX4 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 3, tagH256WitIdx w 2, tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 2, ta]) (T := T2a) hget_e4 hP3
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX4 heX4
    have hH4 : (([tagH256WitIdx w 3, tagH256WitIdx w 2, tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 2, ta] ++ P2.map coms ++ T2a).eraseIdx (6 + ke4))[131]? =
        some (tagH256WitSigma w 4) := by
      rw [heX4, getElem?_app3_right (by simp [hp3])]; simp [hp3]; rfl
    have hX3 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 2, tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 2, ta]) (T := T2a) hget_e3
    have heX3 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 2, tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 2, ta]) (T := T2a) hget_e3 hP4
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX3 heX3
    have hH3 : (([tagH256WitIdx w 2, tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 2, ta] ++ P3.map coms ++ T2a).eraseIdx (5 + ke3))[128]? =
        some (tagH256WitSigma w 3) := by
      rw [heX3, getElem?_app3_right (by simp [hp4])]; simp [hp4]; rfl
    have hX2 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 2, ta]) (T := T2a) hget_e2
    have heX2 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 2, ta]) (T := T2a) hget_e2 hP5
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX2 heX2
    have hH2 : (([tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 2, ta] ++ P4.map coms ++ T2a).eraseIdx (4 + ke2))[125]? =
        some (tagH256WitSigma w 2) := by
      rw [heX2, getElem?_app3_right (by simp [hp5])]; simp [hp5]; rfl
    have hXt0 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 3, tagH256WitIdx w 2, ta]) (T := T2a) hget_t0
    have heXt0 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 3, tagH256WitIdx w 2, ta]) (T := T2a) hget_t0 hP6
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hXt0 heXt0
    have htag0 : (([tagH256WitIdx w 3, tagH256WitIdx w 2, ta] ++ P5.map coms ++ T2a).eraseIdx (3 + kt0))[97]? =
        some (tagH256WitTag w 0) := by
      rw [heXt0, getElem?_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have heTag0 : (([tagH256WitIdx w 3, tagH256WitIdx w 2, ta] ++ P5.map coms ++ T2a).eraseIdx (3 + kt0)).eraseIdx 97 =
        [tagH256WitIdx w 3, tagH256WitIdx w 2, ta] ++ P6.map coms ++ T2 := by
      rw [heXt0, eraseIdx_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have hw4_eq : nums 4 = 6 + ke4 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke4; omega
    have hw3_eq : nums 3 = 5 + ke3 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke3; omega
    have hw2_eq : nums 2 = 4 + ke2 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke2; omega
    have hwt0_eq : nums 4 = 3 + kt0 := by simp [PQSB.tagH256Join0] at hkt0; omega
    refine ⟨_, split_w1a_g2.mpr
      ⟨_, _, _, _, _, _, _, _,
       fixedRollH256_run (by omega) hr2 (by omega) (by simp [hp2, T1, witW1aT1, witH256T0, MAX_STACK]),
       by rw [he2']; exact fixedRollH256_run (by omega) hr3 (by omega) (by simp [hp2, T1, witW1aT1, witH256T0, MAX_STACK]),
       by rw [he3']; exact fixedRollH256_run (by omega) hr4 (by omega) (by simp [hp2, T1, witW1aT1, witH256T0, MAX_STACK]),
       by
         rw [he4', runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))]
         th256_goal []
         exact ⟨by omega, by simp [hp2, T2a, witW1aT2a, witH256T0, MAX_STACK], rfl⟩,
       openCheckH256_run (by omega) (by omega) (by rw [hnums' 4, hw4_eq]) hX4 hH4
         (by rw [hH 4, ← hes' 4]; rfl) (by omega) (by simp [hp2, T2a, witW1aT2a, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 3, tagH256WitIdx w 2, tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 2, ta] ++ P2.map coms ++ T2a).eraseIdx (6 + ke4))) _ _ _) _
         rw [heX4]
         exact openCheckH256_run (by omega) (by omega) (by rw [hnums' 3, hw3_eq]) hX3 hH3
           (by rw [hH 3, ← hes' 3]; rfl) (by omega) (by simp [hp3, T2a, witW1aT2a, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 2, tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 2, ta] ++ P3.map coms ++ T2a).eraseIdx (5 + ke3))) _ _ _) _
         rw [heX3]
         exact openCheckH256_run (by omega) (by omega) (by rw [hnums' 2, hw2_eq]) hX2 hH2
           (by rw [hH 2, ← hes' 2]; rfl) (by omega) (by simp [hp4, T2a, witW1aT2a, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 2, ta] ++ P4.map coms ++ T2a).eraseIdx (4 + ke2))) _ _ _) _
         rw [heX2]
         exact tagCheckH256_run (by omega) (by omega) (by rw [hnums' 4, hwt0_eq]) hXt0 htag0
           (by rw [hT 0, ← hts' 0]; rfl) (by omega) (by simp [hp5, T2a, witW1aT2a, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt (((([tagH256WitIdx w 3, tagH256WitIdx w 2, ta] ++ P5.map coms ++ T2a).eraseIdx (3 + kt0)).eraseIdx 97)) _ _ _) _
         rw [heTag0]
         exact subAbsH256_run (hnums' 3) (hnums' 2) htb_lt (by omega)
           (by simp [hp6, T2, witW1aT2, witW1aT2a, witH256T0, MAX_STACK])⟩⟩
  obtain ⟨pc2, hrun2⟩ := hb2
  -- Group 3: J4i(5, 6, 7)
  have hb3 : ∃ pc3, Runs ops ver script tagH256W1aGroup3 (mkSt ([tb, ta] ++ P6.map coms ++ T2) (n + 35) pc2 pb)
      (mkSt ([tb, ta] ++ P10.map coms ++ T3) (n + 57) pc3 pb) := by
    have hr5 : ([tb, ta] ++ P6.map coms ++ T2)[87]? = some (tagH256WitIdx w 5) := by
      rw [getElem?_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have he5' : ([tb, ta] ++ P6.map coms ++ T2).eraseIdx 87 = [tb, ta] ++ P6.map coms ++ T2.eraseIdx 0 := by
      rw [eraseIdx_app3_right (by simp [hp6])]; simp [hp6]
    have hr6 : (tagH256WitIdx w 5 :: ([tb, ta] ++ P6.map coms ++ T2.eraseIdx 0))[88]? = some (tagH256WitIdx w 6) := by
      change ([tagH256WitIdx w 5, tb, ta] ++ P6.map coms ++ T2.eraseIdx 0)[88]? = _
      rw [getElem?_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have he6' : (tagH256WitIdx w 5 :: ([tb, ta] ++ P6.map coms ++ T2.eraseIdx 0)).eraseIdx 88 =
        [tagH256WitIdx w 5, tb, ta] ++ P6.map coms ++ (T2.eraseIdx 0).eraseIdx 0 := by
      change ([tagH256WitIdx w 5, tb, ta] ++ P6.map coms ++ T2.eraseIdx 0).eraseIdx 88 = _
      rw [eraseIdx_app3_right (by simp [hp6])]; simp [hp6]
    have hr7 : (tagH256WitIdx w 6 :: ([tagH256WitIdx w 5, tb, ta] ++ P6.map coms ++ (T2.eraseIdx 0).eraseIdx 0))[89]? =
        some (tagH256WitIdx w 7) := by
      change ([tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta] ++ P6.map coms ++ (T2.eraseIdx 0).eraseIdx 0)[89]? = _
      rw [getElem?_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have he7' : (tagH256WitIdx w 6 :: ([tagH256WitIdx w 5, tb, ta] ++ P6.map coms ++ (T2.eraseIdx 0).eraseIdx 0)).eraseIdx 89 =
        [tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta] ++ P6.map coms ++ T3a := by
      change ([tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta] ++ P6.map coms ++ (T2.eraseIdx 0).eraseIdx 0).eraseIdx 89 = _
      rw [eraseIdx_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have hX7 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 6, tagH256WitIdx w 5, tagH256WitIdx w 7, tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta]) (T := T3a) hget_e7
    have heX7 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 6, tagH256WitIdx w 5, tagH256WitIdx w 7, tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta]) (T := T3a) hget_e7 hP7
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX7 heX7
    have hH7 : (([tagH256WitIdx w 6, tagH256WitIdx w 5, tagH256WitIdx w 7, tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta] ++ P6.map coms ++ T3a).eraseIdx (7 + ke7))[130]? =
        some (tagH256WitSigma w 7) := by
      rw [heX7, getElem?_app3_right (by simp [hp7])]; simp [hp7]; rfl
    have hX6 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 5, tagH256WitIdx w 7, tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta]) (T := T3a) hget_e6
    have heX6 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 5, tagH256WitIdx w 7, tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta]) (T := T3a) hget_e6 hP8
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX6 heX6
    have hH6 : (([tagH256WitIdx w 5, tagH256WitIdx w 7, tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta] ++ P7.map coms ++ T3a).eraseIdx (6 + ke6))[126]? =
        some (tagH256WitSigma w 6) := by
      rw [heX6, getElem?_app3_right (by simp [hp8])]; simp [hp8]; rfl
    have hX5 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 7, tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta]) (T := T3a) hget_e5
    have heX5 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 7, tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta]) (T := T3a) hget_e5 hP9
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX5 heX5
    have hH5 : (([tagH256WitIdx w 7, tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta] ++ P8.map coms ++ T3a).eraseIdx (5 + ke5))[121]? =
        some (tagH256WitSigma w 5) := by
      rw [heX5, getElem?_app3_right (by simp [hp9])]; simp [hp9]; rfl
    have hXt1 := getElem?_app3_pool91 (coms := coms) (U := [tb, ta]) (T := T3a) hget_t1
    have heXt1 := eraseIdx_app3_pool91 (coms := coms) (U := [tb, ta]) (T := T3a) hget_t1 hP10
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hXt1 heXt1
    have htag1 : (([tb, ta] ++ P9.map coms ++ T3a).eraseIdx (2 + kt1))[89]? =
        some (tagH256WitTag w 1) := by
      rw [heXt1, getElem?_app3_right (by simp [hp10])]; simp [hp10]; rfl
    have heTag1 : (([tb, ta] ++ P9.map coms ++ T3a).eraseIdx (2 + kt1)).eraseIdx 89 =
        [tb, ta] ++ P10.map coms ++ T3 := by
      rw [heXt1, eraseIdx_app3_right (by simp [hp10])]; simp [hp10]; rfl
    have hw7_eq : nums 7 = 7 + ke7 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke7; omega
    have hw6_eq : nums 6 = 6 + ke6 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke6; omega
    have hw5_eq : nums 5 = 5 + ke5 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke5; omega
    have hdec_j4 : decodeNum j4 = some ((2 + kt1 : ℕ) : ℤ) := by
      have h1 := decodeNum_encodeNum_int hj4_lt
      simp only [PQSB.tagH256Join1] at hkt1
      have : (nums 5 : ℤ) - nums 6 + nums 7 = ((2 + kt1 : ℕ) : ℤ) := by omega
      simpa [j4, this] using h1
    refine ⟨_, split_w1a_g3.mpr
      ⟨_, _, _, _, _, _, _, _,
       fixedRollH256_run (by omega) hr5 (by omega) (by simp [hp6, T2, witW1aT2, witW1aT2a, witH256T0, MAX_STACK]),
       by rw [he5']; exact fixedRollH256_run (by omega) hr6 (by omega) (by simp [hp6, T2, witW1aT2, witW1aT2a, witH256T0, MAX_STACK]),
       by rw [he6']; exact fixedRollH256_run (by omega) hr7 (by omega) (by simp [hp6, T2, witW1aT2, witW1aT2a, witH256T0, MAX_STACK]),
       by
         rw [he7', runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))]
         th256_goal []
         exact ⟨by omega, by simp [hp6, T3a, witW1aT3a, witW1aT2, witW1aT2a, witH256T0, MAX_STACK], rfl⟩,
       openCheckH256_run (by omega) (by omega) (by rw [hnums' 7, hw7_eq]) hX7 hH7
         (by rw [hH 7, ← hes' 7]; rfl) (by omega) (by simp [hp6, T3a, witW1aT3a, witW1aT2, witW1aT2a, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 6, tagH256WitIdx w 5, tagH256WitIdx w 7, tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta] ++ P6.map coms ++ T3a).eraseIdx (7 + ke7))) _ _ _) _
         rw [heX7]
         exact openCheckH256_run (by omega) (by omega) (by rw [hnums' 6, hw6_eq]) hX6 hH6
           (by rw [hH 6, ← hes' 6]; rfl) (by omega) (by simp [hp7, T3a, witW1aT3a, witW1aT2, witW1aT2a, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 5, tagH256WitIdx w 7, tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta] ++ P7.map coms ++ T3a).eraseIdx (6 + ke6))) _ _ _) _
         rw [heX6]
         exact openCheckH256_run (by omega) (by omega) (by rw [hnums' 5, hw5_eq]) hX5 hH5
           (by rw [hH 5, ← hes' 5]; rfl) (by omega) (by simp [hp8, T3a, witW1aT3a, witW1aT2, witW1aT2a, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 7, tagH256WitIdx w 6, tagH256WitIdx w 5, tb, ta] ++ P8.map coms ++ T3a).eraseIdx (5 + ke5))) _ _ _) _
         rw [heX5]
         exact subSubH256_run (hnums' 7) (hnums' 6) (hnums' 5) h67_lt (by omega)
           (by simp [hp9, T3a, witW1aT3a, witW1aT2, witW1aT2a, witH256T0, MAX_STACK]),
       by
         rw [← heTag1]
         exact tagCheckH256_run (by omega) (by omega) hdec_j4 hXt1 htag1 (by rw [hT 1, ← hts' 1]; rfl)
           (by omega) (by simp [hp9, T3a, witW1aT3a, witW1aT2, witW1aT2a, witH256T0, MAX_STACK])⟩⟩
  obtain ⟨pc3, hrun3⟩ := hb3
  -- Group 4: F1(8)
  have hb4 : ∃ pc4, Runs ops ver script tagH256W1aGroup4 (mkSt ([tb, ta] ++ P10.map coms ++ T3) (n + 57) pc3 pb)
      (mkSt ([tb, ta] ++ P11.map coms ++ T4) (n + 62) pc4 pb) := by
    have hr8 : ([tb, ta] ++ P10.map coms ++ T3)[83]? = some (tagH256WitIdx w 8) := by
      rw [getElem?_app3_right (by simp [hp10])]; simp [hp10]; rfl
    have he8' : ([tb, ta] ++ P10.map coms ++ T3).eraseIdx 83 = [tb, ta] ++ P10.map coms ++ T4 := by
      rw [eraseIdx_app3_right (by simp [hp10])]; simp [hp10]; rfl
    have hX8 := getElem?_app3_pool91 (coms := coms) (U := [tb, ta]) (T := T4) hget_e8
    have heX8 := eraseIdx_app3_pool91 (coms := coms) (U := [tb, ta]) (T := T4) hget_e8 hP11
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX8 heX8
    have hH8 : (([tb, ta] ++ P10.map coms ++ T4).eraseIdx (2 + ke8))[121]? =
        some (tagH256WitSigma w 8) := by
      rw [heX8, getElem?_app3_right (by simp [hp11])]; simp [hp11]; rfl
    have hw8_eq : nums 8 = 2 + ke8 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke8; omega
    refine ⟨_, split_w1a_g4.mpr
      ⟨_,
       fixedRollH256_run (by omega) hr8 (by omega) (by simp [hp10, T3, witW1aT3, witW1aT3a, witW1aT2, witW1aT2a, witH256T0, MAX_STACK]),
       by
         rw [he8', ← heX8]
         exact openCheckH256_run (by omega) (by omega) (by rw [hnums' 8, hw8_eq]) hX8 hH8
           (by rw [hH 8, ← hes' 8]; rfl) (by omega)
           (by simp [hp10, T4, witW1aT4, witW1aT3, witW1aT3a, witW1aT2, witW1aT2a, witH256T0, MAX_STACK])⟩⟩
  obtain ⟨pc4, hrun4⟩ := hb4
  -- Deferred tag(2) (86) and tag(3) (84)
  have hXt2 := getElem?_app3_pool91 (coms := coms) (U := [ta]) (T := T4) hget_t2
  have heXt2 := eraseIdx_app3_pool91 (coms := coms) (U := [ta]) (T := T4) hget_t2 hP12
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hXt2 heXt2
  have htag2 : (([ta] ++ P11.map coms ++ T4).eraseIdx (1 + kt2))[85]? = some (tagH256WitTag w 2) := by
    rw [heXt2, getElem?_app3_right (by simp [hp12])]; simp [hp12]; rfl
  have heTag2 : (([ta] ++ P11.map coms ++ T4).eraseIdx (1 + kt2)).eraseIdx 85 =
      [ta] ++ P12.map coms ++ T5 := by
    rw [heXt2, eraseIdx_app3_right (by simp [hp12])]; simp [hp12]; rfl
  have hdec_tb : decodeNum tb = some ((1 + kt2 : ℕ) : ℤ) := by
    have h1 := decodeNum_encodeNum_nat htb_lt
    simp only [PQSB.tagH256Join2] at hkt2
    have : ((nums 2 : ℤ) - nums 3).natAbs = 1 + kt2 := by omega
    simpa [tb, this] using h1
  have hrunT2 : Runs ops ver script (tagH256TagCheck 86)
      (mkSt ([tb, ta] ++ P11.map coms ++ T4) (n + 62) pc4 pb)
      (mkSt ([ta] ++ P12.map coms ++ T5) (n + 66) (pc4 + (tagH256TagCheck 86).size) pb) := by
    rw [← heTag2]
    exact tagCheckH256_run (by omega) (by omega) hdec_tb hXt2 htag2 (by rw [hT 2, ← hts' 2]; rfl) (by omega)
      (by simp [hp11, T4, witW1aT4, witW1aT3, witW1aT3a, witW1aT2, witW1aT2a, witH256T0, MAX_STACK])
  have hXt3 := getElem?_app3_pool91 (coms := coms) (U := []) (T := T5) hget_t3
  have heXt3 := eraseIdx_app3_pool91 (coms := coms) (U := []) (T := T5) hget_t3 hP13
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at hXt3 heXt3
  have htag3 : ((P12.map coms ++ T5).eraseIdx kt3)[83]? = some (tagH256WitTag w 3) := by
    rw [heXt3, List.getElem?_append_right (by simp [hp13])]; simp [hp13]; rfl
  have heTag3 : ((P12.map coms ++ T5).eraseIdx kt3).eraseIdx 83 =
      P13.map coms ++ tagH256WitAfterPick w := by
    rw [heXt3, List.eraseIdx_append_of_length_le (by simp [hp13])]; simp [hp13]; rfl
  have hdec_ta : decodeNum ta = some (kt3 : ℤ) := by
    have h1 := decodeNum_encodeNum_nat hta_lt
    simp only [PQSB.tagH256Join3] at hkt3
    have : ((nums 0 : ℤ) - nums 1).natAbs = kt3 := by omega
    simpa [ta, this] using h1
  have hrunT3 : Runs ops ver script (tagH256TagCheck 84)
      (mkSt ([ta] ++ P12.map coms ++ T5) (n + 66) (pc4 + (tagH256TagCheck 86).size) pb)
      (mkSt (P13.map coms ++ tagH256WitAfterPick w) (n + 70)
        (pc4 + (tagH256TagCheck 86).size + (tagH256TagCheck 84).size) pb) := by
    rw [← heTag3]
    exact tagCheckH256_run (by omega) (by omega) hdec_ta hXt3 htag3 (by rw [hT 3, ← hts' 3]; rfl) (by omega)
      (by simp [hp12, T5, witW1aT5, witW1aT4, witW1aT3, witW1aT3a, witW1aT2, witW1aT2a, witH256T0, MAX_STACK])
  exact ⟨_, split_w1a_pick.mpr ⟨_, _, _, _, _, hrun1, hrun2, hrun3, hrun4, hrunT2, hrunT3⟩⟩

theorem tagH256_pick_run_w2 : TagH256PickRun .w2Opt9 := by
  intro ops ver script coms w es ts nums rest n pc pb hwlen hrun hnums hH hT hn
  have hmax : MAX_OPS = 201 := rfl
  have hle : ∀ ℓ : Fin 9, nums ℓ < 128 := fun ℓ => (PQSB.tagH256_91_numbers_le hrun ℓ).2
  have hdepth := PQSB.tagH256PoolRunDepth_of_tagH256PoolRun hrun
  unfold PQSB.tagH256PoolRunDepth at hdepth
  obtain ⟨⟨e0, P1⟩, he0, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e2, P2⟩, he2, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e1, P3⟩, he1, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e5, P4⟩, he5, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e4, P5⟩, he4, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e3, P6⟩, he3, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨t0, P7⟩, ht0, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e7, P8⟩, he7, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e6, P9⟩, he6, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨e8, P10⟩, he8, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨t1, P11⟩, ht1, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨t2, P12⟩, ht2, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨t3, P13⟩, ht3, hres⟩ := Option.map_eq_some_iff.mp hdepth
  obtain ⟨hesEq, hres2⟩ := Prod.mk.inj hres
  obtain ⟨htsEq, rfl⟩ := Prod.mk.inj hres2
  dsimp only at he2 he1 he5 he4 he3 ht0 he7 he6 he8 ht1 ht2 ht3 hesEq htsEq
  have hes' : ∀ i : Fin 9, ![e0, e1, e2, e3, e4, e5, e6, e7, e8] i = es i := fun i => congrFun hesEq i
  have hts' : ∀ k : Fin 4, ![t0, t1, t2, t3] k = ts k := fun k => congrFun htsEq k
  obtain ⟨ke0, hke0, hget_e0, hP1⟩ := takeAtIdx_eq_some_iff.mp he0
  obtain ⟨ke2, hke2, hget_e2, hP2⟩ := takeAtIdx_eq_some_iff.mp he2
  obtain ⟨ke1, hke1, hget_e1, hP3⟩ := takeAtIdx_eq_some_iff.mp he1
  obtain ⟨ke5, hke5, hget_e5, hP4⟩ := takeAtIdx_eq_some_iff.mp he5
  obtain ⟨ke4, hke4, hget_e4, hP5⟩ := takeAtIdx_eq_some_iff.mp he4
  obtain ⟨ke3, hke3, hget_e3, hP6⟩ := takeAtIdx_eq_some_iff.mp he3
  obtain ⟨kt0, hkt0, hget_t0, hP7⟩ := takeAtIdx_eq_some_iff.mp ht0
  obtain ⟨ke7, hke7, hget_e7, hP8⟩ := takeAtIdx_eq_some_iff.mp he7
  obtain ⟨ke6, hke6, hget_e6, hP9⟩ := takeAtIdx_eq_some_iff.mp he6
  obtain ⟨ke8, hke8, hget_e8, hP10⟩ := takeAtIdx_eq_some_iff.mp he8
  obtain ⟨kt1, hkt1, hget_t1, hP11⟩ := takeAtIdx_eq_some_iff.mp ht1
  obtain ⟨kt2, hkt2, hget_t2, hP12⟩ := takeAtIdx_eq_some_iff.mp ht2
  obtain ⟨kt3, hkt3, hget_t3, hP13⟩ := takeAtIdx_eq_some_iff.mp ht3
  let P0 := List.finRange 91
  have hp0 : P0.length = 91 := List.length_finRange
  have hp1 : P1.length = 90 := by have := length_eraseIdx_of_getElem? hget_e0; rw [List.length_finRange] at this; rw [hP1]; omega
  have hp2 : P2.length = 89 := by have := length_eraseIdx_of_getElem? hget_e2; rw [hP2]; omega
  have hp3 : P3.length = 88 := by have := length_eraseIdx_of_getElem? hget_e1; rw [hP3]; omega
  have hp4 : P4.length = 87 := by have := length_eraseIdx_of_getElem? hget_e5; rw [hP4]; omega
  have hp5 : P5.length = 86 := by have := length_eraseIdx_of_getElem? hget_e4; rw [hP5]; omega
  have hp6 : P6.length = 85 := by have := length_eraseIdx_of_getElem? hget_e3; rw [hP6]; omega
  have hp7 : P7.length = 84 := by have := length_eraseIdx_of_getElem? hget_t0; rw [hP7]; omega
  have hp8 : P8.length = 83 := by have := length_eraseIdx_of_getElem? hget_e7; rw [hP8]; omega
  have hp9 : P9.length = 82 := by have := length_eraseIdx_of_getElem? hget_e6; rw [hP9]; omega
  have hp10 : P10.length = 81 := by have := length_eraseIdx_of_getElem? hget_e8; rw [hP10]; omega
  have hp11 : P11.length = 80 := by have := length_eraseIdx_of_getElem? hget_t1; rw [hP11]; omega
  have hp12 : P12.length = 79 := by have := length_eraseIdx_of_getElem? hget_t2; rw [hP12]; omega
  have hp13 : P13.length = 78 := by have := length_eraseIdx_of_getElem? hget_t3; rw [hP13]; omega
  have hnums' : ∀ i : Fin 9, decodeNum (tagH256WitIdx w i) = some (nums i : ℤ) :=
    fun i => by simpa using hnums i
  let T0 := witH256T0 w; let T1 := witW2T1 w; let T2 := witW2T2 w
  let T3a := witW2T3a w; let T3 := witW2T3 w; let T4 := witW2T4 w
  let T5 := witW2T5 w; let T6 := witW2T6 w; let T7 := witW2T7 w
  let ta := encodeNum ((((nums 1 : ℤ) - nums 2).natAbs : ℕ) : ℤ)
  let tb := encodeNum ((((nums 3 : ℤ) - nums 4).natAbs : ℕ) : ℤ)
  let tc := encodeNum ((((nums 6 : ℤ) - nums 7).natAbs : ℕ) : ℤ)
  have hta_lt : ((nums 1 : ℤ) - nums 2).natAbs < 2 ^ 31 := by have := hle 1; have := hle 2; omega
  have htb_lt : ((nums 3 : ℤ) - nums 4).natAbs < 2 ^ 31 := by have := hle 3; have := hle 4; omega
  have htc_lt : ((nums 6 : ℤ) - nums 7).natAbs < 2 ^ 31 := by have := hle 6; have := hle 7; omega
  rw [drop1_eq_witH256T0 hwlen]
  apply Runs.of_exists_pc
  -- Group 1: F1(0)
  have hb1 : ∃ pc1, Runs ops ver script tagH256W2Group1 (mkSt (P0.map coms ++ T0) n pc pb)
      (mkSt (P1.map coms ++ T1) (n + 5) pc1 pb) := by
    have hr0 : (P0.map coms ++ T0)[91]? = some (tagH256WitIdx w 0) := by
      rw [List.getElem?_append_right (by simp [hp0])]; simp [hp0]; rfl
    have he0' : (P0.map coms ++ T0).eraseIdx 91 = P0.map coms ++ T1 := by
      rw [List.eraseIdx_append_of_length_le (by simp [hp0])]; simp [hp0]; rfl
    have hX0 := getElem?_app3_pool91 (coms := coms) (U := []) (T := T1) hget_e0
    have heX0 := eraseIdx_app3_pool91 (coms := coms) (U := []) (T := T1) hget_e0 hP1
    simp only [List.length_nil, Nat.zero_add, List.nil_append] at hX0 heX0
    have hH0 : ((P0.map coms ++ T1).eraseIdx ke0)[127]? = some (tagH256WitSigma w 0) := by
      rw [heX0, List.getElem?_append_right (by simp [hp1])]; simp [hp1]; rfl
    have hw0_eq : nums 0 = ke0 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke0; omega
    refine ⟨_, split_w2_g1.mpr
      ⟨_,
       fixedRollH256_run (by omega) hr0 (by omega) (by simp [hp0, T0, witH256T0, MAX_STACK]),
       by
         rw [he0', ← heX0]
         exact openCheckH256_run (by omega) (by omega) (by rw [hnums' 0, hw0_eq]) hX0 hH0
           (by rw [hH 0, ← hes' 0]; rfl) (by omega) (by simp [hp0, T1, witW2T1, witH256T0, MAX_STACK])⟩⟩
  obtain ⟨pc1, hrun1⟩ := hb1
  -- Group 2: P2ad(1, 2)
  have hb2 : ∃ pc2, Runs ops ver script tagH256W2Group2 (mkSt (P1.map coms ++ T1) (n + 5) pc1 pb)
      (mkSt ([ta] ++ P3.map coms ++ T2) (n + 18) pc2 pb) := by
    have hr1 : (P1.map coms ++ T1)[90]? = some (tagH256WitIdx w 1) := by
      rw [List.getElem?_append_right (by simp [hp1])]; simp [hp1]; rfl
    have he1' : (P1.map coms ++ T1).eraseIdx 90 = P1.map coms ++ T1.eraseIdx 0 := by
      rw [List.eraseIdx_append_of_length_le (by simp [hp1])]; simp [hp1]
    have hr2 : (tagH256WitIdx w 1 :: (P1.map coms ++ T1.eraseIdx 0))[91]? = some (tagH256WitIdx w 2) := by
      simp only [List.getElem?_cons_succ]; rw [List.getElem?_append_right (by simp [hp1])]; simp [hp1]; rfl
    have he2' : (tagH256WitIdx w 1 :: (P1.map coms ++ T1.eraseIdx 0)).eraseIdx 91 =
        tagH256WitIdx w 1 :: (P1.map coms ++ T2) := by
      simp only [List.eraseIdx_cons_succ]; rw [List.eraseIdx_append_of_length_le (by simp [hp1])]; simp [hp1]; rfl
    have hX2 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 1, tagH256WitIdx w 2, tagH256WitIdx w 1]) (T := T2) hget_e2
    have heX2 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 1, tagH256WitIdx w 2, tagH256WitIdx w 1]) (T := T2) hget_e2 hP2
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX2 heX2
    have hH2 : (([tagH256WitIdx w 1, tagH256WitIdx w 2, tagH256WitIdx w 1] ++ P1.map coms ++ T2).eraseIdx (3 + ke2))[129]? =
        some (tagH256WitSigma w 2) := by
      rw [heX2, getElem?_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have hX1 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 2, tagH256WitIdx w 1]) (T := T2) hget_e1
    have heX1 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 2, tagH256WitIdx w 1]) (T := T2) hget_e1 hP3
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX1 heX1
    have hH1 : (([tagH256WitIdx w 2, tagH256WitIdx w 1] ++ P2.map coms ++ T2).eraseIdx (2 + ke1))[126]? =
        some (tagH256WitSigma w 1) := by
      rw [heX1, getElem?_app3_right (by simp [hp3])]; simp [hp3]; rfl
    have hw2_eq : nums 2 = 3 + ke2 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke2; omega
    have hw1_eq : nums 1 = 2 + ke1 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke1; omega
    refine ⟨_, split_w2_g2.mpr
      ⟨_, _, _, _, _,
       fixedRollH256_run (by omega) hr1 (by omega) (by simp [hp1, T1, witW2T1, witH256T0, MAX_STACK]),
       by rw [he1']; exact fixedRollH256_run (by omega) hr2 (by omega) (by simp [hp1, T1, witW2T1, witH256T0, MAX_STACK]),
       by
         rw [he2', runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))]
         th256_goal []
         exact ⟨by omega, by simp [hp1, T2, witW2T2, witH256T0, MAX_STACK], rfl⟩,
       openCheckH256_run (by omega) (by omega) (by rw [hnums' 2, hw2_eq]) hX2 hH2
         (by rw [hH 2, ← hes' 2]; rfl) (by omega) (by simp [hp1, T2, witW2T2, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 1, tagH256WitIdx w 2, tagH256WitIdx w 1] ++ P1.map coms ++ T2).eraseIdx (3 + ke2))) _ _ _) _
         rw [heX2]
         exact openCheckH256_run (by omega) (by omega) (by rw [hnums' 1, hw1_eq]) hX1 hH1
           (by rw [hH 1, ← hes' 1]; rfl) (by omega) (by simp [hp2, T2, witW2T2, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 2, tagH256WitIdx w 1] ++ P2.map coms ++ T2).eraseIdx (2 + ke1))) _ _ _) _
         rw [heX1]
         exact subAbsH256_run (hnums' 2) (hnums' 1) hta_lt (by omega)
           (by simp [hp3, T2, witW2T2, witH256T0, MAX_STACK])⟩⟩
  obtain ⟨pc2, hrun2⟩ := hb2
  -- Group 3: F21a(3, 4, 5)
  have hb3 : ∃ pc3, Runs ops ver script tagH256W2Group3 (mkSt ([ta] ++ P3.map coms ++ T2) (n + 18) pc2 pb)
      (mkSt ([tb, ta] ++ P7.map coms ++ T3) (n + 40) pc3 pb) := by
    have hr3 : ([ta] ++ P3.map coms ++ T2)[89]? = some (tagH256WitIdx w 3) := by
      rw [getElem?_app3_right (by simp [hp3])]; simp [hp3]; rfl
    have he3' : ([ta] ++ P3.map coms ++ T2).eraseIdx 89 = [ta] ++ P3.map coms ++ T2.eraseIdx 0 := by
      rw [eraseIdx_app3_right (by simp [hp3])]; simp [hp3]
    have hr4 : (tagH256WitIdx w 3 :: ([ta] ++ P3.map coms ++ T2.eraseIdx 0))[90]? = some (tagH256WitIdx w 4) := by
      change ([tagH256WitIdx w 3, ta] ++ P3.map coms ++ T2.eraseIdx 0)[90]? = _
      rw [getElem?_app3_right (by simp [hp3])]; simp [hp3]; rfl
    have he4' : (tagH256WitIdx w 3 :: ([ta] ++ P3.map coms ++ T2.eraseIdx 0)).eraseIdx 90 =
        [tagH256WitIdx w 3, ta] ++ P3.map coms ++ (T2.eraseIdx 0).eraseIdx 0 := by
      change ([tagH256WitIdx w 3, ta] ++ P3.map coms ++ T2.eraseIdx 0).eraseIdx 90 = _
      rw [eraseIdx_app3_right (by simp [hp3])]; simp [hp3]
    have hr5 : (tagH256WitIdx w 4 :: ([tagH256WitIdx w 3, ta] ++ P3.map coms ++ (T2.eraseIdx 0).eraseIdx 0))[91]? =
        some (tagH256WitIdx w 5) := by
      change ([tagH256WitIdx w 4, tagH256WitIdx w 3, ta] ++ P3.map coms ++ (T2.eraseIdx 0).eraseIdx 0)[91]? = _
      rw [getElem?_app3_right (by simp [hp3])]; simp [hp3]; rfl
    have he5' : (tagH256WitIdx w 4 :: ([tagH256WitIdx w 3, ta] ++ P3.map coms ++ (T2.eraseIdx 0).eraseIdx 0)).eraseIdx 91 =
        [tagH256WitIdx w 4, tagH256WitIdx w 3, ta] ++ P3.map coms ++ T3a := by
      change ([tagH256WitIdx w 4, tagH256WitIdx w 3, ta] ++ P3.map coms ++ (T2.eraseIdx 0).eraseIdx 0).eraseIdx 91 = _
      rw [eraseIdx_app3_right (by simp [hp3])]; simp [hp3]; rfl
    have hX5 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 5, tagH256WitIdx w 4, tagH256WitIdx w 3, ta]) (T := T3a) hget_e5
    have heX5 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 5, tagH256WitIdx w 4, tagH256WitIdx w 3, ta]) (T := T3a) hget_e5 hP4
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX5 heX5
    have hH5 : (([tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 5, tagH256WitIdx w 4, tagH256WitIdx w 3, ta] ++ P3.map coms ++ T3a).eraseIdx (6 + ke5))[130]? =
        some (tagH256WitSigma w 5) := by
      rw [heX5, getElem?_app3_right (by simp [hp4])]; simp [hp4]; rfl
    have hX4 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 3, tagH256WitIdx w 5, tagH256WitIdx w 4, tagH256WitIdx w 3, ta]) (T := T3a) hget_e4
    have heX4 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 3, tagH256WitIdx w 5, tagH256WitIdx w 4, tagH256WitIdx w 3, ta]) (T := T3a) hget_e4 hP5
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX4 heX4
    have hH4 : (([tagH256WitIdx w 3, tagH256WitIdx w 5, tagH256WitIdx w 4, tagH256WitIdx w 3, ta] ++ P4.map coms ++ T3a).eraseIdx (5 + ke4))[127]? =
        some (tagH256WitSigma w 4) := by
      rw [heX4, getElem?_app3_right (by simp [hp5])]; simp [hp5]; rfl
    have hX3 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 5, tagH256WitIdx w 4, tagH256WitIdx w 3, ta]) (T := T3a) hget_e3
    have heX3 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 5, tagH256WitIdx w 4, tagH256WitIdx w 3, ta]) (T := T3a) hget_e3 hP6
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX3 heX3
    have hH3 : (([tagH256WitIdx w 5, tagH256WitIdx w 4, tagH256WitIdx w 3, ta] ++ P5.map coms ++ T3a).eraseIdx (4 + ke3))[124]? =
        some (tagH256WitSigma w 3) := by
      rw [heX3, getElem?_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have hXt0 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 4, tagH256WitIdx w 3, ta]) (T := T3a) hget_t0
    have heXt0 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 4, tagH256WitIdx w 3, ta]) (T := T3a) hget_t0 hP7
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hXt0 heXt0
    have htag0 : (([tagH256WitIdx w 4, tagH256WitIdx w 3, ta] ++ P6.map coms ++ T3a).eraseIdx (3 + kt0))[95]? =
        some (tagH256WitTag w 0) := by
      rw [heXt0, getElem?_app3_right (by simp [hp7])]; simp [hp7]; rfl
    have heTag0 : (([tagH256WitIdx w 4, tagH256WitIdx w 3, ta] ++ P6.map coms ++ T3a).eraseIdx (3 + kt0)).eraseIdx 95 =
        [tagH256WitIdx w 4, tagH256WitIdx w 3, ta] ++ P7.map coms ++ T3 := by
      rw [heXt0, eraseIdx_app3_right (by simp [hp7])]; simp [hp7]; rfl
    have hw5_eq : nums 5 = 6 + ke5 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke5; omega
    have hw4_eq : nums 4 = 5 + ke4 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke4; omega
    have hw3_eq : nums 3 = 4 + ke3 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke3; omega
    have hwt0_eq : nums 5 = 3 + kt0 := by simp [PQSB.tagH256Join0] at hkt0; omega
    refine ⟨_, split_w2_g3.mpr
      ⟨_, _, _, _, _, _, _, _,
       fixedRollH256_run (by omega) hr3 (by omega) (by simp [hp3, T2, witW2T2, witH256T0, MAX_STACK]),
       by rw [he3']; exact fixedRollH256_run (by omega) hr4 (by omega) (by simp [hp3, T2, witW2T2, witH256T0, MAX_STACK]),
       by rw [he4']; exact fixedRollH256_run (by omega) hr5 (by omega) (by simp [hp3, T2, witW2T2, witH256T0, MAX_STACK]),
       by
         rw [he5', runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))]
         th256_goal []
         exact ⟨by omega, by simp [hp3, T3a, witW2T3a, witH256T0, MAX_STACK], rfl⟩,
       openCheckH256_run (by omega) (by omega) (by rw [hnums' 5, hw5_eq]) hX5 hH5
         (by rw [hH 5, ← hes' 5]; rfl) (by omega) (by simp [hp3, T3a, witW2T3a, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 4, tagH256WitIdx w 3, tagH256WitIdx w 5, tagH256WitIdx w 4, tagH256WitIdx w 3, ta] ++ P3.map coms ++ T3a).eraseIdx (6 + ke5))) _ _ _) _
         rw [heX5]
         exact openCheckH256_run (by omega) (by omega) (by rw [hnums' 4, hw4_eq]) hX4 hH4
           (by rw [hH 4, ← hes' 4]; rfl) (by omega) (by simp [hp4, T3a, witW2T3a, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 3, tagH256WitIdx w 5, tagH256WitIdx w 4, tagH256WitIdx w 3, ta] ++ P4.map coms ++ T3a).eraseIdx (5 + ke4))) _ _ _) _
         rw [heX4]
         exact openCheckH256_run (by omega) (by omega) (by rw [hnums' 3, hw3_eq]) hX3 hH3
           (by rw [hH 3, ← hes' 3]; rfl) (by omega) (by simp [hp5, T3a, witW2T3a, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 5, tagH256WitIdx w 4, tagH256WitIdx w 3, ta] ++ P5.map coms ++ T3a).eraseIdx (4 + ke3))) _ _ _) _
         rw [heX3]
         exact tagCheckH256_run (by omega) (by omega) (by rw [hnums' 5, hwt0_eq]) hXt0 htag0
           (by rw [hT 0, ← hts' 0]; rfl) (by omega) (by simp [hp6, T3a, witW2T3a, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt (((([tagH256WitIdx w 4, tagH256WitIdx w 3, ta] ++ P6.map coms ++ T3a).eraseIdx (3 + kt0)).eraseIdx 95)) _ _ _) _
         rw [heTag0]
         exact subAbsH256_run (hnums' 4) (hnums' 3) htb_lt (by omega)
           (by simp [hp7, T3, witW2T3, witW2T3a, witH256T0, MAX_STACK])⟩⟩
  obtain ⟨pc3, hrun3⟩ := hb3
  -- Group 4: P2ad(6, 7)
  have hb4 : ∃ pc4, Runs ops ver script tagH256W2Group4 (mkSt ([tb, ta] ++ P7.map coms ++ T3) (n + 40) pc3 pb)
      (mkSt ([tc, tb, ta] ++ P9.map coms ++ T4) (n + 53) pc4 pb) := by
    have hr6 : ([tb, ta] ++ P7.map coms ++ T3)[86]? = some (tagH256WitIdx w 6) := by
      rw [getElem?_app3_right (by simp [hp7])]; simp [hp7]; rfl
    have he6' : ([tb, ta] ++ P7.map coms ++ T3).eraseIdx 86 = [tb, ta] ++ P7.map coms ++ T3.eraseIdx 0 := by
      rw [eraseIdx_app3_right (by simp [hp7])]; simp [hp7]
    have hr7 : (tagH256WitIdx w 6 :: ([tb, ta] ++ P7.map coms ++ T3.eraseIdx 0))[87]? = some (tagH256WitIdx w 7) := by
      change ([tagH256WitIdx w 6, tb, ta] ++ P7.map coms ++ T3.eraseIdx 0)[87]? = _
      rw [getElem?_app3_right (by simp [hp7])]; simp [hp7]; rfl
    have he7' : (tagH256WitIdx w 6 :: ([tb, ta] ++ P7.map coms ++ T3.eraseIdx 0)).eraseIdx 87 =
        [tagH256WitIdx w 6, tb, ta] ++ P7.map coms ++ T4 := by
      change ([tagH256WitIdx w 6, tb, ta] ++ P7.map coms ++ T3.eraseIdx 0).eraseIdx 87 = _
      rw [eraseIdx_app3_right (by simp [hp7])]; simp [hp7]; rfl
    have hX7 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 6, tagH256WitIdx w 7, tagH256WitIdx w 6, tb, ta]) (T := T4) hget_e7
    have heX7 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 6, tagH256WitIdx w 7, tagH256WitIdx w 6, tb, ta]) (T := T4) hget_e7 hP8
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX7 heX7
    have hH7 : (([tagH256WitIdx w 6, tagH256WitIdx w 7, tagH256WitIdx w 6, tb, ta] ++ P7.map coms ++ T4).eraseIdx (5 + ke7))[127]? =
        some (tagH256WitSigma w 7) := by
      rw [heX7, getElem?_app3_right (by simp [hp8])]; simp [hp8]; rfl
    have hX6 := getElem?_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 7, tagH256WitIdx w 6, tb, ta]) (T := T4) hget_e6
    have heX6 := eraseIdx_app3_pool91 (coms := coms) (U := [tagH256WitIdx w 7, tagH256WitIdx w 6, tb, ta]) (T := T4) hget_e6 hP9
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX6 heX6
    have hH6 : (([tagH256WitIdx w 7, tagH256WitIdx w 6, tb, ta] ++ P8.map coms ++ T4).eraseIdx (4 + ke6))[123]? =
        some (tagH256WitSigma w 6) := by
      rw [heX6, getElem?_app3_right (by simp [hp9])]; simp [hp9]; rfl
    have hw7_eq : nums 7 = 5 + ke7 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke7; omega
    have hw6_eq : nums 6 = 4 + ke6 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke6; omega
    refine ⟨_, split_w2_g4.mpr
      ⟨_, _, _, _, _,
       fixedRollH256_run (by omega) hr6 (by omega) (by simp [hp7, T3, witW2T3, witW2T3a, witH256T0, MAX_STACK]),
       by rw [he6']; exact fixedRollH256_run (by omega) hr7 (by omega) (by simp [hp7, T3, witW2T3, witW2T3a, witH256T0, MAX_STACK]),
       by
         rw [he7', runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))]
         th256_goal []
         exact ⟨by omega, by simp [hp7, T4, witW2T4, witW2T3, witW2T3a, witH256T0, MAX_STACK], rfl⟩,
       openCheckH256_run (by omega) (by omega) (by rw [hnums' 7, hw7_eq]) hX7 hH7
         (by rw [hH 7, ← hes' 7]; rfl) (by omega) (by simp [hp7, T4, witW2T4, witW2T3, witW2T3a, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 6, tagH256WitIdx w 7, tagH256WitIdx w 6, tb, ta] ++ P7.map coms ++ T4).eraseIdx (5 + ke7))) _ _ _) _
         rw [heX7]
         exact openCheckH256_run (by omega) (by omega) (by rw [hnums' 6, hw6_eq]) hX6 hH6
           (by rw [hH 6, ← hes' 6]; rfl) (by omega) (by simp [hp8, T4, witW2T4, witW2T3, witW2T3a, witH256T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagH256WitIdx w 7, tagH256WitIdx w 6, tb, ta] ++ P8.map coms ++ T4).eraseIdx (4 + ke6))) _ _ _) _
         rw [heX6]
         exact subAbsH256_run (hnums' 7) (hnums' 6) htc_lt (by omega)
           (by simp [hp9, T4, witW2T4, witW2T3, witW2T3a, witH256T0, MAX_STACK])⟩⟩
  obtain ⟨pc4, hrun4⟩ := hb4
  -- Group 5: F1(8)
  have hb5 : ∃ pc5, Runs ops ver script tagH256W2Group5 (mkSt ([tc, tb, ta] ++ P9.map coms ++ T4) (n + 53) pc4 pb)
      (mkSt ([tc, tb, ta] ++ P10.map coms ++ T5) (n + 58) pc5 pb) := by
    have hr8 : ([tc, tb, ta] ++ P9.map coms ++ T4)[85]? = some (tagH256WitIdx w 8) := by
      rw [getElem?_app3_right (by simp [hp9])]; simp [hp9]; rfl
    have he8' : ([tc, tb, ta] ++ P9.map coms ++ T4).eraseIdx 85 = [tc, tb, ta] ++ P9.map coms ++ T5 := by
      rw [eraseIdx_app3_right (by simp [hp9])]; simp [hp9]; rfl
    have hX8 := getElem?_app3_pool91 (coms := coms) (U := [tc, tb, ta]) (T := T5) hget_e8
    have heX8 := eraseIdx_app3_pool91 (coms := coms) (U := [tc, tb, ta]) (T := T5) hget_e8 hP10
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX8 heX8
    have hH8 : (([tc, tb, ta] ++ P9.map coms ++ T5).eraseIdx (3 + ke8))[124]? =
        some (tagH256WitSigma w 8) := by
      rw [heX8, getElem?_app3_right (by simp [hp10])]; simp [hp10]; rfl
    have hw8_eq : nums 8 = 3 + ke8 := by simp [PQSB.tagH256Depth, PQSB.tagH256Above] at hke8; omega
    refine ⟨_, split_w2_g5.mpr
      ⟨_,
       fixedRollH256_run (by omega) hr8 (by omega) (by simp [hp9, T4, witW2T4, witW2T3, witW2T3a, witH256T0, MAX_STACK]),
       by
         rw [he8', ← heX8]
         exact openCheckH256_run (by omega) (by omega) (by rw [hnums' 8, hw8_eq]) hX8 hH8
           (by rw [hH 8, ← hes' 8]; rfl) (by omega)
           (by simp [hp9, T5, witW2T5, witW2T4, witW2T3, witW2T3a, witH256T0, MAX_STACK])⟩⟩
  obtain ⟨pc5, hrun5⟩ := hb5
  -- Deferred tag(1) (88), tag(2) (86), tag(3) (84)
  have hXt1 := getElem?_app3_pool91 (coms := coms) (U := [tb, ta]) (T := T5) hget_t1
  have heXt1 := eraseIdx_app3_pool91 (coms := coms) (U := [tb, ta]) (T := T5) hget_t1 hP11
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hXt1 heXt1
  have htag1 : (([tb, ta] ++ P10.map coms ++ T5).eraseIdx (2 + kt1))[87]? = some (tagH256WitTag w 1) := by
    rw [heXt1, getElem?_app3_right (by simp [hp11])]; simp [hp11]; rfl
  have heTag1 : (([tb, ta] ++ P10.map coms ++ T5).eraseIdx (2 + kt1)).eraseIdx 87 =
      [tb, ta] ++ P11.map coms ++ T6 := by
    rw [heXt1, eraseIdx_app3_right (by simp [hp11])]; simp [hp11]; rfl
  have hdec_tc : decodeNum tc = some ((2 + kt1 : ℕ) : ℤ) := by
    have h1 := decodeNum_encodeNum_nat htc_lt
    simp only [PQSB.tagH256Join1] at hkt1
    have : ((nums 6 : ℤ) - nums 7).natAbs = 2 + kt1 := by omega
    simpa [tc, this] using h1
  have hrunT1 : Runs ops ver script (tagH256TagCheck 88)
      (mkSt ([tc, tb, ta] ++ P10.map coms ++ T5) (n + 58) pc5 pb)
      (mkSt ([tb, ta] ++ P11.map coms ++ T6) (n + 62) (pc5 + (tagH256TagCheck 88).size) pb) := by
    rw [← heTag1]
    exact tagCheckH256_run (by omega) (by omega) hdec_tc hXt1 htag1 (by rw [hT 1, ← hts' 1]; rfl) (by omega)
      (by simp [hp10, T5, witW2T5, witW2T4, witW2T3, witW2T3a, witH256T0, MAX_STACK])
  have hXt2 := getElem?_app3_pool91 (coms := coms) (U := [ta]) (T := T6) hget_t2
  have heXt2 := eraseIdx_app3_pool91 (coms := coms) (U := [ta]) (T := T6) hget_t2 hP12
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hXt2 heXt2
  have htag2 : (([ta] ++ P11.map coms ++ T6).eraseIdx (1 + kt2))[85]? = some (tagH256WitTag w 2) := by
    rw [heXt2, getElem?_app3_right (by simp [hp12])]; simp [hp12]; rfl
  have heTag2 : (([ta] ++ P11.map coms ++ T6).eraseIdx (1 + kt2)).eraseIdx 85 =
      [ta] ++ P12.map coms ++ T7 := by
    rw [heXt2, eraseIdx_app3_right (by simp [hp12])]; simp [hp12]; rfl
  have hdec_tb : decodeNum tb = some ((1 + kt2 : ℕ) : ℤ) := by
    have h1 := decodeNum_encodeNum_nat htb_lt
    simp only [PQSB.tagH256Join2] at hkt2
    have : ((nums 3 : ℤ) - nums 4).natAbs = 1 + kt2 := by omega
    simpa [tb, this] using h1
  have hrunT2 : Runs ops ver script (tagH256TagCheck 86)
      (mkSt ([tb, ta] ++ P11.map coms ++ T6) (n + 62) (pc5 + (tagH256TagCheck 88).size) pb)
      (mkSt ([ta] ++ P12.map coms ++ T7) (n + 66)
        (pc5 + (tagH256TagCheck 88).size + (tagH256TagCheck 86).size) pb) := by
    rw [← heTag2]
    exact tagCheckH256_run (by omega) (by omega) hdec_tb hXt2 htag2 (by rw [hT 2, ← hts' 2]; rfl) (by omega)
      (by simp [hp11, T6, witW2T6, witW2T5, witW2T4, witW2T3, witW2T3a, witH256T0, MAX_STACK])
  have hXt3 := getElem?_app3_pool91 (coms := coms) (U := []) (T := T7) hget_t3
  have heXt3 := eraseIdx_app3_pool91 (coms := coms) (U := []) (T := T7) hget_t3 hP13
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at hXt3 heXt3
  have htag3 : ((P12.map coms ++ T7).eraseIdx kt3)[83]? = some (tagH256WitTag w 3) := by
    rw [heXt3, List.getElem?_append_right (by simp [hp13])]; simp [hp13]; rfl
  have heTag3 : ((P12.map coms ++ T7).eraseIdx kt3).eraseIdx 83 =
      P13.map coms ++ tagH256WitAfterPick w := by
    rw [heXt3, List.eraseIdx_append_of_length_le (by simp [hp13])]; simp [hp13]; rfl
  have hdec_ta : decodeNum ta = some (kt3 : ℤ) := by
    have h1 := decodeNum_encodeNum_nat hta_lt
    simp only [PQSB.tagH256Join3] at hkt3
    have : ((nums 1 : ℤ) - nums 2).natAbs = kt3 := by omega
    simpa [ta, this] using h1
  have hrunT3 : Runs ops ver script (tagH256TagCheck 84)
      (mkSt ([ta] ++ P12.map coms ++ T7) (n + 66)
        (pc5 + (tagH256TagCheck 88).size + (tagH256TagCheck 86).size) pb)
      (mkSt (P13.map coms ++ tagH256WitAfterPick w) (n + 70)
        (pc5 + (tagH256TagCheck 88).size + (tagH256TagCheck 86).size +
          (tagH256TagCheck 84).size) pb) := by
    rw [← heTag3]
    exact tagCheckH256_run (by omega) (by omega) hdec_ta hXt3 htag3 (by rw [hT 3, ← hts' 3]; rfl) (by omega)
      (by simp [hp12, T7, witW2T7, witW2T6, witW2T5, witW2T4, witW2T3, witW2T3a, witH256T0, MAX_STACK])
  exact ⟨_, split_w2_pick.mpr ⟨_, _, _, _, _, _, _, hrun1, hrun2, hrun3, hrun4, hrun5, hrunT1, hrunT2, hrunT3⟩⟩

/-- **Unified forward pick-phase execution for BOTH `W1a` and `W2-Opt9` (`TagH256PickRun`).** -/
theorem tagH256_pick_run (sched : PQSB.TagH256Schedule) : TagH256PickRun sched := by
  cases sched with
  | w1a => exact tagH256_pick_run_w1a
  | w2Opt9 => exact tagH256_pick_run_w2

end PQSB.Script
