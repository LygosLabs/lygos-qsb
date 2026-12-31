/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Soundness and completeness of the 120-byte `[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]` pick
phase (`tag87PickPhase`, with the `m = 5` deferred-tag stack margin `90/85/80/78/76`) for
Standard+ Lock (`tags-87`, `opt-87-1b-n84-d6d0`):
* Exact block-level operational inversions and forward runs (`tag87OpenCheck`, `tag87TagCheck`,
  `tag87Group1`, `tag87Group2`, `tag87Group3`, `tag87Group4`, `tag87DeferredTags`);
* Stack-length conservation (`tag87_pick_len : Tag87PickLen`), gate drop/op accounting
  (`tag87GatesFrom_len`), and unconditional witness-length extraction (`tag87_run_witness_len :
  w.length = 53`);
* Out-of-pool variable `OP_ROLL` exclusion via self-certifying `decodeNum` checkpoints
  (`83/80/77 ROLL`), `m = 5` tag pool isolation (`Tag87Certificates.tag87_fixed_tag_roll_never_touches_pool`),
  and `starHub 0 15 3 pad` `CLEANSTACK` (`cmsv_cleanstack_forces_m_eq_n`) pubkey rejection
  (`tag87_pick_sound : Tag87PickSound`);
* Forward completeness (`tag87_pick_run : Tag87PickRun`) connecting SegWit v0 stack execution
  directly to `PQSB.tag87PoolRun`.
-/
module

public import PQSB.Script.Tag87PickSpec
public import PQSB.Script.Tag113Pick

@[expose] public section

namespace PQSB.Script

variable {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}

local macro "t87_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident : tactic =>
  `(tactic| simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    evalOps_cons, evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_swap_and, List.cons.injEq,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ, Nat.cast_inj,
    step_roll_iff, step_pick_iff, step_hash160_iff, step_ripemd160_iff, step_equalverify_iff,
    step_2dup_iff, step_3dup_iff, step_sub_iff, step_abs_iff, $ts,*] at $h:ident)

local macro "t87_goal" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    evalOps_cons, evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_swap_and, List.cons.injEq,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ, Nat.cast_inj,
    step_roll_iff, step_pick_iff, step_hash160_iff, step_ripemd160_iff, step_equalverify_iff,
    step_2dup_iff, step_3dup_iff, step_sub_iff, step_abs_iff, $ts,*])

/-! ### Section 1: Explicit 52-item tail layout and snapshots -/

/-- Explicit 52-item witness tail below `ownerSig` (`w.drop 1`, exact reverse of
`tag87BelowInitial`). -/
def wit87T0 (w : List ByteArray) : List ByteArray :=
  [ tag87WitIdx w 0, tag87WitIdx w 1, tag87WitIdx w 2, tag87WitIdx w 3,
    tag87WitIdx w 4, tag87WitIdx w 5, tag87WitIdx w 6, tag87WitIdx w 7, tag87WitIdx w 8,
    tag87WitA w 8, tag87WitA w 7, tag87WitA w 6, tag87WitA w 5, tag87WitA w 4,
    tag87WitTag w 0, tag87WitTag w 1, tag87WitTag w 2, tag87WitTag w 3, tag87WitTag w 4,
    tag87WitA w 3, tag87WitA w 2, tag87WitA w 1, tag87WitA w 0,
    tag87WitB w 0, tag87WitB w 1, tag87WitB w 2, tag87WitB w 3, tag87WitB w 4, tag87WitB w 5,
    tag87WitM15 w,
    tag87WitT w 8, tag87WitT w 7, tag87WitT w 6, tag87WitT w 5, tag87WitT w 4,
    tag87WitT w 3, tag87WitT w 2, tag87WitT w 1, tag87WitT w 0,
    tag87WitSigma w 0, tag87WitSigma w 1, tag87WitSigma w 2, tag87WitSigma w 3,
    tag87WitSigma w 4, tag87WitSigma w 5,
    tag87WitDummy w,
    tag87WitB w 6, tag87WitSigma w 6,
    tag87WitB w 7, tag87WitSigma w 7,
    tag87WitB w 8, tag87WitSigma w 8 ]

def wit87T1 (w : List ByteArray) : List ByteArray := (wit87T0 w).drop 2
def wit87T2a (w : List ByteArray) : List ByteArray := (wit87T0 w).drop 5
def wit87T2 (w : List ByteArray) : List ByteArray := (wit87T2a w).eraseIdx 9
def wit87T3a (w : List ByteArray) : List ByteArray := (wit87T2 w).drop 3
def wit87T3 (w : List ByteArray) : List ByteArray := (wit87T3a w).eraseIdx 6
def wit87T4 (w : List ByteArray) : List ByteArray := (wit87T3 w).drop 1
def wit87T5 (w : List ByteArray) : List ByteArray := (wit87T4 w).eraseIdx 5
def wit87T6 (w : List ByteArray) : List ByteArray := (wit87T5 w).eraseIdx 5

theorem wit87T6_erase5 (w : List ByteArray) :
    (wit87T6 w).eraseIdx 5 = tag87WitAfterPick w := rfl

theorem list_eq_wit87 {w : List ByteArray} (hw : w.length = 53) :
    w = tag87WitOwnerSig w :: wit87T0 w := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 53
  · have hget : w[i]? = some (w.getD i ByteArray.empty) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hget]
    interval_cases i <;> rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [wit87T0]; omega)]

theorem drop1_eq_wit87T0 {w : List ByteArray} (hw : w.length = 53) :
    w.drop 1 = wit87T0 w := by
  conv_lhs => rw [list_eq_wit87 hw]
  rfl

/-! ### Section 2: Atomic block parsing, inversions, and forward runs -/

theorem parse_tag87OpenCheck {d : ℕ} (hd : d < 2 ^ 31) :
    parseScript (tag87OpenCheck d) = some
      [opItem OP_ROLL, numItem d, opItem OP_PICK, opItem OP_HASH160, opItem OP_EQUALVERIFY] := by
  unfold tag87OpenCheck
  exact parse_append' (parse_append' (parse_ops [OP_ROLL] (by decide)) (parse_num hd) rfl)
    (parse_ops [OP_PICK, OP_HASH160, OP_EQUALVERIFY] (by decide)) rfl

theorem parse_tag87TagCheck {d : ℕ} (hd : d < 2 ^ 31) :
    parseScript (tag87TagCheck d) = some
      [opItem OP_ROLL, numItem d, opItem OP_ROLL, opItem OP_RIPEMD160, opItem OP_EQUALVERIFY] := by
  unfold tag87TagCheck
  exact parse_append' (parse_append' (parse_ops [OP_ROLL] (by decide)) (parse_num hd) rfl)
    (parse_ops [OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY] (by decide)) rfl

/-- Operational inversion for `tag87OpenCheck dPick`. -/
theorem openCheck87_inv {dPick : ℕ} (hlo : 1 ≤ dPick) (hhi : dPick < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tag87OpenCheck dPick) (mkSt S n pc pb) st') :
    ∃ y R, ∃ d : ℕ, ∃ X H,
      S = y :: R ∧ decodeNum y = some (d : ℤ) ∧
      R[d]? = some X ∧ (R.eraseIdx d)[dPick - 1]? = some H ∧
      ops.hash160 H = X ∧ R.length ≤ MAX_STACK ∧
      st' = mkSt (R.eraseIdx d) (n + 4) (pc + (tag87OpenCheck dPick).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_tag87OpenCheck hhi)] at hrun
  obtain ⟨kP, rfl⟩ : ∃ kP, dPick = kP + 1 := ⟨dPick - 1, by omega⟩
  have hdec := decodeNum_encodeNum_nat hhi
  t87_simp [step_num_iff hhi, hdec] at hrun
  obtain ⟨y, R, rfl, d, hd, X, hX, -, hlen, -, -, H, hH, -, -, -, -, hHash, -, -, rfl⟩ := hrun
  have he := length_eraseIdx_of_getElem? hX
  simp only [Nat.add_sub_cancel]
  exact ⟨y, R, d, X, H, rfl, hd, hX, hH, hHash, by omega,
    mkSt_congr (by omega) hpc⟩

/-- Forward run for `tag87OpenCheck dPick`. -/
theorem openCheck87_run {dPick : ℕ} (hlo : 1 ≤ dPick) (hhi : dPick < 2 ^ 31)
    {y X H : ByteArray} {R : Stack} {n pc pb d : ℕ}
    (hd : decodeNum y = some (d : ℤ))
    (hX : R[d]? = some X) (hH : (R.eraseIdx d)[dPick - 1]? = some H)
    (hHash : ops.hash160 H = X)
    (hn : n + 4 ≤ MAX_OPS) (hlen : R.length + 1 ≤ MAX_STACK) :
    Runs ops ver script (tag87OpenCheck dPick) (mkSt (y :: R) n pc pb)
      (mkSt (R.eraseIdx d) (n + 4) (pc + (tag87OpenCheck dPick).size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + 1 + (encodeSmallInt dPick).size + 1 + 1 + 1, ?_⟩
  rw [runs_iff_of_parse (parse_tag87OpenCheck hhi)]
  obtain ⟨kP, rfl⟩ : ∃ kP, dPick = kP + 1 := ⟨dPick - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hH
  have hdec := decodeNum_encodeNum_nat hhi
  have e1 := length_eraseIdx_of_getElem? hX
  t87_goal [step_num_iff hhi, hdec]
  refine ⟨d, hd, X, hX, by omega, by omega, by omega, by simp only [List.length_cons]; omega,
    H, hH, by omega, by simp only [List.length_cons]; omega, by omega,
    by simp only [List.length_cons]; omega, hHash, by omega, by omega, mkSt_congr (by omega) rfl⟩

/-- Operational inversion for `tag87TagCheck dTag`. -/
theorem tagCheck87_inv {dTag : ℕ} (hlo : 1 ≤ dTag) (hhi : dTag < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tag87TagCheck dTag) (mkSt S n pc pb) st') :
    ∃ y R, ∃ d : ℕ, ∃ X tag,
      S = y :: R ∧ decodeNum y = some (d : ℤ) ∧
      R[d]? = some X ∧ (R.eraseIdx d)[dTag - 1]? = some tag ∧
      ops.ripemd160 tag = X ∧
      st' = mkSt ((R.eraseIdx d).eraseIdx (dTag - 1))
        (n + 4) (pc + (tag87TagCheck dTag).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_tag87TagCheck hhi)] at hrun
  obtain ⟨kT, rfl⟩ : ∃ kT, dTag = kT + 1 := ⟨dTag - 1, by omega⟩
  have hdec := decodeNum_encodeNum_nat hhi
  t87_simp [step_num_iff hhi, hdec] at hrun
  obtain ⟨y, R, rfl, d, hd, X, hX, -, -, -, -, tag, htag, -, -, -, -, hR, -, -, rfl⟩ := hrun
  simp only [Nat.add_sub_cancel]
  exact ⟨y, R, d, X, tag, rfl, hd, hX, htag, hR, mkSt_congr (by omega) hpc⟩

/-- Forward run for `tag87TagCheck dTag`. -/
theorem tagCheck87_run {dTag : ℕ} (hlo : 1 ≤ dTag) (hhi : dTag < 2 ^ 31)
    {y X tag : ByteArray} {R : Stack} {n pc pb d : ℕ}
    (hd : decodeNum y = some (d : ℤ))
    (hX : R[d]? = some X) (htag : (R.eraseIdx d)[dTag - 1]? = some tag)
    (hR : ops.ripemd160 tag = X)
    (hn : n + 4 ≤ MAX_OPS) (hlen : R.length + 1 ≤ MAX_STACK) :
    Runs ops ver script (tag87TagCheck dTag) (mkSt (y :: R) n pc pb)
      (mkSt ((R.eraseIdx d).eraseIdx (dTag - 1))
        (n + 4) (pc + (tag87TagCheck dTag).size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + 1 + (encodeSmallInt dTag).size + 1 + 1 + 1, ?_⟩
  rw [runs_iff_of_parse (parse_tag87TagCheck hhi)]
  obtain ⟨kT, rfl⟩ : ∃ kT, dTag = kT + 1 := ⟨dTag - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at htag
  have hdec := decodeNum_encodeNum_nat hhi
  have e1 := length_eraseIdx_of_getElem? hX
  have e2 := length_eraseIdx_of_getElem? htag
  t87_goal [step_num_iff hhi, hdec]
  refine ⟨d, hd, X, hX, by omega, by omega, by omega, by simp only [List.length_cons]; omega,
    tag, htag, by omega, by simp only [List.length_cons]; omega, by omega,
    by simp only [List.length_cons]; omega, hR, by omega, by omega, mkSt_congr (by omega) rfl⟩

private theorem fixedRoll87_inv {d : ℕ} (hd : d < 2 ^ 31) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (encodeSmallInt d ++ ByteArray.mk #[OP_ROLL]) (mkSt S n pc pb) st') :
    ∃ x, S[d]? = some x ∧
      st' = mkSt (x :: S.eraseIdx d) (n + 1) (pc + (encodeSmallInt d).size + 1) pb := by
  rw [runs_iff_of_parse (parse_append' (parse_num hd) (parse_ops [OP_ROLL] (by decide)) rfl)] at hrun
  have hdec := decodeNum_encodeNum_nat hd
  t87_simp [step_num_iff hd, hdec] at hrun
  obtain ⟨-, -, x, hx, -, -, rfl⟩ := hrun
  exact ⟨x, hx, rfl⟩

private theorem fixedRoll87_run {d : ℕ} (hd : d < 2 ^ 31) {S : Stack} {x : ByteArray}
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
  t87_goal [step_num_iff hd, hdec]
  exact ⟨by omega, hlen, x, hx, by omega, by omega, rfl⟩

private theorem subAbs87_inv {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) (mkSt S n pc pb) st') :
    ∃ x0 x1 R a b, S = x0 :: x1 :: R ∧ decodeNum x0 = some a ∧ decodeNum x1 = some b ∧
      st' = mkSt (encodeNum (((b - a).natAbs : ℕ) : ℤ) :: R) (n + 2) (pc + 2) pb := by
  rw [runs_iff_of_parse (parse_ops [OP_SUB, OP_ABS] (by decide))] at hrun
  t87_simp [] at hrun
  obtain ⟨x0, x1, R, rfl, a, ha, b, hb, -, -, c, hc, -, -, rfl⟩ := hrun
  have hc_eq : c = b - a := decodeNum_encodeNum_eq_some hc
  subst hc_eq
  rw [int_abs_ite_eq_natAbs]
  exact ⟨x0, x1, R, a, b, rfl, ha, hb, mkSt_congr (by omega) (by omega)⟩

private theorem subAbs87_run {x0 x1 : ByteArray} {R : Stack} {a b : ℤ} {n pc pb : ℕ}
    (ha : decodeNum x0 = some a) (hb : decodeNum x1 = some b)
    (hsub : (b - a).natAbs < 2 ^ 31)
    (hn : n + 2 ≤ MAX_OPS) (hlen : R.length + 1 ≤ MAX_STACK) :
    Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) (mkSt (x0 :: x1 :: R) n pc pb)
      (mkSt (encodeNum (((b - a).natAbs : ℕ) : ℤ) :: R) (n + 2) (pc + 2) pb) := by
  rw [runs_iff_of_parse (parse_ops [OP_SUB, OP_ABS] (by decide))]
  have hdec := decodeNum_encodeNum_int hsub
  t87_goal []
  refine ⟨a, ha, b, hb, by omega, hlen, b - a, hdec, by omega, hlen, ?_⟩
  rw [int_abs_ite_eq_natAbs]

/-! ### Section 3: Phase splitting, length conservation, and witness length `53` -/

private theorem split_group1 {st0 st : ExecState} :
    Runs ops ver script tag87Group1 st0 st ↔
      ∃ st1 st2 st3 st4 st5,
        Runs ops ver script (encodeSmallInt 84 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (encodeSmallInt 85 ++ ByteArray.mk #[OP_ROLL]) st1 st2 ∧
        Runs ops ver script (ByteArray.mk #[OP_2DUP]) st2 st3 ∧
        Runs ops ver script (tag87OpenCheck 125) st3 st4 ∧
        Runs ops ver script (tag87OpenCheck 122) st4 st5 ∧
        Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) st5 st := by
  have hp1 : Parses (encodeSmallInt 84 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp2 : Parses (encodeSmallInt 85 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hpdup : Parses (ByteArray.mk #[OP_2DUP]) := parses_ops [OP_2DUP] (by decide)
  have hpo1 : Parses (tag87OpenCheck 125) := parses_tag87OpenCheck (by omega)
  have hpo0 : Parses (tag87OpenCheck 122) := parses_tag87OpenCheck (by omega)
  have hpsa : Parses (ByteArray.mk #[OP_SUB, OP_ABS]) :=
    parses_ops [OP_SUB, OP_ABS] (by decide)
  have hassoc : tag87Group1 =
      (((((encodeSmallInt 84 ++ ByteArray.mk #[OP_ROLL]) ++
          (encodeSmallInt 85 ++ ByteArray.mk #[OP_ROLL])) ++
          ByteArray.mk #[OP_2DUP]) ++
          tag87OpenCheck 125) ++ tag87OpenCheck 122) ++
          ByteArray.mk #[OP_SUB, OP_ABS] := by
    unfold tag87Group1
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

private theorem split_group2 {st0 st : ExecState} :
    Runs ops ver script tag87Group2 st0 st ↔
      ∃ st1 st2 st3 st4 st5 st6 st7 st8,
        Runs ops ver script (encodeSmallInt 83 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (encodeSmallInt 84 ++ ByteArray.mk #[OP_ROLL]) st1 st2 ∧
        Runs ops ver script (encodeSmallInt 85 ++ ByteArray.mk #[OP_ROLL]) st2 st3 ∧
        Runs ops ver script (ByteArray.mk #[OP_3DUP]) st3 st4 ∧
        Runs ops ver script (tag87OpenCheck 126) st4 st5 ∧
        Runs ops ver script (tag87OpenCheck 123) st5 st6 ∧
        Runs ops ver script (tag87OpenCheck 120) st6 st7 ∧
        Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) st7 st8 ∧
        Runs ops ver script (tag87TagCheck 90) st8 st := by
  have hp1 : Parses (encodeSmallInt 83 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp2 : Parses (encodeSmallInt 84 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp3 : Parses (encodeSmallInt 85 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hpdup : Parses (ByteArray.mk #[OP_3DUP]) := parses_ops [OP_3DUP] (by decide)
  have hpo4 : Parses (tag87OpenCheck 126) := parses_tag87OpenCheck (by omega)
  have hpo3 : Parses (tag87OpenCheck 123) := parses_tag87OpenCheck (by omega)
  have hpo2 : Parses (tag87OpenCheck 120) := parses_tag87OpenCheck (by omega)
  have hpsa : Parses (ByteArray.mk #[OP_SUB, OP_ABS]) :=
    parses_ops [OP_SUB, OP_ABS] (by decide)
  have hpt0 : Parses (tag87TagCheck 90) := parses_tag87TagCheck (by omega)
  have hassoc : tag87Group2 =
      ((((((((encodeSmallInt 83 ++ ByteArray.mk #[OP_ROLL]) ++
          (encodeSmallInt 84 ++ ByteArray.mk #[OP_ROLL])) ++
          (encodeSmallInt 85 ++ ByteArray.mk #[OP_ROLL])) ++
          ByteArray.mk #[OP_3DUP]) ++
          tag87OpenCheck 126) ++ tag87OpenCheck 123) ++ tag87OpenCheck 120) ++
          ByteArray.mk #[OP_SUB, OP_ABS]) ++ tag87TagCheck 90 := by
    unfold tag87Group2
    apply byteArray_eq_of_data_eq
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
    rfl
  rw [hassoc, Runs.append_iff
    (((((((hp1.append hp2).append hp3).append hpdup).append hpo4).append hpo3).append hpo2).append
      hpsa) hpt0]
  constructor
  · rintro ⟨st8, h18, h9⟩
    rw [Runs.append_iff
      ((((((hp1.append hp2).append hp3).append hpdup).append hpo4).append hpo3).append hpo2) hpsa]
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
      ((((((hp1.append hp2).append hp3).append hpdup).append hpo4).append hpo3).append hpo2) hpsa]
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

private theorem split_group3 {st0 st : ExecState} :
    Runs ops ver script tag87Group3 st0 st ↔
      ∃ st1 st2 st3 st4 st5 st6 st7 st8,
        Runs ops ver script (encodeSmallInt 80 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (encodeSmallInt 81 ++ ByteArray.mk #[OP_ROLL]) st1 st2 ∧
        Runs ops ver script (encodeSmallInt 82 ++ ByteArray.mk #[OP_ROLL]) st2 st3 ∧
        Runs ops ver script (ByteArray.mk #[OP_3DUP]) st3 st4 ∧
        Runs ops ver script (tag87OpenCheck 125) st4 st5 ∧
        Runs ops ver script (tag87OpenCheck 121) st5 st6 ∧
        Runs ops ver script (tag87OpenCheck 116) st6 st7 ∧
        Runs ops ver script (tag87TagCheck 85) st7 st8 ∧
        Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) st8 st := by
  have hp1 : Parses (encodeSmallInt 80 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp2 : Parses (encodeSmallInt 81 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp3 : Parses (encodeSmallInt 82 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hpdup : Parses (ByteArray.mk #[OP_3DUP]) := parses_ops [OP_3DUP] (by decide)
  have hpo7 : Parses (tag87OpenCheck 125) := parses_tag87OpenCheck (by omega)
  have hpo6 : Parses (tag87OpenCheck 121) := parses_tag87OpenCheck (by omega)
  have hpo5 : Parses (tag87OpenCheck 116) := parses_tag87OpenCheck (by omega)
  have hpt1 : Parses (tag87TagCheck 85) := parses_tag87TagCheck (by omega)
  have hpsa : Parses (ByteArray.mk #[OP_SUB, OP_ABS]) :=
    parses_ops [OP_SUB, OP_ABS] (by decide)
  have hassoc : tag87Group3 =
      ((((((((encodeSmallInt 80 ++ ByteArray.mk #[OP_ROLL]) ++
          (encodeSmallInt 81 ++ ByteArray.mk #[OP_ROLL])) ++
          (encodeSmallInt 82 ++ ByteArray.mk #[OP_ROLL])) ++
          ByteArray.mk #[OP_3DUP]) ++
          tag87OpenCheck 125) ++ tag87OpenCheck 121) ++ tag87OpenCheck 116) ++
          tag87TagCheck 85) ++ ByteArray.mk #[OP_SUB, OP_ABS] := by
    unfold tag87Group3
    apply byteArray_eq_of_data_eq
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
    rfl
  rw [hassoc, Runs.append_iff
    (((((((hp1.append hp2).append hp3).append hpdup).append hpo7).append hpo6).append hpo5).append
      hpt1) hpsa]
  constructor
  · rintro ⟨st8, h18, h9⟩
    rw [Runs.append_iff
      ((((((hp1.append hp2).append hp3).append hpdup).append hpo7).append hpo6).append hpo5) hpt1]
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
      ((((((hp1.append hp2).append hp3).append hpdup).append hpo7).append hpo6).append hpo5) hpt1]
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

private theorem split_group4 {st0 st : ExecState} :
    Runs ops ver script tag87Group4 st0 st ↔
      ∃ st1,
        Runs ops ver script (encodeSmallInt 77 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (tag87OpenCheck 117) st1 st := by
  have hp1 : Parses (encodeSmallInt 77 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  unfold tag87Group4
  exact Runs.append_iff hp1 (parses_tag87OpenCheck (by omega))

private theorem split_deferredTags87 {st0 st : ExecState} :
    Runs ops ver script tag87DeferredTags st0 st ↔
      ∃ st1 st2,
        Runs ops ver script (tag87TagCheck 80) st0 st1 ∧
        Runs ops ver script (tag87TagCheck 78) st1 st2 ∧
        Runs ops ver script (tag87TagCheck 76) st2 st := by
  have h1 := parses_tag87TagCheck (d := 80) (by omega)
  have h2 := parses_tag87TagCheck (d := 78) (by omega)
  have h3 := parses_tag87TagCheck (d := 76) (by omega)
  unfold tag87DeferredTags
  rw [Runs.append_iff (h1.append h2) h3]
  constructor
  · rintro ⟨st2, h12, ht3⟩
    rw [Runs.append_iff h1 h2] at h12
    obtain ⟨st1, ht1, ht2⟩ := h12
    exact ⟨st1, st2, ht1, ht2, ht3⟩
  · rintro ⟨st1, st2, ht1, ht2, ht3⟩
    exact ⟨st2, (Runs.append_iff h1 h2).mpr ⟨st1, ht1, ht2⟩, ht3⟩

private theorem split_pickPhase87 {st0 st : ExecState} :
    Runs ops ver script tag87PickPhase st0 st ↔
      ∃ st1 st2 st3 st4 st5 st6,
        Runs ops ver script tag87Group1 st0 st1 ∧
        Runs ops ver script tag87Group2 st1 st2 ∧
        Runs ops ver script tag87Group3 st2 st3 ∧
        Runs ops ver script tag87Group4 st3 st4 ∧
        Runs ops ver script (tag87TagCheck 80) st4 st5 ∧
        Runs ops ver script (tag87TagCheck 78) st5 st6 ∧
        Runs ops ver script (tag87TagCheck 76) st6 st := by
  have h1 := parses_tag87Group1
  have h2 := parses_tag87Group2
  have h3 := parses_tag87Group3
  have h4 := parses_tag87Group4
  have h5 := parses_tag87DeferredTags
  have hassoc : tag87PickPhase =
      (((tag87Group1 ++ tag87Group2) ++ tag87Group3) ++ tag87Group4) ++ tag87DeferredTags := by
    unfold tag87PickPhase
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
    obtain ⟨st5, st6, ht2, ht3, ht4⟩ := split_deferredTags87.mp hdef
    exact ⟨st1, st2, st3, st4, st5, st6, hg1, hg2, hg3, hg4, ht2, ht3, ht4⟩
  · rintro ⟨st1, st2, st3, st4, st5, st6, hg1, hg2, hg3, hg4, ht2, ht3, ht4⟩
    refine ⟨st4, ?_, split_deferredTags87.mpr ⟨st5, st6, ht2, ht3, ht4⟩⟩
    rw [Runs.append_iff ((h1.append h2).append h3) h4]
    refine ⟨st3, ?_, hg4⟩
    rw [Runs.append_iff (h1.append h2) h3]
    refine ⟨st2, ?_, hg3⟩
    rw [Runs.append_iff h1 h2]
    exact ⟨st1, hg1, hg2⟩

private theorem group1_len {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script tag87Group1 (mkSt S n pc pb) st') :
    ∃ S' pc', st' = mkSt S' (n + 13) pc' pb ∧ S'.length + 3 = S.length := by
  obtain ⟨st1, st2, st3, st4, st5, h1, h2, h3, h4, h5, h6⟩ := split_group1.mp hrun
  obtain ⟨x0, hx0, rfl⟩ := fixedRoll87_inv (by omega) h1
  obtain ⟨x1, hx1, rfl⟩ := fixedRoll87_inv (by omega) h2
  rw [runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))] at h3
  t87_simp [] at h3
  obtain ⟨-, -, rfl⟩ := h3
  obtain ⟨y1, R1, w1, X1, H1, hS3, -, hX1, -, -, -, rfl⟩ := openCheck87_inv (by omega) (by omega) h4
  obtain ⟨y0, R0, w0, X0, H0, hS4, -, hX0, -, -, -, rfl⟩ := openCheck87_inv (by omega) (by omega) h5
  obtain ⟨z0, z1, R5, _, _, hS5, -, -, rfl⟩ := subAbs87_inv h6
  have e1 := length_eraseIdx_of_getElem? hx0
  have e2 := length_eraseIdx_of_getElem? hx1
  have e3 := length_eraseIdx_of_getElem? hX1
  have e4 := length_eraseIdx_of_getElem? hX0
  have hl3 := congrArg List.length hS3
  have hl4 := congrArg List.length hS4
  have hl5 := congrArg List.length hS5
  simp only [List.eraseIdx_cons_succ, List.length_cons] at hl3 hl4 hl5 e2
  exact ⟨_, _, mkSt_congr (by omega) rfl, by simp only [List.length_cons]; omega⟩

private theorem group2_len {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script tag87Group2 (mkSt S n pc pb) st') :
    ∃ S' pc', st' = mkSt S' (n + 22) pc' pb ∧ S'.length + 7 = S.length := by
  obtain ⟨st1, st2, st3, st4, st5, st6, st7, st8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    split_group2.mp hrun
  obtain ⟨x2, hx2, rfl⟩ := fixedRoll87_inv (by omega) h1
  obtain ⟨x3, hx3, rfl⟩ := fixedRoll87_inv (by omega) h2
  obtain ⟨x4, hx4, rfl⟩ := fixedRoll87_inv (by omega) h3
  rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
  t87_simp [] at h4
  obtain ⟨-, -, rfl⟩ := h4
  obtain ⟨y4, R4, w4, X4, H4, hS4, -, hX4, -, -, -, rfl⟩ := openCheck87_inv (by omega) (by omega) h5
  obtain ⟨y3, R5, w3, X3, H3, hS5, -, hX3, -, -, -, rfl⟩ := openCheck87_inv (by omega) (by omega) h6
  obtain ⟨y2, R6, w2, X2, H2, hS6, -, hX2, -, -, -, rfl⟩ := openCheck87_inv (by omega) (by omega) h7
  obtain ⟨z0, z1, R7, _, _, hS7, -, -, rfl⟩ := subAbs87_inv h8
  obtain ⟨yt, R8, wt, Xt, tag0, hS8, -, hXt, htag0, -, rfl⟩ := tagCheck87_inv (by omega) (by omega) h9
  have e1 := length_eraseIdx_of_getElem? hx2
  have e2 := length_eraseIdx_of_getElem? hx3
  have e3 := length_eraseIdx_of_getElem? hx4
  have e4 := length_eraseIdx_of_getElem? hX4
  have e5 := length_eraseIdx_of_getElem? hX3
  have e6 := length_eraseIdx_of_getElem? hX2
  have e7 := length_eraseIdx_of_getElem? hXt
  have e8 := length_eraseIdx_of_getElem? htag0
  have hl4 := congrArg List.length hS4
  have hl5 := congrArg List.length hS5
  have hl6 := congrArg List.length hS6
  have hl7 := congrArg List.length hS7
  have hl8 := congrArg List.length hS8
  simp only [List.eraseIdx_cons_succ, List.length_cons] at hl4 hl5 hl6 hl7 hl8 e2 e3
  exact ⟨_, _, mkSt_congr (by omega) rfl, by omega⟩

private theorem group3_len {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script tag87Group3 (mkSt S n pc pb) st') :
    ∃ S' pc', st' = mkSt S' (n + 22) pc' pb ∧ S'.length + 7 = S.length := by
  obtain ⟨st1, st2, st3, st4, st5, st6, st7, st8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    split_group3.mp hrun
  obtain ⟨x5, hx5, rfl⟩ := fixedRoll87_inv (by omega) h1
  obtain ⟨x6, hx6, rfl⟩ := fixedRoll87_inv (by omega) h2
  obtain ⟨x7, hx7, rfl⟩ := fixedRoll87_inv (by omega) h3
  rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
  t87_simp [] at h4
  obtain ⟨-, -, rfl⟩ := h4
  obtain ⟨y7, R4, w7, X7, H7, hS4, -, hX7, -, -, -, rfl⟩ := openCheck87_inv (by omega) (by omega) h5
  obtain ⟨y6, R5, w6, X6, H6, hS5, -, hX6, -, -, -, rfl⟩ := openCheck87_inv (by omega) (by omega) h6
  obtain ⟨y5, R6, w5, X5, H5, hS6, -, hX5, -, -, -, rfl⟩ := openCheck87_inv (by omega) (by omega) h7
  obtain ⟨yt, R7, wt, Xt, tag1, hS7, -, hXt, htag1, -, rfl⟩ := tagCheck87_inv (by omega) (by omega) h8
  obtain ⟨z0, z1, R8, _, _, hS8, -, -, rfl⟩ := subAbs87_inv h9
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
  exact ⟨_, _, mkSt_congr (by omega) rfl, by simp only [List.length_cons]; omega⟩

private theorem group4_len {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script tag87Group4 (mkSt S n pc pb) st') :
    119 ≤ S.length ∧ ∃ S' pc', st' = mkSt S' (n + 5) pc' pb ∧ S'.length + 2 = S.length := by
  obtain ⟨st1, h1, h2⟩ := split_group4.mp hrun
  obtain ⟨x8, hx8, rfl⟩ := fixedRoll87_inv (by omega) h1
  obtain ⟨y8, R8, w8, X8, H8, hS8, -, hX8, hH8, -, -, rfl⟩ :=
    openCheck87_inv (by omega) (by omega) h2
  have e1 := length_eraseIdx_of_getElem? hx8
  have e2 := length_eraseIdx_of_getElem? hX8
  have hlt := (List.getElem?_eq_some_iff.mp hH8).1
  have hl8 := congrArg List.length hS8
  simp only [List.length_cons] at hl8
  exact ⟨by omega, _, _, mkSt_congr (by omega) rfl, by omega⟩

private theorem tagCheck87_len {dTag : ℕ} (hlo : 1 ≤ dTag) (hhi : dTag < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tag87TagCheck dTag) (mkSt S n pc pb) st') :
    ∃ S' pc', st' = mkSt S' (n + 4) pc' pb ∧ S'.length + 3 = S.length := by
  obtain ⟨y, R, d, X, tag, rfl, -, hX, htag, -, rfl⟩ := tagCheck87_inv hlo hhi hrun
  have e1 := length_eraseIdx_of_getElem? hX
  have e2 := length_eraseIdx_of_getElem? htag
  exact ⟨_, _, rfl, by simp only [List.length_cons]; omega⟩

theorem tag87_pick_len : Tag87PickLen := by
  intro ops ver script S n pc pb st' hrun
  have hpc := hrun.pc
  obtain ⟨st1, st2, st3, st4, st5, st6, hg1, hg2, hg3, hg4, ht2, ht3, ht4⟩ :=
    split_pickPhase87.mp hrun
  obtain ⟨S1, pc1, rfl, hl1⟩ := group1_len hg1
  obtain ⟨S2, pc2, rfl, hl2⟩ := group2_len hg2
  obtain ⟨S3, pc3, rfl, hl3⟩ := group3_len hg3
  obtain ⟨h119, S4, pc4, rfl, hl4⟩ := group4_len hg4
  obtain ⟨S5, pc5, rfl, hl5⟩ := tagCheck87_len (by omega) (by omega) ht2
  obtain ⟨S6, pc6, rfl, hl6⟩ := tagCheck87_len (by omega) (by omega) ht3
  obtain ⟨S7, pc7, rfl, hl7⟩ := tagCheck87_len (by omega) (by omega) ht4
  exact ⟨by omega, S7, mkSt_congr (by omega) hpc, by omega⟩

private theorem tag87GateSegment_len {limits : Fin 9 → ℕ} (hlim : Tag87LimitsValid limits)
    (i : Fin 9) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tag87GateSegment limits i) (mkSt S n pc pb) st') :
    let dDrop := 2 * tag87GateDrops limits i + (if i.val < 8 then 0 else tag87GatePool limits i)
    dDrop ≤ S.length ∧
    ∃ pb', st' = mkSt (S.drop dDrop)
      (n + tag87GateDrops limits i + 7 + (if i.val < 8 then 0 else tag87GatePool limits i / 2) + 1)
      (pc + (tag87GateSegment limits i).size) pb' := by
  have hpc := hrun.pc
  have hi := hlim.1 i
  have hpDrop : Parses (segwitDropPool (2 * tag87GateDrops limits i)) := ⟨_, parse_dropPool _⟩
  have hpGate : Parses (starGate (tag87GateSigmaFirst limits i)
      (tag87GateDepthSigma limits i) (tag87GateDepthT limits i) (tag87GateDepthA limits i)) :=
    parses_starGate hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have hpSep : Parses (ByteArray.mk #[OP_CODESEPARATOR]) :=
    parses_ops [OP_CODESEPARATOR] (by decide)
  unfold tag87GateSegment at hrun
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
    have hpDrop2 : Parses (segwitDropPool (tag87GatePool limits i)) := ⟨_, parse_dropPool _⟩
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
    have hrem : tag87GatePool limits i % 2 = 0 := hi.2.1
    rw [List.length_drop] at hlen2
    refine ⟨by omega, _, by rw [List.drop_drop]; exact mkSt_eq rfl (by omega) hpc rfl⟩

/-- Running `tag87GatesFrom limits 0` drops exactly `70` items from the top of the stack and
consumes `107` ops (`35` `OP_2DROP`s + `63` gate ops + `9` `OP_CODESEPARATOR`s). -/
theorem tag87GatesFrom_len {limits : Fin 9 → ℕ} (hlim : Tag87LimitsValid limits)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tag87GatesFrom limits 0) (mkSt S n pc pb) st') :
    70 ≤ S.length ∧
    ∃ pb', st' = mkSt (S.drop 70) (n + 107) (pc + (tag87GatesFrom limits 0).size) pb' := by
  have hpc := hrun.pc
  have hfilt : (List.finRange 9).filter (fun i => decide (0 ≤ i.val) && decide (i.val < 9)) =
      List.finRange 9 := by decide
  have hpar : ∀ s ∈ (List.finRange 9).map (tag87GateSegment limits), Parses s := by
    intro s hs; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs; exact parses_tag87GateSegment hlim i
  have h0 : tag87GatesFrom limits 0 = concatBytes ((List.finRange 9).map (tag87GateSegment limits)) := by
    unfold tag87GatesFrom tag87GatesRange; rw [hfilt]
  rw [h0] at hrun
  let remPool : ℕ → ℕ := fun k =>
    if h : k = 0 then 70
    else if h8 : k < 9 then tag87GatePool limits ⟨k - 1, by omega⟩
    else 0
  have hrem_even : ∀ k ≤ 9, remPool k % 2 = 0 ∧ remPool k ≤ 70 := by
    intro k hk
    dsimp only [remPool]
    split_ifs with h0' h8'
    · exact ⟨by decide, le_rfl⟩
    · have := hlim.1 ⟨k - 1, by omega⟩
      have hle : tag87GatePool limits ⟨k - 1, by omega⟩ ≤ 70 := by
        have hmono : ∀ m (hm : m < 9), tag87GatePool limits ⟨m, hm⟩ ≤ 70 := by
          intro m
          induction m with
          | zero => intro hm; exact (hlim.1 ⟨0, hm⟩).1
          | succ m ih =>
            intro hm
            have hstep := (hlim.1 ⟨m + 1, hm⟩).1
            simp only [tag87GatePrevPool, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceDIte, Nat.add_sub_cancel] at hstep
            exact le_trans hstep (ih (by omega))
        exact hmono (k - 1) (by omega)
      exact ⟨this.2.1, hle⟩
    · exact ⟨by decide, by decide⟩
  have key := runs_concat_inv (ops := ops) (ver := ver) (script := script) hpar
    (fun k st => ∃ (hk : k ≤ 9) (pc' pb' : ℕ),
      70 - remPool k ≤ S.length ∧
      st = mkSt (S.drop (70 - remPool k)) (n + (70 - remPool k) / 2 + 8 * k) pc' pb')
    (by
      intro k hk st1 st2 ⟨_, pc1, pb1, hlen1, hst1⟩ hr
      subst hst1
      have hk' : k < 9 := by simpa using hk
      rw [List.getElem_map, getElem_finRange' hk'] at hr
      obtain ⟨hlen2, pb2, rfl⟩ := tag87GateSegment_len hlim ⟨k, hk'⟩ hr
      have hprev : tag87GatePrevPool limits ⟨k, hk'⟩ = remPool k := by
        unfold tag87GatePrevPool remPool; split_ifs <;> rfl
      have hi := hlim.1 ⟨k, hk'⟩
      obtain ⟨hprev_even, hprev_le⟩ := hrem_even k (by omega)
      have hpool_even := hi.2.1
      have hpool_le : tag87GatePool limits ⟨k, hk'⟩ ≤ remPool k := hprev ▸ hi.1
      have hdrops : 2 * tag87GateDrops limits ⟨k, hk'⟩ = remPool k - tag87GatePool limits ⟨k, hk'⟩ := by
        unfold tag87GateDrops; rw [hprev]; omega
      have hdrops' : tag87GateDrops limits ⟨k, hk'⟩ = (remPool k - tag87GatePool limits ⟨k, hk'⟩) / 2 := by
        unfold tag87GateDrops; rw [hprev]
      rw [List.length_drop] at hlen2
      dsimp only at hlen2
      have hnext : remPool (k + 1) =
          if k < 8 then tag87GatePool limits ⟨k, hk'⟩ else 0 := by
        dsimp only [remPool]
        by_cases hk8 : k < 8
        · simp [hk8, show k + 1 < 9 by omega]
        · simp [hk8, show ¬ (k + 1 < 9) by omega]
      have htotDrop :
          (70 - remPool k) + (2 * tag87GateDrops limits ⟨k, hk'⟩ +
            if k < 8 then 0 else tag87GatePool limits ⟨k, hk'⟩) =
          70 - remPool (k + 1) := by
        rw [hdrops, hnext]
        by_cases hk8 : k < 8 <;> simp only [hk8, ↓reduceIte] <;> omega
      have htotOps :
          (70 - remPool k) / 2 + 8 * k + tag87GateDrops limits ⟨k, hk'⟩ + 7 +
            (if k < 8 then 0 else tag87GatePool limits ⟨k, hk'⟩ / 2) + 1 =
          (70 - remPool (k + 1)) / 2 + 8 * (k + 1) := by
        rw [hdrops', hnext]
        by_cases hk8 : k < 8 <;> simp only [hk8, ↓reduceIte] <;> omega
      refine ⟨by omega, pc1 + (tag87GateSegment limits ⟨k, hk'⟩).size, pb2,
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

/-- Any accepting run of `tag87Script` leaving a single stack item `[top]` forces `w.length = 53`
unconditionally. -/
theorem tag87_run_witness_len {coms : Fin 84 → ByteArray} {pub pad : ByteArray}
    {limits : Fin 9 → ℕ}
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    {w : List ByteArray} {n pc pb : ℕ} {st : ExecState} {top : ByteArray}
    (hrun : Runs ops ver script (tag87Script coms pub pad limits) (mkSt w n pc pb) st)
    (hstk : st.stack = [top]) :
    w.length = 53 := by
  rw [tag87_run_phases hc hpub hpad hlim] at hrun
  obtain ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩ := hrun
  obtain ⟨ownerSig, R1, rfl, -, -, -, rfl⟩ := (runs_starOwnerPrefix_iff hpub).mp hA
  obtain ⟨-, -, rfl⟩ := (runs_tag87PushComs_iff hc).mp hB
  obtain ⟨h136, S3, rfl, hlen3⟩ := tag87_pick_len ops ver script _ _ _ _ _ hC
  obtain ⟨h70, pb4, rfl⟩ := tag87GatesFrom_len hlim hD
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
  have hS4len : (S3.drop 70).length = 23 + ns := by
    rw [hS4eq, hS_e1eq, hS_e2eq]
    simp only [List.append_nil, List.length_append, List.length_cons, hpreLen, hkeysLen, hsigsLen,
      hpostLen]
    omega
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_drop,
    List.length_cons] at h136 hlen3 hS4len ⊢
  omega

/-! ### Section 4: Ghost-pool helpers and out-of-pool exclusion (`tag87_pick_sound`) -/

private theorem ghost_var_roll_87 {coms : Fin 84 → ByteArray} {U T : List ByteArray}
    {pool : List (Fin 84)} {d : ℕ} {X : ByteArray}
    (hU : ∀ u ∈ U, u.size ≤ 4)
    (hX : (U ++ pool.map coms ++ T)[d]? = some X)
    (hXsz : X.size = 20) :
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

private theorem var_roll_three_way87 {coms : Fin 84 → ByteArray} {P T : List ByteArray}
    {pool : List (Fin 84)} {d : ℕ} {X : ByteArray}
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

private theorem decodeNum_pool_head_ne87 {coms : Fin 84 → ByteArray} {pool : List (Fin 84)}
    {T : List ByteArray} {y : ByteArray} {a : ℤ}
    (hcoms : ∀ j, (coms j).size = 20)
    (hy : (pool.map coms ++ T)[0]? = some y) (hpos : 0 < pool.length)
    (hd : decodeNum y = some a) : False := by
  have h0 : 0 < (pool.map coms).length := by simp; omega
  rw [List.getElem?_append_left h0, List.getElem?_map, List.getElem?_eq_getElem hpos] at hy
  have hyeq : coms pool[0] = y := Option.some.inj hy
  have h4 := decodeNum_size_le_four hd
  have h20 := hcoms pool[0]
  rw [hyeq] at h20
  omega

private theorem squeeze4_87 {a b c d e : ℕ}
    (ha : a - 1 ≤ b) (hb : b ≤ a) (hc : b - 1 ≤ c) (hd : c ≤ b)
    (he : c - 1 ≤ d) (hf : d ≤ c) (hg : d - 1 ≤ e) (hh : e ≤ d)
    (hstart : a = e + 4) :
    b = e + 3 ∧ c = e + 2 ∧ d = e + 1 := by omega

private theorem bounds4_87 {a b c d e : ℕ}
    (ha : a - 1 ≤ b) (hb : b ≤ a) (hc : b - 1 ≤ c) (hd : c ≤ b)
    (he : c - 1 ≤ d) (hf : d ≤ c) (hg : d - 1 ≤ e) (hh : e ≤ d) :
    a - 4 ≤ e ∧ e ≤ a := by omega

/-- `starHub 0 15 3 pad` + SegWit v0 `CLEANSTACK` forces `m = 15` (`cmsv_cleanstack_forces_m_eq_n`),
so the top stack element `keys[0]` MUST pass `checkSig` and therefore cannot be a 20-byte pool
commitment. -/
private theorem starHub87_top_not_size20 {pad : ByteArray} (hpad : pad.size ≤ MAX_PUSH)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState} {top c : ByteArray}
    (hSlen : S.length = 38)
    (hrun : Runs ops ver script (starHub 0 15 3 pad) (mkSt S n pc pb) st')
    (hclean : st'.stack = [top]) (htrue : castToBool top = true)
    (htop : S[0]? = some c) (hc : c.size = 20) : False := by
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
  rw [isValidPubkey_eq_false_of_size_20 hc] at hvalid
  cases hvalid

private theorem encodeNum_absDiff_size_le_four87 {a b : ℕ}
    (ha : a ≤ MAX_STACK) (hb : b ≤ MAX_STACK) :
    (encodeNum (((a : ℤ) - b).natAbs : ℤ)).size ≤ 4 ∧
    decodeNum (encodeNum (((a : ℤ) - b).natAbs : ℤ)) = some (((a : ℤ) - b).natAbs : ℤ) := by
  have hlt : ((a : ℤ) - b).natAbs < 2 ^ 31 := by
    have : MAX_STACK = 1000 := rfl; omega
  have hdec := decodeNum_encodeNum_nat hlt
  exact ⟨decodeNum_size_le_four hdec, hdec⟩

/-- Number of items of `size ≤ 4` in a prefix list `P`. -/
private def goodCnt87 (L : List ByteArray) : ℕ :=
  (L.filter fun b => decide (b.size ≤ 4)).length

private theorem goodCnt87_cons_le4 {y : ByteArray} {L : List ByteArray} (hy : y.size ≤ 4) :
    goodCnt87 (y :: L) = goodCnt87 L + 1 := by
  simp [goodCnt87, hy]

private theorem goodCnt87_cons_le (y : ByteArray) (L : List ByteArray) :
    goodCnt87 (y :: L) ≤ goodCnt87 L + 1 := by
  simp only [goodCnt87, List.filter_cons]
  split_ifs <;> simp

private theorem goodCnt87_eraseIdx_le (L : List ByteArray) (i : ℕ) :
    goodCnt87 (L.eraseIdx i) ≤ goodCnt87 L := by
  induction L generalizing i with
  | nil => simp [goodCnt87]
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [List.eraseIdx_cons_zero, goodCnt87, List.filter_cons]
      split_ifs <;> simp
    | succ j =>
      simp only [List.eraseIdx_cons_succ, goodCnt87, List.filter_cons]
      have hrec := ih j
      dsimp only [goodCnt87] at hrec
      split_ifs <;> simp <;> omega

private theorem goodCnt87_open_step {coms : Fin 84 → ByteArray} (hcoms : ∀ j, (coms j).size = 20)
    {dP : ℕ} (hlo : 1 ≤ dP) (hhi : dP < 2 ^ 31)
    {P T : List ByteArray} {p : List (Fin 84)} {n pc pb : ℕ} {stN : ExecState}
    (hpos : 0 < p.length)
    (hr : Runs ops ver script (tag87OpenCheck dP) (mkSt (P ++ p.map coms ++ T) n pc pb) stN) :
    ∃ (y : ByteArray) (P' P'' : List ByteArray) (p' : List (Fin 84)) (T' : List ByteArray),
      P = y :: P' ∧ y.size ≤ 4 ∧
      goodCnt87 P'' ≤ goodCnt87 P' ∧ P''.length ≤ P'.length ∧
      p.length - 1 ≤ p'.length ∧ p'.length ≤ p.length ∧
      stN = mkSt (P'' ++ p'.map coms ++ T') (n + 4) (pc + (tag87OpenCheck dP).size) pb := by
  obtain ⟨y, R, d, X, H, hSeq, hd, hX, -, -, -, rfl⟩ := openCheck87_inv hlo hhi hr
  cases P with
  | nil => exfalso; exact decodeNum_pool_head_ne87 hcoms (by rw [List.nil_append] at hSeq; rw [hSeq]; rfl) hpos hd
  | cons y0 P' =>
    simp only [List.cons_append, List.cons.injEq] at hSeq
    obtain ⟨rfl, rfl⟩ := hSeq
    have hy : y0.size ≤ 4 := decodeNum_size_le_four hd
    rcases var_roll_three_way87 hX with ⟨hlt, her⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
    · exact ⟨y0, P', P'.eraseIdx d, p, T, rfl, hy, goodCnt87_eraseIdx_le P' d,
        List.length_eraseIdx_le _ _, by omega, le_rfl, by rw [her]⟩
    · have hl : (p.eraseIdx k).length = p.length - 1 := by simp [List.length_eraseIdx, hk]
      exact ⟨y0, P', P', p.eraseIdx k, T, rfl, hy, le_rfl, le_rfl, by omega, by omega, by rw [her]⟩
    · exact ⟨y0, P', P', p, _, rfl, hy, le_rfl, le_rfl, by omega, le_rfl, by rw [her]⟩

private theorem goodCnt87_tag_step {coms : Fin 84 → ByteArray} (hcoms : ∀ j, (coms j).size = 20)
    {dT : ℕ} (hlo : 1 ≤ dT) (hhi : dT < 2 ^ 31)
    {P T : List ByteArray} {p : List (Fin 84)} {n pc pb : ℕ} {stN : ExecState}
    (hpos : 2 ≤ p.length) (hP : P.length ≤ dT)
    (hr : Runs ops ver script (tag87TagCheck dT) (mkSt (P ++ p.map coms ++ T) n pc pb) stN) :
    ∃ (y : ByteArray) (P' P'' : List ByteArray) (p' : List (Fin 84)) (T' : List ByteArray),
      P = y :: P' ∧ y.size ≤ 4 ∧
      goodCnt87 P'' ≤ goodCnt87 P' ∧ P''.length ≤ P'.length ∧
      p.length - 2 ≤ p'.length ∧ p'.length ≤ p.length ∧
      stN = mkSt (P'' ++ p'.map coms ++ T') (n + 4) (pc + (tag87TagCheck dT).size) pb := by
  obtain ⟨y, R, d, X, tag, hSeq, hd, hX, htag, -, rfl⟩ := tagCheck87_inv hlo hhi hr
  cases P with
  | nil => exfalso; exact decodeNum_pool_head_ne87 hcoms (by rw [List.nil_append] at hSeq; rw [hSeq]; rfl) (by omega) hd
  | cons y0 P' =>
    simp only [List.cons_append, List.cons.injEq] at hSeq
    obtain ⟨rfl, rfl⟩ := hSeq
    have hy : y0.size ≤ 4 := decodeNum_size_le_four hd
    have hP' : P'.length ≤ dT - 1 := by simp at hP; omega
    have hfinish_tag : ∀ {Pa Ta : List ByteArray} {pa : List (Fin 84)},
        Pa.length ≤ dT - 1 → pa.length ≤ p.length → p.length - 1 ≤ pa.length →
        (Pa ++ pa.map coms ++ Ta)[dT - 1]? = some tag →
        ∃ (pb' : List (Fin 84)) (Tb' : List ByteArray), p.length - 2 ≤ pb'.length ∧ pb'.length ≤ p.length ∧
          (Pa ++ pa.map coms ++ Ta).eraseIdx (dT - 1) = Pa ++ pb'.map coms ++ Tb' := by
      intro Pa Ta pa hPa hpa_hi hpa_lo hgt
      rcases var_roll_three_way87 hgt with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · omega
      · have hl : (pa.eraseIdx k).length = pa.length - 1 := by simp [List.length_eraseIdx, hk]
        exact ⟨pa.eraseIdx k, Ta, by omega, by omega, her⟩
      · exact ⟨pa, _, by omega, by omega, her⟩
    rcases var_roll_three_way87 hX with ⟨hlt, her⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
    · rw [her] at htag ⊢
      have hPa : (P'.eraseIdx d).length ≤ dT - 1 := le_trans (List.length_eraseIdx_le _ _) hP'
      obtain ⟨pb', Tb', hlo', hhi', her2⟩ := hfinish_tag hPa le_rfl (by omega) htag
      rw [her2]
      exact ⟨y0, P', P'.eraseIdx d, pb', Tb', rfl, hy, goodCnt87_eraseIdx_le P' d,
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

/-- Suffix contradiction from Group 4: if `goodCnt87 P ≤ 1`, `P.length ≤ 3`, and `60 ≤ p.length`,
then executing `tag87Group4`, `tag87TagCheck 80`, and `tag87TagCheck 78` is impossible. -/
private theorem goodCnt87_suffix_from_g4 {coms : Fin 84 → ByteArray}
    (hcoms : ∀ j, (coms j).size = 20)
    {P T : List ByteArray} {p : List (Fin 84)} {n pc pb : ℕ} {s4 s5 s6 : ExecState}
    (hgood : goodCnt87 P ≤ 1) (hPlen : P.length ≤ 3) (hp : 60 ≤ p.length)
    (hg4 : Runs ops ver script tag87Group4 (mkSt (P ++ p.map coms ++ T) n pc pb) s4)
    (ht2 : Runs ops ver script (tag87TagCheck 80) s4 s5)
    (ht3 : Runs ops ver script (tag87TagCheck 78) s5 s6) : False := by
  obtain ⟨sf1, hfr1, hfr2⟩ := split_group4.mp hg4
  obtain ⟨x8, hx8, rfl⟩ := fixedRoll87_inv (by omega) hfr1
  have hfr1_res : ∃ p1 : List (Fin 84), ∃ T1 : List ByteArray,
      p.length - 1 ≤ p1.length ∧
      (P ++ p.map coms ++ T).eraseIdx 77 = P ++ p1.map coms ++ T1 := by
    rcases var_roll_three_way87 hx8 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
    · omega
    · exact ⟨p.eraseIdx k, T, by simp [List.length_eraseIdx, hk], her⟩
    · exact ⟨p, _, by omega, her⟩
  obtain ⟨p1, T1, hp1_lo, her8⟩ := hfr1_res
  rw [her8] at hfr2
  have hsf1_eq : x8 :: (P ++ p1.map coms ++ T1) = (x8 :: P) ++ p1.map coms ++ T1 := rfl
  rw [hsf1_eq] at hfr2
  obtain ⟨y8, P1', P1, p2, T2, hP1, hy8, hg1, hl1, hp2_lo, -, rfl⟩ :=
    goodCnt87_open_step hcoms (by omega) (by omega) (by omega) hfr2
  simp only [List.cons.injEq] at hP1
  obtain ⟨rfl, rfl⟩ := hP1
  obtain ⟨yt2, Pt2', Pt2, p3, T3, hPt2, hyt2, hgt2, hlt2, hp3_lo, -, rfl⟩ :=
    goodCnt87_tag_step hcoms (by omega) (by omega) (by omega) (by omega) ht2
  rw [hPt2, goodCnt87_cons_le4 hyt2] at hg1
  have hPt2_good : goodCnt87 Pt2 = 0 := by omega
  have hPt2_len : Pt2.length ≤ 78 := by
    rw [hPt2] at hl1; simp only [List.length_cons] at hl1; omega
  obtain ⟨yt3, Pt3', _, _, _, hPt3, hyt3, -, -, -, -, -⟩ :=
    goodCnt87_tag_step hcoms (by omega) (by omega) (by omega) hPt2_len ht3
  rw [hPt3, goodCnt87_cons_le4 hyt3] at hPt2_good
  omega

/-- Suffix contradiction from Group 3: if `goodCnt87 P = 0`, `P.length ≤ 2`, and `70 ≤ p.length`,
then executing `tag87Group3`, `tag87Group4`, `tag87TagCheck 80`, and `tag87TagCheck 78` is
impossible. -/
private theorem goodCnt87_suffix_from_g3 {coms : Fin 84 → ByteArray}
    (hcoms : ∀ j, (coms j).size = 20)
    {P T : List ByteArray} {p : List (Fin 84)} {n pc pb : ℕ} {s3 s4 s5 s6 : ExecState}
    (hgood : goodCnt87 P = 0) (hPlen : P.length ≤ 2) (hp : 70 ≤ p.length)
    (hg3 : Runs ops ver script tag87Group3 (mkSt (P ++ p.map coms ++ T) n pc pb) s3)
    (hg4 : Runs ops ver script tag87Group4 s3 s4)
    (ht2 : Runs ops ver script (tag87TagCheck 80) s4 s5)
    (ht3 : Runs ops ver script (tag87TagCheck 78) s5 s6) : False := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    split_group3.mp hg3
  obtain ⟨x5, hx5, rfl⟩ := fixedRoll87_inv (by omega) h1
  have hr1_res : ∃ pa : List (Fin 84), ∃ Ta : List ByteArray, p.length - 1 ≤ pa.length ∧
      (P ++ p.map coms ++ T).eraseIdx 80 = P ++ pa.map coms ++ Ta := by
    rcases var_roll_three_way87 hx5 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
    · omega
    · exact ⟨p.eraseIdx k, T, by simp [List.length_eraseIdx, hk], her⟩
    · exact ⟨p, _, by omega, her⟩
  obtain ⟨pa, Ta, hpa_lo, her1⟩ := hr1_res
  rw [her1] at h2
  have hS1_eq : x5 :: (P ++ pa.map coms ++ Ta) = (x5 :: P) ++ pa.map coms ++ Ta := rfl
  rw [hS1_eq] at h2
  obtain ⟨x6, hx6, rfl⟩ := fixedRoll87_inv (by omega) h2
  have hr2_res : ∃ pb' : List (Fin 84), ∃ Tb : List ByteArray, pa.length - 1 ≤ pb'.length ∧
      ((x5 :: P) ++ pa.map coms ++ Ta).eraseIdx 81 = (x5 :: P) ++ pb'.map coms ++ Tb := by
    rcases var_roll_three_way87 hx6 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
    · simp at hlt; omega
    · exact ⟨pa.eraseIdx k, Ta, by simp [List.length_eraseIdx, hk], her⟩
    · exact ⟨pa, _, by omega, her⟩
  obtain ⟨pb', Tb, hpb_lo, her2⟩ := hr2_res
  rw [her2] at h3
  have hS2_eq : x6 :: ((x5 :: P) ++ pb'.map coms ++ Tb) = (x6 :: x5 :: P) ++ pb'.map coms ++ Tb := rfl
  rw [hS2_eq] at h3
  obtain ⟨x7, hx7, rfl⟩ := fixedRoll87_inv (by omega) h3
  have hr3_res : ∃ pc' : List (Fin 84), ∃ Tc : List ByteArray, pb'.length - 1 ≤ pc'.length ∧
      ((x6 :: x5 :: P) ++ pb'.map coms ++ Tb).eraseIdx 82 = (x6 :: x5 :: P) ++ pc'.map coms ++ Tc := by
    rcases var_roll_three_way87 hx7 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
    · simp at hlt; omega
    · exact ⟨pb'.eraseIdx k, Tb, by simp [List.length_eraseIdx, hk], her⟩
    · exact ⟨pb', _, by omega, her⟩
  obtain ⟨pc', Tc, hpc_lo, her3⟩ := hr3_res
  rw [her3] at h4
  rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
  t87_simp [] at h4
  obtain ⟨-, -, rfl⟩ := h4
  have hS4_eq : x7 :: x6 :: x5 :: x7 :: x6 :: x5 :: (P ++ pc'.map coms ++ Tc) =
      (x7 :: x6 :: x5 :: x7 :: x6 :: x5 :: P) ++ pc'.map coms ++ Tc := rfl
  rw [hS4_eq] at h5
  obtain ⟨y1, P1', P1, p1, T1, hP0, hy1, hg1, hl1, hp1_lo, -, rfl⟩ :=
    goodCnt87_open_step hcoms (by omega) (by omega) (by omega) h5
  simp only [List.cons.injEq] at hP0
  obtain ⟨rfl, rfl⟩ := hP0
  obtain ⟨y2, P2', P2, p2, T2, hP1, hy2, hg2, hl2, hp2_lo, -, rfl⟩ :=
    goodCnt87_open_step hcoms (by omega) (by omega) (by omega) h6
  obtain ⟨y3, P3', P3, p3, T3, hP2, hy3, hg3', hl3, hp3_lo, -, rfl⟩ :=
    goodCnt87_open_step hcoms (by omega) (by omega) (by omega) h7
  have hP3_len : P3.length ≤ 85 := by
    have h1' : P1.length ≤ 7 := by simp at hl1; omega
    rw [hP1] at h1'; simp only [List.length_cons] at h1'
    have h2' : P2.length ≤ 6 := by omega
    rw [hP2] at h2'; simp only [List.length_cons] at h2'
    omega
  obtain ⟨y4, P4', P4, p4, T4, hP3, hy4, hg4', hl4, hp4_lo, -, rfl⟩ :=
    goodCnt87_tag_step hcoms (by omega) (by omega) (by omega) hP3_len h8
  obtain ⟨z0, z1, Rsa, a, b, hSsa, hz0, hz1, rfl⟩ := subAbs87_inv h9
  rcases P4 with _ | ⟨a0, _ | ⟨a1, restP4⟩⟩
  · exact decodeNum_pool_head_ne87 hcoms (by rw [List.nil_append] at hSsa; rw [hSsa]; rfl) (by omega) hz0
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
    exact decodeNum_pool_head_ne87 hcoms (by rw [hSsa.2]; rfl) (by omega) hz1
  · simp only [List.cons_append, List.cons.injEq] at hSsa
    obtain ⟨rfl, rfl, rfl⟩ := hSsa
    have hg0 : goodCnt87 (x6 :: x5 :: x7 :: x6 :: x5 :: P) ≤ 5 := by
      have c1 := goodCnt87_cons_le x6 (x5 :: x7 :: x6 :: x5 :: P)
      have c2 := goodCnt87_cons_le x5 (x7 :: x6 :: x5 :: P)
      have c3 := goodCnt87_cons_le x7 (x6 :: x5 :: P)
      have c4 := goodCnt87_cons_le x6 (x5 :: P)
      have c5 := goodCnt87_cons_le x5 P
      omega
    rw [hP1, goodCnt87_cons_le4 hy2] at hg1
    rw [hP2, goodCnt87_cons_le4 hy3] at hg2
    rw [hP3, goodCnt87_cons_le4 hy4] at hg3'
    rw [goodCnt87_cons_le4 (decodeNum_size_le_four hz0),
      goodCnt87_cons_le4 (decodeNum_size_le_four hz1)] at hg4'
    have hrest_good : goodCnt87 restP4 = 0 := by omega
    have hrest_len : restP4.length ≤ 2 := by
      have h1' : P1.length ≤ 7 := by simp at hl1; omega
      rw [hP1] at h1'; simp only [List.length_cons] at h1'
      have h2' : P2.length ≤ 6 := by omega
      rw [hP2] at h2'; simp only [List.length_cons] at h2'
      have h3' : P3.length ≤ 5 := by omega
      rw [hP3] at h3'; simp only [List.length_cons] at h3'
      simp only [List.length_cons] at hl4; omega
    set U3 := encodeNum (((b - a).natAbs : ℕ) : ℤ) :: restP4
    have hU3_good : goodCnt87 U3 ≤ 1 := by
      dsimp only [U3]
      have := goodCnt87_cons_le (encodeNum (((b - a).natAbs : ℕ) : ℤ)) restP4; omega
    have hU3_len : U3.length ≤ 3 := by dsimp [U3]; simp; omega
    have hU3_eq : encodeNum (((b - a).natAbs : ℕ) : ℤ) :: (restP4 ++ p4.map coms ++ T4) =
        U3 ++ p4.map coms ++ T4 := rfl
    rw [hU3_eq] at hg4
    exact goodCnt87_suffix_from_g4 hcoms hU3_good hU3_len (by omega) hg4 ht2 ht3

/-- One clean variable-roll open step on `y :: U ++ pool.map coms ++ T` where `∀ u ∈ U, u.size ≤ 4`. -/
private theorem ghost_open87_clean {coms : Fin 84 → ByteArray}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    {dPick : ℕ} (hlo : 1 ≤ dPick) (hhi : dPick < 2 ^ 31)
    {y : ByteArray} {U T : List ByteArray} {pool : List (Fin 84)} {n pc pb : ℕ} {st' : ExecState}
    (hU : ∀ u ∈ U, u.size ≤ 4)
    (hrun : Runs ops ver script (tag87OpenCheck dPick)
      (mkSt ((y :: U) ++ pool.map coms ++ T) n pc pb) st') :
    ∃ d : ℕ, ∃ H, ∃ pool' : List (Fin 84), ∃ T' : List ByteArray,
      decodeNum y = some (d : ℤ) ∧ d ≤ MAX_STACK ∧
      pool.length - 1 ≤ pool'.length ∧ pool'.length ≤ pool.length ∧
      st' = mkSt (U ++ pool'.map coms ++ T') (n + 4) (pc + (tag87OpenCheck dPick).size) pb ∧
      (pool'.length = pool.length - 1 → 0 < pool.length →
        ∃ idx : ℕ, ∃ hk : idx < pool.length,
          d = U.length + idx ∧ pool' = pool.eraseIdx idx ∧ T' = T ∧
          (U.length + (pool.length - 1) ≤ dPick - 1 →
            T[dPick - 1 - (U.length + (pool.length - 1))]? = some H) ∧
          ops.hash160 H = coms pool[idx]) := by
  obtain ⟨y0, R, d, X, H, hSeq, hd, hX, hH, hHash, hRlen, rfl⟩ := openCheck87_inv hlo hhi hrun
  simp only [List.cons_append, List.cons.injEq] at hSeq
  obtain ⟨rfl, rfl⟩ := hSeq
  have hXsz : X.size = 20 := by rw [← hHash]; exact hripe (ops.sha256 H)
  have hd_lt : d ≤ MAX_STACK := by have := (List.getElem?_eq_some_iff.mp hX).1; omega
  obtain ⟨-, hvar⟩ := ghost_var_roll_87 hU hX hXsz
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

/-- One clean variable-roll tag step on `y :: U ++ pool.map coms ++ T` where `∀ u ∈ U, u.size ≤ 4`
and `U.length + pool.length ≤ dTag - 1` (so the fixed `dTag ROLL` ALWAYS hits `T`, never `pool`). -/
private theorem ghost_tag87_clean {coms : Fin 84 → ByteArray}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    {dTag : ℕ} (hlo : 1 ≤ dTag) (hhi : dTag < 2 ^ 31)
    {y : ByteArray} {U T : List ByteArray} {pool : List (Fin 84)} {n pc pb : ℕ} {st' : ExecState}
    (hU : ∀ u ∈ U, u.size ≤ 4)
    (hm : U.length + pool.length ≤ dTag - 1)
    (hrun : Runs ops ver script (tag87TagCheck dTag)
      (mkSt ((y :: U) ++ pool.map coms ++ T) n pc pb) st') :
    ∃ d : ℕ, ∃ tag, ∃ pool' : List (Fin 84), ∃ T' : List ByteArray,
      decodeNum y = some (d : ℤ) ∧
      pool.length - 1 ≤ pool'.length ∧ pool'.length ≤ pool.length ∧
      st' = mkSt (U ++ pool'.map coms ++ T') (n + 4) (pc + (tag87TagCheck dTag).size) pb ∧
      (pool'.length = pool.length - 1 → 0 < pool.length →
        ∃ idx : ℕ, ∃ hk : idx < pool.length,
          d = U.length + idx ∧ pool' = pool.eraseIdx idx ∧
          T[dTag - 1 - (U.length + (pool.length - 1))]? = some tag ∧
          T' = T.eraseIdx (dTag - 1 - (U.length + (pool.length - 1))) ∧
          ops.ripemd160 tag = coms pool[idx]) := by
  obtain ⟨y0, R, d, X, tag, hSeq, hd, hX, htag, hR, rfl⟩ := tagCheck87_inv hlo hhi hrun
  simp only [List.cons_append, List.cons.injEq] at hSeq
  obtain ⟨rfl, rfl⟩ := hSeq
  have hXsz : X.size = 20 := by rw [← hR]; exact hripe tag
  obtain ⟨-, hvar⟩ := ghost_var_roll_87 hU hX hXsz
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

/-- Deferred-tag clean step backed directly by `Tag87Certificates.tag87_fixed_tag_roll_never_touches_pool`
(the `m = 5` deferred-tag stack-margin certificate). -/
private theorem ghost_tag87_margin {coms : Fin 84 → ByteArray}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    (k : Fin 5)
    {y : ByteArray} {U T : List ByteArray} {pool : List (Fin 84)} {n pc pb : ℕ} {st' : ExecState}
    (hU : ∀ u ∈ U, u.size ≤ 4)
    (htop : U.length = tag87TagCheckTop k - 1)
    (hpool : pool.length ≤ tag87TagCheckPoolAfter k + 1 + k.val)
    (hrun : Runs ops ver script (tag87TagCheck (tag87TagCheckDepth k))
      (mkSt ((y :: U) ++ pool.map coms ++ T) n pc pb) st') :
    ∃ d : ℕ, ∃ tag, ∃ pool' : List (Fin 84), ∃ T' : List ByteArray,
      decodeNum y = some (d : ℤ) ∧
      pool.length - 1 ≤ pool'.length ∧ pool'.length ≤ pool.length ∧
      st' = mkSt (U ++ pool'.map coms ++ T') (n + 4)
        (pc + (tag87TagCheck (tag87TagCheckDepth k)).size) pb ∧
      (pool'.length = pool.length - 1 → 0 < pool.length →
        ∃ idx : ℕ, ∃ hk : idx < pool.length,
          d = U.length + idx ∧ pool' = pool.eraseIdx idx ∧
          T[tag87TagCheckDepth k - 1 - (U.length + (pool.length - 1))]? = some tag ∧
          T' = T.eraseIdx (tag87TagCheckDepth k - 1 - (U.length + (pool.length - 1))) ∧
          ops.ripemd160 tag = coms pool[idx]) := by
  have hpc := hrun.pc
  have hd_lt : tag87TagCheckDepth k < 2 ^ 31 := by fin_cases k <;> decide
  have htop_pos : 1 ≤ tag87TagCheckTop k := by fin_cases k <;> decide
  have hpar1 : Parses (ByteArray.mk #[OP_ROLL]) := parses_ops [OP_ROLL] (by decide)
  have hpar2 : Parses (encodeSmallInt (tag87TagCheckDepth k) ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num hd_lt).append (parses_ops [OP_ROLL] (by decide))
  have hpar3 : Parses (ByteArray.mk #[OP_RIPEMD160, OP_EQUALVERIFY]) :=
    parses_ops [OP_RIPEMD160, OP_EQUALVERIFY] (by decide)
  have hsplit : tag87TagCheck (tag87TagCheckDepth k) =
      (ByteArray.mk #[OP_ROLL] ++
        (encodeSmallInt (tag87TagCheckDepth k) ++ ByteArray.mk #[OP_ROLL])) ++
      ByteArray.mk #[OP_RIPEMD160, OP_EQUALVERIFY] := by
    unfold tag87TagCheck
    apply byteArray_eq_of_data_eq
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
    rfl
  rw [hsplit, Runs.append_iff (hpar1.append hpar2) hpar3] at hrun
  obtain ⟨st2, h12, h3⟩ := hrun
  rw [Runs.append_iff hpar1 hpar2] at h12
  obtain ⟨st1, h1, h2⟩ := h12
  rw [runs_iff_of_parse (parse_ops [OP_ROLL] (by decide))] at h1
  t87_simp [] at h1
  obtain ⟨d, hd, X, hX, -, -, rfl⟩ := h1
  -- Extract `X.size = 20` directly from `h2` + `h3` (`RIPEMD160` + `EQUALVERIFY`)
  obtain ⟨tag0, -, rfl⟩ := fixedRoll87_inv hd_lt h2
  have hd_pos : 1 ≤ tag87TagCheckDepth k := by fin_cases k <;> decide
  obtain ⟨dT', hdT'⟩ : ∃ dT', tag87TagCheckDepth k = dT' + 1 := ⟨tag87TagCheckDepth k - 1, by omega⟩
  rw [runs_iff_of_parse (parse_ops [OP_RIPEMD160, OP_EQUALVERIFY] (by decide))] at h3
  t87_simp [] at h3
  obtain ⟨-, -, X', restS, hconsX, hR, -, -, hst'⟩ := h3
  have hconsX' : X :: ((U ++ pool.map coms ++ T).eraseIdx d).eraseIdx dT' = X' :: restS := by
    rw [← List.eraseIdx_cons_succ, ← hdT']; exact hconsX
  obtain ⟨rfl, hrestS⟩ := List.cons.inj hconsX'
  have hXsz : X.size = 20 := by rw [← hR]; exact hripe tag0
  obtain ⟨-, hvar⟩ := ghost_var_roll_87 hU hX hXsz
  rcases hvar with ⟨idx, hk, hd_eq, hX_eq, her⟩ | ⟨-, -, her⟩
  · have hl : (pool.eraseIdx idx).length = pool.length - 1 := by simp [List.length_eraseIdx, hk]
    rw [her, List.append_assoc] at h2
    obtain ⟨tagItem, hpref_le, hgetT, hst2⟩ :=
      Tag87Certificates.tag87_fixed_tag_roll_never_touches_pool k
        (rolled := X) (topRest := U) (poolCur := (pool.eraseIdx idx).map coms) (belowCur := T)
        htop (by simp [hl]; omega) h2
    have hst2' := congrArg ExecState.stack hst2
    simp only [List.cons.injEq] at hst2'
    obtain ⟨htag_eq, hstack_eq⟩ := hst2'
    conv_lhs at hstack_eq => rw [hdT', List.eraseIdx_cons_succ]
    have hrest_eq : restS = U ++ (pool.eraseIdx idx).map coms ++
        T.eraseIdx (tag87TagCheckDepth k - 1 - (U.length + (pool.length - 1))) := by
      rw [← hrestS, her, List.append_assoc]
      have htail := (List.cons.inj hstack_eq).2
      rw [htail, List.length_map, hl, ← List.append_assoc]
      congr 2; omega
    have hidx_eq : tag87TagCheckDepth k - (1 + U.length + ((pool.eraseIdx idx).map coms).length) =
        tag87TagCheckDepth k - 1 - (U.length + (pool.length - 1)) := by
      rw [List.length_map, hl]; omega
    rw [hidx_eq] at hgetT
    refine ⟨d, tag0, pool.eraseIdx idx,
      T.eraseIdx (tag87TagCheckDepth k - 1 - (U.length + (pool.length - 1))),
      hd, by omega, by omega, ?_,
      fun _ _ => ⟨idx, hk, hd_eq, rfl, htag_eq ▸ hgetT, rfl, by rw [hR, hX_eq]⟩⟩
    rw [← hst', hrest_eq]
    exact mkSt_eq rfl (by omega) (by rw [← hst'] at hpc; exact hpc) rfl
  · rw [her, List.append_assoc] at h2
    obtain ⟨tagItem, -, -, hst2⟩ :=
      Tag87Certificates.tag87_fixed_tag_roll_never_touches_pool k
        (rolled := X) (topRest := U) (poolCur := pool.map coms)
        (belowCur := T.eraseIdx (d - (U.length + pool.length)))
        htop (by simp; omega) h2
    have hst2' := congrArg ExecState.stack hst2
    simp only [List.cons.injEq] at hst2'
    have hstack_eq := hst2'.2
    conv_lhs at hstack_eq => rw [hdT', List.eraseIdx_cons_succ]
    have hrest_eq : restS = U ++ pool.map coms ++
        (T.eraseIdx (d - (U.length + pool.length))).eraseIdx
          (tag87TagCheckDepth k - (1 + U.length + (pool.map coms).length)) := by
      rw [← hrestS, her, List.append_assoc]
      have htail := (List.cons.inj hstack_eq).2
      rw [htail, List.append_assoc]
    rw [← hst', hrest_eq]
    exact ⟨d, tag0, pool, _, hd, by omega, le_rfl,
      mkSt_eq rfl (by omega) (by rw [← hst'] at hpc; exact hpc) rfl,
      fun heq hpos => by omega⟩

/-- `Group 1` (`P2(0,1)`) analysis on `pool.map coms ++ T0` (`pool.length = 84`). -/
private theorem analyze_group1 {coms : Fin 84 → ByteArray}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20) (hcoms : ∀ j, (coms j).size = 20)
    {pool : List (Fin 84)} (hpool : pool.length = 84) {T0 : List ByteArray}
    {n pc pb : ℕ} {st1 : ExecState}
    (hrun : Runs ops ver script tag87Group1 (mkSt (pool.map coms ++ T0) n pc pb) st1) :
    ∃ x0 x1, ∃ w1 w0 : ℕ, ∃ ta : ByteArray, ∃ pool' : List (Fin 84), ∃ T' : List ByteArray,
      T0[0]? = some x0 ∧
      (T0.eraseIdx 0)[0]? = some x1 ∧
      decodeNum x1 = some (w1 : ℤ) ∧
      decodeNum x0 = some (w0 : ℤ) ∧
      ta = encodeNum (((w0 : ℤ) - w1).natAbs : ℤ) ∧
      ta.size ≤ 4 ∧
      decodeNum ta = some (((w0 : ℤ) - w1).natAbs : ℤ) ∧
      82 ≤ pool'.length ∧ pool'.length ≤ 84 ∧
      st1 = mkSt ([ta] ++ pool'.map coms ++ T') (n + 13) (pc + tag87Group1.size) pb ∧
      (pool'.length = 82 →
        ∃ idx1 : ℕ, ∃ hk1 : idx1 < pool.length,
        ∃ idx0 : ℕ, ∃ hk0 : idx0 < (pool.eraseIdx idx1).length,
        ∃ H1 H0,
          w1 = 3 + idx1 ∧ w0 = 2 + idx0 ∧
          pool' = (pool.eraseIdx idx1).eraseIdx idx0 ∧
          T' = (T0.eraseIdx 0).eraseIdx 0 ∧
          ((T0.eraseIdx 0).eraseIdx 0)[38]? = some H1 ∧
          ((T0.eraseIdx 0).eraseIdx 0)[37]? = some H0 ∧
          ops.hash160 H1 = coms pool[idx1] ∧
          ops.hash160 H0 = coms (pool.eraseIdx idx1)[idx0]) := by
  have hpc := hrun.pc
  obtain ⟨s1, s2, s3, s4, s5, h1, h2, h3, h4, h5, h6⟩ := split_group1.mp hrun
  obtain ⟨x0, hx0, rfl⟩ := fixedRoll87_inv (by omega) h1
  have hget0 : T0[0]? = some x0 ∧
      (pool.map coms ++ T0).eraseIdx 84 = pool.map coms ++ T0.eraseIdx 0 := by
    have hg : (pool.map coms ++ T0)[84]? = T0[84 - (pool.map coms).length]? :=
      List.getElem?_append_right (by simp [hpool])
    have he : (pool.map coms ++ T0).eraseIdx 84 =
        pool.map coms ++ T0.eraseIdx (84 - (pool.map coms).length) :=
      List.eraseIdx_append_of_length_le (by simp [hpool]) T0
    simp only [List.length_map, hpool, Nat.sub_self] at hg he
    rw [hg] at hx0
    exact ⟨hx0, he⟩
  rw [hget0.2] at h2
  obtain ⟨x1, hx1, rfl⟩ := fixedRoll87_inv (by omega) h2
  have hget1 : (T0.eraseIdx 0)[0]? = some x1 ∧
      (x0 :: (pool.map coms ++ T0.eraseIdx 0)).eraseIdx 85 =
        x0 :: (pool.map coms ++ (T0.eraseIdx 0).eraseIdx 0) := by
    simp only [List.getElem?_cons_succ, List.eraseIdx_cons_succ] at hx1 ⊢
    have hg : (pool.map coms ++ T0.eraseIdx 0)[84]? =
        (T0.eraseIdx 0)[84 - (pool.map coms).length]? :=
      List.getElem?_append_right (by simp [hpool])
    have he : (pool.map coms ++ T0.eraseIdx 0).eraseIdx 84 =
        pool.map coms ++ (T0.eraseIdx 0).eraseIdx (84 - (pool.map coms).length) :=
      List.eraseIdx_append_of_length_le (by simp [hpool]) (T0.eraseIdx 0)
    simp only [List.length_map, hpool, Nat.sub_self] at hg he
    rw [hg] at hx1
    exact ⟨hx1, by rw [he]⟩
  rw [hget1.2] at h3
  set T1 := (T0.eraseIdx 0).eraseIdx 0
  rw [runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))] at h3
  t87_simp [] at h3
  obtain ⟨-, -, rfl⟩ := h3
  obtain ⟨y1', R1, w1, X1, H1, hS1, hw1, hX1, hH1, hHash1, hR1len, rfl⟩ :=
    openCheck87_inv (by omega) (by omega) h4
  obtain ⟨rfl, rfl⟩ := List.cons.inj hS1
  have hX1sz : X1.size = 20 := by rw [← hHash1]; exact hripe (ops.sha256 H1)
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
        openCheck87_inv (by omega) (by omega) h5
      obtain ⟨rfl, rfl⟩ := List.cons.inj hS0
      obtain ⟨za, zb, Rsa, a, b, hSsa, ha, -, -⟩ := subAbs87_inv h6
      rcases w0 with _ | w0'
      · simp only [List.eraseIdx_cons_zero] at hSsa
        exact decodeNum_pool_head_ne87 hcoms (by rw [hSsa]; rfl) (by omega) ha
      · simp only [List.eraseIdx_cons_succ, List.cons.injEq] at hSsa
        have h4 := decodeNum_size_le_four (hSsa.1 ▸ ha); omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hX1
      rw [hX1] at hx1_le4; omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hX1
      subst hX1
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h5
      obtain ⟨y0', R0, w0, X0, H0, hS0, hw0, -, -, -, -, -⟩ :=
        openCheck87_inv (by omega) (by omega) h5
      have h4 := decodeNum_size_le_four ((List.cons.inj hS0).1 ▸ hw0); omega
  have hS1_eq : x0 :: x1 :: x0 :: (pool.map coms ++ T1) = [x0, x1, x0] ++ pool.map coms ++ T1 := rfl
  rw [hS1_eq] at hX1 hH1 h5
  have hstep1 : (∃ k1 : ℕ, ∃ hk1 : k1 < pool.length, w1 = 3 + k1 ∧ X1 = coms pool[k1] ∧
        ([x0, x1, x0] ++ pool.map coms ++ T1).eraseIdx w1 =
          [x0, x1, x0] ++ (pool.eraseIdx k1).map coms ++ T1) ∨
      (3 + pool.length ≤ w1 ∧
        ([x0, x1, x0] ++ pool.map coms ++ T1).eraseIdx w1 =
          [x0, x1, x0] ++ pool.map coms ++ T1.eraseIdx (w1 - (3 + pool.length))) := by
    rcases var_roll_three_way87 hX1 with ⟨hlt, _⟩ | hmid | hrt
    · simp only [List.length_cons, List.length_nil] at hlt; omega
    · left; simpa only [List.length_cons, List.length_nil] using hmid
    · right; simpa only [List.length_cons, List.length_nil] using hrt
  have hfinish : ∀ (p1 : List (Fin 84)) (T1' : List ByteArray) (hp1_lo : 83 ≤ p1.length)
      (hp1_hi : p1.length ≤ 84)
      (her1 : ([x0, x1, x0] ++ pool.map coms ++ T1).eraseIdx w1 = [x0, x1, x0] ++ p1.map coms ++ T1'),
      ∃ w0 : ℕ, ∃ ta : ByteArray, ∃ p2 : List (Fin 84), ∃ T2' : List ByteArray,
        decodeNum x0 = some (w0 : ℤ) ∧
        ta = encodeNum (((w0 : ℤ) - w1).natAbs : ℤ) ∧
        ta.size ≤ 4 ∧
        decodeNum ta = some (((w0 : ℤ) - w1).natAbs : ℤ) ∧
        p1.length - 1 ≤ p2.length ∧ p2.length ≤ p1.length ∧
        st1 = mkSt ([ta] ++ p2.map coms ++ T2') (n + 13) (pc + tag87Group1.size) pb ∧
        (p2.length = p1.length - 1 →
          ∃ idx0 : ℕ, ∃ hk0 : idx0 < p1.length, ∃ H0,
            w0 = 2 + idx0 ∧ p2 = p1.eraseIdx idx0 ∧ T2' = T1' ∧
            (p1.length = 83 → T1'[37]? = some H0) ∧
            ops.hash160 H0 = coms p1[idx0]) := by
    intro p1 T1' hp1_lo hp1_hi her1
    rw [her1] at h5
    obtain ⟨y0', R0, w0, X0, H0, hS0, hw0, hX0, hH0, hHash0, hR0len, rfl⟩ :=
      openCheck87_inv (by omega) (by omega) h5
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hS0
    obtain ⟨rfl, rfl⟩ := hS0
    have hx0_le4 : x0.size ≤ 4 := decodeNum_size_le_four hw0
    have hX0sz : X0.size = 20 := by rw [← hHash0]; exact hripe (ops.sha256 H0)
    have hw0_lt : w0 ≤ MAX_STACK := by
      have := (List.getElem?_eq_some_iff.mp hX0).1; omega
    have hR0_eq : x1 :: x0 :: (p1.map coms ++ T1') = [x1, x0] ++ p1.map coms ++ T1' := rfl
    rw [hR0_eq] at hX0 hH0 h6
    have hU2 : ∀ u ∈ ([x1, x0] : List ByteArray), u.size ≤ 4 := by
      intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> assumption
    obtain ⟨-, hvar0⟩ := ghost_var_roll_87 hU2 hX0 hX0sz
    have hta := encodeNum_absDiff_size_le_four87 hw0_lt hw1_lt
    rcases hvar0 with ⟨idx0, hk0, hw0_eq, hX0_eq, her0⟩ | ⟨-, -, her0⟩
    · rw [her0] at hH0 h6
      obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbs87_inv h6
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
      obtain ⟨rfl, rfl, rfl⟩ := hSsa
      have ha_eq : a = (w1 : ℤ) := Option.some.inj (ha.symm.trans hw1)
      have hb_eq : b = (w0 : ℤ) := Option.some.inj (hb.symm.trans hw0)
      subst ha_eq hb_eq
      have hp2_len : (p1.eraseIdx idx0).length = p1.length - 1 := by simp [List.length_eraseIdx, hk0]
      refine ⟨w0, encodeNum (((w0 : ℤ) - w1).natAbs : ℤ), p1.eraseIdx idx0, T1', hw0, rfl,
        hta.1, hta.2, by omega, by omega, mkSt_congr (by omega) hpc, fun _ => ?_⟩
      refine ⟨idx0, hk0, H0, by simpa using hw0_eq, rfl, rfl, fun hp83 => ?_, by rw [hHash0, hX0_eq]⟩
      have hge : ([x1, x0] : List ByteArray).length + ((p1.eraseIdx idx0).map coms).length ≤ 121 := by
        simp [hp2_len, hp83]
      have hget := getElem?_app3_right (U := [x1, x0]) (M := (p1.eraseIdx idx0).map coms) (T := T1') hge
      simp only [List.length_cons, List.length_nil, List.length_map, hp2_len, hp83] at hget
      rw [hget] at hH0; exact hH0
    · rw [her0] at h6
      obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbs87_inv h6
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
      obtain ⟨rfl, rfl, rfl⟩ := hSsa
      have ha_eq : a = (w1 : ℤ) := Option.some.inj (ha.symm.trans hw1)
      have hb_eq : b = (w0 : ℤ) := Option.some.inj (hb.symm.trans hw0)
      subst ha_eq hb_eq
      exact ⟨w0, encodeNum (((w0 : ℤ) - w1).natAbs : ℤ), p1,
        T1'.eraseIdx (w0 - ([x1, x0].length + p1.length)), hw0, rfl,
        hta.1, hta.2, by omega, le_rfl, mkSt_congr (by omega) hpc, fun hcontra => by omega⟩
  rcases hstep1 with ⟨k1, hk1, hw1_eq, hX1_eq, her1⟩ | ⟨-, her1⟩
  · have hp1_len : (pool.eraseIdx k1).length = 83 := by
      rw [List.length_eraseIdx_of_lt hk1, hpool]
    obtain ⟨w0, ta, p2, T2', hw0, hta_eq, hta_sz, hta_dec, hp2_lo, hp2_hi, hst1, hclean0⟩ :=
      hfinish (pool.eraseIdx k1) T1 (by omega) (by omega) her1
    refine ⟨x0, x1, w1, w0, ta, p2, T2', hget0.1, hget1.1, hw1, hw0, hta_eq, hta_sz, hta_dec,
      by omega, by omega, hst1, fun hp82 => ?_⟩
    obtain ⟨idx0, hk0, H0, hw0_eq, rfl, rfl, hH0_get, hH0_hash⟩ := hclean0 (by omega)
    rw [her1] at hH1
    have hge1 : ([x0, x1, x0] : List ByteArray).length +
        ((pool.eraseIdx k1).map coms).length ≤ 124 := by simp [hp1_len]
    have hgetH1 := getElem?_app3_right (U := [x0, x1, x0]) (M := (pool.eraseIdx k1).map coms)
      (T := T1) hge1
    simp only [List.length_cons, List.length_nil, List.length_map, hp1_len] at hgetH1
    rw [hgetH1] at hH1
    exact ⟨k1, hk1, idx0, hk0, H1, H0, hw1_eq, hw0_eq, rfl, rfl, hH1, hH0_get hp1_len,
      by rw [hHash1, hX1_eq], hH0_hash⟩
  · obtain ⟨w0, ta, p2, T2', hw0, hta_eq, hta_sz, hta_dec, hp2_lo, hp2_hi, hst1, _⟩ :=
      hfinish pool _ (by omega) (by omega) her1
    exact ⟨x0, x1, w1, w0, ta, p2, T2', hget0.1, hget1.1, hw1, hw0, hta_eq, hta_sz, hta_dec,
      by omega, by omega, hst1, fun hp82 => by omega⟩

/-- Inside `Group 2` (`F3sf(2,3,4)`), running `open(126), open(123), open(120), SUB/ABS, tag(90)`
followed by `Group3 + Group4 + tag(80) + tag(78)` forces `x4.size ≤ 4 ∧ x3.size ≤ 4 ∧ x2.size ≤ 4`
via `goodCnt87` accounting. -/
private theorem group2_inner_sizes {coms : Fin 84 → ByteArray}
    (hcoms : ∀ j, (coms j).size = 20)
    {x4 x3 x2 ta : ByteArray} {pool : List (Fin 84)} {T : List ByteArray}
    {n pc pb : ℕ} {s5 s6 s7 s8 st2 st3 st4 st5 st6 : ExecState}
    (hpool_lo : 78 ≤ pool.length) (hta : ta.size ≤ 4)
    (h5 : Runs ops ver script (tag87OpenCheck 126)
      (mkSt ([x4, x3, x2, x4, x3, x2, ta] ++ pool.map coms ++ T) n pc pb) s5)
    (h6 : Runs ops ver script (tag87OpenCheck 123) s5 s6)
    (h7 : Runs ops ver script (tag87OpenCheck 120) s6 s7)
    (h8 : Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) s7 s8)
    (h9 : Runs ops ver script (tag87TagCheck 90) s8 st2)
    (hg3 : Runs ops ver script tag87Group3 st2 st3)
    (hg4 : Runs ops ver script tag87Group4 st3 st4)
    (ht2 : Runs ops ver script (tag87TagCheck 80) st4 st5)
    (ht3 : Runs ops ver script (tag87TagCheck 78) st5 st6) :
    x4.size ≤ 4 ∧ x3.size ≤ 4 ∧ x2.size ≤ 4 := by
  obtain ⟨y1, P1', P1, p1, T1, hP0, hy1, hg1, hl1, hp1_lo, -, rfl⟩ :=
    goodCnt87_open_step hcoms (by omega) (by omega) (by omega) h5
  simp only [List.cons.injEq] at hP0
  obtain ⟨rfl, rfl⟩ := hP0
  obtain ⟨y2, P2', P2, p2, T2, hP1, hy2, hg2, hl2, hp2_lo, -, rfl⟩ :=
    goodCnt87_open_step hcoms (by omega) (by omega) (by omega) h6
  obtain ⟨y3, P3', P3, p3, T3, hP2, hy3, hg3', hl3, hp3_lo, -, rfl⟩ :=
    goodCnt87_open_step hcoms (by omega) (by omega) (by omega) h7
  obtain ⟨z0, z1, Rsa, a, b, hSsa, hz0, hz1, rfl⟩ := subAbs87_inv h8
  rcases P3 with _ | ⟨a0, _ | ⟨a1, restP3⟩⟩
  · exfalso; exact decodeNum_pool_head_ne87 hcoms (by rw [List.nil_append] at hSsa; rw [hSsa]; rfl) (by omega) hz0
  · exfalso
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
    exact decodeNum_pool_head_ne87 hcoms (by rw [hSsa.2]; rfl) (by omega) hz1
  · simp only [List.cons_append, List.cons.injEq] at hSsa
    obtain ⟨rfl, rfl, rfl⟩ := hSsa
    have hrest_len : restP3.length ≤ 2 := by
      have h1' : P1.length ≤ 6 := by simpa using hl1
      rw [hP1] at h1'; simp only [List.length_cons] at h1'
      have h2' : P2.length ≤ 5 := by omega
      rw [hP2] at h2'; simp only [List.length_cons] at h2'
      simp only [List.length_cons] at hl3; omega
    set U3 := encodeNum (((b - a).natAbs : ℕ) : ℤ) :: restP3
    have hU3_eq : encodeNum (((b - a).natAbs : ℕ) : ℤ) :: (restP3 ++ p3.map coms ++ T3) =
        U3 ++ p3.map coms ++ T3 := rfl
    rw [hU3_eq] at h9
    obtain ⟨yt0, Pt0', Pt0, p4, T4, hPt0, hyt0, hgt0, hlt0, hp4_lo, -, rfl⟩ :=
      goodCnt87_tag_step hcoms (by omega) (by omega) (by omega) (by dsimp [U3]; simp; omega) h9
    have hPt0_len : Pt0.length ≤ 2 := by
      have hUlen : U3.length ≤ 3 := by dsimp [U3]; simp; omega
      rw [hPt0] at hUlen; simp only [List.length_cons] at hUlen; omega
    have hcontra : goodCnt87 [x3, x2, x4, x3, x2, ta] ≤ 4 → False := by
      intro hle4
      rw [hP1, goodCnt87_cons_le4 hy2] at hg1
      rw [hP2, goodCnt87_cons_le4 hy3] at hg2
      rw [goodCnt87_cons_le4 (decodeNum_size_le_four hz0),
        goodCnt87_cons_le4 (decodeNum_size_le_four hz1)] at hg3'
      have hrg : goodCnt87 restP3 = 0 := by omega
      have hU3g : goodCnt87 U3 ≤ 1 := by
        dsimp only [U3]
        have := goodCnt87_cons_le (encodeNum (((b - a).natAbs : ℕ) : ℤ)) restP3; omega
      rw [hPt0, goodCnt87_cons_le4 hyt0] at hU3g
      have hPt0g : goodCnt87 Pt0 = 0 := by omega
      exact goodCnt87_suffix_from_g3 hcoms hPt0g hPt0_len (by omega) hg3 hg4 ht2 ht3
    refine ⟨hy1, ?_, ?_⟩
    · by_contra hx3
      apply hcontra
      simp only [goodCnt87, List.filter_cons, List.filter_nil,
        decide_eq_false (show ¬ x3.size ≤ 4 from hx3), decide_eq_true hy1, decide_eq_true hta]
      split_ifs <;> simp_all
    · by_contra hx2
      apply hcontra
      simp only [goodCnt87, List.filter_cons, List.filter_nil,
        decide_eq_false (show ¬ x2.size ≤ 4 from hx2), decide_eq_true hy1, decide_eq_true hta]
      split_ifs <;> simp_all

/-- `Group 2` (`F3sf(2,3,4)`) analysis on `[ta] ++ pool1.map coms ++ T1` (`ta.size ≤ 4`,
`82 ≤ pool1.length ≤ 84`). Forces `pool1.length = 82` via `group2_inner_sizes`, extracts
`x2, x3, x4` from `T1`, and leaves `[x2, ta] ++ pool2.map coms ++ T2'` with
`78 ≤ pool2.length ≤ 82`. -/
private theorem analyze_group2 {coms : Fin 84 → ByteArray}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20) (hcoms : ∀ j, (coms j).size = 20)
    {ta : ByteArray} (hta : ta.size ≤ 4)
    {pool1 : List (Fin 84)} (hp1_lo : 82 ≤ pool1.length) (hp1_hi : pool1.length ≤ 84)
    {T1 : List ByteArray} {n pc pb : ℕ} {st2 st3 st4 st5 st6 : ExecState}
    (hrun : Runs ops ver script tag87Group2 (mkSt ([ta] ++ pool1.map coms ++ T1) n pc pb) st2)
    (hg3 : Runs ops ver script tag87Group3 st2 st3)
    (hg4 : Runs ops ver script tag87Group4 st3 st4)
    (ht2 : Runs ops ver script (tag87TagCheck 80) st4 st5)
    (ht3 : Runs ops ver script (tag87TagCheck 78) st5 st6) :
    pool1.length = 82 ∧
    ∃ x2 x3 x4, ∃ w4 w3 w2 : ℕ, ∃ pool2 : List (Fin 84), ∃ T2' : List ByteArray,
      T1[0]? = some x2 ∧
      (T1.eraseIdx 0)[0]? = some x3 ∧
      ((T1.eraseIdx 0).eraseIdx 0)[0]? = some x4 ∧
      decodeNum x4 = some (w4 : ℤ) ∧
      decodeNum x3 = some (w3 : ℤ) ∧
      decodeNum x2 = some (w2 : ℤ) ∧
      x2.size ≤ 4 ∧
      78 ≤ pool2.length ∧ pool2.length ≤ 82 ∧
      st2 = mkSt ([x2, ta] ++ pool2.map coms ++ T2') (n + 22) (pc + tag87Group2.size) pb ∧
      (pool2.length = 78 →
        ∃ idx4 : ℕ, ∃ hk4 : idx4 < pool1.length,
        ∃ idx3 : ℕ, ∃ hk3 : idx3 < (pool1.eraseIdx idx4).length,
        ∃ idx2 : ℕ, ∃ hk2 : idx2 < ((pool1.eraseIdx idx4).eraseIdx idx3).length,
        ∃ idxt0 : ℕ, ∃ hkt0 : idxt0 < (((pool1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2).length,
        ∃ H4 H3 H2 tag0,
          w4 = 6 + idx4 ∧ w3 = 5 + idx3 ∧ w2 = 4 + idx2 ∧
          (((w3 : ℤ) - w4).natAbs : ℕ) = 2 + idxt0 ∧
          pool2 = (((pool1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2).eraseIdx idxt0 ∧
          let T2a := ((T1.eraseIdx 0).eraseIdx 0).eraseIdx 0
          T2' = T2a.eraseIdx 9 ∧
          T2a[38]? = some H4 ∧ T2a[37]? = some H3 ∧ T2a[36]? = some H2 ∧ T2a[9]? = some tag0 ∧
          ops.hash160 H4 = coms pool1[idx4] ∧
          ops.hash160 H3 = coms (pool1.eraseIdx idx4)[idx3] ∧
          ops.hash160 H2 = coms ((pool1.eraseIdx idx4).eraseIdx idx3)[idx2] ∧
          ops.ripemd160 tag0 = coms (((pool1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2)[idxt0]) := by
  have hpc := hrun.pc
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    split_group2.mp hrun
  obtain ⟨x2, hx2, rfl⟩ := fixedRoll87_inv (by omega) h1
  have hp1_82 : pool1.length = 82 := by
    by_contra hne
    have hp1_ge : 83 ≤ pool1.length := by omega
    have hx2_mid := getElem?_app3_mid (U := [ta]) (M := pool1.map coms) (T := T1) (d := 83)
      (by simp) (by simp; omega)
    have her2 := eraseIdx_app3_mid (U := [ta]) (M := pool1.map coms) (T := T1) (d := 83)
      (by simp) (by simp; omega)
    rw [hx2_mid, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)] at hx2
    have hx2_20 : x2.size = 20 := (Option.some.inj hx2) ▸ hcoms _
    rw [List.eraseIdx_map] at her2
    simp only [List.length_cons, List.length_nil] at her2
    rw [her2] at h2
    set pa := pool1.eraseIdx 82
    have hpa_len : pa.length = pool1.length - 1 := by
      simp [pa, List.length_eraseIdx, show 82 < pool1.length by omega]
    obtain ⟨x3, hx3, rfl⟩ := fixedRoll87_inv (by omega) h2
    have hS1_eq : x2 :: ([ta] ++ pa.map coms ++ T1) = [x2, ta] ++ pa.map coms ++ T1 := rfl
    rw [hS1_eq] at hx3 h3
    have hstep3 : ∃ pb' : List (Fin 84), ∃ T1b : List ByteArray, 81 ≤ pb'.length ∧
        ([x2, ta] ++ pa.map coms ++ T1).eraseIdx 84 = [x2, ta] ++ pb'.map coms ++ T1b := by
      rcases var_roll_three_way87 hx3 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pa.eraseIdx k, T1, by simp [List.length_eraseIdx, hk]; omega, her⟩
      · exact ⟨pa, _, by omega, her⟩
    obtain ⟨pb', T1b, hpb_lo, her3⟩ := hstep3
    rw [her3] at h3
    obtain ⟨x4, hx4, rfl⟩ := fixedRoll87_inv (by omega) h3
    have hS2_eq : x3 :: ([x2, ta] ++ pb'.map coms ++ T1b) = [x3, x2, ta] ++ pb'.map coms ++ T1b := rfl
    rw [hS2_eq] at hx4 h4
    have hstep4 : ∃ pc' : List (Fin 84), ∃ T1c : List ByteArray, 80 ≤ pc'.length ∧
        ([x3, x2, ta] ++ pb'.map coms ++ T1b).eraseIdx 85 = [x3, x2, ta] ++ pc'.map coms ++ T1c := by
      rcases var_roll_three_way87 hx4 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pb'.eraseIdx k, T1b, by simp [List.length_eraseIdx, hk]; omega, her⟩
      · exact ⟨pb', _, by omega, her⟩
    obtain ⟨pc', T1c, hpc_lo, her4⟩ := hstep4
    rw [her4] at h4
    rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
    t87_simp [] at h4
    obtain ⟨-, -, rfl⟩ := h4
    have hS4_eq : x4 :: x3 :: x2 :: x4 :: x3 :: x2 :: ta :: (pc'.map coms ++ T1c) =
        [x4, x3, x2, x4, x3, x2, ta] ++ pc'.map coms ++ T1c := rfl
    rw [hS4_eq] at h5
    have ⟨_, _, hx2_le4⟩ := group2_inner_sizes hcoms (by omega) hta h5 h6 h7 h8 h9 hg3 hg4 ht2 ht3
    omega
  refine ⟨hp1_82, ?_⟩
  have hg2 := getElem?_app3_right (U := [ta]) (M := pool1.map coms) (T := T1) (d := 83) (by simp [hp1_82])
  have he2 := eraseIdx_app3_right (U := [ta]) (M := pool1.map coms) (T := T1) (d := 83) (by simp [hp1_82])
  simp only [List.length_cons, List.length_nil, List.length_map, hp1_82] at hg2 he2
  rw [hg2] at hx2; rw [he2] at h2
  obtain ⟨x3, hx3, rfl⟩ := fixedRoll87_inv (by omega) h2
  have hS1_eq : x2 :: ([ta] ++ pool1.map coms ++ T1.eraseIdx 0) =
      [x2, ta] ++ pool1.map coms ++ T1.eraseIdx 0 := rfl
  rw [hS1_eq] at hx3 h3
  have hg3' := getElem?_app3_right (U := [x2, ta]) (M := pool1.map coms) (T := T1.eraseIdx 0)
    (d := 84) (by simp [hp1_82])
  have he3' := eraseIdx_app3_right (U := [x2, ta]) (M := pool1.map coms) (T := T1.eraseIdx 0)
    (d := 84) (by simp [hp1_82])
  simp only [List.length_cons, List.length_nil, List.length_map, hp1_82] at hg3' he3'
  rw [hg3'] at hx3; rw [he3'] at h3
  obtain ⟨x4, hx4, rfl⟩ := fixedRoll87_inv (by omega) h3
  have hS2_eq : x3 :: ([x2, ta] ++ pool1.map coms ++ (T1.eraseIdx 0).eraseIdx 0) =
      [x3, x2, ta] ++ pool1.map coms ++ (T1.eraseIdx 0).eraseIdx 0 := rfl
  rw [hS2_eq] at hx4 h4
  have hg4' := getElem?_app3_right (U := [x3, x2, ta]) (M := pool1.map coms)
    (T := (T1.eraseIdx 0).eraseIdx 0) (d := 85) (by simp [hp1_82])
  have he4' := eraseIdx_app3_right (U := [x3, x2, ta]) (M := pool1.map coms)
    (T := (T1.eraseIdx 0).eraseIdx 0) (d := 85) (by simp [hp1_82])
  simp only [List.length_cons, List.length_nil, List.length_map, hp1_82] at hg4' he4'
  rw [hg4'] at hx4; rw [he4'] at h4
  set T2a := ((T1.eraseIdx 0).eraseIdx 0).eraseIdx 0
  rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
  t87_simp [] at h4
  obtain ⟨-, -, rfl⟩ := h4
  have hS4_eq : x4 :: x3 :: x2 :: x4 :: x3 :: x2 :: ta :: (pool1.map coms ++ T2a) =
      [x4, x3, x2, x4, x3, x2, ta] ++ pool1.map coms ++ T2a := rfl
  rw [hS4_eq] at h5
  have ⟨hx4_le4, hx3_le4, hx2_le4⟩ :=
    group2_inner_sizes hcoms (by omega) hta h5 h6 h7 h8 h9 hg3 hg4 ht2 ht3
  have hU6 : ∀ u ∈ ([x3, x2, x4, x3, x2, ta] : List ByteArray), u.size ≤ 4 := by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hU5 : ∀ u ∈ ([x2, x4, x3, x2, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU6 u (List.mem_cons_of_mem _ hu)
  have hU4 : ∀ u ∈ ([x4, x3, x2, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU5 u (List.mem_cons_of_mem _ hu)
  have hU2 : ∀ u ∈ ([x2, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU4 u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
  obtain ⟨w4, H4, pA, TA, hw4, hw4_lt, hpA_lo, hpA_hi, rfl, hclean4⟩ :=
    ghost_open87_clean hripe (by omega) (by omega) hU6 h5
  obtain ⟨w3, H3, pB, TB, hw3, hw3_lt, hpB_lo, hpB_hi, rfl, hclean3⟩ :=
    ghost_open87_clean hripe (by omega) (by omega) hU5 h6
  obtain ⟨w2, H2, pC, TC, hw2, hw2_lt, hpC_lo, hpC_hi, rfl, hclean2⟩ :=
    ghost_open87_clean hripe (by omega) (by omega) hU4 h7
  obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbs87_inv h8
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
  obtain ⟨rfl, rfl, rfl⟩ := hSsa
  have ha_eq : a = (w4 : ℤ) := Option.some.inj (ha.symm.trans hw4)
  have hb_eq : b = (w3 : ℤ) := Option.some.inj (hb.symm.trans hw3)
  subst ha_eq hb_eq
  have hd34 := encodeNum_absDiff_size_le_four87 hw3_lt hw4_lt
  have h9' : Runs ops ver script (tag87TagCheck 90)
      (mkSt ((encodeNum (((w3 : ℤ) - w4).natAbs : ℤ) :: [x2, ta]) ++ pC.map coms ++ TC) _ _ pb)
      st2 := h9
  obtain ⟨wt0, tag0, pD, TD, hwt0, hpD_lo, hpD_hi, rfl, hcleant0⟩ :=
    ghost_tag87_clean hripe (by omega) (by omega) hU2 (by simp; omega) h9'
  have hwt0_eq : wt0 = ((w3 : ℤ) - w4).natAbs := by
    have := Option.some.inj (hwt0.symm.trans hd34.2); omega
  subst wt0
  have hpb := bounds4_87 hpA_lo hpA_hi hpB_lo hpB_hi hpC_lo hpC_hi hpD_lo hpD_hi
  rw [hp1_82] at hpb
  refine ⟨x2, x3, x4, w4, w3, w2, pD, TD, hx2, hx3, hx4, hw4, hw3, hw2, hx2_le4,
    hpb.1, hpb.2, mkSt_congr (by omega) hpc, fun hp78 => ?_⟩
  have ⟨hpA_81, hpB_80, hpC_79⟩ : pA.length = 81 ∧ pB.length = 80 ∧ pC.length = 79 := by
    have h := squeeze4_87 hpA_lo hpA_hi hpB_lo hpB_hi hpC_lo hpC_hi hpD_lo hpD_hi (by rw [hp1_82, hp78])
    rw [hp78] at h; exact h
  obtain ⟨idx4, hk4, hw4_eq, rfl, rfl, hH4_get, hH4_hash⟩ :=
    hclean4 (by rw [hpA_81, hp1_82]) (by rw [hp1_82]; decide)
  obtain ⟨idx3, hk3, hw3_eq, rfl, rfl, hH3_get, hH3_hash⟩ :=
    hclean3 (by rw [hpB_80, hpA_81]) (by rw [hpA_81]; decide)
  obtain ⟨idx2, hk2, hw2_eq, rfl, rfl, hH2_get, hH2_hash⟩ :=
    hclean2 (by rw [hpC_79, hpB_80]) (by rw [hpB_80]; decide)
  obtain ⟨idxt0, hkt0, hwt0_eq', rfl, htag0_get, rfl, htag0_hash⟩ :=
    hcleant0 (by rw [hp78, hpC_79]) (by rw [hpC_79]; decide)
  have hlA : (pool1.eraseIdx idx4).length = 81 := by rw [List.length_eraseIdx_of_lt hk4, hp1_82]
  have hlB : ((pool1.eraseIdx idx4).eraseIdx idx3).length = 80 := by
    rw [List.length_eraseIdx_of_lt hk3, hlA]
  have hlC : (((pool1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2).length = 79 := by
    rw [List.length_eraseIdx_of_lt hk2, hlB]
  simp only [List.length_cons, List.length_nil, hp1_82, hlA, hlB, hlC]
    at hw4_eq hw3_eq hw2_eq hwt0_eq' hH4_get hH3_get hH2_get htag0_get
  exact ⟨idx4, hk4, idx3, hk3, idx2, hk2, idxt0, hkt0, H4, H3, H2, tag0,
    hw4_eq, hw3_eq, hw2_eq, hwt0_eq', rfl, by simp only [List.length_cons, List.length_nil, hlC],
    hH4_get (by decide), hH3_get (by decide), hH2_get (by decide), htag0_get,
    hH4_hash, hH3_hash, hH2_hash, htag0_hash⟩

/-- Inside `Group 3` (`F21(5,6,7)`), running `open(125), open(121), open(116), tag(85), SUB/ABS`
followed by `Group4 + tag(80) + tag(78)` forces `x7.size ≤ 4 ∧ x6.size ≤ 4 ∧ x5.size ≤ 4`
via `goodCnt87` accounting. -/
private theorem group3_inner_sizes {coms : Fin 84 → ByteArray}
    (hcoms : ∀ j, (coms j).size = 20)
    {x7 x6 x5 tb ta : ByteArray} {pool : List (Fin 84)} {T : List ByteArray}
    {n pc pb : ℕ} {s5 s6 s7 s8 st3 st4 st5 st6 : ExecState}
    (hpool_lo : 74 ≤ pool.length) (htb : tb.size ≤ 4) (hta : ta.size ≤ 4)
    (h5 : Runs ops ver script (tag87OpenCheck 125)
      (mkSt ([x7, x6, x5, x7, x6, x5, tb, ta] ++ pool.map coms ++ T) n pc pb) s5)
    (h6 : Runs ops ver script (tag87OpenCheck 121) s5 s6)
    (h7 : Runs ops ver script (tag87OpenCheck 116) s6 s7)
    (h8 : Runs ops ver script (tag87TagCheck 85) s7 s8)
    (h9 : Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) s8 st3)
    (hg4 : Runs ops ver script tag87Group4 st3 st4)
    (ht2 : Runs ops ver script (tag87TagCheck 80) st4 st5)
    (ht3 : Runs ops ver script (tag87TagCheck 78) st5 st6) :
    x7.size ≤ 4 ∧ x6.size ≤ 4 ∧ x5.size ≤ 4 := by
  obtain ⟨y1, P1', P1, p1, T1, hP0, hy1, hg1, hl1, hp1_lo, -, rfl⟩ :=
    goodCnt87_open_step hcoms (by omega) (by omega) (by omega) h5
  simp only [List.cons.injEq] at hP0
  obtain ⟨rfl, rfl⟩ := hP0
  obtain ⟨y2, P2', P2, p2, T2, hP1, hy2, hg2, hl2, hp2_lo, -, rfl⟩ :=
    goodCnt87_open_step hcoms (by omega) (by omega) (by omega) h6
  obtain ⟨y3, P3', P3, p3, T3, hP2, hy3, hg3', hl3, hp3_lo, -, rfl⟩ :=
    goodCnt87_open_step hcoms (by omega) (by omega) (by omega) h7
  have hP3_len : P3.length ≤ 85 := by
    have h1' : P1.length ≤ 7 := by simpa using hl1
    rw [hP1] at h1'; simp only [List.length_cons] at h1'
    have h2' : P2.length ≤ 6 := by omega
    rw [hP2] at h2'; simp only [List.length_cons] at h2'
    omega
  obtain ⟨y4, P4', P4, p4, T4, hP3, hy4, hg4', hl4, hp4_lo, -, rfl⟩ :=
    goodCnt87_tag_step hcoms (by omega) (by omega) (by omega) hP3_len h8
  obtain ⟨z0, z1, Rsa, a, b, hSsa, hz0, hz1, rfl⟩ := subAbs87_inv h9
  rcases P4 with _ | ⟨a0, _ | ⟨a1, restP4⟩⟩
  · exfalso; exact decodeNum_pool_head_ne87 hcoms (by rw [List.nil_append] at hSsa; rw [hSsa]; rfl) (by omega) hz0
  · exfalso
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
    exact decodeNum_pool_head_ne87 hcoms (by rw [hSsa.2]; rfl) (by omega) hz1
  · simp only [List.cons_append, List.cons.injEq] at hSsa
    obtain ⟨rfl, rfl, rfl⟩ := hSsa
    have hrest_len : restP4.length ≤ 2 := by
      have h1' : P1.length ≤ 7 := by simpa using hl1
      rw [hP1] at h1'; simp only [List.length_cons] at h1'
      have h2' : P2.length ≤ 6 := by omega
      rw [hP2] at h2'; simp only [List.length_cons] at h2'
      have h3' : P3.length ≤ 5 := by omega
      rw [hP3] at h3'; simp only [List.length_cons] at h3'
      simp only [List.length_cons] at hl4; omega
    have hcontra : goodCnt87 [x6, x5, x7, x6, x5, tb, ta] ≤ 5 → False := by
      intro hle5
      rw [hP1, goodCnt87_cons_le4 hy2] at hg1
      rw [hP2, goodCnt87_cons_le4 hy3] at hg2
      rw [hP3, goodCnt87_cons_le4 hy4] at hg3'
      rw [goodCnt87_cons_le4 (decodeNum_size_le_four hz0),
        goodCnt87_cons_le4 (decodeNum_size_le_four hz1)] at hg4'
      have hrg : goodCnt87 restP4 = 0 := by omega
      set U3 := encodeNum (((b - a).natAbs : ℕ) : ℤ) :: restP4
      have hU3g : goodCnt87 U3 ≤ 1 := by
        dsimp only [U3]
        have := goodCnt87_cons_le (encodeNum (((b - a).natAbs : ℕ) : ℤ)) restP4; omega
      have hU3_eq : encodeNum (((b - a).natAbs : ℕ) : ℤ) :: (restP4 ++ p4.map coms ++ T4) =
          U3 ++ p4.map coms ++ T4 := rfl
      rw [hU3_eq] at hg4
      exact goodCnt87_suffix_from_g4 hcoms hU3g (by dsimp [U3]; simp; omega) (by omega) hg4 ht2 ht3
    refine ⟨hy1, ?_, ?_⟩
    · by_contra hx6
      apply hcontra
      simp only [goodCnt87, List.filter_cons, List.filter_nil,
        decide_eq_false (show ¬ x6.size ≤ 4 from hx6), decide_eq_true hy1,
        decide_eq_true htb, decide_eq_true hta]
      split_ifs <;> simp_all
    · by_contra hx5
      apply hcontra
      simp only [goodCnt87, List.filter_cons, List.filter_nil,
        decide_eq_false (show ¬ x5.size ≤ 4 from hx5), decide_eq_true hy1,
        decide_eq_true htb, decide_eq_true hta]
      split_ifs <;> simp_all

/-- `Group 3` (`F21(5,6,7)`) analysis on `[tb, ta] ++ pool2.map coms ++ T2` (`tb, ta.size ≤ 4`,
`78 ≤ pool2.length ≤ 82`). Forces `pool2.length = 78` via `group3_inner_sizes`, extracts
`x5, x6, x7` from `T2`, and leaves `[tc, tb, ta] ++ pool3.map coms ++ T3'` with
`74 ≤ pool3.length ≤ 78`. -/
private theorem analyze_group3 {coms : Fin 84 → ByteArray}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20) (hcoms : ∀ j, (coms j).size = 20)
    {tb ta : ByteArray} (htb : tb.size ≤ 4) (hta : ta.size ≤ 4)
    {pool2 : List (Fin 84)} (hp2_lo : 78 ≤ pool2.length) (hp2_hi : pool2.length ≤ 82)
    {T2 : List ByteArray} {n pc pb : ℕ} {st3 st4 st5 st6 : ExecState}
    (hrun : Runs ops ver script tag87Group3 (mkSt ([tb, ta] ++ pool2.map coms ++ T2) n pc pb) st3)
    (hg4 : Runs ops ver script tag87Group4 st3 st4)
    (ht2 : Runs ops ver script (tag87TagCheck 80) st4 st5)
    (ht3 : Runs ops ver script (tag87TagCheck 78) st5 st6) :
    pool2.length = 78 ∧
    ∃ x5 x6 x7, ∃ w7 w6 w5 : ℕ, ∃ tc : ByteArray, ∃ pool3 : List (Fin 84),
      ∃ T3' : List ByteArray,
      T2[0]? = some x5 ∧
      (T2.eraseIdx 0)[0]? = some x6 ∧
      ((T2.eraseIdx 0).eraseIdx 0)[0]? = some x7 ∧
      decodeNum x7 = some (w7 : ℤ) ∧
      decodeNum x6 = some (w6 : ℤ) ∧
      decodeNum x5 = some (w5 : ℤ) ∧
      tc = encodeNum (((w5 : ℤ) - w6).natAbs : ℤ) ∧
      tc.size ≤ 4 ∧
      decodeNum tc = some (((w5 : ℤ) - w6).natAbs : ℤ) ∧
      74 ≤ pool3.length ∧ pool3.length ≤ 78 ∧
      st3 = mkSt ([tc, tb, ta] ++ pool3.map coms ++ T3') (n + 22) (pc + tag87Group3.size) pb ∧
      (pool3.length = 74 →
        ∃ idx7 : ℕ, ∃ hk7 : idx7 < pool2.length,
        ∃ idx6 : ℕ, ∃ hk6 : idx6 < (pool2.eraseIdx idx7).length,
        ∃ idx5 : ℕ, ∃ hk5 : idx5 < ((pool2.eraseIdx idx7).eraseIdx idx6).length,
        ∃ idxt1 : ℕ, ∃ hkt1 : idxt1 < (((pool2.eraseIdx idx7).eraseIdx idx6).eraseIdx idx5).length,
        ∃ H7 H6 H5 tag1,
          w7 = 7 + idx7 ∧ w6 = 6 + idx6 ∧ w5 = 5 + idx5 ∧ w7 = 4 + idxt1 ∧
          pool3 = (((pool2.eraseIdx idx7).eraseIdx idx6).eraseIdx idx5).eraseIdx idxt1 ∧
          let T3a := ((T2.eraseIdx 0).eraseIdx 0).eraseIdx 0
          T3' = T3a.eraseIdx 6 ∧
          T3a[40]? = some H7 ∧ T3a[38]? = some H6 ∧ T3a[35]? = some H5 ∧ T3a[6]? = some tag1 ∧
          ops.hash160 H7 = coms pool2[idx7] ∧
          ops.hash160 H6 = coms (pool2.eraseIdx idx7)[idx6] ∧
          ops.hash160 H5 = coms ((pool2.eraseIdx idx7).eraseIdx idx6)[idx5] ∧
          ops.ripemd160 tag1 = coms (((pool2.eraseIdx idx7).eraseIdx idx6).eraseIdx idx5)[idxt1]) := by
  have hpc := hrun.pc
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    split_group3.mp hrun
  obtain ⟨x5, hx5, rfl⟩ := fixedRoll87_inv (by omega) h1
  have hp2_78 : pool2.length = 78 := by
    by_contra hne
    have hp2_ge : 79 ≤ pool2.length := by omega
    have hx5_mid := getElem?_app3_mid (U := [tb, ta]) (M := pool2.map coms) (T := T2) (d := 80)
      (by simp) (by simp; omega)
    have her5 := eraseIdx_app3_mid (U := [tb, ta]) (M := pool2.map coms) (T := T2) (d := 80)
      (by simp) (by simp; omega)
    rw [hx5_mid, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)] at hx5
    have hx5_20 : x5.size = 20 := (Option.some.inj hx5) ▸ hcoms _
    rw [List.eraseIdx_map] at her5
    simp only [List.length_cons, List.length_nil] at her5
    rw [her5] at h2
    set pa := pool2.eraseIdx 78
    have hpa_len : pa.length = pool2.length - 1 := by
      simp [pa, List.length_eraseIdx, show 78 < pool2.length by omega]
    obtain ⟨x6, hx6, rfl⟩ := fixedRoll87_inv (by omega) h2
    have hS1_eq : x5 :: ([tb, ta] ++ pa.map coms ++ T2) = [x5, tb, ta] ++ pa.map coms ++ T2 := rfl
    rw [hS1_eq] at hx6 h3
    have hstep6 : ∃ pb' : List (Fin 84), ∃ T2b : List ByteArray, 77 ≤ pb'.length ∧
        ([x5, tb, ta] ++ pa.map coms ++ T2).eraseIdx 81 = [x5, tb, ta] ++ pb'.map coms ++ T2b := by
      rcases var_roll_three_way87 hx6 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pa.eraseIdx k, T2, by simp [List.length_eraseIdx, hk]; omega, her⟩
      · exact ⟨pa, _, by omega, her⟩
    obtain ⟨pb', T2b, hpb_lo, her6⟩ := hstep6
    rw [her6] at h3
    obtain ⟨x7, hx7, rfl⟩ := fixedRoll87_inv (by omega) h3
    have hS2_eq : x6 :: ([x5, tb, ta] ++ pb'.map coms ++ T2b) =
        [x6, x5, tb, ta] ++ pb'.map coms ++ T2b := rfl
    rw [hS2_eq] at hx7 h4
    have hstep7 : ∃ pc' : List (Fin 84), ∃ T2c : List ByteArray, 76 ≤ pc'.length ∧
        ([x6, x5, tb, ta] ++ pb'.map coms ++ T2b).eraseIdx 82 =
          [x6, x5, tb, ta] ++ pc'.map coms ++ T2c := by
      rcases var_roll_three_way87 hx7 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pb'.eraseIdx k, T2b, by simp [List.length_eraseIdx, hk]; omega, her⟩
      · exact ⟨pb', _, by omega, her⟩
    obtain ⟨pc', T2c, hpc_lo, her7⟩ := hstep7
    rw [her7] at h4
    rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
    t87_simp [] at h4
    obtain ⟨-, -, rfl⟩ := h4
    have hS4_eq : x7 :: x6 :: x5 :: x7 :: x6 :: x5 :: tb :: ta :: (pc'.map coms ++ T2c) =
        [x7, x6, x5, x7, x6, x5, tb, ta] ++ pc'.map coms ++ T2c := rfl
    rw [hS4_eq] at h5
    have ⟨_, _, hx5_le4⟩ := group3_inner_sizes hcoms (by omega) htb hta h5 h6 h7 h8 h9 hg4 ht2 ht3
    omega
  refine ⟨hp2_78, ?_⟩
  have hg5 := getElem?_app3_right (U := [tb, ta]) (M := pool2.map coms) (T := T2) (d := 80) (by simp [hp2_78])
  have he5 := eraseIdx_app3_right (U := [tb, ta]) (M := pool2.map coms) (T := T2) (d := 80) (by simp [hp2_78])
  simp only [List.length_cons, List.length_nil, List.length_map, hp2_78] at hg5 he5
  rw [hg5] at hx5; rw [he5] at h2
  obtain ⟨x6, hx6, rfl⟩ := fixedRoll87_inv (by omega) h2
  have hS1_eq : x5 :: ([tb, ta] ++ pool2.map coms ++ T2.eraseIdx 0) =
      [x5, tb, ta] ++ pool2.map coms ++ T2.eraseIdx 0 := rfl
  rw [hS1_eq] at hx6 h3
  have hg6 := getElem?_app3_right (U := [x5, tb, ta]) (M := pool2.map coms) (T := T2.eraseIdx 0)
    (d := 81) (by simp [hp2_78])
  have he6 := eraseIdx_app3_right (U := [x5, tb, ta]) (M := pool2.map coms) (T := T2.eraseIdx 0)
    (d := 81) (by simp [hp2_78])
  simp only [List.length_cons, List.length_nil, List.length_map, hp2_78] at hg6 he6
  rw [hg6] at hx6; rw [he6] at h3
  obtain ⟨x7, hx7, rfl⟩ := fixedRoll87_inv (by omega) h3
  have hS2_eq : x6 :: ([x5, tb, ta] ++ pool2.map coms ++ (T2.eraseIdx 0).eraseIdx 0) =
      [x6, x5, tb, ta] ++ pool2.map coms ++ (T2.eraseIdx 0).eraseIdx 0 := rfl
  rw [hS2_eq] at hx7 h4
  have hg7 := getElem?_app3_right (U := [x6, x5, tb, ta]) (M := pool2.map coms)
    (T := (T2.eraseIdx 0).eraseIdx 0) (d := 82) (by simp [hp2_78])
  have he7 := eraseIdx_app3_right (U := [x6, x5, tb, ta]) (M := pool2.map coms)
    (T := (T2.eraseIdx 0).eraseIdx 0) (d := 82) (by simp [hp2_78])
  simp only [List.length_cons, List.length_nil, List.length_map, hp2_78] at hg7 he7
  rw [hg7] at hx7; rw [he7] at h4
  set T3a := ((T2.eraseIdx 0).eraseIdx 0).eraseIdx 0
  rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
  t87_simp [] at h4
  obtain ⟨-, -, rfl⟩ := h4
  have hS4_eq : x7 :: x6 :: x5 :: x7 :: x6 :: x5 :: tb :: ta :: (pool2.map coms ++ T3a) =
      [x7, x6, x5, x7, x6, x5, tb, ta] ++ pool2.map coms ++ T3a := rfl
  rw [hS4_eq] at h5
  have ⟨hx7_le4, hx6_le4, hx5_le4⟩ :=
    group3_inner_sizes hcoms (by omega) htb hta h5 h6 h7 h8 h9 hg4 ht2 ht3
  have hU7 : ∀ u ∈ ([x6, x5, x7, x6, x5, tb, ta] : List ByteArray), u.size ≤ 4 := by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hU6 : ∀ u ∈ ([x5, x7, x6, x5, tb, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU7 u (List.mem_cons_of_mem _ hu)
  have hU5 : ∀ u ∈ ([x7, x6, x5, tb, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU6 u (List.mem_cons_of_mem _ hu)
  have hU4 : ∀ u ∈ ([x6, x5, tb, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU5 u (List.mem_cons_of_mem _ hu)
  obtain ⟨w7, H7, pA, TA, hw7, hw7_lt, hpA_lo, hpA_hi, rfl, hclean7⟩ :=
    ghost_open87_clean hripe (by omega) (by omega) hU7 h5
  obtain ⟨w6, H6, pB, TB, hw6, hw6_lt, hpB_lo, hpB_hi, rfl, hclean6⟩ :=
    ghost_open87_clean hripe (by omega) (by omega) hU6 h6
  obtain ⟨w5, H5, pC, TC, hw5, hw5_lt, hpC_lo, hpC_hi, rfl, hclean5⟩ :=
    ghost_open87_clean hripe (by omega) (by omega) hU5 h7
  obtain ⟨wt1, tag1, pD, TD, hwt1, hpD_lo, hpD_hi, rfl, hcleant1⟩ :=
    ghost_tag87_clean hripe (by omega) (by omega) hU4 (by simp; omega) h8
  obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbs87_inv h9
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
  obtain ⟨rfl, rfl, rfl⟩ := hSsa
  have ha_eq : a = (w6 : ℤ) := Option.some.inj (ha.symm.trans hw6)
  have hb_eq : b = (w5 : ℤ) := Option.some.inj (hb.symm.trans hw5)
  have hwt1_eq : wt1 = w7 := by have := Option.some.inj (hwt1.symm.trans hw7); omega
  subst ha_eq hb_eq
  subst wt1
  have htc := encodeNum_absDiff_size_le_four87 hw5_lt hw6_lt
  have hpb := bounds4_87 hpA_lo hpA_hi hpB_lo hpB_hi hpC_lo hpC_hi hpD_lo hpD_hi
  rw [hp2_78] at hpb
  refine ⟨x5, x6, x7, w7, w6, w5, encodeNum (((w5 : ℤ) - w6).natAbs : ℤ), pD, TD,
    hx5, hx6, hx7, hw7, hw6, hw5, rfl, htc.1, htc.2, hpb.1, hpb.2,
    mkSt_congr (by omega) hpc, fun hp74 => ?_⟩
  have ⟨hpA_77, hpB_76, hpC_75⟩ : pA.length = 77 ∧ pB.length = 76 ∧ pC.length = 75 := by
    have h := squeeze4_87 hpA_lo hpA_hi hpB_lo hpB_hi hpC_lo hpC_hi hpD_lo hpD_hi (by rw [hp2_78, hp74])
    rw [hp74] at h; exact h
  obtain ⟨idx7, hk7, hw7_eq, rfl, rfl, hH7_get, hH7_hash⟩ :=
    hclean7 (by rw [hpA_77, hp2_78]) (by rw [hp2_78]; decide)
  obtain ⟨idx6, hk6, hw6_eq, rfl, rfl, hH6_get, hH6_hash⟩ :=
    hclean6 (by rw [hpB_76, hpA_77]) (by rw [hpA_77]; decide)
  obtain ⟨idx5, hk5, hw5_eq, rfl, rfl, hH5_get, hH5_hash⟩ :=
    hclean5 (by rw [hpC_75, hpB_76]) (by rw [hpB_76]; decide)
  obtain ⟨idxt1, hkt1, hwt1_eq', rfl, htag1_get, rfl, htag1_hash⟩ :=
    hcleant1 (by rw [hp74, hpC_75]) (by rw [hpC_75]; decide)
  have hlA : (pool2.eraseIdx idx7).length = 77 := by rw [List.length_eraseIdx_of_lt hk7, hp2_78]
  have hlB : ((pool2.eraseIdx idx7).eraseIdx idx6).length = 76 := by
    rw [List.length_eraseIdx_of_lt hk6, hlA]
  have hlC : (((pool2.eraseIdx idx7).eraseIdx idx6).eraseIdx idx5).length = 75 := by
    rw [List.length_eraseIdx_of_lt hk5, hlB]
  simp only [List.length_cons, List.length_nil, hp2_78, hlA, hlB, hlC]
    at hw7_eq hw6_eq hw5_eq hwt1_eq' hH7_get hH6_get hH5_get htag1_get
  exact ⟨idx7, hk7, idx6, hk6, idx5, hk5, idxt1, hkt1, H7, H6, H5, tag1,
    hw7_eq, hw6_eq, hw5_eq, hwt1_eq', rfl, by simp only [List.length_cons, List.length_nil, hlC],
    hH7_get (by decide), hH6_get (by decide), hH5_get (by decide), htag1_get,
    hH7_hash, hH6_hash, hH5_hash, htag1_hash⟩

/-- **Pick-phase soundness for Standard+ Lock (`Tag87PickSound`).**
Proves witness length `53`, leading owner signature check, unconditional out-of-pool exclusion
for all 14 variable `OP_ROLL`s (via `83/80/77 ROLL` checkpoints, `m = 5` deferred-tag pool
isolation `90/85/80/78/76`, and `starHub 0 15 3 pad` `CLEANSTACK`), `PQSB.tag87PoolRun
(List.finRange 84) es tags = some (nums, rest)`, all 14 commitment hash equalities, and the
exact post-pick state entering `tag87GatesFrom`. -/
theorem tag87_pick_sound : Tag87PickSound := by
  intro ops coms pub pad limits w hripe hcoms hpub hpad hlim hacc
  dsimp only
  set sc := tag87Script coms pub pad limits
  rw [evalSegwitV0_true_iff] at hacc
  obtain ⟨-, -, -, st5, top, hrun, -, hstk, htop⟩ := hacc
  have hwlen : w.length = 53 := tag87_run_witness_len hcoms hpub hpad hlim hrun hstk
  rw [tag87_run_phases hcoms hpub hpad hlim] at hrun
  obtain ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩ := hrun
  have hpcC := hC.pc
  obtain ⟨ownerSig, R1, hw1, hownerOk, -, -, rfl⟩ := (runs_starOwnerPrefix_iff hpub).mp hA
  obtain ⟨-, -, rfl⟩ := (runs_tag87PushComs_iff hcoms).mp hB
  have hw_eq := hw1.symm.trans (list_eq_wit87 hwlen)
  obtain ⟨rfl, rfl⟩ := List.cons.inj hw_eq
  refine ⟨hwlen, hownerOk, ?_⟩
  obtain ⟨sp1, sp2, sp3, sp4, sp5, sp6, hg1, hg2, hg3, hg4, ht2, ht3, ht4⟩ :=
    split_pickPhase87.mp hC
  -- Group 1: P2(0, 1)
  obtain ⟨x0, x1, w1, w0, ta, p1, T1, hx0, hx1, hw1d, hw0d, hta_eq, hta_sz, hta_dec,
    hp1_lo, hp1_hi, rfl, hcleanG1⟩ :=
    analyze_group1 hripe hcoms (by simp) hg1
  -- Group 2: F3sf(2, 3, 4) (forces p1.length = 82!)
  obtain ⟨hp1_82, x2, x3, x4, w4, w3, w2, p2, T2, hx2, hx3, hx4, hw4d, hw3d, hw2d, hx2_sz,
    hp2_lo, hp2_hi, rfl, hcleanG2⟩ :=
    analyze_group2 hripe hcoms hta_sz hp1_lo hp1_hi hg2 hg3 hg4 ht2 ht3
  obtain ⟨idx1, hk1, idx0, hk0, H1, H0, hw1_eq, hw0_eq, hp1_eq, hT1_eq, hH1, hH0, hHash1, hHash0⟩ :=
    hcleanG1 hp1_82
  -- Group 3: F21(5, 6, 7) (forces p2.length = 78!)
  obtain ⟨hp2_78, x5, x6, x7, w7, w6, w5, tc, p3, T3, hx5, hx6, hx7, hw7d, hw6d, hw5d,
    htc_eq, htc_sz, htc_dec, hp3_lo, hp3_hi, rfl, hcleanG3⟩ :=
    analyze_group3 hripe hcoms hx2_sz hta_sz hp2_lo hp2_hi hg3 hg4 ht2 ht3
  obtain ⟨idx4, hk4, idx3, hk3, idx2, hk2, idxt0, hkt0, H4, H3, H2, tag0,
    hw4_eq, hw3_eq, hw2_eq, hwt0_eq, hp2_eq, hT2_eq, hH4, hH3, hH2, htag0,
    hHash4, hHash3, hHash2, hR0⟩ := hcleanG2 hp2_78
  -- Group 4: F1(8) (forces p3.length = 74!)
  obtain ⟨sf1, hfr1, hfr2⟩ := split_group4.mp hg4
  obtain ⟨x8, hx8, rfl⟩ := fixedRoll87_inv (by omega) hfr1
  have hx8_le4 : x8.size ≤ 4 := by
    obtain ⟨y8, _, _, _, _, hS, hd, -, -, -, -, -⟩ := openCheck87_inv (by omega) (by omega) hfr2
    exact decodeNum_size_le_four ((List.cons.inj hS).1 ▸ hd)
  have hp3_74 : p3.length = 74 := by
    by_contra hne
    have hge : 75 ≤ p3.length := by omega
    have hmid := getElem?_app3_mid (U := [tc, x2, ta]) (M := p3.map coms) (T := T3) (d := 77)
      (by simp) (by simp; omega)
    rw [hmid, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)] at hx8
    have h20 : x8.size = 20 := (Option.some.inj hx8) ▸ hcoms _
    omega
  obtain ⟨idx7, hk7, idx6, hk6, idx5, hk5, idxt1, hkt1, H7, H6, H5, tag1,
    hw7_eq, hw6_eq, hw5_eq, hwt1_eq, hp3_eq, hT3_eq, hH7, hH6, hH5, htag1,
    hHash7, hHash6, hHash5, hR1⟩ := hcleanG3 hp3_74
  have hg8 := getElem?_app3_right (U := [tc, x2, ta]) (M := p3.map coms) (T := T3) (d := 77)
    (by simp [hp3_74])
  have he8 := eraseIdx_app3_right (U := [tc, x2, ta]) (M := p3.map coms) (T := T3) (d := 77)
    (by simp [hp3_74])
  simp only [List.length_cons, List.length_nil, List.length_map, hp3_74] at hg8 he8
  rw [hg8] at hx8; rw [he8] at hfr2
  have hU3 : ∀ u ∈ ([tc, x2, ta] : List ByteArray), u.size ≤ 4 := by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hU2 : ∀ u ∈ ([x2, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU3 u (List.mem_cons_of_mem _ hu)
  have hU1 : ∀ u ∈ ([ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU2 u (List.mem_cons_of_mem _ hu)
  have hfr2' : Runs ops .witnessV0 sc (tag87OpenCheck 117)
      (mkSt ((x8 :: [tc, x2, ta]) ++ p3.map coms ++ T3.eraseIdx 0) _ _ 0) sp4 := hfr2
  obtain ⟨w8, H8, p4, T4, hw8d, -, hp4_lo, hp4_hi, rfl, hcleanG4⟩ :=
    ghost_open87_clean hripe (by omega) (by omega) hU3 hfr2'
  -- Deferred tags LIFO (`m = 5` margin via `tag87_fixed_tag_roll_never_touches_pool`!)
  obtain ⟨wt2, tag2, p5, T5, hwt2d, hp5_lo, hp5_hi, rfl, hcleanT2⟩ :=
    ghost_tag87_margin hripe 2 hU2 rfl (by simp [tag87TagCheckPoolAfter]; omega) ht2
  obtain ⟨wt3, tag3, p6, T6, hwt3d, hp6_lo, hp6_hi, rfl, hcleanT3⟩ :=
    ghost_tag87_margin hripe 3 hU1 rfl (by simp [tag87TagCheckPoolAfter]; omega) ht3
  obtain ⟨wt4, tag4, p7, T7, hwt4d, hp7_lo, hp7_hi, rfl, hcleanT4⟩ :=
    ghost_tag87_margin hripe 4 (by simp) rfl (by simp [tag87TagCheckPoolAfter]; omega) ht4
  -- Force p7.length = 70 via tag87GatesFrom_len + starHub87_top_not_size20!
  have hp7_bounds := bounds4_87 hp4_lo hp4_hi hp5_lo hp5_hi hp6_lo hp6_hi hp7_lo hp7_hi
  rw [hp3_74] at hp7_bounds
  have hp7_70 : p7.length = 70 := by
    by_contra hne
    have hge71 : 71 ≤ p7.length := Nat.lt_of_le_of_ne hp7_bounds.1 (Ne.symm hne)
    obtain ⟨-, S3', hCeq, hC_len⟩ := tag87_pick_len ops .witnessV0 sc _ _ _ _ _ hC
    have hS3'_eq : S3' = [] ++ p7.map coms ++ T7 := (congrArg ExecState.stack hCeq).symm
    obtain ⟨-, pb4, hst4⟩ := tag87GatesFrom_len hlim hD
    rw [hst4] at hE
    have hlen_drop : (([] ++ p7.map coms ++ T7).drop 70).length = 38 := by
      rw [← hS3'_eq, List.length_drop]
      simp only [List.length_append, List.length_map, List.length_finRange, wit87T0,
        List.length_cons, List.length_nil] at hC_len
      omega
    have hgetTop : (([] ++ p7.map coms ++ T7).drop 70)[0]? =
        some (coms (p7[70]'(Nat.lt_of_lt_of_le (by decide) hge71))) := by
      simp only [List.nil_append, List.getElem?_drop, Nat.add_zero]
      rw [List.getElem?_append_left (by simp; exact Nat.lt_of_lt_of_le (by decide) hge71),
        List.getElem?_map, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) hge71)]
      rfl
    exact starHub87_top_not_size20 hpad hlen_drop hE hstk htop hgetTop (hcoms _)
  -- All 4 final rolls hit pool!
  have ⟨hp4_73, hp5_72, hp6_71⟩ : p4.length = 73 ∧ p5.length = 72 ∧ p6.length = 71 := by
    have h := squeeze4_87 hp4_lo hp4_hi hp5_lo hp5_hi hp6_lo hp6_hi hp7_lo hp7_hi (by rw [hp3_74, hp7_70])
    rw [hp7_70] at h; exact h
  obtain ⟨idx8, hk8, hw8_eq, hp4_eq, hT4_eq, hH8_get, hHash8⟩ :=
    hcleanG4 (by rw [hp4_73, hp3_74]) (by rw [hp3_74]; decide)
  obtain ⟨idxt2, hkt2, hwt2_eq, hp5_eq, htag2, hT5_eq, hR2⟩ :=
    hcleanT2 (by rw [hp5_72, hp4_73]) (by rw [hp4_73]; decide)
  obtain ⟨idxt3, hkt3, hwt3_eq, hp6_eq, htag3, hT6_eq, hR3⟩ :=
    hcleanT3 (by rw [hp6_71, hp5_72]) (by rw [hp5_72]; decide)
  obtain ⟨idxt4, hkt4, hwt4_eq, hp7_eq, htag4, hT7_eq, hR4⟩ :=
    hcleanT4 (by rw [hp7_70, hp6_71]) (by rw [hp6_71]; decide)
  -- Identify every witness element from wit87T0..wit87T6!
  subst hT1_eq hT2_eq hT3_eq hT4_eq hT5_eq hT6_eq hT7_eq
  have hT1_def : ((wit87T0 w).eraseIdx 0).eraseIdx 0 = wit87T1 w := rfl
  have hT2a_def : (((wit87T1 w).eraseIdx 0).eraseIdx 0).eraseIdx 0 = wit87T2a w := rfl
  have hT2_def : (wit87T2a w).eraseIdx 9 = wit87T2 w := rfl
  have hT3a_def : (((wit87T2 w).eraseIdx 0).eraseIdx 0).eraseIdx 0 = wit87T3a w := rfl
  have hT3_def : (wit87T3a w).eraseIdx 6 = wit87T3 w := rfl
  have hT4_def : (wit87T3 w).eraseIdx 0 = wit87T4 w := rfl
  simp only [List.length_cons, List.length_nil, hp3_74, hp4_73, hp5_72, hp6_71]
    at hw8_eq hH8_get hwt2_eq htag2 hwt3_eq htag3 hwt4_eq htag4 hD
  have hH8 := hH8_get (by decide)
  rw [hT1_def] at hx2 hx3 hx4 hH1 hH0 hH4 hH3 hH2 htag0 hx5 hx6 hx7 hH7 hH6 hH5 htag1 hx8 hH8 htag2 htag3 htag4 hD
  rw [hT2a_def] at hH4 hH3 hH2 htag0 hx5 hx6 hx7 hH7 hH6 hH5 htag1 hx8 hH8 htag2 htag3 htag4 hD
  rw [hT2_def] at hx5 hx6 hx7 hH7 hH6 hH5 htag1 hx8 hH8 htag2 htag3 htag4 hD
  rw [hT3a_def] at hH7 hH6 hH5 htag1 hx8 hH8 htag2 htag3 htag4 hD
  rw [hT3_def] at hx8 hH8 htag2 htag3 htag4 hD
  rw [hT4_def] at hH8 htag2 htag3 htag4 hD
  change (wit87T5 w)[5]? = some tag3 at htag3
  change (wit87T6 w)[5]? = some tag4 at htag4
  have hx0_eq : x0 = tag87WitIdx w 0 := (Option.some.inj hx0).symm
  have hx1_eq : x1 = tag87WitIdx w 1 := (Option.some.inj hx1).symm
  have hx2_eq : x2 = tag87WitIdx w 2 := (Option.some.inj hx2).symm
  have hx3_eq : x3 = tag87WitIdx w 3 := (Option.some.inj hx3).symm
  have hx4_eq : x4 = tag87WitIdx w 4 := (Option.some.inj hx4).symm
  have hx5_eq : x5 = tag87WitIdx w 5 := (Option.some.inj hx5).symm
  have hx6_eq : x6 = tag87WitIdx w 6 := (Option.some.inj hx6).symm
  have hx7_eq : x7 = tag87WitIdx w 7 := (Option.some.inj hx7).symm
  have hx8_eq : x8 = tag87WitIdx w 8 := (Option.some.inj hx8).symm
  have hH0_eq : H0 = tag87WitSigma w 0 := (Option.some.inj hH0).symm
  have hH1_eq : H1 = tag87WitSigma w 1 := (Option.some.inj hH1).symm
  have hH2_eq : H2 = tag87WitSigma w 2 := (Option.some.inj hH2).symm
  have hH3_eq : H3 = tag87WitSigma w 3 := (Option.some.inj hH3).symm
  have hH4_eq : H4 = tag87WitSigma w 4 := (Option.some.inj hH4).symm
  have hH5_eq : H5 = tag87WitSigma w 5 := (Option.some.inj hH5).symm
  have hH6_eq : H6 = tag87WitSigma w 6 := (Option.some.inj hH6).symm
  have hH7_eq : H7 = tag87WitSigma w 7 := (Option.some.inj hH7).symm
  have hH8_eq : H8 = tag87WitSigma w 8 := (Option.some.inj hH8).symm
  have ht0_eq : tag0 = tag87WitTag w 0 := (Option.some.inj htag0).symm
  have ht1_eq : tag1 = tag87WitTag w 1 := (Option.some.inj htag1).symm
  have ht2_eq : tag2 = tag87WitTag w 2 := (Option.some.inj htag2).symm
  have ht3_eq : tag3 = tag87WitTag w 3 := (Option.some.inj htag3).symm
  have ht4_eq : tag4 = tag87WitTag w 4 := (Option.some.inj htag4).symm
  have hwt2_val : (wt2 : ℤ) = (((w5 : ℤ) - w6).natAbs : ℤ) := Option.some.inj (hwt2d.symm.trans htc_dec)
  have hwt3_val : (wt3 : ℤ) = (w2 : ℤ) := Option.some.inj (hwt3d.symm.trans hw2d)
  have hwt4_val : (wt4 : ℤ) = (((w0 : ℤ) - w1).natAbs : ℤ) := Option.some.inj (hwt4d.symm.trans hta_dec)
  -- Build es, tags, nums and assemble PQSB.tag87PoolRunDepth!
  let P0 := List.finRange 84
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
  let t4 := p6[idxt4]'hkt4
  let es : Fin 9 → Fin 84 := ![e0, e1, e2, e3, e4, e5, e6, e7, e8]
  let tags : Fin 5 → Fin 84 := ![t0, t1, t2, t3, t4]
  let nums : Fin 9 → ℕ := ![w0, w1, w2, w3, w4, w5, w6, w7, w8]
  have hdepth : PQSB.tag87PoolRunDepth P0 nums = some (es, tags, p7) := by
    unfold PQSB.tag87PoolRunDepth
    have r1 : PQSB.takeAtIdx P0 (PQSB.tag87Depth nums 1) = some (e1, P1) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx1, by simp [PQSB.tag87Depth, PQSB.tag87Above, nums]; omega,
        List.getElem?_eq_getElem hk1, rfl⟩
    have r0 : PQSB.takeAtIdx P1 (PQSB.tag87Depth nums 0) = some (e0, p1) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx0, by simp [PQSB.tag87Depth, PQSB.tag87Above, nums]; omega,
        List.getElem?_eq_getElem hk0, hp1_eq⟩
    have r4 : PQSB.takeAtIdx p1 (PQSB.tag87Depth nums 4) = some (e4, p1.eraseIdx idx4) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx4, by simp [PQSB.tag87Depth, PQSB.tag87Above, nums]; omega,
        List.getElem?_eq_getElem hk4, rfl⟩
    have r3 : PQSB.takeAtIdx (p1.eraseIdx idx4) (PQSB.tag87Depth nums 3) =
        some (e3, (p1.eraseIdx idx4).eraseIdx idx3) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx3, by simp [PQSB.tag87Depth, PQSB.tag87Above, nums]; omega,
        List.getElem?_eq_getElem hk3, rfl⟩
    have r2 : PQSB.takeAtIdx ((p1.eraseIdx idx4).eraseIdx idx3) (PQSB.tag87Depth nums 2) =
        some (e2, ((p1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx2, by simp [PQSB.tag87Depth, PQSB.tag87Above, nums]; omega,
        List.getElem?_eq_getElem hk2, rfl⟩
    have rt0 : PQSB.takeAtIdx (((p1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2)
        (PQSB.tag87Join0 nums) = some (t0, p2) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt0, by
          unfold PQSB.tag87Join0; change (((w3 : ℤ) - w4).natAbs : ℤ) - 2 = (idxt0 : ℤ); omega,
        List.getElem?_eq_getElem hkt0, hp2_eq⟩
    have r7 : PQSB.takeAtIdx p2 (PQSB.tag87Depth nums 7) = some (e7, p2.eraseIdx idx7) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx7, by simp [PQSB.tag87Depth, PQSB.tag87Above, nums]; omega,
        List.getElem?_eq_getElem hk7, rfl⟩
    have r6 : PQSB.takeAtIdx (p2.eraseIdx idx7) (PQSB.tag87Depth nums 6) =
        some (e6, (p2.eraseIdx idx7).eraseIdx idx6) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx6, by simp [PQSB.tag87Depth, PQSB.tag87Above, nums]; omega,
        List.getElem?_eq_getElem hk6, rfl⟩
    have r5 : PQSB.takeAtIdx ((p2.eraseIdx idx7).eraseIdx idx6) (PQSB.tag87Depth nums 5) =
        some (e5, ((p2.eraseIdx idx7).eraseIdx idx6).eraseIdx idx5) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx5, by simp [PQSB.tag87Depth, PQSB.tag87Above, nums]; omega,
        List.getElem?_eq_getElem hk5, rfl⟩
    have rt1 : PQSB.takeAtIdx (((p2.eraseIdx idx7).eraseIdx idx6).eraseIdx idx5)
        (PQSB.tag87Join1 nums) = some (t1, p3) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt1, by simp [PQSB.tag87Join1, nums]; omega,
        List.getElem?_eq_getElem hkt1, hp3_eq⟩
    have r8 : PQSB.takeAtIdx p3 (PQSB.tag87Depth nums 8) = some (e8, p4) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx8, by simp [PQSB.tag87Depth, PQSB.tag87Above, nums]; omega,
        List.getElem?_eq_getElem hk8, hp4_eq⟩
    have rt2 : PQSB.takeAtIdx p4 (PQSB.tag87Join2 nums) = some (t2, p5) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt2, by
          unfold PQSB.tag87Join2; change (((w5 : ℤ) - w6).natAbs : ℤ) - 2 = (idxt2 : ℤ); omega,
        List.getElem?_eq_getElem hkt2, hp5_eq⟩
    have rt3 : PQSB.takeAtIdx p5 (PQSB.tag87Join3 nums) = some (t3, p6) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt3, by
          unfold PQSB.tag87Join3; change (w2 : ℤ) - 1 = (idxt3 : ℤ); omega,
        List.getElem?_eq_getElem hkt3, hp6_eq⟩
    have rt4 : PQSB.takeAtIdx p6 (PQSB.tag87Join4 nums) = some (t4, p7) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt4, by
          unfold PQSB.tag87Join4; change (((w0 : ℤ) - w1).natAbs : ℤ) = (idxt4 : ℤ); omega,
        List.getElem?_eq_getElem hkt4, hp7_eq⟩
    rw [r1, Option.bind_some, r0, Option.bind_some, r4, Option.bind_some, r3, Option.bind_some,
      r2, Option.bind_some, rt0, Option.bind_some, r7, Option.bind_some, r6, Option.bind_some,
      r5, Option.bind_some, rt1, Option.bind_some, r8, Option.bind_some, rt2, Option.bind_some,
      rt3, Option.bind_some, rt4, Option.map_some]
  have hpoolRun : PQSB.tag87PoolRun (List.finRange 84) es tags = some (nums, p7) :=
    PQSB.tag87PoolRun_of_depth (List.nodup_finRange 84) hdepth
  have hD' : Runs ops .witnessV0 sc (tag87GatesFrom limits 0)
      (mkSt (p7.map coms ++ tag87WitAfterPick w) 75
        ((starOwnerPrefix pub).size + (segwitPushComs coms).size +
          tag87PickPhase.size) 0) st4 := by
    have heq_st :
        mkSt ([] ++ p7.map coms ++ (((wit87T4 w).eraseIdx 5).eraseIdx 5).eraseIdx 5)
          (0 + 1 + 13 + 22 + 22 + 1 + 4 + 4 + 4 + 4)
          (0 + (starOwnerPrefix pub).size + (segwitPushComs coms).size +
            tag87Group1.size + tag87Group2.size + tag87Group3.size +
            (encodeSmallInt 77).size + 1 + (tag87OpenCheck 117).size +
            (tag87TagCheck 80).size + (tag87TagCheck 78).size + (tag87TagCheck 76).size) 0 =
        mkSt (p7.map coms ++ tag87WitAfterPick w) 75
          ((starOwnerPrefix pub).size + (segwitPushComs coms).size +
            tag87PickPhase.size) 0 := by
      have hpc_eq :
          0 + (starOwnerPrefix pub).size + (segwitPushComs coms).size +
            tag87Group1.size + tag87Group2.size + tag87Group3.size +
            (encodeSmallInt 77).size + 1 + (tag87OpenCheck 117).size +
            (tag87TagCheck 80).size + (tag87TagCheck 78).size + (tag87TagCheck 76).size =
          (starOwnerPrefix pub).size + (segwitPushComs coms).size +
            tag87PickPhase.size := by
        simpa [tag87TagCheckDepth, Nat.add_assoc] using hpcC
      exact mkSt_eq (by rw [List.nil_append]; rfl) (by decide) hpc_eq rfl
    rw [← heq_st]; exact hD
  refine ⟨es, tags, nums, p7, st4, st5, top, hpoolRun, hp7_70, ?_, ?_, ?_, hD', hE, hstk, htop⟩
  · intro i; fin_cases i
    · change decodeNum (tag87WitIdx w 0) = _; rw [← hx0_eq]; exact hw0d
    · change decodeNum (tag87WitIdx w 1) = _; rw [← hx1_eq]; exact hw1d
    · change decodeNum (tag87WitIdx w 2) = _; rw [← hx2_eq]; exact hw2d
    · change decodeNum (tag87WitIdx w 3) = _; rw [← hx3_eq]; exact hw3d
    · change decodeNum (tag87WitIdx w 4) = _; rw [← hx4_eq]; exact hw4d
    · change decodeNum (tag87WitIdx w 5) = _; rw [← hx5_eq]; exact hw5d
    · change decodeNum (tag87WitIdx w 6) = _; rw [← hx6_eq]; exact hw6d
    · change decodeNum (tag87WitIdx w 7) = _; rw [← hx7_eq]; exact hw7d
    · change decodeNum (tag87WitIdx w 8) = _; rw [← hx8_eq]; exact hw8d
  · intro i; fin_cases i
    · change ops.hash160 (tag87WitSigma w 0) = _; rw [← hH0_eq]; exact hHash0
    · change ops.hash160 (tag87WitSigma w 1) = _; rw [← hH1_eq]; exact hHash1
    · change ops.hash160 (tag87WitSigma w 2) = _; rw [← hH2_eq]; exact hHash2
    · change ops.hash160 (tag87WitSigma w 3) = _; rw [← hH3_eq]; exact hHash3
    · change ops.hash160 (tag87WitSigma w 4) = _; rw [← hH4_eq]; exact hHash4
    · change ops.hash160 (tag87WitSigma w 5) = _; rw [← hH5_eq]; exact hHash5
    · change ops.hash160 (tag87WitSigma w 6) = _; rw [← hH6_eq]; exact hHash6
    · change ops.hash160 (tag87WitSigma w 7) = _; rw [← hH7_eq]; exact hHash7
    · change ops.hash160 (tag87WitSigma w 8) = _; rw [← hH8_eq]; exact hHash8
  · intro k; fin_cases k
    · change ops.ripemd160 (tag87WitTag w 0) = _; rw [← ht0_eq]; exact hR0
    · change ops.ripemd160 (tag87WitTag w 1) = _; rw [← ht1_eq]; exact hR1
    · change ops.ripemd160 (tag87WitTag w 2) = _; rw [← ht2_eq]; exact hR2
    · change ops.ripemd160 (tag87WitTag w 3) = _; rw [← ht3_eq]; exact hR3
    · change ops.ripemd160 (tag87WitTag w 4) = _; rw [← ht4_eq]; exact hR4

/-! ### Section 5: Forward completeness (`tag87_pick_run : Tag87PickRun`) -/

private theorem getElem?_app3_pool84 {coms : Fin 84 → ByteArray} {U T : List ByteArray}
    {pool : List (Fin 84)} {idx : ℕ} {e : Fin 84} (hget : pool[idx]? = some e) :
    (U ++ pool.map coms ++ T)[U.length + idx]? = some (coms e) := by
  have hk : idx < pool.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [getElem?_app3_mid (by omega) (by simp; omega), Nat.add_sub_cancel_left,
    List.getElem?_map, hget]
  rfl

private theorem eraseIdx_app3_pool84 {coms : Fin 84 → ByteArray} {U T : List ByteArray}
    {pool pool' : List (Fin 84)} {idx : ℕ} {e : Fin 84} (hget : pool[idx]? = some e)
    (hpeq : pool' = pool.eraseIdx idx) :
    (U ++ pool.map coms ++ T).eraseIdx (U.length + idx) = U ++ pool'.map coms ++ T := by
  subst hpeq
  have hk : idx < pool.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [eraseIdx_app3_mid (by omega) (by simp; omega), Nat.add_sub_cancel_left, List.eraseIdx_map]

/-- **Forward execution of `tag87PickPhase` (`Tag87PickRun`).** -/
theorem tag87_pick_run : Tag87PickRun := by
  intro ops ver script coms w es ts nums rest n pc pb hwlen hrun hnums hH hT hn
  have hmax : MAX_OPS = 201 := rfl
  have hle : ∀ ℓ : Fin 9, nums ℓ < 128 := fun ℓ => (PQSB.tag87_84_numbers_le hrun ℓ).2
  have hdepth := PQSB.tag87PoolRunDepth_of_tag87PoolRun hrun
  unfold PQSB.tag87PoolRunDepth at hdepth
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
  obtain ⟨⟨t3, P13⟩, ht3, hdepth⟩ := Option.bind_eq_some_iff.mp hdepth
  obtain ⟨⟨t4, P14⟩, ht4, hres⟩ := Option.map_eq_some_iff.mp hdepth
  obtain ⟨hesEq, hres2⟩ := Prod.mk.inj hres
  obtain ⟨htsEq, rfl⟩ := Prod.mk.inj hres2
  dsimp only at he0 he4 he3 he2 ht0 he7 he6 he5 ht1 he8 ht2 ht3 ht4 hesEq htsEq
  have hes' : ∀ i : Fin 9, ![e0, e1, e2, e3, e4, e5, e6, e7, e8] i = es i := fun i => congrFun hesEq i
  have hts' : ∀ k : Fin 5, ![t0, t1, t2, t3, t4] k = ts k := fun k => congrFun htsEq k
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
  obtain ⟨kt4, hkt4, hget_t4, hP14⟩ := takeAtIdx_eq_some_iff.mp ht4
  let P0 := List.finRange 84
  have hp0 : P0.length = 84 := List.length_finRange
  have hp1 : P1.length = 83 := by have := length_eraseIdx_of_getElem? hget_e1; rw [List.length_finRange] at this; rw [hP1]; omega
  have hp2 : P2.length = 82 := by have := length_eraseIdx_of_getElem? hget_e0; rw [hP2]; omega
  have hp3 : P3.length = 81 := by have := length_eraseIdx_of_getElem? hget_e4; rw [hP3]; omega
  have hp4 : P4.length = 80 := by have := length_eraseIdx_of_getElem? hget_e3; rw [hP4]; omega
  have hp5 : P5.length = 79 := by have := length_eraseIdx_of_getElem? hget_e2; rw [hP5]; omega
  have hp6 : P6.length = 78 := by have := length_eraseIdx_of_getElem? hget_t0; rw [hP6]; omega
  have hp7 : P7.length = 77 := by have := length_eraseIdx_of_getElem? hget_e7; rw [hP7]; omega
  have hp8 : P8.length = 76 := by have := length_eraseIdx_of_getElem? hget_e6; rw [hP8]; omega
  have hp9 : P9.length = 75 := by have := length_eraseIdx_of_getElem? hget_e5; rw [hP9]; omega
  have hp10 : P10.length = 74 := by have := length_eraseIdx_of_getElem? hget_t1; rw [hP10]; omega
  have hp11 : P11.length = 73 := by have := length_eraseIdx_of_getElem? hget_e8; rw [hP11]; omega
  have hp12 : P12.length = 72 := by have := length_eraseIdx_of_getElem? hget_t2; rw [hP12]; omega
  have hp13 : P13.length = 71 := by have := length_eraseIdx_of_getElem? hget_t3; rw [hP13]; omega
  have hp14 : P14.length = 70 := by have := length_eraseIdx_of_getElem? hget_t4; rw [hP14]; omega
  have hnums' : ∀ i : Fin 9, decodeNum (tag87WitIdx w i) = some (nums i : ℤ) :=
    fun i => by simpa using hnums i
  let T0 := wit87T0 w; let T1 := wit87T1 w; let T2a := wit87T2a w; let T2 := wit87T2 w
  let T3a := wit87T3a w; let T3 := wit87T3 w; let T4 := wit87T4 w; let T5 := wit87T5 w; let T6 := wit87T6 w
  let ta := encodeNum ((((nums 0 : ℤ) - nums 1).natAbs : ℕ) : ℤ)
  let td0 := encodeNum ((((nums 3 : ℤ) - nums 4).natAbs : ℕ) : ℤ)
  let tc := encodeNum ((((nums 5 : ℤ) - nums 6).natAbs : ℕ) : ℤ)
  have hta_lt : ((nums 0 : ℤ) - nums 1).natAbs < 2 ^ 31 := by have := hle 0; have := hle 1; omega
  have hd0_lt : ((nums 3 : ℤ) - nums 4).natAbs < 2 ^ 31 := by have := hle 3; have := hle 4; omega
  have htc_lt : ((nums 5 : ℤ) - nums 6).natAbs < 2 ^ 31 := by have := hle 5; have := hle 6; omega
  rw [drop1_eq_wit87T0 hwlen]
  apply Runs.of_exists_pc
  -- Group 1: P2(0, 1)
  have hb1 : ∃ pc1, Runs ops ver script tag87Group1 (mkSt (P0.map coms ++ T0) n pc pb)
      (mkSt ([ta] ++ P2.map coms ++ T1) (n + 13) pc1 pb) := by
    have hr1 : (P0.map coms ++ T0)[84]? = some (tag87WitIdx w 0) := by
      rw [List.getElem?_append_right (by simp [hp0])]; simp [hp0]; rfl
    have he1' : (P0.map coms ++ T0).eraseIdx 84 = P0.map coms ++ T0.eraseIdx 0 := by
      rw [List.eraseIdx_append_of_length_le (by simp [hp0])]; simp [hp0]
    have hr2 : (tag87WitIdx w 0 :: (P0.map coms ++ T0.eraseIdx 0))[85]? = some (tag87WitIdx w 1) := by
      simp only [List.getElem?_cons_succ]; rw [List.getElem?_append_right (by simp [hp0])]; simp [hp0]; rfl
    have he2' : (tag87WitIdx w 0 :: (P0.map coms ++ T0.eraseIdx 0)).eraseIdx 85 =
        tag87WitIdx w 0 :: (P0.map coms ++ T1) := by
      simp only [List.eraseIdx_cons_succ]; rw [List.eraseIdx_append_of_length_le (by simp [hp0])]; simp [hp0]; rfl
    have hX1 := getElem?_app3_pool84 (coms := coms) (U := [tag87WitIdx w 0, tag87WitIdx w 1, tag87WitIdx w 0]) (T := T1) hget_e1
    have heX1 := eraseIdx_app3_pool84 (coms := coms) (U := [tag87WitIdx w 0, tag87WitIdx w 1, tag87WitIdx w 0]) (T := T1) hget_e1 hP1
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX1 heX1
    have hH1 : (([tag87WitIdx w 0, tag87WitIdx w 1, tag87WitIdx w 0] ++ P0.map coms ++ T1).eraseIdx (3 + ke1))[124]? =
        some (tag87WitSigma w 1) := by
      rw [heX1, getElem?_app3_right (by simp [hp1])]; simp [hp1]; rfl
    have hX0 := getElem?_app3_pool84 (coms := coms) (U := [tag87WitIdx w 1, tag87WitIdx w 0]) (T := T1) hget_e0
    have heX0 := eraseIdx_app3_pool84 (coms := coms) (U := [tag87WitIdx w 1, tag87WitIdx w 0]) (T := T1) hget_e0 hP2
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX0 heX0
    have hH0 : (([tag87WitIdx w 1, tag87WitIdx w 0] ++ P1.map coms ++ T1).eraseIdx (2 + ke0))[121]? =
        some (tag87WitSigma w 0) := by
      rw [heX0, getElem?_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have hw1_eq : nums 1 = 3 + ke1 := by simp [PQSB.tag87Depth, PQSB.tag87Above] at hke1; omega
    have hw0_eq : nums 0 = 2 + ke0 := by simp [PQSB.tag87Depth, PQSB.tag87Above] at hke0; omega
    refine ⟨_, split_group1.mpr
      ⟨_, _, _, _, _,
       fixedRoll87_run (by omega) hr1 (by omega) (by simp [hp0, T0, wit87T0, MAX_STACK]),
       by rw [he1']; exact fixedRoll87_run (by omega) hr2 (by omega) (by simp [hp0, T0, wit87T0, MAX_STACK]),
       by
         rw [he2', runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))]
         t87_goal []
         exact ⟨by omega, by simp [hp0, T1, wit87T1, wit87T0, MAX_STACK], rfl⟩,
       openCheck87_run (by omega) (by omega) (by rw [hnums' 1, hw1_eq]) hX1 hH1
         (by rw [hH 1, ← hes' 1]; rfl) (by omega) (by simp [T1, wit87T1, wit87T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tag87WitIdx w 0, tag87WitIdx w 1, tag87WitIdx w 0] ++ P0.map coms ++ T1).eraseIdx (3 + ke1))) _ _ _) _
         rw [heX1]
         exact openCheck87_run (by omega) (by omega) (by rw [hnums' 0, hw0_eq]) hX0 hH0
           (by rw [hH 0, ← hes' 0]; rfl) (by omega) (by simp [hp1, T1, wit87T1, wit87T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tag87WitIdx w 1, tag87WitIdx w 0] ++ P1.map coms ++ T1).eraseIdx (2 + ke0))) _ _ _) _
         rw [heX0]
         exact subAbs87_run (hnums' 1) (hnums' 0) hta_lt (by omega)
           (by simp [hp2, T1, wit87T1, wit87T0, MAX_STACK])⟩⟩
  obtain ⟨pc1, hrun1⟩ := hb1
  -- Group 2: F3sf(2, 3, 4)
  have hb2 : ∃ pc2, Runs ops ver script tag87Group2 (mkSt ([ta] ++ P2.map coms ++ T1) (n + 13) pc1 pb)
      (mkSt ([tag87WitIdx w 2, ta] ++ P6.map coms ++ T2) (n + 35) pc2 pb) := by
    have hr2 : ([ta] ++ P2.map coms ++ T1)[83]? = some (tag87WitIdx w 2) := by
      rw [getElem?_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have he2' : ([ta] ++ P2.map coms ++ T1).eraseIdx 83 = [ta] ++ P2.map coms ++ T1.eraseIdx 0 := by
      rw [eraseIdx_app3_right (by simp [hp2])]; simp [hp2]
    have hr3 : (tag87WitIdx w 2 :: ([ta] ++ P2.map coms ++ T1.eraseIdx 0))[84]? = some (tag87WitIdx w 3) := by
      change ([tag87WitIdx w 2, ta] ++ P2.map coms ++ T1.eraseIdx 0)[84]? = _
      rw [getElem?_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have he3' : (tag87WitIdx w 2 :: ([ta] ++ P2.map coms ++ T1.eraseIdx 0)).eraseIdx 84 =
        [tag87WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0 := by
      change ([tag87WitIdx w 2, ta] ++ P2.map coms ++ T1.eraseIdx 0).eraseIdx 84 = _
      rw [eraseIdx_app3_right (by simp [hp2])]; simp [hp2]
    have hr4 : (tag87WitIdx w 3 :: ([tag87WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0))[85]? =
        some (tag87WitIdx w 4) := by
      change ([tag87WitIdx w 3, tag87WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0)[85]? = _
      rw [getElem?_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have he4' : (tag87WitIdx w 3 :: ([tag87WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0)).eraseIdx 85 =
        [tag87WitIdx w 3, tag87WitIdx w 2, ta] ++ P2.map coms ++ T2a := by
      change ([tag87WitIdx w 3, tag87WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0).eraseIdx 85 = _
      rw [eraseIdx_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have hX4 := getElem?_app3_pool84 (coms := coms) (U := [tag87WitIdx w 3, tag87WitIdx w 2, tag87WitIdx w 4, tag87WitIdx w 3, tag87WitIdx w 2, ta]) (T := T2a) hget_e4
    have heX4 := eraseIdx_app3_pool84 (coms := coms) (U := [tag87WitIdx w 3, tag87WitIdx w 2, tag87WitIdx w 4, tag87WitIdx w 3, tag87WitIdx w 2, ta]) (T := T2a) hget_e4 hP3
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX4 heX4
    have hH4 : (([tag87WitIdx w 3, tag87WitIdx w 2, tag87WitIdx w 4, tag87WitIdx w 3, tag87WitIdx w 2, ta] ++ P2.map coms ++ T2a).eraseIdx (6 + ke4))[125]? =
        some (tag87WitSigma w 4) := by
      rw [heX4, getElem?_app3_right (by simp [hp3])]; simp [hp3]; rfl
    have hX3 := getElem?_app3_pool84 (coms := coms) (U := [tag87WitIdx w 2, tag87WitIdx w 4, tag87WitIdx w 3, tag87WitIdx w 2, ta]) (T := T2a) hget_e3
    have heX3 := eraseIdx_app3_pool84 (coms := coms) (U := [tag87WitIdx w 2, tag87WitIdx w 4, tag87WitIdx w 3, tag87WitIdx w 2, ta]) (T := T2a) hget_e3 hP4
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX3 heX3
    have hH3 : (([tag87WitIdx w 2, tag87WitIdx w 4, tag87WitIdx w 3, tag87WitIdx w 2, ta] ++ P3.map coms ++ T2a).eraseIdx (5 + ke3))[122]? =
        some (tag87WitSigma w 3) := by
      rw [heX3, getElem?_app3_right (by simp [hp4])]; simp [hp4]; rfl
    have hX2 := getElem?_app3_pool84 (coms := coms) (U := [tag87WitIdx w 4, tag87WitIdx w 3, tag87WitIdx w 2, ta]) (T := T2a) hget_e2
    have heX2 := eraseIdx_app3_pool84 (coms := coms) (U := [tag87WitIdx w 4, tag87WitIdx w 3, tag87WitIdx w 2, ta]) (T := T2a) hget_e2 hP5
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX2 heX2
    have hH2 : (([tag87WitIdx w 4, tag87WitIdx w 3, tag87WitIdx w 2, ta] ++ P4.map coms ++ T2a).eraseIdx (4 + ke2))[119]? =
        some (tag87WitSigma w 2) := by
      rw [heX2, getElem?_app3_right (by simp [hp5])]; simp [hp5]; rfl
    have hXt0 := getElem?_app3_pool84 (coms := coms) (U := [tag87WitIdx w 2, ta]) (T := T2a) hget_t0
    have heXt0 := eraseIdx_app3_pool84 (coms := coms) (U := [tag87WitIdx w 2, ta]) (T := T2a) hget_t0 hP6
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hXt0 heXt0
    have htag0 : (([tag87WitIdx w 2, ta] ++ P5.map coms ++ T2a).eraseIdx (2 + kt0))[89]? =
        some (tag87WitTag w 0) := by
      rw [heXt0, getElem?_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have heTag0 : (([tag87WitIdx w 2, ta] ++ P5.map coms ++ T2a).eraseIdx (2 + kt0)).eraseIdx 89 =
        [tag87WitIdx w 2, ta] ++ P6.map coms ++ T2 := by
      rw [heXt0, eraseIdx_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have hw4_eq : nums 4 = 6 + ke4 := by simp [PQSB.tag87Depth, PQSB.tag87Above] at hke4; omega
    have hw3_eq : nums 3 = 5 + ke3 := by simp [PQSB.tag87Depth, PQSB.tag87Above] at hke3; omega
    have hw2_eq : nums 2 = 4 + ke2 := by simp [PQSB.tag87Depth, PQSB.tag87Above] at hke2; omega
    have hdec_td0 : decodeNum td0 = some ((2 + kt0 : ℕ) : ℤ) := by
      have h1 := decodeNum_encodeNum_nat hd0_lt
      unfold PQSB.tag87Join0 at hkt0
      have : ((nums 3 : ℤ) - nums 4).natAbs = 2 + kt0 := by omega
      simpa [td0, this] using h1
    refine ⟨_, split_group2.mpr
      ⟨_, _, _, _, _, _, _, _,
       fixedRoll87_run (by omega) hr2 (by omega) (by simp [hp2, T1, wit87T1, wit87T0, MAX_STACK]),
       by rw [he2']; exact fixedRoll87_run (by omega) hr3 (by omega) (by simp [hp2, T1, wit87T1, wit87T0, MAX_STACK]),
       by rw [he3']; exact fixedRoll87_run (by omega) hr4 (by omega) (by simp [hp2, T1, wit87T1, wit87T0, MAX_STACK]),
       by
         rw [he4', runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))]
         t87_goal []
         exact ⟨by omega, by simp [hp2, T2a, wit87T2a, wit87T0, MAX_STACK], rfl⟩,
       openCheck87_run (by omega) (by omega) (by rw [hnums' 4, hw4_eq]) hX4 hH4
         (by rw [hH 4, ← hes' 4]; rfl) (by omega) (by simp [hp2, T2a, wit87T2a, wit87T0, MAX_STACK]),
       by
         rw [heX4]
         exact openCheck87_run (by omega) (by omega) (by rw [hnums' 3, hw3_eq]) hX3 hH3
           (by rw [hH 3, ← hes' 3]; rfl) (by omega) (by simp [hp3, T2a, wit87T2a, wit87T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tag87WitIdx w 2, tag87WitIdx w 4, tag87WitIdx w 3, tag87WitIdx w 2, ta] ++ P3.map coms ++ T2a).eraseIdx (5 + ke3))) _ _ _) _
         rw [heX3]
         exact openCheck87_run (by omega) (by omega) (by rw [hnums' 2, hw2_eq]) hX2 hH2
           (by rw [hH 2, ← hes' 2]; rfl) (by omega) (by simp [hp4, T2a, wit87T2a, wit87T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tag87WitIdx w 4, tag87WitIdx w 3, tag87WitIdx w 2, ta] ++ P4.map coms ++ T2a).eraseIdx (4 + ke2))) _ _ _) _
         rw [heX2]
         exact subAbs87_run (hnums' 4) (hnums' 3) hd0_lt (by omega)
           (by simp [hp5, T2a, wit87T2a, wit87T0, MAX_STACK]),
       by
         have hr := tagCheck87_run (ops := ops) (ver := ver) (script := script) (dTag := 90)
           (n := n + 13 + 1 + 1 + 1 + 1 + 4 + 4 + 4 + 2)
           (pc := pc1 + (encodeSmallInt 83).size + 1 + (encodeSmallInt 84).size + 1 +
             (encodeSmallInt 85).size + 1 + 1 + (tag87OpenCheck 126).size +
             (tag87OpenCheck 123).size + (tag87OpenCheck 120).size + 2)
           (pb := pb) (by omega) (by omega) hdec_td0 hXt0 htag0
           (by rw [hT 0, ← hts' 0]; rfl) (by omega)
           (by simp [hp5, T2a, wit87T2a, wit87T0, MAX_STACK])
         have h35 : n + 13 + 1 + 1 + 1 + 1 + 4 + 4 + 4 + 2 + 4 = n + 35 := by omega
         rw [heTag0, h35] at hr
         exact hr⟩⟩
  obtain ⟨pc2, hrun2⟩ := hb2
  -- Group 3: F21(5, 6, 7)
  have hb3 : ∃ pc3, Runs ops ver script tag87Group3
      (mkSt ([tag87WitIdx w 2, ta] ++ P6.map coms ++ T2) (n + 35) pc2 pb)
      (mkSt ([tc, tag87WitIdx w 2, ta] ++ P10.map coms ++ T3) (n + 57) pc3 pb) := by
    have hr5 : ([tag87WitIdx w 2, ta] ++ P6.map coms ++ T2)[80]? = some (tag87WitIdx w 5) := by
      rw [getElem?_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have he5' : ([tag87WitIdx w 2, ta] ++ P6.map coms ++ T2).eraseIdx 80 =
        [tag87WitIdx w 2, ta] ++ P6.map coms ++ T2.eraseIdx 0 := by
      rw [eraseIdx_app3_right (by simp [hp6])]; simp [hp6]
    have hr6 : (tag87WitIdx w 5 :: ([tag87WitIdx w 2, ta] ++ P6.map coms ++ T2.eraseIdx 0))[81]? =
        some (tag87WitIdx w 6) := by
      change ([tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P6.map coms ++ T2.eraseIdx 0)[81]? = _
      rw [getElem?_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have he6' : (tag87WitIdx w 5 :: ([tag87WitIdx w 2, ta] ++ P6.map coms ++ T2.eraseIdx 0)).eraseIdx 81 =
        [tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P6.map coms ++ (T2.eraseIdx 0).eraseIdx 0 := by
      change ([tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P6.map coms ++ T2.eraseIdx 0).eraseIdx 81 = _
      rw [eraseIdx_app3_right (by simp [hp6])]; simp [hp6]
    have hr7 : (tag87WitIdx w 6 :: ([tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P6.map coms ++ (T2.eraseIdx 0).eraseIdx 0))[82]? =
        some (tag87WitIdx w 7) := by
      change ([tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P6.map coms ++ (T2.eraseIdx 0).eraseIdx 0)[82]? = _
      rw [getElem?_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have he7' : (tag87WitIdx w 6 :: ([tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P6.map coms ++ (T2.eraseIdx 0).eraseIdx 0)).eraseIdx 82 =
        [tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P6.map coms ++ T3a := by
      change ([tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P6.map coms ++ (T2.eraseIdx 0).eraseIdx 0).eraseIdx 82 = _
      rw [eraseIdx_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have hX7 := getElem?_app3_pool84 (coms := coms) (U := [tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 7, tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta]) (T := T3a) hget_e7
    have heX7 := eraseIdx_app3_pool84 (coms := coms) (U := [tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 7, tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta]) (T := T3a) hget_e7 hP7
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX7 heX7
    have hH7 : (([tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 7, tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P6.map coms ++ T3a).eraseIdx (7 + ke7))[124]? =
        some (tag87WitSigma w 7) := by
      rw [heX7, getElem?_app3_right (by simp [hp7])]; simp [hp7]; rfl
    have hX6 := getElem?_app3_pool84 (coms := coms) (U := [tag87WitIdx w 5, tag87WitIdx w 7, tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta]) (T := T3a) hget_e6
    have heX6 := eraseIdx_app3_pool84 (coms := coms) (U := [tag87WitIdx w 5, tag87WitIdx w 7, tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta]) (T := T3a) hget_e6 hP8
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX6 heX6
    have hH6 : (([tag87WitIdx w 5, tag87WitIdx w 7, tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P7.map coms ++ T3a).eraseIdx (6 + ke6))[120]? =
        some (tag87WitSigma w 6) := by
      rw [heX6, getElem?_app3_right (by simp [hp8])]; simp [hp8]; rfl
    have hX5 := getElem?_app3_pool84 (coms := coms) (U := [tag87WitIdx w 7, tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta]) (T := T3a) hget_e5
    have heX5 := eraseIdx_app3_pool84 (coms := coms) (U := [tag87WitIdx w 7, tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta]) (T := T3a) hget_e5 hP9
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX5 heX5
    have hH5 : (([tag87WitIdx w 7, tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P8.map coms ++ T3a).eraseIdx (5 + ke5))[115]? =
        some (tag87WitSigma w 5) := by
      rw [heX5, getElem?_app3_right (by simp [hp9])]; simp [hp9]; rfl
    have hXt1 := getElem?_app3_pool84 (coms := coms) (U := [tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta]) (T := T3a) hget_t1
    have heXt1 := eraseIdx_app3_pool84 (coms := coms) (U := [tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta]) (T := T3a) hget_t1 hP10
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hXt1 heXt1
    have htag1 : (([tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P9.map coms ++ T3a).eraseIdx (4 + kt1))[84]? =
        some (tag87WitTag w 1) := by
      rw [heXt1, getElem?_app3_right (by simp [hp10])]; simp [hp10]; rfl
    have heTag1 : (([tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P9.map coms ++ T3a).eraseIdx (4 + kt1)).eraseIdx 84 =
        [tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P10.map coms ++ T3 := by
      rw [heXt1, eraseIdx_app3_right (by simp [hp10])]; simp [hp10]; rfl
    have hw7_eq : nums 7 = 7 + ke7 := by simp [PQSB.tag87Depth, PQSB.tag87Above] at hke7; omega
    have hw6_eq : nums 6 = 6 + ke6 := by simp [PQSB.tag87Depth, PQSB.tag87Above] at hke6; omega
    have hw5_eq : nums 5 = 5 + ke5 := by simp [PQSB.tag87Depth, PQSB.tag87Above] at hke5; omega
    have hwt1_eq : nums 7 = 4 + kt1 := by simp [PQSB.tag87Join1] at hkt1; omega
    refine ⟨_, split_group3.mpr
      ⟨_, _, _, _, _, _, _, _,
       fixedRoll87_run (by omega) hr5 (by omega) (by simp [hp6, T2, wit87T2, wit87T2a, wit87T0, MAX_STACK]),
       by rw [he5']; exact fixedRoll87_run (by omega) hr6 (by omega) (by simp [hp6, T2, wit87T2, wit87T2a, wit87T0, MAX_STACK]),
       by rw [he6']; exact fixedRoll87_run (by omega) hr7 (by omega) (by simp [hp6, T2, wit87T2, wit87T2a, wit87T0, MAX_STACK]),
       by
         rw [he7', runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))]
         t87_goal []
         exact ⟨by omega, by simp [hp6, T3a, wit87T3a, wit87T2, wit87T2a, wit87T0, MAX_STACK], rfl⟩,
       openCheck87_run (by omega) (by omega) (by rw [hnums' 7, hw7_eq]) hX7 hH7
         (by rw [hH 7, ← hes' 7]; rfl) (by omega) (by simp [hp6, T3a, wit87T3a, wit87T2, wit87T2a, wit87T0, MAX_STACK]),
       by
         rw [heX7]
         exact openCheck87_run (by omega) (by omega) (by rw [hnums' 6, hw6_eq]) hX6 hH6
           (by rw [hH 6, ← hes' 6]; rfl) (by omega) (by simp [hp7, T3a, wit87T3a, wit87T2, wit87T2a, wit87T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tag87WitIdx w 5, tag87WitIdx w 7, tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P7.map coms ++ T3a).eraseIdx (6 + ke6))) _ _ _) _
         rw [heX6]
         exact openCheck87_run (by omega) (by omega) (by rw [hnums' 5, hw5_eq]) hX5 hH5
           (by rw [hH 5, ← hes' 5]; rfl) (by omega) (by simp [hp8, T3a, wit87T3a, wit87T2, wit87T2a, wit87T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tag87WitIdx w 7, tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P8.map coms ++ T3a).eraseIdx (5 + ke5))) _ _ _) _
         rw [heX5]
         exact tagCheck87_run (by omega) (by omega) (by rw [hnums' 7, hwt1_eq]) hXt1 htag1
           (by rw [hT 1, ← hts' 1]; rfl) (by omega) (by simp [hp9, T3a, wit87T3a, wit87T2, wit87T2a, wit87T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tag87WitIdx w 6, tag87WitIdx w 5, tag87WitIdx w 2, ta] ++ P9.map coms ++ T3a).eraseIdx (4 + kt1)).eraseIdx 84) _ _ _) _
         rw [heTag1]
         exact subAbs87_run (hnums' 6) (hnums' 5) htc_lt (by omega)
           (by simp [hp10, T3, wit87T3, wit87T3a, wit87T2, wit87T2a, wit87T0, MAX_STACK])⟩⟩
  obtain ⟨pc3, hrun3⟩ := hb3
  -- Group 4: F1(8)
  have hb4 : ∃ pc4, Runs ops ver script tag87Group4
      (mkSt ([tc, tag87WitIdx w 2, ta] ++ P10.map coms ++ T3) (n + 57) pc3 pb)
      (mkSt ([tc, tag87WitIdx w 2, ta] ++ P11.map coms ++ T4) (n + 62) pc4 pb) := by
    have hr8 : ([tc, tag87WitIdx w 2, ta] ++ P10.map coms ++ T3)[77]? = some (tag87WitIdx w 8) := by
      rw [getElem?_app3_right (by simp [hp10])]; simp [hp10]; rfl
    have he8' : ([tc, tag87WitIdx w 2, ta] ++ P10.map coms ++ T3).eraseIdx 77 =
        [tc, tag87WitIdx w 2, ta] ++ P10.map coms ++ T4 := by
      rw [eraseIdx_app3_right (by simp [hp10])]; simp [hp10]; rfl
    have hX8 := getElem?_app3_pool84 (coms := coms) (U := [tc, tag87WitIdx w 2, ta]) (T := T4) hget_e8
    have heX8 := eraseIdx_app3_pool84 (coms := coms) (U := [tc, tag87WitIdx w 2, ta]) (T := T4) hget_e8 hP11
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX8 heX8
    have hH8 : (([tc, tag87WitIdx w 2, ta] ++ P10.map coms ++ T4).eraseIdx (3 + ke8))[116]? =
        some (tag87WitSigma w 8) := by
      rw [heX8, getElem?_app3_right (by simp [hp11])]; simp [hp11]; rfl
    have hw8_eq : nums 8 = 3 + ke8 := by simp [PQSB.tag87Depth, PQSB.tag87Above] at hke8; omega
    refine ⟨_, split_group4.mpr
      ⟨_,
       fixedRoll87_run (by omega) hr8 (by omega) (by simp [hp10, T3, wit87T3, wit87T3a, wit87T2, wit87T2a, wit87T0, MAX_STACK]),
       by
         rw [he8']
         have hr := openCheck87_run (ops := ops) (ver := ver) (script := script)
           (dPick := 117) (n := n + 57 + 1) (pc := pc3 + (encodeSmallInt 77).size + 1)
           (pb := pb) (by omega) (by omega) (by rw [hnums' 8, hw8_eq]) hX8 hH8
           (by rw [hH 8, ← hes' 8]; rfl) (by omega)
           (by simp [hp10, T4, wit87T4, wit87T3, wit87T3a, wit87T2, wit87T2a, wit87T0, MAX_STACK])
         rw [heX8] at hr; exact hr⟩⟩
  obtain ⟨pc4, hrun4⟩ := hb4
  -- Deferred tags LIFO: tag(80), tag(78), tag(76)
  have hrun5 : Runs ops ver script (tag87TagCheck 80)
      (mkSt ([tc, tag87WitIdx w 2, ta] ++ P11.map coms ++ T4) (n + 62) pc4 pb)
      (mkSt ([tag87WitIdx w 2, ta] ++ P12.map coms ++ T5) (n + 66) (pc4 + (tag87TagCheck 80).size) pb) := by
    have hXt2 := getElem?_app3_pool84 (coms := coms) (U := [tag87WitIdx w 2, ta]) (T := T4) hget_t2
    have heXt2 := eraseIdx_app3_pool84 (coms := coms) (U := [tag87WitIdx w 2, ta]) (T := T4) hget_t2 hP12
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hXt2 heXt2
    have htag2 : (([tag87WitIdx w 2, ta] ++ P11.map coms ++ T4).eraseIdx (2 + kt2))[79]? =
        some (tag87WitTag w 2) := by
      rw [heXt2, getElem?_app3_right (by simp [hp12])]; simp [hp12]; rfl
    have heTag2 : (([tag87WitIdx w 2, ta] ++ P11.map coms ++ T4).eraseIdx (2 + kt2)).eraseIdx 79 =
        [tag87WitIdx w 2, ta] ++ P12.map coms ++ T5 := by
      rw [heXt2, eraseIdx_app3_right (by simp [hp12])]; simp [hp12]; rfl
    have hdec_tc : decodeNum tc = some ((2 + kt2 : ℕ) : ℤ) := by
      have h1 := decodeNum_encodeNum_nat htc_lt
      unfold PQSB.tag87Join2 at hkt2
      have : ((nums 5 : ℤ) - nums 6).natAbs = 2 + kt2 := by omega
      simpa [tc, this] using h1
    have hr := tagCheck87_run (ops := ops) (ver := ver) (script := script)
      (dTag := 80) (n := n + 62) (pc := pc4) (pb := pb)
      (by omega) (by omega) hdec_tc hXt2 htag2
      (by rw [hT 2, ← hts' 2]; rfl) (by omega)
      (by simp [hp11, T4, wit87T4, wit87T3, wit87T3a, wit87T2, wit87T2a, wit87T0, MAX_STACK])
    rw [heTag2] at hr; exact hr
  have hrun6 : Runs ops ver script (tag87TagCheck 78)
      (mkSt ([tag87WitIdx w 2, ta] ++ P12.map coms ++ T5) (n + 66) (pc4 + (tag87TagCheck 80).size) pb)
      (mkSt ([ta] ++ P13.map coms ++ T6) (n + 70)
        (pc4 + (tag87TagCheck 80).size + (tag87TagCheck 78).size) pb) := by
    have hXt3 := getElem?_app3_pool84 (coms := coms) (U := [ta]) (T := T5) hget_t3
    have heXt3 := eraseIdx_app3_pool84 (coms := coms) (U := [ta]) (T := T5) hget_t3 hP13
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at hXt3 heXt3
    have htag3 : (([ta] ++ P12.map coms ++ T5).eraseIdx (1 + kt3))[77]? = some (tag87WitTag w 3) := by
      rw [heXt3, getElem?_app3_right (by simp [hp13])]; simp [hp13]; rfl
    have heTag3 : (([ta] ++ P12.map coms ++ T5).eraseIdx (1 + kt3)).eraseIdx 77 =
        [ta] ++ P13.map coms ++ T6 := by
      rw [heXt3, eraseIdx_app3_right (by simp [hp13])]; simp [hp13]; rfl
    have hw2_t3 : nums 2 = 1 + kt3 := by unfold PQSB.tag87Join3 at hkt3; omega
    have hr := tagCheck87_run (ops := ops) (ver := ver) (script := script)
      (dTag := 78) (n := n + 66) (pc := pc4 + (tag87TagCheck 80).size) (pb := pb)
      (by omega) (by omega) (by rw [hnums' 2, hw2_t3]) hXt3 htag3
      (by rw [hT 3, ← hts' 3]; rfl) (by omega)
      (by simp [hp12, T5, wit87T5, wit87T4, wit87T3, wit87T3a, wit87T2, wit87T2a, wit87T0, MAX_STACK])
    rw [heTag3] at hr; exact hr
  have hrun7 : Runs ops ver script (tag87TagCheck 76)
      (mkSt ([ta] ++ P13.map coms ++ T6) (n + 70)
        (pc4 + (tag87TagCheck 80).size + (tag87TagCheck 78).size) pb)
      (mkSt (P14.map coms ++ tag87WitAfterPick w) (n + 74)
        (pc4 + (tag87TagCheck 80).size + (tag87TagCheck 78).size + (tag87TagCheck 76).size) pb) := by
    have hXt4 := getElem?_app3_pool84 (coms := coms) (U := []) (T := T6) hget_t4
    have heXt4 := eraseIdx_app3_pool84 (coms := coms) (U := []) (T := T6) hget_t4 hP14
    simp only [List.length_nil, Nat.zero_add, List.nil_append] at hXt4 heXt4
    have htag4 : ((P13.map coms ++ T6).eraseIdx kt4)[75]? = some (tag87WitTag w 4) := by
      rw [heXt4, List.getElem?_append_right (by simp [hp14])]; simp [hp14]; rfl
    have heTag4 : ((P13.map coms ++ T6).eraseIdx kt4).eraseIdx 75 =
        P14.map coms ++ tag87WitAfterPick w := by
      rw [heXt4, List.eraseIdx_append_of_length_le (by simp [hp14])]; simp [hp14]; rfl
    have hdec_ta : decodeNum ta = some (kt4 : ℤ) := by
      have h1 := decodeNum_encodeNum_nat hta_lt
      unfold PQSB.tag87Join4 at hkt4
      have : ((nums 0 : ℤ) - nums 1).natAbs = kt4 := by omega
      simpa [ta, this] using h1
    have hr := tagCheck87_run (ops := ops) (ver := ver) (script := script)
      (dTag := 76) (n := n + 70) (pc := pc4 + (tag87TagCheck 80).size + (tag87TagCheck 78).size)
      (pb := pb) (by omega) (by omega) hdec_ta hXt4 htag4
      (by rw [hT 4, ← hts' 4]; rfl) (by omega)
      (by simp [hp13, T6, wit87T6, wit87T5, wit87T4, wit87T3, wit87T3a, wit87T2, wit87T2a, wit87T0, MAX_STACK])
    rw [heTag4] at hr; exact hr
  exact ⟨_, split_pickPhase87.mpr ⟨_, _, _, _, _, _, hrun1, hrun2, hrun3, hrun4, hrun5, hrun6, hrun7⟩⟩

end PQSB.Script
