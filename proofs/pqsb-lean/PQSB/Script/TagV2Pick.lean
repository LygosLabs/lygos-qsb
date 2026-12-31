/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Soundness and completeness of the 113-byte `Opt2212f` pick phase (`tagV2PickPhase`, with the
`m = 4` tag-margin layout `119/111/109/107`) for Standard Lock v2 (`tags-80-v2` and `tags-88-v2`):
* Exact block-level operational inversions and forward runs (`tagV2OpenCheck`, `tagV2TagCheck`,
  `tagV2Pair0`, `tagV2Fused21`, `tagV2Pair2`, `tagV2Free7`, `tagV2DeferredTags`);
* Stack-length conservation (`tagV2_pick_len : TagV2PickLen`), gate drop/op accounting
  (`tagV2GatesFrom_len`), and unconditional witness-length extraction (`tagV2_run_witness_len :
  w.length = 48`);
* Out-of-pool variable `OP_ROLL` exclusion via self-certifying `decodeNum` checkpoints
  (`113/110/109 ROLL`), margin-4 tag isolation (`119/111/109/107 ROLL`), and leading `starHub`
  `OP_CHECKSIGVERIFY` pubkey rejection (`tagV2_pick_sound : TagV2PickSound`);
* Forward completeness (`tagV2_pick_run : TagV2PickRun`) for both Branch 0 (`OP_IF`) and
  Branch 1 (`OP_ELSE`) 114-commitment pools.
-/
module

public import PQSB.Script.TagV2PickSpec
public import PQSB.Script.Tag113Pick

@[expose] public section

namespace PQSB.Script

variable {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}

local macro "v2_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident : tactic =>
  `(tactic| simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    evalOps_cons, evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_swap_and, List.cons.injEq,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ, Nat.cast_inj,
    step_roll_iff, step_pick_iff, step_hash160_iff, step_ripemd160_iff, step_equalverify_iff,
    step_2dup_iff, step_3dup_iff, step_sub_iff, step_abs_iff, $ts,*] at $h:ident)

local macro "v2_goal" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    evalOps_cons, evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_swap_and, List.cons.injEq,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ, Nat.cast_inj,
    step_roll_iff, step_pick_iff, step_hash160_iff, step_ripemd160_iff, step_equalverify_iff,
    step_2dup_iff, step_3dup_iff, step_sub_iff, step_abs_iff, $ts,*])

/-! ### Section 1: Explicit 46-item tail layout and snapshots -/

/-- Explicit 46-item witness tail below `[ownerSig, branchSel]` (`w.drop 2`). -/
def witV2T0 (w : List ByteArray) : List ByteArray :=
  [ tagV2WitIdx w 0, tagV2WitIdx w 1, tagV2WitIdx w 2, tagV2WitIdx w 3,
    tagV2WitIdx w 4, tagV2WitIdx w 5, tagV2WitIdx w 6, tagV2WitIdx w 7,
    tagV2WitA w 7, tagV2WitT w 7, tagV2WitA w 6, tagV2WitA w 5,
    tagV2WitTag w 0, tagV2WitTag w 1, tagV2WitTag w 2, tagV2WitTag w 3,
    tagV2WitA w 4, tagV2WitA w 3, tagV2WitA w 2, tagV2WitA w 1, tagV2WitA w 0,
    tagV2WitB w 0, tagV2WitB w 1, tagV2WitB w 2, tagV2WitB w 3, tagV2WitB w 4,
    tagV2WitM12 w,
    tagV2WitT w 6, tagV2WitT w 5, tagV2WitT w 4, tagV2WitT w 3,
    tagV2WitT w 2, tagV2WitT w 1, tagV2WitT w 0,
    tagV2WitSigma w 0, tagV2WitSigma w 1, tagV2WitSigma w 2, tagV2WitSigma w 3,
    tagV2WitSigma w 4,
    tagV2WitDummy w,
    tagV2WitB w 5, tagV2WitSigma w 5,
    tagV2WitB w 6, tagV2WitSigma w 6,
    tagV2WitB w 7, tagV2WitSigma w 7 ]

def witV2T1 (w : List ByteArray) : List ByteArray := (witV2T0 w).drop 2
def witV2T2a (w : List ByteArray) : List ByteArray := (witV2T0 w).drop 5
def witV2T2 (w : List ByteArray) : List ByteArray := (witV2T2a w).eraseIdx 7
def witV2T3 (w : List ByteArray) : List ByteArray := (witV2T2 w).drop 2
def witV2T4 (w : List ByteArray) : List ByteArray := (witV2T3 w).drop 1
def witV2T5 (w : List ByteArray) : List ByteArray := (witV2T4 w).eraseIdx 4
def witV2T6 (w : List ByteArray) : List ByteArray := (witV2T5 w).eraseIdx 4

theorem witV2T6_erase4 (w : List ByteArray) :
    (witV2T6 w).eraseIdx 4 = tagV2WitAfterPick w := rfl

theorem list_eq_witV2 {w : List ByteArray} (hw : w.length = 48) :
    w = tagV2WitOwnerSig w :: tagV2WitBranch w :: witV2T0 w := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 48
  · have hget : w[i]? = some (w.getD i ByteArray.empty) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hget]
    interval_cases i <;> rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [witV2T0]; omega)]

theorem drop2_eq_witV2T0 {w : List ByteArray} (hw : w.length = 48) :
    w.drop 2 = witV2T0 w := by
  conv_lhs => rw [list_eq_witV2 hw]
  rfl

/-! ### Section 2: Atomic block parsing, inversions, and forward runs -/

theorem parse_tagV2OpenCheck {d : ℕ} (hd : d < 2 ^ 31) :
    parseScript (tagV2OpenCheck d) = some
      [opItem OP_ROLL, numItem d, opItem OP_PICK, opItem OP_HASH160, opItem OP_EQUALVERIFY] := by
  unfold tagV2OpenCheck
  exact parse_append' (parse_append' (parse_ops [OP_ROLL] (by decide)) (parse_num hd) rfl)
    (parse_ops [OP_PICK, OP_HASH160, OP_EQUALVERIFY] (by decide)) rfl

theorem parse_tagV2TagCheck {d : ℕ} (hd : d < 2 ^ 31) :
    parseScript (tagV2TagCheck d) = some
      [opItem OP_ROLL, numItem d, opItem OP_ROLL, opItem OP_RIPEMD160, opItem OP_EQUALVERIFY] := by
  unfold tagV2TagCheck
  exact parse_append' (parse_append' (parse_ops [OP_ROLL] (by decide)) (parse_num hd) rfl)
    (parse_ops [OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY] (by decide)) rfl

/-- Operational inversion for `tagV2OpenCheck dPick`. -/
theorem openCheck_inv {dPick : ℕ} (hlo : 1 ≤ dPick) (hhi : dPick < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tagV2OpenCheck dPick) (mkSt S n pc pb) st') :
    ∃ y R, ∃ d : ℕ, ∃ X H,
      S = y :: R ∧ decodeNum y = some (d : ℤ) ∧
      R[d]? = some X ∧ (R.eraseIdx d)[dPick - 1]? = some H ∧
      ops.hash160 H = X ∧ R.length ≤ MAX_STACK ∧
      st' = mkSt (R.eraseIdx d) (n + 4) (pc + (tagV2OpenCheck dPick).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_tagV2OpenCheck hhi)] at hrun
  obtain ⟨kP, rfl⟩ : ∃ kP, dPick = kP + 1 := ⟨dPick - 1, by omega⟩
  have hdec := decodeNum_encodeNum_nat hhi
  v2_simp [step_num_iff hhi, hdec] at hrun
  obtain ⟨y, R, rfl, d, hd, X, hX, -, hlen, -, -, H, hH, -, -, -, -, hHash, -, -, rfl⟩ := hrun
  have he := length_eraseIdx_of_getElem? hX
  simp only [Nat.add_sub_cancel]
  exact ⟨y, R, d, X, H, rfl, hd, hX, hH, hHash, by omega,
    mkSt_congr (by omega) hpc⟩

/-- Forward run for `tagV2OpenCheck dPick`. -/
theorem openCheck_run {dPick : ℕ} (hlo : 1 ≤ dPick) (hhi : dPick < 2 ^ 31)
    {y X H : ByteArray} {R : Stack} {n pc pb d : ℕ}
    (hd : decodeNum y = some (d : ℤ))
    (hX : R[d]? = some X) (hH : (R.eraseIdx d)[dPick - 1]? = some H)
    (hHash : ops.hash160 H = X)
    (hn : n + 4 ≤ MAX_OPS) (hlen : R.length + 1 ≤ MAX_STACK) :
    Runs ops ver script (tagV2OpenCheck dPick) (mkSt (y :: R) n pc pb)
      (mkSt (R.eraseIdx d) (n + 4) (pc + (tagV2OpenCheck dPick).size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + 1 + (encodeSmallInt dPick).size + 1 + 1 + 1, ?_⟩
  rw [runs_iff_of_parse (parse_tagV2OpenCheck hhi)]
  obtain ⟨kP, rfl⟩ : ∃ kP, dPick = kP + 1 := ⟨dPick - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hH
  have hdec := decodeNum_encodeNum_nat hhi
  have e1 := length_eraseIdx_of_getElem? hX
  v2_goal [step_num_iff hhi, hdec]
  refine ⟨d, hd, X, hX, by omega, by omega, by omega, by simp only [List.length_cons]; omega,
    H, hH, by omega, by simp only [List.length_cons]; omega, by omega,
    by simp only [List.length_cons]; omega, hHash, by omega, by omega, mkSt_congr (by omega) rfl⟩

/-- Operational inversion for `tagV2TagCheck dTag`. -/
theorem tagCheck_inv {dTag : ℕ} (hlo : 1 ≤ dTag) (hhi : dTag < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tagV2TagCheck dTag) (mkSt S n pc pb) st') :
    ∃ y R, ∃ d : ℕ, ∃ X tag,
      S = y :: R ∧ decodeNum y = some (d : ℤ) ∧
      R[d]? = some X ∧ (R.eraseIdx d)[dTag - 1]? = some tag ∧
      ops.ripemd160 tag = X ∧
      st' = mkSt ((R.eraseIdx d).eraseIdx (dTag - 1))
        (n + 4) (pc + (tagV2TagCheck dTag).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_tagV2TagCheck hhi)] at hrun
  obtain ⟨kT, rfl⟩ : ∃ kT, dTag = kT + 1 := ⟨dTag - 1, by omega⟩
  have hdec := decodeNum_encodeNum_nat hhi
  v2_simp [step_num_iff hhi, hdec] at hrun
  obtain ⟨y, R, rfl, d, hd, X, hX, -, -, -, -, tag, htag, -, -, -, -, hR, -, -, rfl⟩ := hrun
  simp only [Nat.add_sub_cancel]
  exact ⟨y, R, d, X, tag, rfl, hd, hX, htag, hR, mkSt_congr (by omega) hpc⟩

/-- Forward run for `tagV2TagCheck dTag`. -/
theorem tagCheck_run {dTag : ℕ} (hlo : 1 ≤ dTag) (hhi : dTag < 2 ^ 31)
    {y X tag : ByteArray} {R : Stack} {n pc pb d : ℕ}
    (hd : decodeNum y = some (d : ℤ))
    (hX : R[d]? = some X) (htag : (R.eraseIdx d)[dTag - 1]? = some tag)
    (hR : ops.ripemd160 tag = X)
    (hn : n + 4 ≤ MAX_OPS) (hlen : R.length + 1 ≤ MAX_STACK) :
    Runs ops ver script (tagV2TagCheck dTag) (mkSt (y :: R) n pc pb)
      (mkSt ((R.eraseIdx d).eraseIdx (dTag - 1))
        (n + 4) (pc + (tagV2TagCheck dTag).size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + 1 + (encodeSmallInt dTag).size + 1 + 1 + 1, ?_⟩
  rw [runs_iff_of_parse (parse_tagV2TagCheck hhi)]
  obtain ⟨kT, rfl⟩ : ∃ kT, dTag = kT + 1 := ⟨dTag - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at htag
  have hdec := decodeNum_encodeNum_nat hhi
  have e1 := length_eraseIdx_of_getElem? hX
  have e2 := length_eraseIdx_of_getElem? htag
  v2_goal [step_num_iff hhi, hdec]
  refine ⟨d, hd, X, hX, by omega, by omega, by omega, by simp only [List.length_cons]; omega,
    tag, htag, by omega, by simp only [List.length_cons]; omega, by omega,
    by simp only [List.length_cons]; omega, hR, by omega, by omega, mkSt_congr (by omega) rfl⟩

private theorem fixedRoll_inv {d : ℕ} (hd : d < 2 ^ 31) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (encodeSmallInt d ++ ByteArray.mk #[OP_ROLL]) (mkSt S n pc pb) st') :
    ∃ x, S[d]? = some x ∧
      st' = mkSt (x :: S.eraseIdx d) (n + 1) (pc + (encodeSmallInt d).size + 1) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_append' (parse_num hd) (parse_ops [OP_ROLL] (by decide)) rfl)] at hrun
  have hdec := decodeNum_encodeNum_nat hd
  v2_simp [step_num_iff hd, hdec] at hrun
  obtain ⟨-, -, x, hx, -, -, rfl⟩ := hrun
  exact ⟨x, hx, rfl⟩

private theorem fixedRoll_run {d : ℕ} (hd : d < 2 ^ 31) {S : Stack} {x : ByteArray}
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
  v2_goal [step_num_iff hd, hdec]
  exact ⟨by omega, hlen, x, hx, by omega, by omega, rfl⟩

private theorem subAbs_inv {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) (mkSt S n pc pb) st') :
    ∃ x0 x1 R a b, S = x0 :: x1 :: R ∧ decodeNum x0 = some a ∧ decodeNum x1 = some b ∧
      st' = mkSt (encodeNum (((b - a).natAbs : ℕ) : ℤ) :: R) (n + 2) (pc + 2) pb := by
  rw [runs_iff_of_parse (parse_ops [OP_SUB, OP_ABS] (by decide))] at hrun
  v2_simp [] at hrun
  obtain ⟨x0, x1, R, rfl, a, ha, b, hb, -, -, c, hc, -, -, rfl⟩ := hrun
  have hc_eq : c = b - a := decodeNum_encodeNum_eq_some hc
  subst hc_eq
  rw [int_abs_ite_eq_natAbs]
  exact ⟨x0, x1, R, a, b, rfl, ha, hb, mkSt_congr (by omega) (by omega)⟩

private theorem subAbs_run {x0 x1 : ByteArray} {R : Stack} {a b : ℤ} {n pc pb : ℕ}
    (ha : decodeNum x0 = some a) (hb : decodeNum x1 = some b)
    (hsub : (b - a).natAbs < 2 ^ 31)
    (hn : n + 2 ≤ MAX_OPS) (hlen : R.length + 1 ≤ MAX_STACK) :
    Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) (mkSt (x0 :: x1 :: R) n pc pb)
      (mkSt (encodeNum (((b - a).natAbs : ℕ) : ℤ) :: R) (n + 2) (pc + 2) pb) := by
  rw [runs_iff_of_parse (parse_ops [OP_SUB, OP_ABS] (by decide))]
  have hdec := decodeNum_encodeNum_int hsub
  v2_goal []
  refine ⟨a, ha, b, hb, by omega, hlen, b - a, hdec, by omega, hlen, ?_⟩
  rw [int_abs_ite_eq_natAbs]

/-! ### Section 3: Phase splitting, length conservation, and witness length `48` -/

private theorem split_pairBlock {d1 d2 dO1 dO0 : ℕ} (hd1 : d1 < 2 ^ 31) (hd2 : d2 < 2 ^ 31)
    (hO1 : dO1 < 2 ^ 31) (hO0 : dO0 < 2 ^ 31) {st0 st : ExecState} :
    Runs ops ver script
        (encodeSmallInt d1 ++ ByteArray.mk #[OP_ROLL] ++
          encodeSmallInt d2 ++ ByteArray.mk #[OP_ROLL, OP_2DUP] ++
          tagV2OpenCheck dO1 ++ tagV2OpenCheck dO0 ++ ByteArray.mk #[OP_SUB, OP_ABS])
        st0 st ↔
      ∃ st1 st2 st3 st4 st5,
        Runs ops ver script (encodeSmallInt d1 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (encodeSmallInt d2 ++ ByteArray.mk #[OP_ROLL]) st1 st2 ∧
        Runs ops ver script (ByteArray.mk #[OP_2DUP]) st2 st3 ∧
        Runs ops ver script (tagV2OpenCheck dO1) st3 st4 ∧
        Runs ops ver script (tagV2OpenCheck dO0) st4 st5 ∧
        Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) st5 st := by
  have hp1 : Parses (encodeSmallInt d1 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num hd1).append (parses_ops [OP_ROLL] (by decide))
  have hp2 : Parses (encodeSmallInt d2 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num hd2).append (parses_ops [OP_ROLL] (by decide))
  have hpdup : Parses (ByteArray.mk #[OP_2DUP]) := parses_ops [OP_2DUP] (by decide)
  have hpo1 : Parses (tagV2OpenCheck dO1) := parses_tagV2OpenCheck hO1
  have hpo0 : Parses (tagV2OpenCheck dO0) := parses_tagV2OpenCheck hO0
  have hpsa : Parses (ByteArray.mk #[OP_SUB, OP_ABS]) :=
    parses_ops [OP_SUB, OP_ABS] (by decide)
  have hassoc :
      encodeSmallInt d1 ++ ByteArray.mk #[OP_ROLL] ++
        encodeSmallInt d2 ++ ByteArray.mk #[OP_ROLL, OP_2DUP] ++
        tagV2OpenCheck dO1 ++ tagV2OpenCheck dO0 ++ ByteArray.mk #[OP_SUB, OP_ABS] =
      (((((encodeSmallInt d1 ++ ByteArray.mk #[OP_ROLL]) ++
          (encodeSmallInt d2 ++ ByteArray.mk #[OP_ROLL])) ++
          ByteArray.mk #[OP_2DUP]) ++
          tagV2OpenCheck dO1) ++ tagV2OpenCheck dO0) ++
          ByteArray.mk #[OP_SUB, OP_ABS] := by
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

private theorem split_fused21 {st0 st : ExecState} :
    Runs ops ver script tagV2Fused21 st0 st ↔
      ∃ st1 st2 st3 st4 st5 st6 st7 st8,
        Runs ops ver script (encodeSmallInt 113 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (encodeSmallInt 114 ++ ByteArray.mk #[OP_ROLL]) st1 st2 ∧
        Runs ops ver script (encodeSmallInt 115 ++ ByteArray.mk #[OP_ROLL]) st2 st3 ∧
        Runs ops ver script (ByteArray.mk #[OP_3DUP]) st3 st4 ∧
        Runs ops ver script (tagV2OpenCheck 151) st4 st5 ∧
        Runs ops ver script (tagV2OpenCheck 148) st5 st6 ∧
        Runs ops ver script (tagV2OpenCheck 145) st6 st7 ∧
        Runs ops ver script (tagV2TagCheck 119) st7 st8 ∧
        Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) st8 st := by
  have hp1 : Parses (encodeSmallInt 113 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp2 : Parses (encodeSmallInt 114 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hp3 : Parses (encodeSmallInt 115 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  have hpdup : Parses (ByteArray.mk #[OP_3DUP]) := parses_ops [OP_3DUP] (by decide)
  have hpo4 : Parses (tagV2OpenCheck 151) := parses_tagV2OpenCheck (by omega)
  have hpo3 : Parses (tagV2OpenCheck 148) := parses_tagV2OpenCheck (by omega)
  have hpo2 : Parses (tagV2OpenCheck 145) := parses_tagV2OpenCheck (by omega)
  have hpt0 : Parses (tagV2TagCheck 119) := parses_tagV2TagCheck (by omega)
  have hpsa : Parses (ByteArray.mk #[OP_SUB, OP_ABS]) :=
    parses_ops [OP_SUB, OP_ABS] (by decide)
  have hassoc : tagV2Fused21 =
      ((((((((encodeSmallInt 113 ++ ByteArray.mk #[OP_ROLL]) ++
          (encodeSmallInt 114 ++ ByteArray.mk #[OP_ROLL])) ++
          (encodeSmallInt 115 ++ ByteArray.mk #[OP_ROLL])) ++
          ByteArray.mk #[OP_3DUP]) ++
          tagV2OpenCheck 151) ++ tagV2OpenCheck 148) ++ tagV2OpenCheck 145) ++
          tagV2TagCheck 119) ++ ByteArray.mk #[OP_SUB, OP_ABS] := by
    unfold tagV2Fused21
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

private theorem split_free7 {st0 st : ExecState} :
    Runs ops ver script tagV2Free7 st0 st ↔
      ∃ st1,
        Runs ops ver script (encodeSmallInt 109 ++ ByteArray.mk #[OP_ROLL]) st0 st1 ∧
        Runs ops ver script (tagV2OpenCheck 145) st1 st := by
  have hp1 : Parses (encodeSmallInt 109 ++ ByteArray.mk #[OP_ROLL]) :=
    (parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))
  unfold tagV2Free7
  exact Runs.append_iff hp1 (parses_tagV2OpenCheck (by omega))

private theorem split_deferredTags {st0 st : ExecState} :
    Runs ops ver script tagV2DeferredTags st0 st ↔
      ∃ st1 st2,
        Runs ops ver script (tagV2TagCheck 111) st0 st1 ∧
        Runs ops ver script (tagV2TagCheck 109) st1 st2 ∧
        Runs ops ver script (tagV2TagCheck 107) st2 st := by
  have h1 := parses_tagV2TagCheck (d := 111) (by omega)
  have h2 := parses_tagV2TagCheck (d := 109) (by omega)
  have h3 := parses_tagV2TagCheck (d := 107) (by omega)
  unfold tagV2DeferredTags
  rw [Runs.append_iff (h1.append h2) h3]
  constructor
  · rintro ⟨st2, h12, ht3⟩
    rw [Runs.append_iff h1 h2] at h12
    obtain ⟨st1, ht1, ht2⟩ := h12
    exact ⟨st1, st2, ht1, ht2, ht3⟩
  · rintro ⟨st1, st2, ht1, ht2, ht3⟩
    exact ⟨st2, (Runs.append_iff h1 h2).mpr ⟨st1, ht1, ht2⟩, ht3⟩

private theorem split_pickPhase {st0 st : ExecState} :
    Runs ops ver script tagV2PickPhase st0 st ↔
      ∃ st1 st2 st3 st4 st5 st6,
        Runs ops ver script tagV2Pair0 st0 st1 ∧
        Runs ops ver script tagV2Fused21 st1 st2 ∧
        Runs ops ver script tagV2Pair2 st2 st3 ∧
        Runs ops ver script tagV2Free7 st3 st4 ∧
        Runs ops ver script (tagV2TagCheck 111) st4 st5 ∧
        Runs ops ver script (tagV2TagCheck 109) st5 st6 ∧
        Runs ops ver script (tagV2TagCheck 107) st6 st := by
  have h1 := parses_tagV2Pair0
  have h2 := parses_tagV2Fused21
  have h3 := parses_tagV2Pair2
  have h4 := parses_tagV2Free7
  have h5 := parses_tagV2DeferredTags
  have hassoc : tagV2PickPhase =
      (((tagV2Pair0 ++ tagV2Fused21) ++ tagV2Pair2) ++ tagV2Free7) ++ tagV2DeferredTags := by
    unfold tagV2PickPhase
    simp only [concatBytes_cons, concatBytes_nil, ByteArray.append_empty]
    apply byteArray_eq_of_data_eq
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
  rw [hassoc, Runs.append_iff (((h1.append h2).append h3).append h4) h5]
  constructor
  · rintro ⟨st4, h14, hdef⟩
    rw [Runs.append_iff ((h1.append h2).append h3) h4] at h14
    obtain ⟨st3, h13, hf7⟩ := h14
    rw [Runs.append_iff (h1.append h2) h3] at h13
    obtain ⟨st2, h12, hp2⟩ := h13
    rw [Runs.append_iff h1 h2] at h12
    obtain ⟨st1, hp0, hf21⟩ := h12
    obtain ⟨st5, st6, ht1, ht2, ht3⟩ := split_deferredTags.mp hdef
    exact ⟨st1, st2, st3, st4, st5, st6, hp0, hf21, hp2, hf7, ht1, ht2, ht3⟩
  · rintro ⟨st1, st2, st3, st4, st5, st6, hp0, hf21, hp2, hf7, ht1, ht2, ht3⟩
    refine ⟨st4, ?_, split_deferredTags.mpr ⟨st5, st6, ht1, ht2, ht3⟩⟩
    rw [Runs.append_iff ((h1.append h2).append h3) h4]
    refine ⟨st3, ?_, hf7⟩
    rw [Runs.append_iff (h1.append h2) h3]
    refine ⟨st2, ?_, hp2⟩
    rw [Runs.append_iff h1 h2]
    exact ⟨st1, hp0, hf21⟩

private theorem pairBlock_len {d1 d2 dO1 dO0 : ℕ} (hd1 : d1 < 2 ^ 31) (hd2 : d2 < 2 ^ 31)
    (hO1 : 1 ≤ dO1) (hO1' : dO1 < 2 ^ 31) (hO0 : 1 ≤ dO0) (hO0' : dO0 < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script
      (encodeSmallInt d1 ++ ByteArray.mk #[OP_ROLL] ++
        encodeSmallInt d2 ++ ByteArray.mk #[OP_ROLL, OP_2DUP] ++
        tagV2OpenCheck dO1 ++ tagV2OpenCheck dO0 ++ ByteArray.mk #[OP_SUB, OP_ABS])
      (mkSt S n pc pb) st') :
    ∃ S' pc', st' = mkSt S' (n + 13) pc' pb ∧ S'.length + 3 = S.length := by
  obtain ⟨st1, st2, st3, st4, st5, h1, h2, h3, h4, h5, h6⟩ :=
    (split_pairBlock hd1 hd2 hO1' hO0').mp hrun
  obtain ⟨x0, hx0, rfl⟩ := fixedRoll_inv hd1 h1
  obtain ⟨x1, hx1, rfl⟩ := fixedRoll_inv hd2 h2
  rw [runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))] at h3
  v2_simp [] at h3
  obtain ⟨b, R2, hS2, -, -, rfl⟩ := h3
  obtain ⟨y1, R1, w1, X1, H1, hS3, -, hX1, -, -, -, rfl⟩ := openCheck_inv hO1 hO1' h4
  obtain ⟨y0, R0, w0, X0, H0, hS4, -, hX0, -, -, -, rfl⟩ := openCheck_inv hO0 hO0' h5
  obtain ⟨z0, z1, R5, _, _, hS5, -, -, rfl⟩ := subAbs_inv h6
  have e1 := length_eraseIdx_of_getElem? hx0
  have e2 := length_eraseIdx_of_getElem? hx1
  have e3 := length_eraseIdx_of_getElem? hX1
  have e4 := length_eraseIdx_of_getElem? hX0
  have hl2 := congrArg List.length hS2
  have hl3 := congrArg List.length hS3
  have hl4 := congrArg List.length hS4
  have hl5 := congrArg List.length hS5
  simp only [List.length_cons] at hl2 hl3 hl4 hl5 e2
  exact ⟨_, _, mkSt_congr (by omega) rfl, by simp only [List.length_cons]; omega⟩

private theorem fused21_len {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script tagV2Fused21 (mkSt S n pc pb) st') :
    ∃ S' pc', st' = mkSt S' (n + 22) pc' pb ∧ S'.length + 7 = S.length := by
  obtain ⟨st1, st2, st3, st4, st5, st6, st7, st8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    split_fused21.mp hrun
  obtain ⟨x2, hx2, rfl⟩ := fixedRoll_inv (by omega) h1
  obtain ⟨x3, hx3, rfl⟩ := fixedRoll_inv (by omega) h2
  obtain ⟨x4, hx4, rfl⟩ := fixedRoll_inv (by omega) h3
  rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
  v2_simp [] at h4
  obtain ⟨-, -, rfl⟩ := h4
  obtain ⟨y4, R4, w4, X4, H4, hS4, -, hX4, -, -, -, rfl⟩ := openCheck_inv (by omega) (by omega) h5
  obtain ⟨y3, R5, w3, X3, H3, hS5, -, hX3, -, -, -, rfl⟩ := openCheck_inv (by omega) (by omega) h6
  obtain ⟨y2, R6, w2, X2, H2, hS6, -, hX2, -, -, -, rfl⟩ := openCheck_inv (by omega) (by omega) h7
  obtain ⟨yt, R7, wt, Xt, tag0, hS7, -, hXt, htag0, -, rfl⟩ := tagCheck_inv (by omega) (by omega) h8
  obtain ⟨z0, z1, R8, _, _, hS8, -, -, rfl⟩ := subAbs_inv h9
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
  exact ⟨_, _, mkSt_congr (by omega) rfl, by simp only [List.length_cons]; omega⟩

private theorem free7_len {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script tagV2Free7 (mkSt S n pc pb) st') :
    147 ≤ S.length ∧ ∃ S' pc', st' = mkSt S' (n + 5) pc' pb ∧ S'.length + 2 = S.length := by
  obtain ⟨st1, h1, h2⟩ := split_free7.mp hrun
  obtain ⟨x7, hx7, rfl⟩ := fixedRoll_inv (by omega) h1
  obtain ⟨y7, R7, w7, X7, H7, hS7, -, hX7, hH7, -, -, rfl⟩ :=
    openCheck_inv (by omega) (by omega) h2
  have e1 := length_eraseIdx_of_getElem? hx7
  have e2 := length_eraseIdx_of_getElem? hX7
  have hlt := (List.getElem?_eq_some_iff.mp hH7).1
  have hl7 := congrArg List.length hS7
  simp only [List.length_cons] at hl7
  exact ⟨by omega, _, _, mkSt_congr (by omega) rfl, by omega⟩

private theorem tagCheck_len {dTag : ℕ} (hlo : 1 ≤ dTag) (hhi : dTag < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tagV2TagCheck dTag) (mkSt S n pc pb) st') :
    ∃ S' pc', st' = mkSt S' (n + 4) pc' pb ∧ S'.length + 3 = S.length := by
  obtain ⟨y, R, d, X, tag, rfl, -, hX, htag, -, rfl⟩ := tagCheck_inv hlo hhi hrun
  have e1 := length_eraseIdx_of_getElem? hX
  have e2 := length_eraseIdx_of_getElem? htag
  exact ⟨_, _, rfl, by simp only [List.length_cons]; omega⟩

theorem tagV2_pick_len : TagV2PickLen := by
  intro ops ver script S n pc pb st' hrun
  have hpc := hrun.pc
  obtain ⟨st1, st2, st3, st4, st5, st6, hp0, hf21, hp2, hf7, ht1, ht2, ht3⟩ :=
    split_pickPhase.mp hrun
  obtain ⟨S1, pc1, rfl, hl1⟩ := pairBlock_len (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hp0
  obtain ⟨S2, pc2, rfl, hl2⟩ := fused21_len hf21
  obtain ⟨S3, pc3, rfl, hl3⟩ := pairBlock_len (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hp2
  obtain ⟨h147, S4, pc4, rfl, hl4⟩ := free7_len hf7
  obtain ⟨S5, pc5, rfl, hl5⟩ := tagCheck_len (by omega) (by omega) ht1
  obtain ⟨S6, pc6, rfl, hl6⟩ := tagCheck_len (by omega) (by omega) ht2
  obtain ⟨S7, pc7, rfl, hl7⟩ := tagCheck_len (by omega) (by omega) ht3
  exact ⟨by omega, S7, mkSt_congr (by omega) hpc, by omega⟩

private theorem tagV2GateSegment_len {limits : Fin 8 → ℕ} (hlim : TagV2LimitsValid limits)
    (i : Fin 8) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tagV2GateSegment limits i) (mkSt S n pc pb) st') :
    let dDrop := 2 * tagV2GateDrops limits i + (if i.val < 7 then 0 else tagV2GatePool limits i)
    dDrop ≤ S.length ∧
    ∃ pb', st' = mkSt (S.drop dDrop)
      (n + tagV2GateDrops limits i + 7 + (if i.val < 7 then 0 else tagV2GatePool limits i / 2) + 1)
      (pc + (tagV2GateSegment limits i).size) pb' := by
  have hpc := hrun.pc
  have hi := hlim.1 i
  have hpDrop : Parses (segwitDropPool (2 * tagV2GateDrops limits i)) := ⟨_, parse_dropPool _⟩
  have hpGate : Parses (starGate (tagV2GateSigmaFirst limits i)
      (tagV2GateDepthSigma limits i) (tagV2GateDepthT limits i) (tagV2GateDepthA limits i)) :=
    parses_starGate hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
  have hpSep : Parses (ByteArray.mk #[OP_CODESEPARATOR]) :=
    parses_ops [OP_CODESEPARATOR] (by decide)
  unfold tagV2GateSegment at hrun
  by_cases hlt7 : i.val < 7
  · simp only [hlt7, ↓reduceIte, Nat.add_zero] at hrun ⊢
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
  · simp only [hlt7, ↓reduceIte] at hrun ⊢
    have hpDrop2 : Parses (segwitDropPool (tagV2GatePool limits i)) := ⟨_, parse_dropPool _⟩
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
    have hrem : tagV2GatePool limits i % 2 = 0 := hi.2.1
    rw [List.length_drop] at hlen2
    refine ⟨by omega, _, by rw [List.drop_drop]; exact mkSt_eq rfl (by omega) hpc rfl⟩

/-- Running `tagV2GatesFrom limits 0` drops exactly `102` items from the top of the stack and
consumes `115` ops (`51` `OP_2DROP`s + `56` gate ops + `8` `OP_CODESEPARATOR`s). -/
theorem tagV2GatesFrom_len {limits : Fin 8 → ℕ} (hlim : TagV2LimitsValid limits)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (tagV2GatesFrom limits 0) (mkSt S n pc pb) st') :
    102 ≤ S.length ∧
    ∃ pb', st' = mkSt (S.drop 102) (n + 115) (pc + (tagV2GatesFrom limits 0).size) pb' := by
  have hpc := hrun.pc
  have hfilt : (List.finRange 8).filter (fun i => decide (0 ≤ i.val) && decide (i.val < 8)) =
      List.finRange 8 := by decide
  have hpar : ∀ s ∈ (List.finRange 8).map (tagV2GateSegment limits), Parses s := by
    intro s hs; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs; exact parses_tagV2GateSegment hlim i
  have h0 : tagV2GatesFrom limits 0 = concatBytes ((List.finRange 8).map (tagV2GateSegment limits)) := by
    unfold tagV2GatesFrom tagV2GatesRange; rw [hfilt]
  rw [h0] at hrun
  let remPool : ℕ → ℕ := fun k =>
    if h : k = 0 then 102
    else if h7 : k < 8 then tagV2GatePool limits ⟨k - 1, by omega⟩
    else 0
  have hrem_even : ∀ k ≤ 8, remPool k % 2 = 0 ∧ remPool k ≤ 102 := by
    intro k hk
    dsimp only [remPool]
    split_ifs with h0' h7'
    · exact ⟨by decide, le_rfl⟩
    · have := hlim.1 ⟨k - 1, by omega⟩
      have hle : tagV2GatePool limits ⟨k - 1, by omega⟩ ≤ 102 := by
        have hmono : ∀ m (hm : m < 8), tagV2GatePool limits ⟨m, hm⟩ ≤ 102 := by
          intro m
          induction m with
          | zero => intro hm; exact (hlim.1 ⟨0, hm⟩).1
          | succ m ih =>
            intro hm
            have hstep := (hlim.1 ⟨m + 1, hm⟩).1
            simp only [tagV2GatePrevPool, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceDIte, Nat.add_sub_cancel] at hstep
            exact le_trans hstep (ih (by omega))
        exact hmono (k - 1) (by omega)
      exact ⟨this.2.1, hle⟩
    · exact ⟨by decide, by decide⟩
  have key := runs_concat_inv (ops := ops) (ver := ver) (script := script) hpar
    (fun k st => ∃ (hk : k ≤ 8) (pc' pb' : ℕ),
      102 - remPool k ≤ S.length ∧
      st = mkSt (S.drop (102 - remPool k)) (n + (102 - remPool k) / 2 + 8 * k) pc' pb')
    (by
      intro k hk st1 st2 ⟨_, pc1, pb1, hlen1, hst1⟩ hr
      subst hst1
      have hk' : k < 8 := by simpa using hk
      rw [List.getElem_map, getElem_finRange' hk'] at hr
      obtain ⟨hlen2, pb2, rfl⟩ := tagV2GateSegment_len hlim ⟨k, hk'⟩ hr
      have hprev : tagV2GatePrevPool limits ⟨k, hk'⟩ = remPool k := by
        unfold tagV2GatePrevPool remPool; split_ifs <;> rfl
      have hi := hlim.1 ⟨k, hk'⟩
      obtain ⟨hprev_even, hprev_le⟩ := hrem_even k (by omega)
      have hpool_even := hi.2.1
      have hpool_le : tagV2GatePool limits ⟨k, hk'⟩ ≤ remPool k := hprev ▸ hi.1
      have hdrops : 2 * tagV2GateDrops limits ⟨k, hk'⟩ = remPool k - tagV2GatePool limits ⟨k, hk'⟩ := by
        unfold tagV2GateDrops; rw [hprev]; omega
      have hdrops' : tagV2GateDrops limits ⟨k, hk'⟩ = (remPool k - tagV2GatePool limits ⟨k, hk'⟩) / 2 := by
        unfold tagV2GateDrops; rw [hprev]
      rw [List.length_drop] at hlen2
      dsimp only at hlen2
      have hnext : remPool (k + 1) =
          if k < 7 then tagV2GatePool limits ⟨k, hk'⟩ else 0 := by
        dsimp only [remPool]
        by_cases hk7 : k < 7
        · simp [hk7, show k + 1 < 8 by omega]
        · simp [hk7, show ¬ (k + 1 < 8) by omega]
      have htotDrop :
          (102 - remPool k) + (2 * tagV2GateDrops limits ⟨k, hk'⟩ +
            if k < 7 then 0 else tagV2GatePool limits ⟨k, hk'⟩) =
          102 - remPool (k + 1) := by
        rw [hdrops, hnext]
        by_cases hk7 : k < 7 <;> simp only [hk7, ↓reduceIte] <;> omega
      have htotOps :
          (102 - remPool k) / 2 + 8 * k + tagV2GateDrops limits ⟨k, hk'⟩ + 7 +
            (if k < 7 then 0 else tagV2GatePool limits ⟨k, hk'⟩ / 2) + 1 =
          (102 - remPool (k + 1)) / 2 + 8 * (k + 1) := by
        rw [hdrops', hnext]
        by_cases hk7 : k < 7 <;> simp only [hk7, ↓reduceIte] <;> omega
      refine ⟨by omega, pc1 + (tagV2GateSegment limits ⟨k, hk'⟩).size, pb2,
        by rw [← htotDrop]; omega, ?_⟩
      dsimp only
      rw [List.drop_drop, htotDrop]
      exact mkSt_eq rfl (by omega) rfl rfl)
    (mkSt S n pc pb) st'
    ⟨Nat.zero_le _, pc, pb, by simp [remPool], by simp [remPool]⟩ hrun
  simp only [List.length_map, List.length_finRange] at key
  obtain ⟨_, pc', pb', hlen, hst⟩ := key
  have hrem8 : remPool 8 = 0 := rfl
  rw [hrem8] at hlen hst
  exact ⟨by omega, pb', hst.trans (mkSt_eq rfl (by omega) (by rw [hst] at hpc; exact hpc) rfl)⟩

/-- Any accepting run of `tagV2Script` leaving a single stack item `[top]` forces `w.length = 48`
unconditionally. -/
theorem tagV2_run_witness_len {shared : Fin 73 → ByteArray} {bank0 bank1 : Fin 41 → ByteArray}
    {pub pad : ByteArray} {limits : Fin 8 → ℕ}
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagV2LimitsValid limits)
    {w : List ByteArray} {n pc pb : ℕ} {st : ExecState} {top : ByteArray}
    (hrun : Runs ops ver script (tagV2Script shared bank0 bank1 pub pad limits)
      (mkSt w n pc pb) st)
    (hstk : st.stack = [top]) :
    w.length = 48 := by
  rw [tagV2_run_phases hs hb0 hb1 hpub hpad hlim] at hrun
  obtain ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩ := hrun
  obtain ⟨ownerSig, R1, rfl, -, -, -, rfl⟩ := (runs_starOwnerPrefix_iff hpub).mp hA
  obtain ⟨sel, R2, rfl, -, -, rfl⟩ := (runs_tagV2DualBankPool_iff hs hb0 hb1).mp hB
  obtain ⟨h160, S3, rfl, hlen3⟩ := tagV2_pick_len ops ver script _ _ _ _ _ hC
  obtain ⟨h102, pb4, rfl⟩ := tagV2GatesFrom_len hlim hD
  have hp1 := parses_starChecksigBatch 1
  have hp2 := parses_starNumCmsv (nk := 12) (by decide)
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
  have hS4len : (S3.drop 102).length = 22 + ns := by
    rw [hS4eq, hS_e1eq, hS_e2eq]
    simp only [List.append_nil, List.length_append, List.length_cons, hpreLen, hkeysLen, hsigsLen,
      hpostLen]
    omega
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_drop,
    List.length_cons] at h160 hlen3 hS4len ⊢
  omega

/-! ### Section 4: Ghost-pool helpers and out-of-pool exclusion (`tagV2_pick_sound`) -/

private theorem ghost_var_roll_v2 {coms : Fin 114 → ByteArray} {U T : List ByteArray}
    {pool : List (Fin 114)} {d : ℕ} {X : ByteArray}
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

private theorem var_roll_three_way {coms : Fin 114 → ByteArray} {P T : List ByteArray}
    {pool : List (Fin 114)} {d : ℕ} {X : ByteArray}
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

private theorem decodeNum_pool_head_ne {coms : Fin 114 → ByteArray} {pool : List (Fin 114)}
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

private theorem squeeze4 {a b c d e : ℕ}
    (ha : a - 1 ≤ b) (hb : b ≤ a) (hc : b - 1 ≤ c) (hd : c ≤ b)
    (he : c - 1 ≤ d) (hf : d ≤ c) (hg : d - 1 ≤ e) (hh : e ≤ d)
    (hstart : a = e + 4) :
    b = e + 3 ∧ c = e + 2 ∧ d = e + 1 := by omega

private theorem squeeze2 {a b c : ℕ}
    (ha : a - 1 ≤ b) (hb : b ≤ a) (hc : b - 1 ≤ c) (hd : c ≤ b)
    (hstart : a = c + 2) :
    b = c + 1 := by omega

private theorem bounds4 {a b c d e : ℕ}
    (ha : a - 1 ≤ b) (hb : b ≤ a) (hc : b - 1 ≤ c) (hd : c ≤ b)
    (he : c - 1 ≤ d) (hf : d ≤ c) (hg : d - 1 ≤ e) (hh : e ≤ d) :
    a - 4 ≤ e ∧ e ≤ a := by omega

private theorem bounds2 {a b c : ℕ}
    (ha : a - 1 ≤ b) (hb : b ≤ a) (hc : b - 1 ≤ c) (hd : c ≤ b) :
    a - 2 ≤ c ∧ c ≤ a := by omega

private theorem starHub_top_not_size20 {pad : ByteArray} (hpad : pad.size ≤ MAX_PUSH)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState} {c : ByteArray}
    (hrun : Runs ops ver script (starHub 1 12 3 pad) (mkSt S n pc pb) st')
    (htop : S[0]? = some c) (hc : c.size = 20) : False := by
  have hp1 := parses_starChecksigBatch 1
  have hp2 := parses_starNumCmsv (nk := 12) (by decide)
  have hp3 := parses_starChecksigBatch 3
  have hp4 := parses_push hpad
  unfold starHub at hrun
  rw [Runs.append_iff ((hp1.append hp2).append hp3) hp4] at hrun
  obtain ⟨st3, h13, -⟩ := hrun
  rw [Runs.append_iff (hp1.append hp2) hp3] at h13
  obtain ⟨st2, h12, -⟩ := h13
  rw [Runs.append_iff hp1 hp2] at h12
  obtain ⟨st1, h1, -⟩ := h12
  obtain ⟨pairs, rest, hplen, hSeq, hok, -, -⟩ := runs_starChecksigBatch_iff.mp h1
  rcases pairs with _ | ⟨pk, _ | ⟨sig, pairs'⟩⟩
  · simp at hplen
  · simp at hplen
  · rw [hSeq] at htop
    simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at htop
    subst htop
    have hchk := hok ⟨0, by decide⟩
    simp only [List.getD, Nat.mul_zero, List.getElem?_cons_zero, Option.getD_some] at hchk
    have hvalid := (checkSig_true_parse hchk).2
    rw [isValidPubkey_eq_false_of_size_20 hc] at hvalid
    cases hvalid

private theorem encodeNum_absDiff_size_le_four {a b : ℕ} (ha : a ≤ MAX_STACK) (hb : b ≤ MAX_STACK) :
    (encodeNum (((a : ℤ) - b).natAbs : ℤ)).size ≤ 4 ∧
    decodeNum (encodeNum (((a : ℤ) - b).natAbs : ℤ)) = some (((a : ℤ) - b).natAbs : ℤ) := by
  have hlt : ((a : ℤ) - b).natAbs < 2 ^ 31 := by
    have : MAX_STACK = 1000 := rfl; omega
  have hdec := decodeNum_encodeNum_nat hlt
  exact ⟨decodeNum_size_le_four hdec, hdec⟩

/-- Number of items of `size ≤ 4` in a prefix list `P`. -/
private def goodCnt (L : List ByteArray) : ℕ :=
  (L.filter fun b => decide (b.size ≤ 4)).length

private theorem goodCnt_cons_le4 {y : ByteArray} {L : List ByteArray} (hy : y.size ≤ 4) :
    goodCnt (y :: L) = goodCnt L + 1 := by
  simp [goodCnt, hy]

private theorem goodCnt_cons_gt4 {y : ByteArray} {L : List ByteArray} (hy : 4 < y.size) :
    goodCnt (y :: L) = goodCnt L := by
  simp [goodCnt, show ¬ (y.size ≤ 4) by omega]

private theorem goodCnt_eraseIdx_le (L : List ByteArray) (i : ℕ) :
    goodCnt (L.eraseIdx i) ≤ goodCnt L := by
  induction L generalizing i with
  | nil => simp [goodCnt]
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [List.eraseIdx_cons_zero, goodCnt, List.filter_cons]
      split_ifs <;> simp
    | succ j =>
      simp only [List.eraseIdx_cons_succ, goodCnt, List.filter_cons]
      have hrec := ih j
      dsimp only [goodCnt] at hrec
      split_ifs <;> simp <;> omega

/-- One `tagV2OpenCheck` step with no size bound on `P`: consumes one `≤ 4`-byte head item
(reducing `goodCnt` by at least 1), and leaves `pool` shrinking by at most 1. -/
private theorem goodCnt_open_step {coms : Fin 114 → ByteArray} (hcoms : ∀ j, (coms j).size = 20)
    {dP : ℕ} (hlo : 1 ≤ dP) (hhi : dP < 2 ^ 31)
    {P T : List ByteArray} {p : List (Fin 114)} {n pc pb : ℕ} {stN : ExecState}
    (hpos : 0 < p.length)
    (hr : Runs ops ver script (tagV2OpenCheck dP) (mkSt (P ++ p.map coms ++ T) n pc pb) stN) :
    ∃ (y : ByteArray) (P' P'' : List ByteArray) (p' : List (Fin 114)) (T' : List ByteArray),
      P = y :: P' ∧ y.size ≤ 4 ∧
      goodCnt P'' ≤ goodCnt P' ∧ P''.length ≤ P'.length ∧
      p.length - 1 ≤ p'.length ∧ p'.length ≤ p.length ∧
      stN = mkSt (P'' ++ p'.map coms ++ T') (n + 4) (pc + (tagV2OpenCheck dP).size) pb := by
  obtain ⟨y, R, d, X, H, hSeq, hd, hX, -, -, -, rfl⟩ := openCheck_inv hlo hhi hr
  cases P with
  | nil => exfalso; exact decodeNum_pool_head_ne hcoms (by rw [List.nil_append] at hSeq; rw [hSeq]; rfl) hpos hd
  | cons y0 P' =>
    simp only [List.cons_append, List.cons.injEq] at hSeq
    obtain ⟨rfl, rfl⟩ := hSeq
    have hy : y0.size ≤ 4 := decodeNum_size_le_four hd
    rcases var_roll_three_way hX with ⟨hlt, her⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
    · exact ⟨y0, P', P'.eraseIdx d, p, T, rfl, hy, goodCnt_eraseIdx_le P' d,
        List.length_eraseIdx_le _ _, by omega, le_rfl, by rw [her]⟩
    · have hl : (p.eraseIdx k).length = p.length - 1 := by simp [List.length_eraseIdx, hk]
      exact ⟨y0, P', P', p.eraseIdx k, T, rfl, hy, le_rfl, le_rfl, by omega, by omega, by rw [her]⟩
    · exact ⟨y0, P', P', p, _, rfl, hy, le_rfl, le_rfl, by omega, le_rfl, by rw [her]⟩

/-- One `tagV2TagCheck` step with no size bound on `P`: when `P'.length + p.length ≤ dTag - 1`
(or even if `dTag - 1` hits `p`, `P'` is untouched since `P'.length ≤ dTag - 1`), consumes one
`≤ 4`-byte head item (reducing `goodCnt` by at least 1), and leaves `pool` shrinking by at most 2. -/
private theorem goodCnt_tag_step {coms : Fin 114 → ByteArray} (hcoms : ∀ j, (coms j).size = 20)
    {dT : ℕ} (hlo : 1 ≤ dT) (hhi : dT < 2 ^ 31)
    {P T : List ByteArray} {p : List (Fin 114)} {n pc pb : ℕ} {stN : ExecState}
    (hpos : 2 ≤ p.length) (hP : P.length ≤ dT)
    (hr : Runs ops ver script (tagV2TagCheck dT) (mkSt (P ++ p.map coms ++ T) n pc pb) stN) :
    ∃ (y : ByteArray) (P' P'' : List ByteArray) (p' : List (Fin 114)) (T' : List ByteArray),
      P = y :: P' ∧ y.size ≤ 4 ∧
      goodCnt P'' ≤ goodCnt P' ∧ P''.length ≤ P'.length ∧
      p.length - 2 ≤ p'.length ∧ p'.length ≤ p.length ∧
      stN = mkSt (P'' ++ p'.map coms ++ T') (n + 4) (pc + (tagV2TagCheck dT).size) pb := by
  obtain ⟨y, R, d, X, tag, hSeq, hd, hX, htag, -, rfl⟩ := tagCheck_inv hlo hhi hr
  cases P with
  | nil => exfalso; exact decodeNum_pool_head_ne hcoms (by rw [List.nil_append] at hSeq; rw [hSeq]; rfl) (by omega) hd
  | cons y0 P' =>
    simp only [List.cons_append, List.cons.injEq] at hSeq
    obtain ⟨rfl, rfl⟩ := hSeq
    have hy : y0.size ≤ 4 := decodeNum_size_le_four hd
    have hP' : P'.length ≤ dT - 1 := by simp at hP; omega
    have hfinish_tag : ∀ {Pa Ta : List ByteArray} {pa : List (Fin 114)},
        Pa.length ≤ dT - 1 → pa.length ≤ p.length → p.length - 1 ≤ pa.length →
        (Pa ++ pa.map coms ++ Ta)[dT - 1]? = some tag →
        ∃ (pb' : List (Fin 114)) (Tb' : List ByteArray), p.length - 2 ≤ pb'.length ∧ pb'.length ≤ p.length ∧
          (Pa ++ pa.map coms ++ Ta).eraseIdx (dT - 1) = Pa ++ pb'.map coms ++ Tb' := by
      intro Pa Ta pa hPa hpa_hi hpa_lo hgt
      rcases var_roll_three_way hgt with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · omega
      · have hl : (pa.eraseIdx k).length = pa.length - 1 := by simp [List.length_eraseIdx, hk]
        exact ⟨pa.eraseIdx k, Ta, by omega, by omega, her⟩
      · exact ⟨pa, _, by omega, by omega, her⟩
    rcases var_roll_three_way hX with ⟨hlt, her⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
    · rw [her] at htag ⊢
      have hPa : (P'.eraseIdx d).length ≤ dT - 1 := le_trans (List.length_eraseIdx_le _ _) hP'
      obtain ⟨pb', Tb', hlo', hhi', her2⟩ := hfinish_tag hPa le_rfl (by omega) htag
      rw [her2]
      exact ⟨y0, P', P'.eraseIdx d, pb', Tb', rfl, hy, goodCnt_eraseIdx_le P' d,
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

/-- `Pair0` analysis on `pool.map coms ++ T0` (`pool.length = 114`). -/
private theorem analyze_pair0 {coms : Fin 114 → ByteArray}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20) (hcoms : ∀ j, (coms j).size = 20)
    {pool : List (Fin 114)} (hpool : pool.length = 114) {T0 : List ByteArray}
    {n pc pb : ℕ} {st1 : ExecState}
    (hrun : Runs ops ver script tagV2Pair0 (mkSt (pool.map coms ++ T0) n pc pb) st1) :
    ∃ x0 x1, ∃ w1 w0 : ℕ, ∃ ta : ByteArray, ∃ pool' : List (Fin 114), ∃ T' : List ByteArray,
      T0[0]? = some x0 ∧
      (T0.eraseIdx 0)[0]? = some x1 ∧
      decodeNum x1 = some (w1 : ℤ) ∧
      decodeNum x0 = some (w0 : ℤ) ∧
      ta = encodeNum (((w0 : ℤ) - w1).natAbs : ℤ) ∧
      ta.size ≤ 4 ∧
      decodeNum ta = some (((w0 : ℤ) - w1).natAbs : ℤ) ∧
      112 ≤ pool'.length ∧ pool'.length ≤ 114 ∧
      st1 = mkSt ([ta] ++ pool'.map coms ++ T') (n + 13) (pc + tagV2Pair0.size) pb ∧
      (pool'.length = 112 →
        ∃ idx1 : ℕ, ∃ hk1 : idx1 < pool.length,
        ∃ idx0 : ℕ, ∃ hk0 : idx0 < (pool.eraseIdx idx1).length,
        ∃ H1 H0,
          w1 = 3 + idx1 ∧ w0 = 2 + idx0 ∧
          pool' = (pool.eraseIdx idx1).eraseIdx idx0 ∧
          T' = (T0.eraseIdx 0).eraseIdx 0 ∧
          ((T0.eraseIdx 0).eraseIdx 0)[33]? = some H1 ∧
          ((T0.eraseIdx 0).eraseIdx 0)[32]? = some H0 ∧
          ops.hash160 H1 = coms pool[idx1] ∧
          ops.hash160 H0 = coms (pool.eraseIdx idx1)[idx0]) := by
  have hpc := hrun.pc
  obtain ⟨s1, s2, s3, s4, s5, h1, h2, h3, h4, h5, h6⟩ :=
    (split_pairBlock (by omega) (by omega) (by omega) (by omega)).mp hrun
  obtain ⟨x0, hx0, rfl⟩ := fixedRoll_inv (by omega) h1
  have hget0 : T0[0]? = some x0 ∧ (pool.map coms ++ T0).eraseIdx 114 = pool.map coms ++ T0.eraseIdx 0 := by
    have hg : (pool.map coms ++ T0)[114]? = T0[114 - (pool.map coms).length]? :=
      List.getElem?_append_right (by simp [hpool])
    have he : (pool.map coms ++ T0).eraseIdx 114 = pool.map coms ++ T0.eraseIdx (114 - (pool.map coms).length) :=
      List.eraseIdx_append_of_length_le (by simp [hpool]) T0
    simp only [List.length_map, hpool, Nat.sub_self] at hg he
    rw [hg] at hx0
    exact ⟨hx0, he⟩
  rw [hget0.2] at h2
  obtain ⟨x1, hx1, rfl⟩ := fixedRoll_inv (by omega) h2
  have hget1 : (T0.eraseIdx 0)[0]? = some x1 ∧
      (x0 :: (pool.map coms ++ T0.eraseIdx 0)).eraseIdx 115 =
        x0 :: (pool.map coms ++ (T0.eraseIdx 0).eraseIdx 0) := by
    simp only [List.getElem?_cons_succ, List.eraseIdx_cons_succ] at hx1 ⊢
    have hg : (pool.map coms ++ T0.eraseIdx 0)[114]? = (T0.eraseIdx 0)[114 - (pool.map coms).length]? :=
      List.getElem?_append_right (by simp [hpool])
    have he : (pool.map coms ++ T0.eraseIdx 0).eraseIdx 114 =
        pool.map coms ++ (T0.eraseIdx 0).eraseIdx (114 - (pool.map coms).length) :=
      List.eraseIdx_append_of_length_le (by simp [hpool]) (T0.eraseIdx 0)
    simp only [List.length_map, hpool, Nat.sub_self] at hg he
    rw [hg] at hx1
    exact ⟨hx1, by rw [he]⟩
  rw [hget1.2] at h3
  set T1 := (T0.eraseIdx 0).eraseIdx 0
  rw [runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))] at h3
  v2_simp [] at h3
  obtain ⟨-, -, rfl⟩ := h3
  obtain ⟨y1', R1, w1, X1, H1, hS1, hw1, hX1, hH1, hHash1, hR1len, rfl⟩ :=
    openCheck_inv (by omega) (by omega) h4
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
        openCheck_inv (by omega) (by omega) h5
      obtain ⟨rfl, rfl⟩ := List.cons.inj hS0
      obtain ⟨za, zb, Rsa, a, b, hSsa, ha, -, -⟩ := subAbs_inv h6
      rcases w0 with _ | w0'
      · simp only [List.eraseIdx_cons_zero] at hSsa
        exact decodeNum_pool_head_ne hcoms (by rw [hSsa]; rfl) (by omega) ha
      · simp only [List.eraseIdx_cons_succ, List.cons.injEq] at hSsa
        have h4 := decodeNum_size_le_four (hSsa.1 ▸ ha); omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hX1
      rw [hX1] at hx1_le4; omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hX1
      subst hX1
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at h5
      obtain ⟨y0', R0, w0, X0, H0, hS0, hw0, -, -, -, -, -⟩ :=
        openCheck_inv (by omega) (by omega) h5
      have h4 := decodeNum_size_le_four ((List.cons.inj hS0).1 ▸ hw0); omega
  have hS1_eq : x0 :: x1 :: x0 :: (pool.map coms ++ T1) = [x0, x1, x0] ++ pool.map coms ++ T1 := rfl
  rw [hS1_eq] at hX1 hH1 h5
  have hstep1 : (∃ k1 : ℕ, ∃ hk1 : k1 < pool.length, w1 = 3 + k1 ∧ X1 = coms pool[k1] ∧
        ([x0, x1, x0] ++ pool.map coms ++ T1).eraseIdx w1 =
          [x0, x1, x0] ++ (pool.eraseIdx k1).map coms ++ T1) ∨
      (3 + pool.length ≤ w1 ∧
        ([x0, x1, x0] ++ pool.map coms ++ T1).eraseIdx w1 =
          [x0, x1, x0] ++ pool.map coms ++ T1.eraseIdx (w1 - (3 + pool.length))) := by
    rcases var_roll_three_way hX1 with ⟨hlt, _⟩ | hmid | hrt
    · simp only [List.length_cons, List.length_nil] at hlt; omega
    · left; simpa only [List.length_cons, List.length_nil] using hmid
    · right; simpa only [List.length_cons, List.length_nil] using hrt
  have hfinish : ∀ (p1 : List (Fin 114)) (T1' : List ByteArray) (hp1_lo : 113 ≤ p1.length)
      (hp1_hi : p1.length ≤ 114)
      (her1 : ([x0, x1, x0] ++ pool.map coms ++ T1).eraseIdx w1 = [x0, x1, x0] ++ p1.map coms ++ T1'),
      ∃ w0 : ℕ, ∃ ta : ByteArray, ∃ p2 : List (Fin 114), ∃ T2' : List ByteArray,
        decodeNum x0 = some (w0 : ℤ) ∧
        ta = encodeNum (((w0 : ℤ) - w1).natAbs : ℤ) ∧
        ta.size ≤ 4 ∧
        decodeNum ta = some (((w0 : ℤ) - w1).natAbs : ℤ) ∧
        p1.length - 1 ≤ p2.length ∧ p2.length ≤ p1.length ∧
        st1 = mkSt ([ta] ++ p2.map coms ++ T2') (n + 13) (pc + tagV2Pair0.size) pb ∧
        (p2.length = p1.length - 1 →
          ∃ idx0 : ℕ, ∃ hk0 : idx0 < p1.length, ∃ H0,
            w0 = 2 + idx0 ∧ p2 = p1.eraseIdx idx0 ∧ T2' = T1' ∧
            (p1.length = 113 → T1'[32]? = some H0) ∧
            ops.hash160 H0 = coms p1[idx0]) := by
    intro p1 T1' hp1_lo hp1_hi her1
    rw [her1] at h5
    obtain ⟨y0', R0, w0, X0, H0, hS0, hw0, hX0, hH0, hHash0, hR0len, rfl⟩ :=
      openCheck_inv (by omega) (by omega) h5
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
    obtain ⟨-, hvar0⟩ := ghost_var_roll_v2 hU2 hX0 hX0sz
    have hta := encodeNum_absDiff_size_le_four hw0_lt hw1_lt
    rcases hvar0 with ⟨idx0, hk0, hw0_eq, hX0_eq, her0⟩ | ⟨-, -, her0⟩
    · rw [her0] at hH0 h6
      obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbs_inv h6
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
      obtain ⟨rfl, rfl, rfl⟩ := hSsa
      have ha_eq : a = (w1 : ℤ) := Option.some.inj (ha.symm.trans hw1)
      have hb_eq : b = (w0 : ℤ) := Option.some.inj (hb.symm.trans hw0)
      subst ha_eq hb_eq
      have hp2_len : (p1.eraseIdx idx0).length = p1.length - 1 := by simp [List.length_eraseIdx, hk0]
      refine ⟨w0, encodeNum (((w0 : ℤ) - w1).natAbs : ℤ), p1.eraseIdx idx0, T1', hw0, rfl,
        hta.1, hta.2, by omega, by omega, mkSt_congr (by omega) hpc, fun _ => ?_⟩
      refine ⟨idx0, hk0, H0, by simpa using hw0_eq, rfl, rfl, fun hp113 => ?_, by rw [hHash0, hX0_eq]⟩
      have hge : ([x1, x0] : List ByteArray).length + ((p1.eraseIdx idx0).map coms).length ≤ 146 := by
        simp [hp2_len, hp113]
      have hget := getElem?_app3_right (U := [x1, x0]) (M := (p1.eraseIdx idx0).map coms) (T := T1') hge
      simp only [List.length_cons, List.length_nil, List.length_map, hp2_len, hp113] at hget
      rw [hget] at hH0; exact hH0
    · rw [her0] at h6
      obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbs_inv h6
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
      obtain ⟨rfl, rfl, rfl⟩ := hSsa
      have ha_eq : a = (w1 : ℤ) := Option.some.inj (ha.symm.trans hw1)
      have hb_eq : b = (w0 : ℤ) := Option.some.inj (hb.symm.trans hw0)
      subst ha_eq hb_eq
      exact ⟨w0, encodeNum (((w0 : ℤ) - w1).natAbs : ℤ), p1,
        T1'.eraseIdx (w0 - ([x1, x0].length + p1.length)), hw0, rfl,
        hta.1, hta.2, by omega, le_rfl, mkSt_congr (by omega) hpc, fun hcontra => by omega⟩
  rcases hstep1 with ⟨k1, hk1, hw1_eq, hX1_eq, her1⟩ | ⟨-, her1⟩
  · have hp1_len : (pool.eraseIdx k1).length = 113 := by
      rw [List.length_eraseIdx_of_lt hk1, hpool]
    obtain ⟨w0, ta, p2, T2', hw0, hta_eq, hta_sz, hta_dec, hp2_lo, hp2_hi, hst1, hclean0⟩ :=
      hfinish (pool.eraseIdx k1) T1 (by omega) (by omega) her1
    refine ⟨x0, x1, w1, w0, ta, p2, T2', hget0.1, hget1.1, hw1, hw0, hta_eq, hta_sz, hta_dec,
      by omega, by omega, hst1, fun hp112 => ?_⟩
    obtain ⟨idx0, hk0, H0, hw0_eq, rfl, rfl, hH0_get, hH0_hash⟩ := hclean0 (by omega)
    rw [her1] at hH1
    have hge1 : ([x0, x1, x0] : List ByteArray).length +
        ((pool.eraseIdx k1).map coms).length ≤ 149 := by simp [hp1_len]
    have hgetH1 := getElem?_app3_right (U := [x0, x1, x0]) (M := (pool.eraseIdx k1).map coms)
      (T := T1) hge1
    simp only [List.length_cons, List.length_nil, List.length_map, hp1_len] at hgetH1
    rw [hgetH1] at hH1
    exact ⟨k1, hk1, idx0, hk0, H1, H0, hw1_eq, hw0_eq, rfl, rfl, hH1, hH0_get hp1_len,
      by rw [hHash1, hX1_eq], hH0_hash⟩
  · obtain ⟨w0, ta, p2, T2', hw0, hta_eq, hta_sz, hta_dec, hp2_lo, hp2_hi, hst1, _⟩ :=
      hfinish pool _ (by omega) (by omega) her1
    exact ⟨x0, x1, w1, w0, ta, p2, T2', hget0.1, hget1.1, hw1, hw0, hta_eq, hta_sz, hta_dec,
      by omega, by omega, hst1, fun hp112 => by omega⟩

/-- Inside `Fused21`, running `open(151), open(148), open(145), tag(119), subAbs` on
`[x4, x3, x2, x4, x3, x2, ta] ++ pool.map coms ++ T` (`ta.size ≤ 4`, `105 ≤ pool.length ≤ 114`)
forces `x4.size ≤ 4 ∧ x3.size ≤ 4 ∧ x2.size ≤ 4` via `goodCnt` accounting. -/
private theorem fused21_inner_sizes {coms : Fin 114 → ByteArray}
    (hcoms : ∀ j, (coms j).size = 20)
    {x4 x3 x2 ta : ByteArray} {pool : List (Fin 114)} {T : List ByteArray}
    {n pc pb : ℕ} {s5 s6 s7 s8 st2 : ExecState}
    (hpool_lo : 105 ≤ pool.length)
    (hta : ta.size ≤ 4)
    (h5 : Runs ops ver script (tagV2OpenCheck 151)
      (mkSt ([x4, x3, x2, x4, x3, x2, ta] ++ pool.map coms ++ T) n pc pb) s5)
    (h6 : Runs ops ver script (tagV2OpenCheck 148) s5 s6)
    (h7 : Runs ops ver script (tagV2OpenCheck 145) s6 s7)
    (h8 : Runs ops ver script (tagV2TagCheck 119) s7 s8)
    (h9 : Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) s8 st2) :
    x4.size ≤ 4 ∧ x3.size ≤ 4 ∧ x2.size ≤ 4 := by
  obtain ⟨y1, P1', P1, p1, T1, hP0, hy1, hg1, hl1, hp1_lo, -, rfl⟩ :=
    goodCnt_open_step hcoms (by omega) (by omega) (by omega) h5
  simp only [List.cons.injEq] at hP0
  obtain ⟨rfl, rfl⟩ := hP0
  obtain ⟨y2, P2', P2, p2, T2, hP1, hy2, hg2, hl2, hp2_lo, -, rfl⟩ :=
    goodCnt_open_step hcoms (by omega) (by omega) (by omega) h6
  obtain ⟨y3, P3', P3, p3, T3, hP2, hy3, hg3, hl3, hp3_lo, -, rfl⟩ :=
    goodCnt_open_step hcoms (by omega) (by omega) (by omega) h7
  have hP3_len : P3.length ≤ 119 := by
    have : P1.length ≤ 6 := by simpa using hl1
    rw [hP1] at this; simp only [List.length_cons] at this
    have : P2.length ≤ 5 := by omega
    rw [hP2] at this; simp only [List.length_cons] at this
    omega
  obtain ⟨y4, P4', P4, p4, T4, hP3, hy4, hg4, -, hp4_lo, -, rfl⟩ :=
    goodCnt_tag_step hcoms (by omega) (by omega) (by omega) hP3_len h8
  obtain ⟨z0, z1, Rsa, _, _, hSsa, hz0, hz1, -⟩ := subAbs_inv h9
  have hgP4 : 2 ≤ goodCnt P4 := by
    rcases P4 with _ | ⟨a0, _ | ⟨a1, restP4⟩⟩
    · exfalso; exact decodeNum_pool_head_ne hcoms (by rw [List.nil_append] at hSsa; rw [hSsa]; rfl) (by omega) hz0
    · exfalso
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
      exact decodeNum_pool_head_ne hcoms (by rw [hSsa.2]; rfl) (by omega) hz1
    · simp only [List.cons_append, List.cons.injEq] at hSsa
      obtain ⟨rfl, rfl, -⟩ := hSsa
      rw [goodCnt_cons_le4 (decodeNum_size_le_four hz0),
        goodCnt_cons_le4 (decodeNum_size_le_four hz1)]
      omega
  rw [hP1, goodCnt_cons_le4 hy2] at hg1
  rw [hP2, goodCnt_cons_le4 hy3] at hg2
  rw [hP3, goodCnt_cons_le4 hy4] at hg3
  have hg0 : 5 ≤ goodCnt [x3, x2, x4, x3, x2, ta] := by omega
  refine ⟨hy1, ?_, ?_⟩
  · by_contra hx3
    have hcalc : goodCnt [x3, x2, x4, x3, x2, ta] ≤ 4 := by
      simp only [goodCnt, List.filter_cons, List.filter_nil,
        decide_eq_false (show ¬ x3.size ≤ 4 from hx3), decide_eq_true hy1, decide_eq_true hta]
      split_ifs <;> simp_all
    omega
  · by_contra hx2
    have hcalc : goodCnt [x3, x2, x4, x3, x2, ta] ≤ 4 := by
      simp only [goodCnt, List.filter_cons, List.filter_nil,
        decide_eq_false (show ¬ x2.size ≤ 4 from hx2), decide_eq_true hy1, decide_eq_true hta]
      split_ifs <;> simp_all
    omega

/-- One clean variable-roll open step on `y :: U ++ pool.map coms ++ T` where `∀ u ∈ U, u.size ≤ 4`. -/
private theorem ghost_open_clean {coms : Fin 114 → ByteArray}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    {dPick : ℕ} (hlo : 1 ≤ dPick) (hhi : dPick < 2 ^ 31)
    {y : ByteArray} {U T : List ByteArray} {pool : List (Fin 114)} {n pc pb : ℕ} {st' : ExecState}
    (hU : ∀ u ∈ U, u.size ≤ 4)
    (hrun : Runs ops ver script (tagV2OpenCheck dPick)
      (mkSt ((y :: U) ++ pool.map coms ++ T) n pc pb) st') :
    ∃ d : ℕ, ∃ H, ∃ pool' : List (Fin 114), ∃ T' : List ByteArray,
      decodeNum y = some (d : ℤ) ∧ d ≤ MAX_STACK ∧
      pool.length - 1 ≤ pool'.length ∧ pool'.length ≤ pool.length ∧
      st' = mkSt (U ++ pool'.map coms ++ T') (n + 4) (pc + (tagV2OpenCheck dPick).size) pb ∧
      (pool'.length = pool.length - 1 → 0 < pool.length →
        ∃ idx : ℕ, ∃ hk : idx < pool.length,
          d = U.length + idx ∧ pool' = pool.eraseIdx idx ∧ T' = T ∧
          (U.length + (pool.length - 1) ≤ dPick - 1 →
            T[dPick - 1 - (U.length + (pool.length - 1))]? = some H) ∧
          ops.hash160 H = coms pool[idx]) := by
  obtain ⟨y0, R, d, X, H, hSeq, hd, hX, hH, hHash, hRlen, rfl⟩ := openCheck_inv hlo hhi hrun
  simp only [List.cons_append, List.cons.injEq] at hSeq
  obtain ⟨rfl, rfl⟩ := hSeq
  have hXsz : X.size = 20 := by rw [← hHash]; exact hripe (ops.sha256 H)
  have hd_lt : d ≤ MAX_STACK := by have := (List.getElem?_eq_some_iff.mp hX).1; omega
  obtain ⟨-, hvar⟩ := ghost_var_roll_v2 hU hX hXsz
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
private theorem ghost_tag_clean {coms : Fin 114 → ByteArray}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20)
    {dTag : ℕ} (hlo : 1 ≤ dTag) (hhi : dTag < 2 ^ 31)
    {y : ByteArray} {U T : List ByteArray} {pool : List (Fin 114)} {n pc pb : ℕ} {st' : ExecState}
    (hU : ∀ u ∈ U, u.size ≤ 4)
    (hm : U.length + pool.length ≤ dTag - 1)
    (hrun : Runs ops ver script (tagV2TagCheck dTag)
      (mkSt ((y :: U) ++ pool.map coms ++ T) n pc pb) st') :
    ∃ d : ℕ, ∃ tag, ∃ pool' : List (Fin 114), ∃ T' : List ByteArray,
      decodeNum y = some (d : ℤ) ∧
      pool.length - 1 ≤ pool'.length ∧ pool'.length ≤ pool.length ∧
      st' = mkSt (U ++ pool'.map coms ++ T') (n + 4) (pc + (tagV2TagCheck dTag).size) pb ∧
      (pool'.length = pool.length - 1 → 0 < pool.length →
        ∃ idx : ℕ, ∃ hk : idx < pool.length,
          d = U.length + idx ∧ pool' = pool.eraseIdx idx ∧
          T[dTag - 1 - (U.length + (pool.length - 1))]? = some tag ∧
          T' = T.eraseIdx (dTag - 1 - (U.length + (pool.length - 1))) ∧
          ops.ripemd160 tag = coms pool[idx]) := by
  obtain ⟨y0, R, d, X, tag, hSeq, hd, hX, htag, hR, rfl⟩ := tagCheck_inv hlo hhi hrun
  simp only [List.cons_append, List.cons.injEq] at hSeq
  obtain ⟨rfl, rfl⟩ := hSeq
  have hXsz : X.size = 20 := by rw [← hR]; exact hripe tag
  obtain ⟨-, hvar⟩ := ghost_var_roll_v2 hU hX hXsz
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

/-- `Fused21` analysis on `[ta] ++ pool1.map coms ++ T1` (`ta.size ≤ 4`, `112 ≤ pool1.length ≤ 114`).
Forces `pool1.length = 112` via `fused21_inner_sizes`, extracts `x2, x3, x4` from `T1`, and
leaves `[tb, ta] ++ pool2.map coms ++ T2'` with `108 ≤ pool2.length ≤ 112`. -/
private theorem analyze_fused21 {coms : Fin 114 → ByteArray}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20) (hcoms : ∀ j, (coms j).size = 20)
    {ta : ByteArray} (hta : ta.size ≤ 4)
    {pool1 : List (Fin 114)} (hp1_lo : 112 ≤ pool1.length) (hp1_hi : pool1.length ≤ 114)
    {T1 : List ByteArray} {n pc pb : ℕ} {st2 : ExecState}
    (hrun : Runs ops ver script tagV2Fused21 (mkSt ([ta] ++ pool1.map coms ++ T1) n pc pb) st2) :
    pool1.length = 112 ∧
    ∃ x2 x3 x4, ∃ w4 w3 w2 : ℕ, ∃ tb : ByteArray, ∃ pool2 : List (Fin 114),
      ∃ T2' : List ByteArray,
      T1[0]? = some x2 ∧
      (T1.eraseIdx 0)[0]? = some x3 ∧
      ((T1.eraseIdx 0).eraseIdx 0)[0]? = some x4 ∧
      decodeNum x4 = some (w4 : ℤ) ∧
      decodeNum x3 = some (w3 : ℤ) ∧
      decodeNum x2 = some (w2 : ℤ) ∧
      tb = encodeNum (((w2 : ℤ) - w3).natAbs : ℤ) ∧
      tb.size ≤ 4 ∧
      decodeNum tb = some (((w2 : ℤ) - w3).natAbs : ℤ) ∧
      108 ≤ pool2.length ∧ pool2.length ≤ 112 ∧
      st2 = mkSt ([tb, ta] ++ pool2.map coms ++ T2') (n + 22) (pc + tagV2Fused21.size) pb ∧
      (pool2.length = 108 →
        ∃ idx4 : ℕ, ∃ hk4 : idx4 < pool1.length,
        ∃ idx3 : ℕ, ∃ hk3 : idx3 < (pool1.eraseIdx idx4).length,
        ∃ idx2 : ℕ, ∃ hk2 : idx2 < ((pool1.eraseIdx idx4).eraseIdx idx3).length,
        ∃ idxt0 : ℕ, ∃ hkt0 : idxt0 < (((pool1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2).length,
        ∃ H4 H3 H2 tag0,
          w4 = 6 + idx4 ∧ w3 = 5 + idx3 ∧ w2 = 4 + idx2 ∧ w4 = 3 + idxt0 ∧
          pool2 = (((pool1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2).eraseIdx idxt0 ∧
          let T2a := ((T1.eraseIdx 0).eraseIdx 0).eraseIdx 0
          T2' = T2a.eraseIdx 7 ∧
          T2a[33]? = some H4 ∧ T2a[32]? = some H3 ∧ T2a[31]? = some H2 ∧ T2a[7]? = some tag0 ∧
          ops.hash160 H4 = coms pool1[idx4] ∧
          ops.hash160 H3 = coms (pool1.eraseIdx idx4)[idx3] ∧
          ops.hash160 H2 = coms ((pool1.eraseIdx idx4).eraseIdx idx3)[idx2] ∧
          ops.ripemd160 tag0 = coms (((pool1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2)[idxt0]) := by
  have hpc := hrun.pc
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    split_fused21.mp hrun
  obtain ⟨x2, hx2, rfl⟩ := fixedRoll_inv (by omega) h1
  have hp1_112 : pool1.length = 112 := by
    by_contra hne
    have hp1_ge : 113 ≤ pool1.length := by omega
    have hx2_mid := getElem?_app3_mid (U := [ta]) (M := pool1.map coms) (T := T1) (d := 113)
      (by simp) (by simp; omega)
    have her2 := eraseIdx_app3_mid (U := [ta]) (M := pool1.map coms) (T := T1) (d := 113)
      (by simp) (by simp; omega)
    rw [hx2_mid, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)] at hx2
    have hx2_20 : x2.size = 20 := (Option.some.inj hx2) ▸ hcoms _
    rw [List.eraseIdx_map] at her2
    simp only [List.length_cons, List.length_nil] at her2
    rw [her2] at h2
    set pa := pool1.eraseIdx 112
    have hpa_len : pa.length = pool1.length - 1 := by
      simp [pa, List.length_eraseIdx, show 112 < pool1.length by omega]
    obtain ⟨x3, hx3, rfl⟩ := fixedRoll_inv (by omega) h2
    have hS1_eq : x2 :: ([ta] ++ pa.map coms ++ T1) = [x2, ta] ++ pa.map coms ++ T1 := rfl
    rw [hS1_eq] at hx3 h3
    have hstep3 : ∃ pb' : List (Fin 114), ∃ T1b : List ByteArray, 111 ≤ pb'.length ∧
        ([x2, ta] ++ pa.map coms ++ T1).eraseIdx 114 = [x2, ta] ++ pb'.map coms ++ T1b := by
      rcases var_roll_three_way hx3 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pa.eraseIdx k, T1, by simp [List.length_eraseIdx, hk]; omega, her⟩
      · exact ⟨pa, _, by omega, her⟩
    obtain ⟨pb', T1b, hpb_lo, her3⟩ := hstep3
    rw [her3] at h3
    obtain ⟨x4, hx4, rfl⟩ := fixedRoll_inv (by omega) h3
    have hS2_eq : x3 :: ([x2, ta] ++ pb'.map coms ++ T1b) = [x3, x2, ta] ++ pb'.map coms ++ T1b := rfl
    rw [hS2_eq] at hx4 h4
    have hstep4 : ∃ pc' : List (Fin 114), ∃ T1c : List ByteArray, 110 ≤ pc'.length ∧
        ([x3, x2, ta] ++ pb'.map coms ++ T1b).eraseIdx 115 = [x3, x2, ta] ++ pc'.map coms ++ T1c := by
      rcases var_roll_three_way hx4 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pb'.eraseIdx k, T1b, by simp [List.length_eraseIdx, hk]; omega, her⟩
      · exact ⟨pb', _, by omega, her⟩
    obtain ⟨pc', T1c, hpc_lo, her4⟩ := hstep4
    rw [her4] at h4
    rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
    v2_simp [] at h4
    obtain ⟨-, -, rfl⟩ := h4
    have hS4_eq : x4 :: x3 :: x2 :: x4 :: x3 :: x2 :: ta :: (pc'.map coms ++ T1c) =
        [x4, x3, x2, x4, x3, x2, ta] ++ pc'.map coms ++ T1c := rfl
    rw [hS4_eq] at h5
    have ⟨_, _, hx2_le4⟩ := fused21_inner_sizes hcoms (by omega) hta h5 h6 h7 h8 h9
    omega
  refine ⟨hp1_112, ?_⟩
  -- Pull x2, x3, x4 cleanly from T1 (since pool1.length = 112)
  have hg2 := getElem?_app3_right (U := [ta]) (M := pool1.map coms) (T := T1) (d := 113) (by simp [hp1_112])
  have he2 := eraseIdx_app3_right (U := [ta]) (M := pool1.map coms) (T := T1) (d := 113) (by simp [hp1_112])
  simp only [List.length_cons, List.length_nil, List.length_map, hp1_112] at hg2 he2
  rw [hg2] at hx2; rw [he2] at h2
  obtain ⟨x3, hx3, rfl⟩ := fixedRoll_inv (by omega) h2
  have hS1_eq : x2 :: ([ta] ++ pool1.map coms ++ T1.eraseIdx 0) =
      [x2, ta] ++ pool1.map coms ++ T1.eraseIdx 0 := rfl
  rw [hS1_eq] at hx3 h3
  have hg3 := getElem?_app3_right (U := [x2, ta]) (M := pool1.map coms) (T := T1.eraseIdx 0)
    (d := 114) (by simp [hp1_112])
  have he3 := eraseIdx_app3_right (U := [x2, ta]) (M := pool1.map coms) (T := T1.eraseIdx 0)
    (d := 114) (by simp [hp1_112])
  simp only [List.length_cons, List.length_nil, List.length_map, hp1_112] at hg3 he3
  rw [hg3] at hx3; rw [he3] at h3
  obtain ⟨x4, hx4, rfl⟩ := fixedRoll_inv (by omega) h3
  have hS2_eq : x3 :: ([x2, ta] ++ pool1.map coms ++ (T1.eraseIdx 0).eraseIdx 0) =
      [x3, x2, ta] ++ pool1.map coms ++ (T1.eraseIdx 0).eraseIdx 0 := rfl
  rw [hS2_eq] at hx4 h4
  have hg4 := getElem?_app3_right (U := [x3, x2, ta]) (M := pool1.map coms)
    (T := (T1.eraseIdx 0).eraseIdx 0) (d := 115) (by simp [hp1_112])
  have he4 := eraseIdx_app3_right (U := [x3, x2, ta]) (M := pool1.map coms)
    (T := (T1.eraseIdx 0).eraseIdx 0) (d := 115) (by simp [hp1_112])
  simp only [List.length_cons, List.length_nil, List.length_map, hp1_112] at hg4 he4
  rw [hg4] at hx4; rw [he4] at h4
  set T2a := ((T1.eraseIdx 0).eraseIdx 0).eraseIdx 0
  rw [runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))] at h4
  v2_simp [] at h4
  obtain ⟨-, -, rfl⟩ := h4
  have hS4_eq : x4 :: x3 :: x2 :: x4 :: x3 :: x2 :: ta :: (pool1.map coms ++ T2a) =
      [x4, x3, x2, x4, x3, x2, ta] ++ pool1.map coms ++ T2a := rfl
  rw [hS4_eq] at h5
  have ⟨hx4_le4, hx3_le4, hx2_le4⟩ := fused21_inner_sizes hcoms (by omega) hta h5 h6 h7 h8 h9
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
    ghost_open_clean hripe (by omega) (by omega) hU6 h5
  obtain ⟨w3, H3, pB, TB, hw3, hw3_lt, hpB_lo, hpB_hi, rfl, hclean3⟩ :=
    ghost_open_clean hripe (by omega) (by omega) hU5 h6
  obtain ⟨w2, H2, pC, TC, hw2, hw2_lt, hpC_lo, hpC_hi, rfl, hclean2⟩ :=
    ghost_open_clean hripe (by omega) (by omega) hU4 h7
  obtain ⟨wt0, tag0, pD, TD, hwt0, hpD_lo, hpD_hi, rfl, hcleant0⟩ :=
    ghost_tag_clean hripe (by omega) (by omega) hU3 (by simp; omega) h8
  obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbs_inv h9
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
  obtain ⟨rfl, rfl, rfl⟩ := hSsa
  have ha_eq : a = (w3 : ℤ) := Option.some.inj (ha.symm.trans hw3)
  have hb_eq : b = (w2 : ℤ) := Option.some.inj (hb.symm.trans hw2)
  have hwt0_eq : wt0 = w4 := by have := Option.some.inj (hwt0.symm.trans hw4); omega
  subst ha_eq hb_eq
  subst wt0
  have htb := encodeNum_absDiff_size_le_four hw2_lt hw3_lt
  have hpb := bounds4 hpA_lo hpA_hi hpB_lo hpB_hi hpC_lo hpC_hi hpD_lo hpD_hi
  rw [hp1_112] at hpb
  refine ⟨x2, x3, x4, w4, w3, w2, encodeNum (((w2 : ℤ) - w3).natAbs : ℤ), pD, TD,
    hx2, hx3, hx4, hw4, hw3, hw2, rfl, htb.1, htb.2, hpb.1, hpb.2,
    mkSt_congr (by omega) hpc, fun hp108 => ?_⟩
  have ⟨hpA_111, hpB_110, hpC_109⟩ : pA.length = 111 ∧ pB.length = 110 ∧ pC.length = 109 := by
    have h := squeeze4 hpA_lo hpA_hi hpB_lo hpB_hi hpC_lo hpC_hi hpD_lo hpD_hi (by rw [hp1_112, hp108])
    rw [hp108] at h; exact h
  obtain ⟨idx4, hk4, hw4_eq, rfl, rfl, hH4_get, hH4_hash⟩ :=
    hclean4 (by rw [hpA_111, hp1_112]) (by rw [hp1_112]; decide)
  obtain ⟨idx3, hk3, hw3_eq, rfl, rfl, hH3_get, hH3_hash⟩ :=
    hclean3 (by rw [hpB_110, hpA_111]) (by rw [hpA_111]; decide)
  obtain ⟨idx2, hk2, hw2_eq, rfl, rfl, hH2_get, hH2_hash⟩ :=
    hclean2 (by rw [hpC_109, hpB_110]) (by rw [hpB_110]; decide)
  obtain ⟨idxt0, hkt0, hwt0_eq, rfl, htag0_get, rfl, htag0_hash⟩ :=
    hcleant0 (by rw [hp108, hpC_109]) (by rw [hpC_109]; decide)
  have hlA : (pool1.eraseIdx idx4).length = 111 := by rw [List.length_eraseIdx_of_lt hk4, hp1_112]
  have hlB : ((pool1.eraseIdx idx4).eraseIdx idx3).length = 110 := by
    rw [List.length_eraseIdx_of_lt hk3, hlA]
  have hlC : (((pool1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2).length = 109 := by
    rw [List.length_eraseIdx_of_lt hk2, hlB]
  simp only [List.length_cons, List.length_nil, hp1_112, hlA, hlB, hlC] at hw4_eq hw3_eq hw2_eq hwt0_eq hH4_get hH3_get hH2_get htag0_get
  exact ⟨idx4, hk4, idx3, hk3, idx2, hk2, idxt0, hkt0, H4, H3, H2, tag0,
    hw4_eq, hw3_eq, hw2_eq, hwt0_eq, rfl, by simp only [List.length_cons, List.length_nil, hlC],
    hH4_get (by decide), hH3_get (by decide), hH2_get (by decide), htag0_get,
    hH4_hash, hH3_hash, hH2_hash, htag0_hash⟩

/-- `Pair2` analysis on `[tb, ta] ++ pool2.map coms ++ T2` (`tb, ta.size ≤ 4`,
`108 ≤ pool2.length ≤ 112`), using `Free7 + tag(111) + tag(109)` to rule out `pool2.length ≥ 109`
via `goodCnt` accounting! -/
private theorem analyze_pair2 {coms : Fin 114 → ByteArray}
    (hripe : ∀ b, (ops.ripemd160 b).size = 20) (hcoms : ∀ j, (coms j).size = 20)
    {tb ta : ByteArray} (htb : tb.size ≤ 4) (hta : ta.size ≤ 4)
    {pool2 : List (Fin 114)} (hp2_lo : 108 ≤ pool2.length) (hp2_hi : pool2.length ≤ 112)
    {T2 : List ByteArray} {n pc pb : ℕ} {st3 st4 st5 st6 : ExecState}
    (hrun : Runs ops ver script tagV2Pair2 (mkSt ([tb, ta] ++ pool2.map coms ++ T2) n pc pb) st3)
    (hf7 : Runs ops ver script tagV2Free7 st3 st4)
    (ht1 : Runs ops ver script (tagV2TagCheck 111) st4 st5)
    (ht2 : Runs ops ver script (tagV2TagCheck 109) st5 st6) :
    pool2.length = 108 ∧
    ∃ x5 x6, ∃ w6 w5 : ℕ, ∃ tc : ByteArray, ∃ pool3 : List (Fin 114), ∃ T3' : List ByteArray,
      T2[0]? = some x5 ∧
      (T2.eraseIdx 0)[0]? = some x6 ∧
      decodeNum x6 = some (w6 : ℤ) ∧
      decodeNum x5 = some (w5 : ℤ) ∧
      tc = encodeNum (((w5 : ℤ) - w6).natAbs : ℤ) ∧
      tc.size ≤ 4 ∧
      decodeNum tc = some (((w5 : ℤ) - w6).natAbs : ℤ) ∧
      106 ≤ pool3.length ∧ pool3.length ≤ 108 ∧
      st3 = mkSt ([tc, tb, ta] ++ pool3.map coms ++ T3') (n + 13) (pc + tagV2Pair2.size) pb ∧
      (pool3.length = 106 →
        ∃ idx6 : ℕ, ∃ hk6 : idx6 < pool2.length,
        ∃ idx5 : ℕ, ∃ hk5 : idx5 < (pool2.eraseIdx idx6).length,
        ∃ H6 H5,
          w6 = 5 + idx6 ∧ w5 = 4 + idx5 ∧
          pool3 = (pool2.eraseIdx idx6).eraseIdx idx5 ∧
          T3' = (T2.eraseIdx 0).eraseIdx 0 ∧
          ((T2.eraseIdx 0).eraseIdx 0)[35]? = some H6 ∧
          ((T2.eraseIdx 0).eraseIdx 0)[33]? = some H5 ∧
          ops.hash160 H6 = coms pool2[idx6] ∧
          ops.hash160 H5 = coms (pool2.eraseIdx idx6)[idx5]) := by
  have hpc := hrun.pc
  obtain ⟨s1, s2, s3, s4, s5, h1, h2, h3, h4, h5, h6⟩ :=
    (split_pairBlock (by omega) (by omega) (by omega) (by omega)).mp hrun
  obtain ⟨x5, hx5, rfl⟩ := fixedRoll_inv (by omega) h1
  -- Helper: show x5.size <= 4 from `h4, h5, h6, hf7, ht1, ht2` via `goodCnt`!
  have hx5_must_le4 : ∀ {p0 : List (Fin 114)} {T0' : List ByteArray} {x6 : ByteArray} {n0 pc0 : ℕ},
      105 ≤ p0.length →
      Runs ops ver script (tagV2OpenCheck 148)
        (mkSt ([x6, x5, x6, x5, tb, ta] ++ p0.map coms ++ T0') n0 pc0 pb) s4 →
      Runs ops ver script (tagV2OpenCheck 144) s4 s5 →
      Runs ops ver script (ByteArray.mk #[OP_SUB, OP_ABS]) s5 st3 →
      x5.size ≤ 4 := by
    intro p0 T0' x6 n0 pc0 hp0 ha hb hc
    by_contra hx5_gt
    have hx5_4 : 4 < x5.size := by omega
    obtain ⟨y1, P1', P1, p1, T1, hP0, hy1, hg1, hl1, hp1_lo, -, rfl⟩ :=
      goodCnt_open_step hcoms (by omega) (by omega) (by omega) ha
    simp only [List.cons.injEq] at hP0
    obtain ⟨rfl, rfl⟩ := hP0
    obtain ⟨y2, P2', P2, p2, T2', hP1, hy2, hg2, hl2, hp2_lo, -, rfl⟩ :=
      goodCnt_open_step hcoms (by omega) (by omega) (by omega) hb
    obtain ⟨z0, z1, Rsa, a, b, hSsa, hz0, hz1, rfl⟩ := subAbs_inv hc
    -- P2 must have >= 2 items (else z0 or z1 is a 20-byte pool head!)
    rcases P2 with _ | ⟨a0, _ | ⟨a1, restP2⟩⟩
    · exact decodeNum_pool_head_ne hcoms (by rw [List.nil_append] at hSsa; rw [hSsa]; rfl) (by omega) hz0
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
      exact decodeNum_pool_head_ne hcoms (by rw [hSsa.2]; rfl) (by omega) hz1
    · simp only [List.cons_append, List.cons.injEq] at hSsa
      obtain ⟨rfl, rfl, rfl⟩ := hSsa
      -- Bound goodCnt restP2 = 0!
      have hgP1' : goodCnt [x5, x6, x5, tb, ta] = 3 := by
        simp [goodCnt, decide_eq_false (show ¬ x5.size ≤ 4 from hx5_gt),
          decide_eq_true hy1, decide_eq_true htb, decide_eq_true hta]
      rw [hgP1', hP1, goodCnt_cons_le4 hy2] at hg1
      rw [goodCnt_cons_le4 (decodeNum_size_le_four hz0),
        goodCnt_cons_le4 (decodeNum_size_le_four hz1)] at hg2
      have hrest_good : goodCnt restP2 = 0 := by omega
      have hrest_len : restP2.length ≤ 2 := by
        have h1' : P1.length ≤ 5 := by simpa using hl1
        rw [hP1] at h1'; simp only [List.length_cons] at h1'
        simp only [List.length_cons] at hl2; omega
      -- Now stack entering Free7 is (t_new :: restP2) ++ p2.map coms ++ T2' with goodCnt <= 1!
      set U3 := encodeNum (((b - a).natAbs : ℕ) : ℤ) :: restP2
      have hU3_good : goodCnt U3 ≤ 1 := by
        dsimp only [U3, goodCnt]; rw [List.filter_cons]
        split_ifs
        · simp only [List.length_cons]; dsimp only [goodCnt] at hrest_good; omega
        · dsimp only [goodCnt] at hrest_good; omega
      have hU3_len : U3.length ≤ 3 := by dsimp [U3]; simp; omega
      -- Step through Free7: 109 ROLL (can't hit U3 since U3.length <= 3 < 109) + open(145)
      obtain ⟨sf1, hfr1, hfr2⟩ := split_free7.mp hf7
      have hU3_eq : encodeNum (((b - a).natAbs : ℕ) : ℤ) :: (restP2 ++ p2.map coms ++ T2') =
          U3 ++ p2.map coms ++ T2' := rfl
      rw [hU3_eq] at hfr1
      obtain ⟨x7, hx7, rfl⟩ := fixedRoll_inv (by omega) hfr1
      have hfr1_res : ∃ p3 : List (Fin 114), ∃ T3 : List ByteArray,
          102 ≤ p3.length ∧
          (U3 ++ p2.map coms ++ T2').eraseIdx 109 = U3 ++ p3.map coms ++ T3 := by
        rcases var_roll_three_way hx7 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
        · omega
        · exact ⟨p2.eraseIdx k, T2', by simp [List.length_eraseIdx, hk]; omega, her⟩
        · exact ⟨p2, _, by omega, her⟩
      obtain ⟨p3, T3, hp3_lo, her7⟩ := hfr1_res
      rw [her7] at hfr2
      have hsf1_eq : x7 :: (U3 ++ p3.map coms ++ T3) = (x7 :: U3) ++ p3.map coms ++ T3 := rfl
      rw [hsf1_eq] at hfr2
      obtain ⟨y7, P7', P7, p4, T4, hP7, hy7, hg7, hl7, hp4_lo, -, rfl⟩ :=
        goodCnt_open_step hcoms (by omega) (by omega) (by omega) hfr2
      simp only [List.cons.injEq] at hP7
      obtain ⟨rfl, rfl⟩ := hP7
      -- After Free7: goodCnt P7 <= 1, P7.length <= 3, p4.length >= 101
      obtain ⟨yt1, Pt1', Pt1, p5, T5, hPt1, hyt1, hgt1, hlt1, hp5_lo, -, rfl⟩ :=
        goodCnt_tag_step hcoms (by omega) (by omega) (by omega) (by omega) ht1
      -- After tag(111): goodCnt Pt1 = 0!
      rw [hPt1, goodCnt_cons_le4 hyt1] at hg7
      have hPt1_good : goodCnt Pt1 = 0 := by omega
      -- Now tag(109) tries to decode head of Pt1 ++ p5.map coms ++ T5 -> contradiction!
      obtain ⟨yt2, Pt2', _, _, _, hPt2, hyt2, -, -, -, -, _⟩ :=
        goodCnt_tag_step hcoms (by omega) (by omega) (by omega)
          (by rw [hPt1] at hl7; simp at hl7; omega) ht2
      rw [hPt2, goodCnt_cons_le4 hyt2] at hPt1_good
      omega
  have hp2_108 : pool2.length = 108 := by
    by_contra hne
    have hp2_ge : 109 ≤ pool2.length := by omega
    have hx5_mid := getElem?_app3_mid (U := [tb, ta]) (M := pool2.map coms) (T := T2) (d := 110)
      (by simp) (by simp; omega)
    have her5 := eraseIdx_app3_mid (U := [tb, ta]) (M := pool2.map coms) (T := T2) (d := 110)
      (by simp) (by simp; omega)
    rw [hx5_mid, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)] at hx5
    have hx5_20 : x5.size = 20 := (Option.some.inj hx5) ▸ hcoms _
    rw [List.eraseIdx_map] at her5
    simp only [List.length_cons, List.length_nil] at her5
    rw [her5] at h2
    set pa := pool2.eraseIdx 108
    have hpa_len : pa.length = pool2.length - 1 := by
      simp [pa, List.length_eraseIdx, show 108 < pool2.length by omega]
    obtain ⟨x6, hx6, rfl⟩ := fixedRoll_inv (by omega) h2
    have hS1_eq : x5 :: ([tb, ta] ++ pa.map coms ++ T2) = [x5, tb, ta] ++ pa.map coms ++ T2 := rfl
    rw [hS1_eq] at hx6 h3
    have hstep6 : ∃ pb' : List (Fin 114), ∃ T2b : List ByteArray, 107 ≤ pb'.length ∧
        ([x5, tb, ta] ++ pa.map coms ++ T2).eraseIdx 111 = [x5, tb, ta] ++ pb'.map coms ++ T2b := by
      rcases var_roll_three_way hx6 with ⟨hlt, _⟩ | ⟨k, hk, -, -, her⟩ | ⟨-, her⟩
      · simp at hlt
      · exact ⟨pa.eraseIdx k, T2, by simp [List.length_eraseIdx, hk]; omega, her⟩
      · exact ⟨pa, _, by omega, her⟩
    obtain ⟨pb', T2b, hpb_lo, her6⟩ := hstep6
    rw [her6] at h3
    rw [runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))] at h3
    v2_simp [] at h3
    obtain ⟨-, -, rfl⟩ := h3
    have hS3_eq : x6 :: x5 :: x6 :: x5 :: tb :: ta :: (pb'.map coms ++ T2b) =
        [x6, x5, x6, x5, tb, ta] ++ pb'.map coms ++ T2b := rfl
    rw [hS3_eq] at h4
    have hx5_le4 := hx5_must_le4 (by omega) h4 h5 h6
    omega
  refine ⟨hp2_108, ?_⟩
  have hg5 := getElem?_app3_right (U := [tb, ta]) (M := pool2.map coms) (T := T2) (d := 110)
    (by simp [hp2_108])
  have he5 := eraseIdx_app3_right (U := [tb, ta]) (M := pool2.map coms) (T := T2) (d := 110)
    (by simp [hp2_108])
  simp only [List.length_cons, List.length_nil, List.length_map, hp2_108] at hg5 he5
  rw [hg5] at hx5; rw [he5] at h2
  obtain ⟨x6, hx6, rfl⟩ := fixedRoll_inv (by omega) h2
  have hS1_eq : x5 :: ([tb, ta] ++ pool2.map coms ++ T2.eraseIdx 0) =
      [x5, tb, ta] ++ pool2.map coms ++ T2.eraseIdx 0 := rfl
  rw [hS1_eq] at hx6 h3
  have hg6 := getElem?_app3_right (U := [x5, tb, ta]) (M := pool2.map coms) (T := T2.eraseIdx 0)
    (d := 111) (by simp [hp2_108])
  have he6 := eraseIdx_app3_right (U := [x5, tb, ta]) (M := pool2.map coms) (T := T2.eraseIdx 0)
    (d := 111) (by simp [hp2_108])
  simp only [List.length_cons, List.length_nil, List.length_map, hp2_108] at hg6 he6
  rw [hg6] at hx6; rw [he6] at h3
  set T3a := (T2.eraseIdx 0).eraseIdx 0
  rw [runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))] at h3
  v2_simp [] at h3
  obtain ⟨-, -, rfl⟩ := h3
  have hS3_eq : x6 :: x5 :: x6 :: x5 :: tb :: ta :: (pool2.map coms ++ T3a) =
      [x6, x5, x6, x5, tb, ta] ++ pool2.map coms ++ T3a := rfl
  rw [hS3_eq] at h4
  have hx5_le4 := hx5_must_le4 (by omega) h4 h5 h6
  -- Also x6.size <= 4 from h4's openCheck_inv head!
  have hx6_le4 : x6.size ≤ 4 := by
    obtain ⟨y1, _, _, _, _, hS, hd, -, -, -, -, -⟩ := openCheck_inv (by omega) (by omega) h4
    exact decodeNum_size_le_four ((List.cons.inj hS).1 ▸ hd)
  have hU5 : ∀ u ∈ ([x5, x6, x5, tb, ta] : List ByteArray), u.size ≤ 4 := by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hU4 : ∀ u ∈ ([x6, x5, tb, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU5 u (List.mem_cons_of_mem _ hu)
  obtain ⟨w6, H6, pA, TA, hw6, hw6_lt, hpA_lo, hpA_hi, rfl, hclean6⟩ :=
    ghost_open_clean hripe (by omega) (by omega) hU5 h4
  obtain ⟨w5, H5, pB, TB, hw5, hw5_lt, hpB_lo, hpB_hi, rfl, hclean5⟩ :=
    ghost_open_clean hripe (by omega) (by omega) hU4 h5
  obtain ⟨za, zb, Rsa, a, b, hSsa, ha, hb, rfl⟩ := subAbs_inv h6
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hSsa
  obtain ⟨rfl, rfl, rfl⟩ := hSsa
  have ha_eq : a = (w6 : ℤ) := Option.some.inj (ha.symm.trans hw6)
  have hb_eq : b = (w5 : ℤ) := Option.some.inj (hb.symm.trans hw5)
  subst ha_eq hb_eq
  have htc := encodeNum_absDiff_size_le_four hw5_lt hw6_lt
  have hpb := bounds2 hpA_lo hpA_hi hpB_lo hpB_hi
  rw [hp2_108] at hpb
  refine ⟨x5, x6, w6, w5, encodeNum (((w5 : ℤ) - w6).natAbs : ℤ), pB, TB,
    hx5, hx6, hw6, hw5, rfl, htc.1, htc.2, hpb.1, hpb.2,
    mkSt_congr (by omega) hpc, fun hp106 => ?_⟩
  have hpA_107 : pA.length = 107 := by
    have h := squeeze2 hpA_lo hpA_hi hpB_lo hpB_hi (by rw [hp2_108, hp106])
    rw [hp106] at h; exact h
  obtain ⟨idx6, hk6, hw6_eq, rfl, rfl, hH6_get, hH6_hash⟩ :=
    hclean6 (by rw [hpA_107, hp2_108]) (by rw [hp2_108]; decide)
  obtain ⟨idx5, hk5, hw5_eq, rfl, rfl, hH5_get, hH5_hash⟩ :=
    hclean5 (by rw [hp106, hpA_107]) (by rw [hpA_107]; decide)
  have hlA : (pool2.eraseIdx idx6).length = 107 := by rw [List.length_eraseIdx_of_lt hk6, hp2_108]
  simp only [List.length_cons, List.length_nil, hp2_108, hlA] at hw6_eq hw5_eq hH6_get hH5_get
  exact ⟨idx6, hk6, idx5, hk5, H6, H5, hw6_eq, hw5_eq, rfl, rfl,
    hH6_get (by decide), hH5_get (by decide), hH6_hash, hH5_hash⟩

/-- **Pick-phase soundness for Standard Lock v2 (`TagV2PickSound`).**
Proves witness length `48`, leading owner signature check, branch selection `branchIf`,
unconditional out-of-pool exclusion for all 12 variable `OP_ROLL`s (via `113/110/109 ROLL`
checkpoints, `m = 4` tag isolation `119/111/109/107`, and `starHub`'s leading `OP_CHECKSIGVERIFY`),
`PQSB.tagV2PoolRun (List.finRange 114) es tags = some (nums, rest)`, all 12 commitment hash
equalities, and the exact post-pick state entering `tagV2GatesFrom`. -/
theorem tagV2_pick_sound : TagV2PickSound := by
  intro ops shared bank0 bank1 pub pad limits w hripe hsh hb0 hb1 hpub hpad hlim hacc
  dsimp only
  set sc := tagV2Script shared bank0 bank1 pub pad limits
  rw [evalSegwitV0_true_iff] at hacc
  obtain ⟨-, -, -, st5, top, hrun, -, hstk, htop⟩ := hacc
  have hwlen : w.length = 48 := tagV2_run_witness_len hsh hb0 hb1 hpub hpad hlim hrun hstk
  rw [tagV2_run_phases hsh hb0 hb1 hpub hpad hlim] at hrun
  obtain ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩ := hrun
  have hpcC := hC.pc
  obtain ⟨ownerSig, R1, hw1, hownerOk, -, -, rfl⟩ := (runs_starOwnerPrefix_iff hpub).mp hA
  obtain ⟨sel, R2, hR1, -, -, rfl⟩ := (runs_tagV2DualBankPool_iff hsh hb0 hb1).mp hB
  rw [hR1] at hw1
  have hw_eq := hw1.symm.trans (list_eq_witV2 hwlen)
  obtain ⟨rfl, htail⟩ := List.cons.inj hw_eq
  obtain ⟨rfl, rfl⟩ := List.cons.inj htail
  refine ⟨hwlen, hownerOk, ?_⟩
  set branchIf := castToBool (tagV2WitBranch w)
  set coms := tagV2BankComs shared bank0 bank1 branchIf
  have hcoms : ∀ j, (coms j).size = 20 := tagV2BankComs_size hsh hb0 hb1 branchIf
  obtain ⟨sp1, sp2, sp3, sp4, sp5, sp6, hp0, hf21, hp2, hf7, ht1, ht2, ht3⟩ :=
    split_pickPhase.mp hC
  -- Block 0: Pair0
  obtain ⟨x0, x1, w1, w0, ta, p1, T1, hx0, hx1, hw1d, hw0d, hta_eq, hta_sz, hta_dec,
    hp1_lo, hp1_hi, rfl, hcleanP0⟩ :=
    analyze_pair0 hripe hcoms (by simp) hp0
  -- Block 1: Fused21 (forces p1.length = 112!)
  obtain ⟨hp1_112, x2, x3, x4, w4, w3, w2, tb, p2, T2, hx2, hx3, hx4, hw4d, hw3d, hw2d,
    htb_eq, htb_sz, htb_dec, hp2_lo, hp2_hi, rfl, hcleanF21⟩ :=
    analyze_fused21 hripe hcoms hta_sz hp1_lo hp1_hi hf21
  obtain ⟨idx1, hk1, idx0, hk0, H1, H0, hw1_eq, hw0_eq, hp1_eq, hT1_eq, hH1, hH0, hHash1, hHash0⟩ :=
    hcleanP0 hp1_112
  -- Block 2: Pair2 (forces p2.length = 108!)
  obtain ⟨hp2_108, x5, x6, w6, w5, tc, p3, T3, hx5, hx6, hw6d, hw5d, htc_eq, htc_sz, htc_dec,
    hp3_lo, hp3_hi, rfl, hcleanP2⟩ :=
    analyze_pair2 hripe hcoms htb_sz hta_sz hp2_lo hp2_hi hp2 hf7 ht1 ht2
  obtain ⟨idx4, hk4, idx3, hk3, idx2, hk2, idxt0, hkt0, H4, H3, H2, tag0,
    hw4_eq, hw3_eq, hw2_eq, hwt0_eq, hp2_eq, hT2_eq, hH4, hH3, hH2, htag0,
    hHash4, hHash3, hHash2, hR0⟩ := hcleanF21 hp2_108
  -- Block 3: Free7 (forces p3.length = 106!)
  obtain ⟨sf1, hfr1, hfr2⟩ := split_free7.mp hf7
  obtain ⟨x7, hx7, rfl⟩ := fixedRoll_inv (by omega) hfr1
  have hx7_le4 : x7.size ≤ 4 := by
    obtain ⟨y7, _, _, _, _, hS, hd, -, -, -, -, -⟩ := openCheck_inv (by omega) (by omega) hfr2
    exact decodeNum_size_le_four ((List.cons.inj hS).1 ▸ hd)
  have hp3_106 : p3.length = 106 := by
    by_contra hne
    have hge : 107 ≤ p3.length := by omega
    have hmid := getElem?_app3_mid (U := [tc, tb, ta]) (M := p3.map coms) (T := T3) (d := 109)
      (by simp) (by simp; omega)
    rw [hmid, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)] at hx7
    have h20 : x7.size = 20 := (Option.some.inj hx7) ▸ hcoms _
    omega
  obtain ⟨idx6, hk6, idx5, hk5, H6, H5, hw6_eq, hw5_eq, hp3_eq, hT3_eq, hH6, hH5, hHash6, hHash5⟩ :=
    hcleanP2 hp3_106
  have hg7 := getElem?_app3_right (U := [tc, tb, ta]) (M := p3.map coms) (T := T3) (d := 109)
    (by simp [hp3_106])
  have he7 := eraseIdx_app3_right (U := [tc, tb, ta]) (M := p3.map coms) (T := T3) (d := 109)
    (by simp [hp3_106])
  simp only [List.length_cons, List.length_nil, List.length_map, hp3_106] at hg7 he7
  rw [hg7] at hx7; rw [he7] at hfr2
  have hU3 : ∀ u ∈ ([tc, tb, ta] : List ByteArray), u.size ≤ 4 := by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hU2 : ∀ u ∈ ([tb, ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU3 u (List.mem_cons_of_mem _ hu)
  have hU1 : ∀ u ∈ ([ta] : List ByteArray), u.size ≤ 4 :=
    fun u hu => hU2 u (List.mem_cons_of_mem _ hu)
  have hfr2' : Runs ops SigVersion.witnessV0 sc (tagV2OpenCheck 145)
      (mkSt ((x7 :: [tc, tb, ta]) ++ p3.map coms ++ T3.eraseIdx 0) _ _ 0) sp4 := hfr2
  obtain ⟨w7, H7, p4, T4, hw7d, -, hp4_lo, hp4_hi, rfl, hcleanF7⟩ :=
    ghost_open_clean hripe (by omega) (by omega) hU3 hfr2'
  -- Blocks 4, 5, 6: Deferred tags (m = 4 guarantees 111/109/107 NEVER touch pool!)
  obtain ⟨wt1, tag1, p5, T5, hwt1d, hp5_lo, hp5_hi, rfl, hcleanT1⟩ :=
    ghost_tag_clean hripe (by omega) (by omega) hU2 (by simp; omega) ht1
  obtain ⟨wt2, tag2, p6, T6, hwt2d, hp6_lo, hp6_hi, rfl, hcleanT2⟩ :=
    ghost_tag_clean hripe (by omega) (by omega) hU1 (by simp; omega) ht2
  obtain ⟨wt3, tag3, p7, T7, hwt3d, hp7_lo, hp7_hi, rfl, hcleanT3⟩ :=
    ghost_tag_clean hripe (by omega) (by omega) (by simp) (by simp; omega) ht3
  -- Force p7.length = 102 via tagV2GatesFrom_len + starHub_top_not_size20!
  have hp7_bounds := bounds4 hp4_lo hp4_hi hp5_lo hp5_hi hp6_lo hp6_hi hp7_lo hp7_hi
  rw [hp3_106] at hp7_bounds
  have hp7_102 : p7.length = 102 := by
    by_contra hne
    have hge103 : 103 ≤ p7.length := Nat.lt_of_le_of_ne hp7_bounds.1 (Ne.symm hne)
    obtain ⟨-, pb4, hst4⟩ := tagV2GatesFrom_len hlim hD
    rw [hst4] at hE
    have hgetTop : (([] ++ p7.map coms ++ T7).drop 102)[0]? = some (coms (p7[102]'(Nat.lt_of_lt_of_le (by decide) hge103))) := by
      simp only [List.nil_append, List.getElem?_drop, Nat.add_zero]
      rw [List.getElem?_append_left (by simp; exact Nat.lt_of_lt_of_le (by decide) hge103), List.getElem?_map,
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) hge103)]
      rfl
    exact starHub_top_not_size20 hpad hE hgetTop (hcoms _)
  -- All 4 final rolls hit pool!
  have ⟨hp4_105, hp5_104, hp6_103⟩ : p4.length = 105 ∧ p5.length = 104 ∧ p6.length = 103 := by
    have h := squeeze4 hp4_lo hp4_hi hp5_lo hp5_hi hp6_lo hp6_hi hp7_lo hp7_hi (by rw [hp3_106, hp7_102])
    rw [hp7_102] at h; exact h
  obtain ⟨idx7, hk7, hw7_eq, hp4_eq, hT4_eq, hH7_get, hHash7⟩ :=
    hcleanF7 (by rw [hp4_105, hp3_106]) (by rw [hp3_106]; decide)
  obtain ⟨idxt1, hkt1, hwt1_eq, hp5_eq, htag1, hT5_eq, hR1_eq⟩ :=
    hcleanT1 (by rw [hp5_104, hp4_105]) (by rw [hp4_105]; decide)
  obtain ⟨idxt2, hkt2, hwt2_eq, hp6_eq, htag2, hT6_eq, hR2_eq⟩ :=
    hcleanT2 (by rw [hp6_103, hp5_104]) (by rw [hp5_104]; decide)
  obtain ⟨idxt3, hkt3, hwt3_eq, hp7_eq, htag3, hT7_eq, hR3_eq⟩ :=
    hcleanT3 (by rw [hp7_102, hp6_103]) (by rw [hp6_103]; decide)
  -- Identify every witness element from witV2T0..witV2T6!
  subst hT1_eq hT2_eq hT3_eq hT4_eq hT5_eq hT6_eq hT7_eq
  have hT1_def : ((witV2T0 w).eraseIdx 0).eraseIdx 0 = witV2T1 w := rfl
  have hT2a_def : (((witV2T1 w).eraseIdx 0).eraseIdx 0).eraseIdx 0 = witV2T2a w := rfl
  have hT2_def : (witV2T2a w).eraseIdx 7 = witV2T2 w := rfl
  have hT3_def : ((witV2T2 w).eraseIdx 0).eraseIdx 0 = witV2T3 w := rfl
  have hT4_def : (witV2T3 w).eraseIdx 0 = witV2T4 w := rfl
  simp only [List.length_cons, List.length_nil, hp3_106, hp4_105, hp5_104, hp6_103]
    at hw7_eq hH7_get hwt1_eq htag1 hwt2_eq htag2 hwt3_eq htag3 hD
  have hH7 := hH7_get (by decide)
  rw [hT1_def] at hx2 hx3 hx4 hH1 hH0 hH4 hH3 hH2 htag0 hx5 hx6 hH6 hH5 hx7 hH7 htag1 htag2 htag3 hD
  rw [hT2a_def] at hH4 hH3 hH2 htag0 hx5 hx6 hH6 hH5 hx7 hH7 htag1 htag2 htag3 hD
  rw [hT2_def] at hx5 hx6 hH6 hH5 hx7 hH7 htag1 htag2 htag3 hD
  rw [hT3_def] at hH6 hH5 hx7 hH7 htag1 htag2 htag3 hD
  rw [hT4_def] at hH7 htag1 htag2 htag3 hD
  change (witV2T5 w)[4]? = some tag2 at htag2
  change (witV2T6 w)[4]? = some tag3 at htag3
  have hx0_eq : x0 = tagV2WitIdx w 0 := (Option.some.inj hx0).symm
  have hx1_eq : x1 = tagV2WitIdx w 1 := (Option.some.inj hx1).symm
  have hx2_eq : x2 = tagV2WitIdx w 2 := (Option.some.inj hx2).symm
  have hx3_eq : x3 = tagV2WitIdx w 3 := (Option.some.inj hx3).symm
  have hx4_eq : x4 = tagV2WitIdx w 4 := (Option.some.inj hx4).symm
  have hx5_eq : x5 = tagV2WitIdx w 5 := (Option.some.inj hx5).symm
  have hx6_eq : x6 = tagV2WitIdx w 6 := (Option.some.inj hx6).symm
  have hx7_eq : x7 = tagV2WitIdx w 7 := (Option.some.inj hx7).symm
  have hH0_eq : H0 = tagV2WitSigma w 0 := (Option.some.inj hH0).symm
  have hH1_eq : H1 = tagV2WitSigma w 1 := (Option.some.inj hH1).symm
  have hH2_eq : H2 = tagV2WitSigma w 2 := (Option.some.inj hH2).symm
  have hH3_eq : H3 = tagV2WitSigma w 3 := (Option.some.inj hH3).symm
  have hH4_eq : H4 = tagV2WitSigma w 4 := (Option.some.inj hH4).symm
  have hH5_eq : H5 = tagV2WitSigma w 5 := (Option.some.inj hH5).symm
  have hH6_eq : H6 = tagV2WitSigma w 6 := (Option.some.inj hH6).symm
  have hH7_eq : H7 = tagV2WitSigma w 7 := (Option.some.inj hH7).symm
  have ht0_eq : tag0 = tagV2WitTag w 0 := (Option.some.inj htag0).symm
  have ht1_eq : tag1 = tagV2WitTag w 1 := (Option.some.inj htag1).symm
  have ht2_eq : tag2 = tagV2WitTag w 2 := (Option.some.inj htag2).symm
  have ht3_eq : tag3 = tagV2WitTag w 3 := (Option.some.inj htag3).symm
  have hwt1_val : (wt1 : ℤ) = (((w5 : ℤ) - w6).natAbs : ℤ) := Option.some.inj (hwt1d.symm.trans htc_dec)
  have hwt2_val : (wt2 : ℤ) = (((w2 : ℤ) - w3).natAbs : ℤ) := Option.some.inj (hwt2d.symm.trans htb_dec)
  have hwt3_val : (wt3 : ℤ) = (((w0 : ℤ) - w1).natAbs : ℤ) := Option.some.inj (hwt3d.symm.trans hta_dec)
  -- Build es, tags, nums and assemble PQSB.tagV2PoolRunDepth!
  let P0 := List.finRange 114
  let P1 := P0.eraseIdx idx1
  let e1 := P0[idx1]'hk1
  let e0 := P1[idx0]'hk0
  let e4 := p1[idx4]'hk4
  let e3 := (p1.eraseIdx idx4)[idx3]'hk3
  let e2 := ((p1.eraseIdx idx4).eraseIdx idx3)[idx2]'hk2
  let t0 := (((p1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2)[idxt0]'hkt0
  let e6 := p2[idx6]'hk6
  let e5 := (p2.eraseIdx idx6)[idx5]'hk5
  let e7 := p3[idx7]'hk7
  let t1 := p4[idxt1]'hkt1
  let t2 := p5[idxt2]'hkt2
  let t3 := p6[idxt3]'hkt3
  let es : Fin 8 → Fin 114 := ![e0, e1, e2, e3, e4, e5, e6, e7]
  let tags : Fin 4 → Fin 114 := ![t0, t1, t2, t3]
  let nums : Fin 8 → ℕ := ![w0, w1, w2, w3, w4, w5, w6, w7]
  have hdepth : PQSB.tagV2PoolRunDepth P0 nums = some (es, tags, p7) := by
    unfold PQSB.tagV2PoolRunDepth
    have r1 : PQSB.takeAtIdx P0 (PQSB.tagV2Depth nums 1) = some (e1, P1) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx1, by simp [PQSB.tagV2Depth, PQSB.tagV2Above, nums]; omega,
        List.getElem?_eq_getElem hk1, rfl⟩
    have r0 : PQSB.takeAtIdx P1 (PQSB.tagV2Depth nums 0) = some (e0, p1) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx0, by simp [PQSB.tagV2Depth, PQSB.tagV2Above, nums]; omega,
        List.getElem?_eq_getElem hk0, hp1_eq⟩
    have r4 : PQSB.takeAtIdx p1 (PQSB.tagV2Depth nums 4) = some (e4, p1.eraseIdx idx4) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx4, by simp [PQSB.tagV2Depth, PQSB.tagV2Above, nums]; omega,
        List.getElem?_eq_getElem hk4, rfl⟩
    have r3 : PQSB.takeAtIdx (p1.eraseIdx idx4) (PQSB.tagV2Depth nums 3) =
        some (e3, (p1.eraseIdx idx4).eraseIdx idx3) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx3, by simp [PQSB.tagV2Depth, PQSB.tagV2Above, nums]; omega,
        List.getElem?_eq_getElem hk3, rfl⟩
    have r2 : PQSB.takeAtIdx ((p1.eraseIdx idx4).eraseIdx idx3) (PQSB.tagV2Depth nums 2) =
        some (e2, ((p1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx2, by simp [PQSB.tagV2Depth, PQSB.tagV2Above, nums]; omega,
        List.getElem?_eq_getElem hk2, rfl⟩
    have rt0 : PQSB.takeAtIdx (((p1.eraseIdx idx4).eraseIdx idx3).eraseIdx idx2)
        (PQSB.tagV2Join0 nums) = some (t0, p2) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt0, by simp [PQSB.tagV2Join0, nums]; omega,
        List.getElem?_eq_getElem hkt0, hp2_eq⟩
    have r6 : PQSB.takeAtIdx p2 (PQSB.tagV2Depth nums 6) = some (e6, p2.eraseIdx idx6) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx6, by simp [PQSB.tagV2Depth, PQSB.tagV2Above, nums]; omega,
        List.getElem?_eq_getElem hk6, rfl⟩
    have r5 : PQSB.takeAtIdx (p2.eraseIdx idx6) (PQSB.tagV2Depth nums 5) = some (e5, p3) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx5, by simp [PQSB.tagV2Depth, PQSB.tagV2Above, nums]; omega,
        List.getElem?_eq_getElem hk5, hp3_eq⟩
    have r7 : PQSB.takeAtIdx p3 (PQSB.tagV2Depth nums 7) = some (e7, p4) :=
      takeAtIdx_eq_some_iff.mpr ⟨idx7, by simp [PQSB.tagV2Depth, PQSB.tagV2Above, nums]; omega,
        List.getElem?_eq_getElem hk7, hp4_eq⟩
    have rt1 : PQSB.takeAtIdx p4 (PQSB.tagV2Join1 nums) = some (t1, p5) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt1, by
          unfold PQSB.tagV2Join1; change (((w5 : ℤ) - w6).natAbs : ℤ) - 2 = (idxt1 : ℤ); omega,
        List.getElem?_eq_getElem hkt1, hp5_eq⟩
    have rt2 : PQSB.takeAtIdx p5 (PQSB.tagV2Join2 nums) = some (t2, p6) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt2, by
          unfold PQSB.tagV2Join2; change (((w2 : ℤ) - w3).natAbs : ℤ) - 1 = (idxt2 : ℤ); omega,
        List.getElem?_eq_getElem hkt2, hp6_eq⟩
    have rt3 : PQSB.takeAtIdx p6 (PQSB.tagV2Join3 nums) = some (t3, p7) :=
      takeAtIdx_eq_some_iff.mpr ⟨idxt3, by
          unfold PQSB.tagV2Join3; change (((w0 : ℤ) - w1).natAbs : ℤ) = (idxt3 : ℤ); omega,
        List.getElem?_eq_getElem hkt3, hp7_eq⟩
    rw [r1, Option.bind_some, r0, Option.bind_some, r4, Option.bind_some, r3, Option.bind_some,
      r2, Option.bind_some, rt0, Option.bind_some, r6, Option.bind_some, r5, Option.bind_some,
      r7, Option.bind_some, rt1, Option.bind_some, rt2, Option.bind_some, rt3, Option.map_some]
  have hpoolRun : PQSB.tagV2PoolRun (List.finRange 114) es tags = some (nums, p7) :=
    PQSB.tagV2PoolRun_of_depth (List.nodup_finRange 114) hdepth
  have hD' : Runs ops .witnessV0 sc (tagV2GatesFrom limits 0)
      (mkSt (p7.map coms ++ tagV2WitAfterPick w) 69
        ((starOwnerPrefix pub).size + (tagV2DualBankPool shared bank0 bank1).size +
          tagV2PickPhase.size) 0) st4 := by
    have heq_st :
        mkSt ([] ++ p7.map coms ++ (((witV2T4 w).eraseIdx 4).eraseIdx 4).eraseIdx 4)
          (0 + 1 + 3 + 13 + 22 + 13 + 1 + 4 + 4 + 4 + 4)
          (0 + (starOwnerPrefix pub).size + (tagV2DualBankPool shared bank0 bank1).size +
            tagV2Pair0.size + tagV2Fused21.size + tagV2Pair2.size +
            (encodeSmallInt 109).size + 1 + (tagV2OpenCheck 145).size +
            (tagV2TagCheck 111).size + (tagV2TagCheck 109).size + (tagV2TagCheck 107).size) 0 =
        mkSt (p7.map coms ++ tagV2WitAfterPick w) 69
          ((starOwnerPrefix pub).size + (tagV2DualBankPool shared bank0 bank1).size +
            tagV2PickPhase.size) 0 := by
      have hpc_eq :
          0 + (starOwnerPrefix pub).size + (tagV2DualBankPool shared bank0 bank1).size +
            tagV2Pair0.size + tagV2Fused21.size + tagV2Pair2.size +
            (encodeSmallInt 109).size + 1 + (tagV2OpenCheck 145).size +
            (tagV2TagCheck 111).size + (tagV2TagCheck 109).size + (tagV2TagCheck 107).size =
          (starOwnerPrefix pub).size + (tagV2DualBankPool shared bank0 bank1).size +
            tagV2PickPhase.size := by
        simpa [Nat.add_assoc] using hpcC
      exact mkSt_eq (by rw [List.nil_append]; rfl) (by decide) hpc_eq rfl
    rw [← heq_st]; exact hD
  refine ⟨es, tags, nums, p7, st4, st5, top, hpoolRun, hp7_102, ?_, ?_, ?_, hD', hE, hstk, htop⟩
  · intro i; fin_cases i
    · change decodeNum (tagV2WitIdx w 0) = _; rw [← hx0_eq]; exact hw0d
    · change decodeNum (tagV2WitIdx w 1) = _; rw [← hx1_eq]; exact hw1d
    · change decodeNum (tagV2WitIdx w 2) = _; rw [← hx2_eq]; exact hw2d
    · change decodeNum (tagV2WitIdx w 3) = _; rw [← hx3_eq]; exact hw3d
    · change decodeNum (tagV2WitIdx w 4) = _; rw [← hx4_eq]; exact hw4d
    · change decodeNum (tagV2WitIdx w 5) = _; rw [← hx5_eq]; exact hw5d
    · change decodeNum (tagV2WitIdx w 6) = _; rw [← hx6_eq]; exact hw6d
    · change decodeNum (tagV2WitIdx w 7) = _; rw [← hx7_eq]; exact hw7d
  · intro i; fin_cases i
    · change ops.hash160 (tagV2WitSigma w 0) = _; rw [← hH0_eq]; exact hHash0
    · change ops.hash160 (tagV2WitSigma w 1) = _; rw [← hH1_eq]; exact hHash1
    · change ops.hash160 (tagV2WitSigma w 2) = _; rw [← hH2_eq]; exact hHash2
    · change ops.hash160 (tagV2WitSigma w 3) = _; rw [← hH3_eq]; exact hHash3
    · change ops.hash160 (tagV2WitSigma w 4) = _; rw [← hH4_eq]; exact hHash4
    · change ops.hash160 (tagV2WitSigma w 5) = _; rw [← hH5_eq]; exact hHash5
    · change ops.hash160 (tagV2WitSigma w 6) = _; rw [← hH6_eq]; exact hHash6
    · change ops.hash160 (tagV2WitSigma w 7) = _; rw [← hH7_eq]; exact hHash7
  · intro k; fin_cases k
    · change ops.ripemd160 (tagV2WitTag w 0) = _; rw [← ht0_eq]; exact hR0
    · change ops.ripemd160 (tagV2WitTag w 1) = _; rw [← ht1_eq]; exact hR1_eq
    · change ops.ripemd160 (tagV2WitTag w 2) = _; rw [← ht2_eq]; exact hR2_eq
    · change ops.ripemd160 (tagV2WitTag w 3) = _; rw [← ht3_eq]; exact hR3_eq

/-! ### Section 5: Forward completeness (`tagV2_pick_run : TagV2PickRun`) -/

private theorem getElem?_app3_pool114 {coms : Fin 114 → ByteArray} {U T : List ByteArray}
    {pool : List (Fin 114)} {idx : ℕ} {e : Fin 114} (hget : pool[idx]? = some e) :
    (U ++ pool.map coms ++ T)[U.length + idx]? = some (coms e) := by
  have hk : idx < pool.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [getElem?_app3_mid (by omega) (by simp; omega), Nat.add_sub_cancel_left,
    List.getElem?_map, hget]
  rfl

private theorem eraseIdx_app3_pool114 {coms : Fin 114 → ByteArray} {U T : List ByteArray}
    {pool pool' : List (Fin 114)} {idx : ℕ} {e : Fin 114} (hget : pool[idx]? = some e)
    (hpeq : pool' = pool.eraseIdx idx) :
    (U ++ pool.map coms ++ T).eraseIdx (U.length + idx) = U ++ pool'.map coms ++ T := by
  subst hpeq
  have hk : idx < pool.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [eraseIdx_app3_mid (by omega) (by simp; omega), Nat.add_sub_cancel_left, List.eraseIdx_map]

/-- **Forward execution of `tagV2PickPhase` (`TagV2PickRun`)** for both Branch 0 (`OP_IF`) and
Branch 1 (`OP_ELSE`) 114-commitment pools. -/
theorem tagV2_pick_run : TagV2PickRun := by
  intro ops ver script coms w es ts nums rest n pc pb hwlen hrun hnums hH hT hn
  have hmax : MAX_OPS = 201 := rfl
  have hle : ∀ ℓ : Fin 8, nums ℓ < 128 := PQSB.tagV2_114_numbers_lt hrun
  have hdepth := PQSB.tagV2PoolRunDepth_of_tagV2PoolRun hrun
  unfold PQSB.tagV2PoolRunDepth at hdepth
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hdepth
  obtain ⟨⟨e1, P1⟩, he1, ⟨e0, P2⟩, he0, ⟨e4, P3⟩, he4, ⟨e3, P4⟩, he3, ⟨e2, P5⟩, he2,
    ⟨t0, P6⟩, ht0, ⟨e6, P7⟩, he6, ⟨e5, P8⟩, he5, ⟨e7, P9⟩, he7,
    ⟨t1, P10⟩, ht1, ⟨t2, P11⟩, ht2, ⟨t3, P12⟩, ht3, hesEq, htsEq, rfl⟩ := hdepth
  dsimp only at he1 he0 he4 he3 he2 ht0 he6 he5 he7 ht1 ht2 ht3 hesEq htsEq
  have hes' : ∀ i : Fin 8, ![e0, e1, e2, e3, e4, e5, e6, e7] i = es i := fun i => congrFun hesEq i
  have hts' : ∀ k : Fin 4, ![t0, t1, t2, t3] k = ts k := fun k => congrFun htsEq k
  obtain ⟨ke1, hke1, hget_e1, hP1⟩ := takeAtIdx_eq_some_iff.mp he1
  obtain ⟨ke0, hke0, hget_e0, hP2⟩ := takeAtIdx_eq_some_iff.mp he0
  obtain ⟨ke4, hke4, hget_e4, hP3⟩ := takeAtIdx_eq_some_iff.mp he4
  obtain ⟨ke3, hke3, hget_e3, hP4⟩ := takeAtIdx_eq_some_iff.mp he3
  obtain ⟨ke2, hke2, hget_e2, hP5⟩ := takeAtIdx_eq_some_iff.mp he2
  obtain ⟨kt0, hkt0, hget_t0, hP6⟩ := takeAtIdx_eq_some_iff.mp ht0
  obtain ⟨ke6, hke6, hget_e6, hP7⟩ := takeAtIdx_eq_some_iff.mp he6
  obtain ⟨ke5, hke5, hget_e5, hP8⟩ := takeAtIdx_eq_some_iff.mp he5
  obtain ⟨ke7, hke7, hget_e7, hP9⟩ := takeAtIdx_eq_some_iff.mp he7
  obtain ⟨kt1, hkt1, hget_t1, hP10⟩ := takeAtIdx_eq_some_iff.mp ht1
  obtain ⟨kt2, hkt2, hget_t2, hP11⟩ := takeAtIdx_eq_some_iff.mp ht2
  obtain ⟨kt3, hkt3, hget_t3, hP12⟩ := takeAtIdx_eq_some_iff.mp ht3
  let P0 := List.finRange 114
  have hp0 : P0.length = 114 := List.length_finRange
  have hp1 : P1.length = 113 := by have := length_eraseIdx_of_getElem? hget_e1; rw [List.length_finRange] at this; rw [hP1]; omega
  have hp2 : P2.length = 112 := by have := length_eraseIdx_of_getElem? hget_e0; rw [hP2]; omega
  have hp3 : P3.length = 111 := by have := length_eraseIdx_of_getElem? hget_e4; rw [hP3]; omega
  have hp4 : P4.length = 110 := by have := length_eraseIdx_of_getElem? hget_e3; rw [hP4]; omega
  have hp5 : P5.length = 109 := by have := length_eraseIdx_of_getElem? hget_e2; rw [hP5]; omega
  have hp6 : P6.length = 108 := by have := length_eraseIdx_of_getElem? hget_t0; rw [hP6]; omega
  have hp7 : P7.length = 107 := by have := length_eraseIdx_of_getElem? hget_e6; rw [hP7]; omega
  have hp8 : P8.length = 106 := by have := length_eraseIdx_of_getElem? hget_e5; rw [hP8]; omega
  have hp9 : P9.length = 105 := by have := length_eraseIdx_of_getElem? hget_e7; rw [hP9]; omega
  have hp10 : P10.length = 104 := by have := length_eraseIdx_of_getElem? hget_t1; rw [hP10]; omega
  have hp11 : P11.length = 103 := by have := length_eraseIdx_of_getElem? hget_t2; rw [hP11]; omega
  have hp12 : P12.length = 102 := by have := length_eraseIdx_of_getElem? hget_t3; rw [hP12]; omega
  have hnums' : ∀ i : Fin 8, decodeNum (tagV2WitIdx w i) = some (nums i : ℤ) :=
    fun i => by simpa using hnums i
  let T0 := witV2T0 w; let T1 := witV2T1 w; let T2a := witV2T2a w; let T2 := witV2T2 w
  let T3 := witV2T3 w; let T4 := witV2T4 w; let T5 := witV2T5 w; let T6 := witV2T6 w
  let ta := encodeNum ((((nums 0 : ℤ) - nums 1).natAbs : ℕ) : ℤ)
  let tb := encodeNum ((((nums 2 : ℤ) - nums 3).natAbs : ℕ) : ℤ)
  let tc := encodeNum ((((nums 5 : ℤ) - nums 6).natAbs : ℕ) : ℤ)
  have hta_lt : ((nums 0 : ℤ) - nums 1).natAbs < 2 ^ 31 := by have := hle 0; have := hle 1; omega
  have htb_lt : ((nums 2 : ℤ) - nums 3).natAbs < 2 ^ 31 := by have := hle 2; have := hle 3; omega
  have htc_lt : ((nums 5 : ℤ) - nums 6).natAbs < 2 ^ 31 := by have := hle 5; have := hle 6; omega
  rw [drop2_eq_witV2T0 hwlen]
  apply Runs.of_exists_pc
  -- Pair 0
  have hb0 : ∃ pc1, Runs ops ver script tagV2Pair0 (mkSt (P0.map coms ++ T0) n pc pb)
      (mkSt ([ta] ++ P2.map coms ++ T1) (n + 13) pc1 pb) := by
    have hr1 : (P0.map coms ++ T0)[114]? = some (tagV2WitIdx w 0) := by
      rw [List.getElem?_append_right (by simp [hp0])]; simp [hp0]; rfl
    have he1' : (P0.map coms ++ T0).eraseIdx 114 = P0.map coms ++ T0.eraseIdx 0 := by
      rw [List.eraseIdx_append_of_length_le (by simp [hp0])]; simp [hp0]
    have hr2 : (tagV2WitIdx w 0 :: (P0.map coms ++ T0.eraseIdx 0))[115]? = some (tagV2WitIdx w 1) := by
      simp only [List.getElem?_cons_succ]; rw [List.getElem?_append_right (by simp [hp0])]; simp [hp0]; rfl
    have he2' : (tagV2WitIdx w 0 :: (P0.map coms ++ T0.eraseIdx 0)).eraseIdx 115 =
        tagV2WitIdx w 0 :: (P0.map coms ++ T1) := by
      simp only [List.eraseIdx_cons_succ]; rw [List.eraseIdx_append_of_length_le (by simp [hp0])]; simp [hp0]; rfl
    have hX1 := getElem?_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 0, tagV2WitIdx w 1, tagV2WitIdx w 0]) (T := T1) hget_e1
    have heX1 := eraseIdx_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 0, tagV2WitIdx w 1, tagV2WitIdx w 0]) (T := T1) hget_e1 hP1
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX1 heX1
    have hH1 : (([tagV2WitIdx w 0, tagV2WitIdx w 1, tagV2WitIdx w 0] ++ P0.map coms ++ T1).eraseIdx (3 + ke1))[149]? =
        some (tagV2WitSigma w 1) := by
      rw [heX1, getElem?_app3_right (by simp [hp1])]; simp [hp1]; rfl
    have hX0 := getElem?_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 1, tagV2WitIdx w 0]) (T := T1) hget_e0
    have heX0 := eraseIdx_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 1, tagV2WitIdx w 0]) (T := T1) hget_e0 hP2
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX0 heX0
    have hH0 : (([tagV2WitIdx w 1, tagV2WitIdx w 0] ++ P1.map coms ++ T1).eraseIdx (2 + ke0))[146]? =
        some (tagV2WitSigma w 0) := by
      rw [heX0, getElem?_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have hw1_eq : nums 1 = 3 + ke1 := by simp [PQSB.tagV2Depth, PQSB.tagV2Above] at hke1; omega
    have hw0_eq : nums 0 = 2 + ke0 := by simp [PQSB.tagV2Depth, PQSB.tagV2Above] at hke0; omega
    refine ⟨_, (split_pairBlock (by omega) (by omega) (by omega) (by omega)).mpr
      ⟨_, _, _, _, _,
       fixedRoll_run (by omega) hr1 (by omega) (by simp [hp0, T0, witV2T0, MAX_STACK]),
       by rw [he1']; exact fixedRoll_run (by omega) hr2 (by omega) (by simp [hp0, T0, witV2T0, MAX_STACK]),
       by
         rw [he2', runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))]
         v2_goal []
         exact ⟨by omega, by simp [hp0, T1, witV2T1, witV2T0, MAX_STACK], rfl⟩,
       openCheck_run (by omega) (by omega) (by rw [hnums' 1, hw1_eq]) hX1 hH1
         (by rw [hH 1, ← hes' 1]; rfl) (by omega) (by simp [T1, witV2T1, witV2T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagV2WitIdx w 0, tagV2WitIdx w 1, tagV2WitIdx w 0] ++ P0.map coms ++ T1).eraseIdx (3 + ke1))) _ _ _) _
         rw [heX1]
         exact openCheck_run (by omega) (by omega) (by rw [hnums' 0, hw0_eq]) hX0 hH0
           (by rw [hH 0, ← hes' 0]; rfl) (by omega) (by simp [hp1, T1, witV2T1, witV2T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagV2WitIdx w 1, tagV2WitIdx w 0] ++ P1.map coms ++ T1).eraseIdx (2 + ke0))) _ _ _) _
         rw [heX0]
         exact subAbs_run (hnums' 1) (hnums' 0) hta_lt (by omega)
           (by simp [hp2, T1, witV2T1, witV2T0, MAX_STACK])⟩⟩
  obtain ⟨pc1, hrun0⟩ := hb0
  -- Fused 2+1
  have hb1 : ∃ pc2, Runs ops ver script tagV2Fused21 (mkSt ([ta] ++ P2.map coms ++ T1) (n + 13) pc1 pb)
      (mkSt ([tb, ta] ++ P6.map coms ++ T2) (n + 35) pc2 pb) := by
    have hr2 : ([ta] ++ P2.map coms ++ T1)[113]? = some (tagV2WitIdx w 2) := by
      rw [getElem?_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have he2' : ([ta] ++ P2.map coms ++ T1).eraseIdx 113 = [ta] ++ P2.map coms ++ T1.eraseIdx 0 := by
      rw [eraseIdx_app3_right (by simp [hp2])]; simp [hp2]
    have hr3 : (tagV2WitIdx w 2 :: ([ta] ++ P2.map coms ++ T1.eraseIdx 0))[114]? = some (tagV2WitIdx w 3) := by
      change ([tagV2WitIdx w 2, ta] ++ P2.map coms ++ T1.eraseIdx 0)[114]? = _
      rw [getElem?_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have he3' : (tagV2WitIdx w 2 :: ([ta] ++ P2.map coms ++ T1.eraseIdx 0)).eraseIdx 114 =
        [tagV2WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0 := by
      change ([tagV2WitIdx w 2, ta] ++ P2.map coms ++ T1.eraseIdx 0).eraseIdx 114 = _
      rw [eraseIdx_app3_right (by simp [hp2])]; simp [hp2]
    have hr4 : (tagV2WitIdx w 3 :: ([tagV2WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0))[115]? =
        some (tagV2WitIdx w 4) := by
      change ([tagV2WitIdx w 3, tagV2WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0)[115]? = _
      rw [getElem?_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have he4' : (tagV2WitIdx w 3 :: ([tagV2WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0)).eraseIdx 115 =
        [tagV2WitIdx w 3, tagV2WitIdx w 2, ta] ++ P2.map coms ++ T2a := by
      change ([tagV2WitIdx w 3, tagV2WitIdx w 2, ta] ++ P2.map coms ++ (T1.eraseIdx 0).eraseIdx 0).eraseIdx 115 = _
      rw [eraseIdx_app3_right (by simp [hp2])]; simp [hp2]; rfl
    have hX4 := getElem?_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 3, tagV2WitIdx w 2, tagV2WitIdx w 4, tagV2WitIdx w 3, tagV2WitIdx w 2, ta]) (T := T2a) hget_e4
    have heX4 := eraseIdx_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 3, tagV2WitIdx w 2, tagV2WitIdx w 4, tagV2WitIdx w 3, tagV2WitIdx w 2, ta]) (T := T2a) hget_e4 hP3
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX4 heX4
    have hH4 : (([tagV2WitIdx w 3, tagV2WitIdx w 2, tagV2WitIdx w 4, tagV2WitIdx w 3, tagV2WitIdx w 2, ta] ++ P2.map coms ++ T2a).eraseIdx (6 + ke4))[150]? =
        some (tagV2WitSigma w 4) := by
      rw [heX4, getElem?_app3_right (by simp [hp3])]; simp [hp3]; rfl
    have hX3 := getElem?_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 2, tagV2WitIdx w 4, tagV2WitIdx w 3, tagV2WitIdx w 2, ta]) (T := T2a) hget_e3
    have heX3 := eraseIdx_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 2, tagV2WitIdx w 4, tagV2WitIdx w 3, tagV2WitIdx w 2, ta]) (T := T2a) hget_e3 hP4
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX3 heX3
    have hH3 : (([tagV2WitIdx w 2, tagV2WitIdx w 4, tagV2WitIdx w 3, tagV2WitIdx w 2, ta] ++ P3.map coms ++ T2a).eraseIdx (5 + ke3))[147]? =
        some (tagV2WitSigma w 3) := by
      rw [heX3, getElem?_app3_right (by simp [hp4])]; simp [hp4]; rfl
    have hX2 := getElem?_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 4, tagV2WitIdx w 3, tagV2WitIdx w 2, ta]) (T := T2a) hget_e2
    have heX2 := eraseIdx_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 4, tagV2WitIdx w 3, tagV2WitIdx w 2, ta]) (T := T2a) hget_e2 hP5
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX2 heX2
    have hH2 : (([tagV2WitIdx w 4, tagV2WitIdx w 3, tagV2WitIdx w 2, ta] ++ P4.map coms ++ T2a).eraseIdx (4 + ke2))[144]? =
        some (tagV2WitSigma w 2) := by
      rw [heX2, getElem?_app3_right (by simp [hp5])]; simp [hp5]; rfl
    have hXt0 := getElem?_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 3, tagV2WitIdx w 2, ta]) (T := T2a) hget_t0
    have heXt0 := eraseIdx_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 3, tagV2WitIdx w 2, ta]) (T := T2a) hget_t0 hP6
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hXt0 heXt0
    have htag0 : (([tagV2WitIdx w 3, tagV2WitIdx w 2, ta] ++ P5.map coms ++ T2a).eraseIdx (3 + kt0))[118]? =
        some (tagV2WitTag w 0) := by
      rw [heXt0, getElem?_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have heTag0 : (([tagV2WitIdx w 3, tagV2WitIdx w 2, ta] ++ P5.map coms ++ T2a).eraseIdx (3 + kt0)).eraseIdx 118 =
        [tagV2WitIdx w 3, tagV2WitIdx w 2, ta] ++ P6.map coms ++ T2 := by
      rw [heXt0, eraseIdx_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have hw4_eq : nums 4 = 6 + ke4 := by simp [PQSB.tagV2Depth, PQSB.tagV2Above] at hke4; omega
    have hw3_eq : nums 3 = 5 + ke3 := by simp [PQSB.tagV2Depth, PQSB.tagV2Above] at hke3; omega
    have hw2_eq : nums 2 = 4 + ke2 := by simp [PQSB.tagV2Depth, PQSB.tagV2Above] at hke2; omega
    have hwt0_eq : nums 4 = 3 + kt0 := by simp [PQSB.tagV2Join0] at hkt0; omega
    refine ⟨_, split_fused21.mpr
      ⟨_, _, _, _, _, _, _, _,
       fixedRoll_run (by omega) hr2 (by omega) (by simp [hp2, T1, witV2T1, witV2T0, MAX_STACK]),
       by rw [he2']; exact fixedRoll_run (by omega) hr3 (by omega) (by simp [hp2, T1, witV2T1, witV2T0, MAX_STACK]),
       by rw [he3']; exact fixedRoll_run (by omega) hr4 (by omega) (by simp [hp2, T1, witV2T1, witV2T0, MAX_STACK]),
       by
         rw [he4', runs_iff_of_parse (parse_ops [OP_3DUP] (by decide))]
         v2_goal []
         exact ⟨by omega, by simp [hp2, T2a, witV2T2a, witV2T0, MAX_STACK], rfl⟩,
       openCheck_run (by omega) (by omega) (by rw [hnums' 4, hw4_eq]) hX4 hH4
         (by rw [hH 4, ← hes' 4]; rfl) (by omega) (by simp [hp2, T2a, witV2T2a, witV2T0, MAX_STACK]),
       by
         rw [heX4]
         exact openCheck_run (by omega) (by omega) (by rw [hnums' 3, hw3_eq]) hX3 hH3
           (by rw [hH 3, ← hes' 3]; rfl) (by omega) (by simp [hp3, T2a, witV2T2a, witV2T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagV2WitIdx w 2, tagV2WitIdx w 4, tagV2WitIdx w 3, tagV2WitIdx w 2, ta] ++ P3.map coms ++ T2a).eraseIdx (5 + ke3))) _ _ _) _
         rw [heX3]
         exact openCheck_run (by omega) (by omega) (by rw [hnums' 2, hw2_eq]) hX2 hH2
           (by rw [hH 2, ← hes' 2]; rfl) (by omega) (by simp [hp4, T2a, witV2T2a, witV2T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagV2WitIdx w 4, tagV2WitIdx w 3, tagV2WitIdx w 2, ta] ++ P4.map coms ++ T2a).eraseIdx (4 + ke2))) _ _ _) _
         rw [heX2]
         exact tagCheck_run (by omega) (by omega) (by rw [hnums' 4, hwt0_eq]) hXt0 htag0
           (by rw [hT 0, ← hts' 0]; rfl) (by omega) (by simp [hp5, T2a, witV2T2a, witV2T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagV2WitIdx w 3, tagV2WitIdx w 2, ta] ++ P5.map coms ++ T2a).eraseIdx (3 + kt0)).eraseIdx 118) _ _ _) _
         rw [heTag0]
         exact subAbs_run (hnums' 3) (hnums' 2) htb_lt (by omega)
           (by simp [hp6, T2, witV2T2, witV2T2a, witV2T0, MAX_STACK])⟩⟩
  obtain ⟨pc2, hrun1⟩ := hb1
  -- Pair 2
  have hb2 : ∃ pc3, Runs ops ver script tagV2Pair2 (mkSt ([tb, ta] ++ P6.map coms ++ T2) (n + 35) pc2 pb)
      (mkSt ([tc, tb, ta] ++ P8.map coms ++ T3) (n + 48) pc3 pb) := by
    have hr5 : ([tb, ta] ++ P6.map coms ++ T2)[110]? = some (tagV2WitIdx w 5) := by
      rw [getElem?_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have he5' : ([tb, ta] ++ P6.map coms ++ T2).eraseIdx 110 = [tb, ta] ++ P6.map coms ++ T2.eraseIdx 0 := by
      rw [eraseIdx_app3_right (by simp [hp6])]; simp [hp6]
    have hr6 : (tagV2WitIdx w 5 :: ([tb, ta] ++ P6.map coms ++ T2.eraseIdx 0))[111]? = some (tagV2WitIdx w 6) := by
      change ([tagV2WitIdx w 5, tb, ta] ++ P6.map coms ++ T2.eraseIdx 0)[111]? = _
      rw [getElem?_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have he6' : (tagV2WitIdx w 5 :: ([tb, ta] ++ P6.map coms ++ T2.eraseIdx 0)).eraseIdx 111 =
        [tagV2WitIdx w 5, tb, ta] ++ P6.map coms ++ T3 := by
      change ([tagV2WitIdx w 5, tb, ta] ++ P6.map coms ++ T2.eraseIdx 0).eraseIdx 111 = _
      rw [eraseIdx_app3_right (by simp [hp6])]; simp [hp6]; rfl
    have hX6 := getElem?_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 5, tagV2WitIdx w 6, tagV2WitIdx w 5, tb, ta]) (T := T3) hget_e6
    have heX6 := eraseIdx_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 5, tagV2WitIdx w 6, tagV2WitIdx w 5, tb, ta]) (T := T3) hget_e6 hP7
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX6 heX6
    have hH6 : (([tagV2WitIdx w 5, tagV2WitIdx w 6, tagV2WitIdx w 5, tb, ta] ++ P6.map coms ++ T3).eraseIdx (5 + ke6))[147]? =
        some (tagV2WitSigma w 6) := by
      rw [heX6, getElem?_app3_right (by simp [hp7])]; simp [hp7]; rfl
    have hX5 := getElem?_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 6, tagV2WitIdx w 5, tb, ta]) (T := T3) hget_e5
    have heX5 := eraseIdx_app3_pool114 (coms := coms) (U := [tagV2WitIdx w 6, tagV2WitIdx w 5, tb, ta]) (T := T3) hget_e5 hP8
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX5 heX5
    have hH5 : (([tagV2WitIdx w 6, tagV2WitIdx w 5, tb, ta] ++ P7.map coms ++ T3).eraseIdx (4 + ke5))[143]? =
        some (tagV2WitSigma w 5) := by
      rw [heX5, getElem?_app3_right (by simp [hp8])]; simp [hp8]; rfl
    have hw6_eq : nums 6 = 5 + ke6 := by simp [PQSB.tagV2Depth, PQSB.tagV2Above] at hke6; omega
    have hw5_eq : nums 5 = 4 + ke5 := by simp [PQSB.tagV2Depth, PQSB.tagV2Above] at hke5; omega
    refine ⟨_, (split_pairBlock (by omega) (by omega) (by omega) (by omega)).mpr
      ⟨_, _, _, _, _,
       fixedRoll_run (by omega) hr5 (by omega) (by simp [hp6, T2, witV2T2, witV2T2a, witV2T0, MAX_STACK]),
       by rw [he5']; exact fixedRoll_run (by omega) hr6 (by omega) (by simp [hp6, T2, witV2T2, witV2T2a, witV2T0, MAX_STACK]),
       by
         rw [he6', runs_iff_of_parse (parse_ops [OP_2DUP] (by decide))]
         v2_goal []
         exact ⟨by omega, by simp [hp6, T3, witV2T3, witV2T2, witV2T2a, witV2T0, MAX_STACK], rfl⟩,
       openCheck_run (by omega) (by omega) (by rw [hnums' 6, hw6_eq]) hX6 hH6
         (by rw [hH 6, ← hes' 6]; rfl) (by omega) (by simp [hp6, T3, witV2T3, witV2T2, witV2T2a, witV2T0, MAX_STACK]),
       by
         rw [heX6]
         exact openCheck_run (by omega) (by omega) (by rw [hnums' 5, hw5_eq]) hX5 hH5
           (by rw [hH 5, ← hes' 5]; rfl) (by omega) (by simp [hp7, T3, witV2T3, witV2T2, witV2T2a, witV2T0, MAX_STACK]),
       by
         change Runs _ _ _ _ (mkSt ((([tagV2WitIdx w 6, tagV2WitIdx w 5, tb, ta] ++ P7.map coms ++ T3).eraseIdx (4 + ke5))) _ _ _) _
         rw [heX5]
         exact subAbs_run (hnums' 6) (hnums' 5) htc_lt (by omega)
           (by simp [hp8, T3, witV2T3, witV2T2, witV2T2a, witV2T0, MAX_STACK])⟩⟩
  obtain ⟨pc3, hrun2⟩ := hb2
  -- Free 7
  have hb3 : ∃ pc4, Runs ops ver script tagV2Free7 (mkSt ([tc, tb, ta] ++ P8.map coms ++ T3) (n + 48) pc3 pb)
      (mkSt ([tc, tb, ta] ++ P9.map coms ++ T4) (n + 53) pc4 pb) := by
    have hr7 : ([tc, tb, ta] ++ P8.map coms ++ T3)[109]? = some (tagV2WitIdx w 7) := by
      rw [getElem?_app3_right (by simp [hp8])]; simp [hp8]; rfl
    have he7' : ([tc, tb, ta] ++ P8.map coms ++ T3).eraseIdx 109 = [tc, tb, ta] ++ P8.map coms ++ T4 := by
      rw [eraseIdx_app3_right (by simp [hp8])]; simp [hp8]; rfl
    have hX7 := getElem?_app3_pool114 (coms := coms) (U := [tc, tb, ta]) (T := T4) hget_e7
    have heX7 := eraseIdx_app3_pool114 (coms := coms) (U := [tc, tb, ta]) (T := T4) hget_e7 hP9
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hX7 heX7
    have hH7 : (([tc, tb, ta] ++ P8.map coms ++ T4).eraseIdx (3 + ke7))[144]? =
        some (tagV2WitSigma w 7) := by
      rw [heX7, getElem?_app3_right (by simp [hp9])]; simp [hp9]; rfl
    have hw7_eq : nums 7 = 3 + ke7 := by simp [PQSB.tagV2Depth, PQSB.tagV2Above] at hke7; omega
    refine ⟨_, split_free7.mpr
      ⟨_,
       fixedRoll_run (by omega) hr7 (by omega) (by simp [hp8, T3, witV2T3, witV2T2, witV2T2a, witV2T0, MAX_STACK]),
       by
         rw [he7']
         have hr := openCheck_run (ops := ops) (ver := ver) (script := script)
           (dPick := 145) (n := n + 48 + 1) (pc := pc3 + (encodeSmallInt 109).size + 1)
           (pb := pb) (by omega) (by omega) (by rw [hnums' 7, hw7_eq]) hX7 hH7
           (by rw [hH 7, ← hes' 7]; rfl) (by omega)
           (by simp [hp8, T4, witV2T4, witV2T3, witV2T2, witV2T2a, witV2T0, MAX_STACK])
         rw [heX7] at hr; exact hr⟩⟩
  obtain ⟨pc4, hrun3⟩ := hb3
  -- Deferred tags: tag(111), tag(109), tag(107)
  have hrun4 : Runs ops ver script (tagV2TagCheck 111)
      (mkSt ([tc, tb, ta] ++ P9.map coms ++ T4) (n + 53) pc4 pb)
      (mkSt ([tb, ta] ++ P10.map coms ++ T5) (n + 57) (pc4 + (tagV2TagCheck 111).size) pb) := by
    have hXt1 := getElem?_app3_pool114 (coms := coms) (U := [tb, ta]) (T := T4) hget_t1
    have heXt1 := eraseIdx_app3_pool114 (coms := coms) (U := [tb, ta]) (T := T4) hget_t1 hP10
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hXt1 heXt1
    have htag1 : (([tb, ta] ++ P9.map coms ++ T4).eraseIdx (2 + kt1))[110]? = some (tagV2WitTag w 1) := by
      rw [heXt1, getElem?_app3_right (by simp [hp10])]; simp [hp10]; rfl
    have heTag1 : (([tb, ta] ++ P9.map coms ++ T4).eraseIdx (2 + kt1)).eraseIdx 110 =
        [tb, ta] ++ P10.map coms ++ T5 := by
      rw [heXt1, eraseIdx_app3_right (by simp [hp10])]; simp [hp10]; rfl
    have hdec_tc : decodeNum tc = some ((2 + kt1 : ℕ) : ℤ) := by
      have h1 := decodeNum_encodeNum_nat htc_lt
      unfold PQSB.tagV2Join1 at hkt1
      have : ((nums 5 : ℤ) - nums 6).natAbs = 2 + kt1 := by omega
      simpa [tc, this] using h1
    have hr := tagCheck_run (ops := ops) (ver := ver) (script := script)
      (dTag := 111) (n := n + 53) (pc := pc4) (pb := pb)
      (by omega) (by omega) hdec_tc hXt1 htag1
      (by rw [hT 1, ← hts' 1]; rfl) (by omega)
      (by simp [hp9, T4, witV2T4, witV2T3, witV2T2, witV2T2a, witV2T0, MAX_STACK])
    rw [heTag1] at hr; exact hr
  have hrun5 : Runs ops ver script (tagV2TagCheck 109)
      (mkSt ([tb, ta] ++ P10.map coms ++ T5) (n + 57) (pc4 + (tagV2TagCheck 111).size) pb)
      (mkSt ([ta] ++ P11.map coms ++ T6) (n + 61)
        (pc4 + (tagV2TagCheck 111).size + (tagV2TagCheck 109).size) pb) := by
    have hXt2 := getElem?_app3_pool114 (coms := coms) (U := [ta]) (T := T5) hget_t2
    have heXt2 := eraseIdx_app3_pool114 (coms := coms) (U := [ta]) (T := T5) hget_t2 hP11
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at hXt2 heXt2
    have htag2 : (([ta] ++ P10.map coms ++ T5).eraseIdx (1 + kt2))[108]? = some (tagV2WitTag w 2) := by
      rw [heXt2, getElem?_app3_right (by simp [hp11])]; simp [hp11]; rfl
    have heTag2 : (([ta] ++ P10.map coms ++ T5).eraseIdx (1 + kt2)).eraseIdx 108 =
        [ta] ++ P11.map coms ++ T6 := by
      rw [heXt2, eraseIdx_app3_right (by simp [hp11])]; simp [hp11]; rfl
    have hdec_tb : decodeNum tb = some ((1 + kt2 : ℕ) : ℤ) := by
      have h1 := decodeNum_encodeNum_nat htb_lt
      unfold PQSB.tagV2Join2 at hkt2
      have : ((nums 2 : ℤ) - nums 3).natAbs = 1 + kt2 := by omega
      simpa [tb, this] using h1
    have hr := tagCheck_run (ops := ops) (ver := ver) (script := script)
      (dTag := 109) (n := n + 57) (pc := pc4 + (tagV2TagCheck 111).size) (pb := pb)
      (by omega) (by omega) hdec_tb hXt2 htag2
      (by rw [hT 2, ← hts' 2]; rfl) (by omega)
      (by simp [hp10, T5, witV2T5, witV2T4, witV2T3, witV2T2, witV2T2a, witV2T0, MAX_STACK])
    rw [heTag2] at hr; exact hr
  have hrun6 : Runs ops ver script (tagV2TagCheck 107)
      (mkSt ([ta] ++ P11.map coms ++ T6) (n + 61)
        (pc4 + (tagV2TagCheck 111).size + (tagV2TagCheck 109).size) pb)
      (mkSt (P12.map coms ++ tagV2WitAfterPick w) (n + 65)
        (pc4 + (tagV2TagCheck 111).size + (tagV2TagCheck 109).size + (tagV2TagCheck 107).size) pb) := by
    have hXt3 := getElem?_app3_pool114 (coms := coms) (U := []) (T := T6) hget_t3
    have heXt3 := eraseIdx_app3_pool114 (coms := coms) (U := []) (T := T6) hget_t3 hP12
    simp only [List.length_nil, Nat.zero_add, List.nil_append] at hXt3 heXt3
    have htag3 : ((P11.map coms ++ T6).eraseIdx kt3)[106]? = some (tagV2WitTag w 3) := by
      rw [heXt3, List.getElem?_append_right (by simp [hp12])]; simp [hp12]; rfl
    have heTag3 : ((P11.map coms ++ T6).eraseIdx kt3).eraseIdx 106 =
        P12.map coms ++ tagV2WitAfterPick w := by
      rw [heXt3, List.eraseIdx_append_of_length_le (by simp [hp12])]; simp [hp12]; rfl
    have hdec_ta : decodeNum ta = some ((kt3 : ℕ) : ℤ) := by
      have h1 := decodeNum_encodeNum_nat hta_lt
      unfold PQSB.tagV2Join3 at hkt3
      have : ((nums 0 : ℤ) - nums 1).natAbs = kt3 := by omega
      simpa [ta, this] using h1
    have hr := tagCheck_run (ops := ops) (ver := ver) (script := script)
      (dTag := 107) (n := n + 61)
      (pc := pc4 + (tagV2TagCheck 111).size + (tagV2TagCheck 109).size) (pb := pb)
      (by omega) (by omega) hdec_ta hXt3 htag3
      (by rw [hT 3, ← hts' 3]; rfl) (by omega)
      (by simp [hp11, T6, witV2T6, witV2T5, witV2T4, witV2T3, witV2T2, witV2T2a, witV2T0, MAX_STACK])
    rw [heTag3] at hr; exact hr
  exact ⟨_, split_pickPhase.mpr ⟨_, _, _, _, _, _, hrun0, hrun1, hrun2, hrun3, hrun4, hrun5, hrun6⟩⟩

end PQSB.Script
