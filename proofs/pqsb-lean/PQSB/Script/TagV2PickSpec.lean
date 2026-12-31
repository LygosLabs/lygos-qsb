/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Interface specification for the 113-byte `Opt2212f` pick phase of Standard Lock v2
(`tags-80-v2` and `tags-88-v2`, `PQSB.Script.tagV2Script`), mirroring `Tag113PickSpec.lean`:
* Dual-bank active 114-commitment pool selector (`tagV2BankComs`, matching `PQSB.bankEmbed`);
* Post-pick 34-item stack (`tagV2WitAfterPick`) and window-profile validity (`TagV2LimitsValid`);
* Five-phase execution decomposition (`tagV2_run_phases`);
* Prop-valued pick-phase interfaces (`TagV2PickLen`, `TagV2PickSound`, `TagV2PickRun`) proved
  in `PQSB.Script.TagV2Pick` and consumed by `PQSB.Script.TagV2Soundness`.
-/
module

public import PQSB.DualBank114
public import PQSB.Script.TagV2Certificates

@[expose] public section

namespace PQSB.Script

/-! ### Dual-bank active pool (`N = 114`) and post-pick 34-item stack -/

/-- Active 114-commitment pool selected by branch `branchIf` (`true` = `OP_IF` / Bank 0,
`false` = `OP_ELSE` / Bank 1): indices `0..72` are `shared`, indices `73..113` are `bank0` or
`bank1`. Matches `PQSB.bankEmbed branchIf`. -/
def tagV2BankComs (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (branchIf : Bool) (j : Fin 114) : ByteArray :=
  if h : j.val < 73 then shared ⟨j.val, h⟩
  else if branchIf then bank0 ⟨j.val - 73, by omega⟩
  else bank1 ⟨j.val - 73, by omega⟩

theorem tagV2BankComs_size {shared : Fin 73 → ByteArray} {bank0 bank1 : Fin 41 → ByteArray}
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (branchIf : Bool) (j : Fin 114) :
    (tagV2BankComs shared bank0 bank1 branchIf j).size = 20 := by
  unfold tagV2BankComs
  split_ifs
  · exact hs _
  · exact hb0 _
  · exact hb1 _

theorem tagV2BankComs_map_finRange (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (branchIf : Bool) :
    (List.finRange 114).map (tagV2BankComs shared bank0 bank1 branchIf) =
      (List.finRange 73).map shared ++
      (List.finRange 41).map (if branchIf then bank0 else bank1) := by
  apply List.ext_getElem?
  intro i
  by_cases h114 : i < 114
  · rw [List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)]
    have hfi : (List.finRange 114)[i]'(by simp; omega) = ⟨i, h114⟩ := getElem_finRange' h114 _
    rw [hfi]
    by_cases h73 : i < 73
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
        List.getElem?_eq_getElem (by simp; omega)]
      have hfi73 : (List.finRange 73)[i]'(by simp; omega) = ⟨i, h73⟩ := getElem_finRange' h73 _
      rw [hfi73]
      simp [tagV2BankComs, h73]
    · rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_finRange,
        List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)]
      have hfi41 : (List.finRange 41)[i - 73]'(by simp; omega) = ⟨i - 73, by omega⟩ :=
        getElem_finRange' (by omega) _
      rw [hfi41]
      cases branchIf <;> simp [tagV2BankComs, h73]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- The 34-item top-first stack beneath the remaining commitment pool after `tagV2PickPhase`
consumes `Idx(0..7)` and `Tag(0..3)` (exact reverse of `tagV2BelowAfterPick`). -/
def tagV2WitAfterPick (w : List ByteArray) : List ByteArray :=
  [ tagV2WitA w 7, tagV2WitT w 7,
    tagV2WitA w 6, tagV2WitA w 5, tagV2WitA w 4, tagV2WitA w 3, tagV2WitA w 2,
    tagV2WitA w 1, tagV2WitA w 0,
    tagV2WitB w 0, tagV2WitB w 1, tagV2WitB w 2, tagV2WitB w 3, tagV2WitB w 4,
    tagV2WitM12 w,
    tagV2WitT w 6, tagV2WitT w 5, tagV2WitT w 4, tagV2WitT w 3, tagV2WitT w 2,
    tagV2WitT w 1, tagV2WitT w 0,
    tagV2WitSigma w 0, tagV2WitSigma w 1, tagV2WitSigma w 2, tagV2WitSigma w 3,
    tagV2WitSigma w 4,
    tagV2WitDummy w,
    tagV2WitB w 5, tagV2WitSigma w 5,
    tagV2WitB w 6, tagV2WitSigma w 6,
    tagV2WitB w 7, tagV2WitSigma w 7 ]

theorem tagV2WitAfterPick_length (w : List ByteArray) : (tagV2WitAfterPick w).length = 34 := rfl

/-! ### Window-profile validity and five-phase decomposition of `tagV2Script` -/

/-- Well-formedness of a window profile `limits : Fin 8 → ℕ` for `tagV2GatesFrom limits 0`:
each gate's pool target is even, monotonically reachable from `102` via `OP_2DROP`s,
has `34 ≤ limits i + tagV2PosB i`, and all gate `OP_PICK` depths fit in signed 32-bit `CScriptNum`. -/
def TagV2LimitsValid (limits : Fin 8 → ℕ) : Prop :=
  (∀ i : Fin 8,
    tagV2GatePool limits i ≤ tagV2GatePrevPool limits i ∧
    tagV2GatePool limits i % 2 = 0 ∧
    34 ≤ limits i + tagV2PosB i ∧
    tagV2GateDepthSigma limits i < 2 ^ 31 ∧
    tagV2GateDepthT limits i < 2 ^ 31 ∧
    tagV2GateDepthA limits i < 2 ^ 31) ∧
  tagV2GatePool limits 7 % 2 = 0

theorem tagV2D80_limitsValid : TagV2LimitsValid tagV2D80 := by
  refine ⟨fun i => ?_, by decide⟩
  fin_cases i <;> decide

theorem tagV2D88_limitsValid : TagV2LimitsValid tagV2D88 := by
  refine ⟨fun i => ?_, by decide⟩
  fin_cases i <;> decide

theorem tagV2DTest_limitsValid : TagV2LimitsValid tagV2DTest := by
  refine ⟨fun i => ?_, by decide⟩
  fin_cases i <;> decide

section Parsing

theorem parses_tagV2DualBankPool {shared : Fin 73 → ByteArray} {bank0 bank1 : Fin 41 → ByteArray}
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) :
    Parses (tagV2DualBankPool shared bank0 bank1) := by
  unfold tagV2DualBankPool
  refine (parses_dualBankIfElse ?_ ?_).append (parses_pushComs hs)
  · intro b hb; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb; rw [hb0]; decide
  · intro b hb; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb; rw [hb1]; decide

theorem parses_tagV2OpenCheck {d : ℕ} (hd : d < 2 ^ 31) : Parses (tagV2OpenCheck d) := by
  unfold tagV2OpenCheck
  exact ((parses_ops [OP_ROLL] (by decide)).append (parses_num hd)).append
    (parses_ops [OP_PICK, OP_HASH160, OP_EQUALVERIFY] (by decide))

theorem parses_tagV2TagCheck {d : ℕ} (hd : d < 2 ^ 31) : Parses (tagV2TagCheck d) := by
  unfold tagV2TagCheck
  exact ((parses_ops [OP_ROLL] (by decide)).append (parses_num hd)).append
    (parses_ops [OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY] (by decide))

theorem parses_tagV2Pair0 : Parses tagV2Pair0 := by
  unfold tagV2Pair0
  exact ((((((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL, OP_2DUP] (by decide))).append
    (parses_tagV2OpenCheck (by omega))).append (parses_tagV2OpenCheck (by omega))).append
    (parses_ops [OP_SUB, OP_ABS] (by decide))

theorem parses_tagV2Fused21 : Parses tagV2Fused21 := by
  unfold tagV2Fused21
  exact ((((((((((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL, OP_3DUP] (by decide))).append
    (parses_tagV2OpenCheck (by omega))).append (parses_tagV2OpenCheck (by omega))).append
    (parses_tagV2OpenCheck (by omega))).append (parses_tagV2TagCheck (by omega))).append
    (parses_ops [OP_SUB, OP_ABS] (by decide))

theorem parses_tagV2Pair2 : Parses tagV2Pair2 := by
  unfold tagV2Pair2
  exact ((((((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL, OP_2DUP] (by decide))).append
    (parses_tagV2OpenCheck (by omega))).append (parses_tagV2OpenCheck (by omega))).append
    (parses_ops [OP_SUB, OP_ABS] (by decide))

theorem parses_tagV2Free7 : Parses tagV2Free7 := by
  unfold tagV2Free7
  exact ((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_tagV2OpenCheck (by omega))

theorem parses_tagV2DeferredTags : Parses tagV2DeferredTags := by
  unfold tagV2DeferredTags
  exact ((parses_tagV2TagCheck (by omega)).append (parses_tagV2TagCheck (by omega))).append
    (parses_tagV2TagCheck (by omega))

theorem parses_tagV2PickPhase : Parses tagV2PickPhase := by
  unfold tagV2PickPhase
  apply parses_concatBytes
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact parses_tagV2Pair0
  · exact parses_tagV2Fused21
  · exact parses_tagV2Pair2
  · exact parses_tagV2Free7
  · exact parses_tagV2DeferredTags

theorem parses_tagV2GateSegment {limits : Fin 8 → ℕ} (hlim : TagV2LimitsValid limits)
    (i : Fin 8) : Parses (tagV2GateSegment limits i) := by
  have hi := hlim.1 i
  unfold tagV2GateSegment
  have hcore : Parses (segwitDropPool (2 * tagV2GateDrops limits i) ++
      starGate (tagV2GateSigmaFirst limits i)
        (tagV2GateDepthSigma limits i)
        (tagV2GateDepthT limits i)
        (tagV2GateDepthA limits i)) :=
    Parses.append ⟨_, parse_dropPool _⟩ (parses_starGate hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2)
  split_ifs
  · exact hcore.append (parses_ops [OP_CODESEPARATOR] (by decide))
  · exact (hcore.append ⟨_, parse_dropPool _⟩).append (parses_ops [OP_CODESEPARATOR] (by decide))

theorem parses_tagV2GatesRange {limits : Fin 8 → ℕ} (hlim : TagV2LimitsValid limits)
    (start stop : ℕ) : Parses (tagV2GatesRange limits start stop) := by
  unfold tagV2GatesRange
  apply parses_concatBytes
  intro s hs
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
  exact parses_tagV2GateSegment hlim i

theorem parses_tagV2GatesFrom {limits : Fin 8 → ℕ} (hlim : TagV2LimitsValid limits)
    (start : ℕ) : Parses (tagV2GatesFrom limits start) :=
  parses_tagV2GatesRange hlim start 8

variable {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}

private theorem runs_pushes_stack_le {bs : List ByteArray} (hbs : ∀ b ∈ bs, b.size ≤ MAX_PUSH)
    (hne : bs ≠ []) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (concatBytes (bs.map encodePush)) (mkSt S n pc pb) st') :
    S.length + bs.length ≤ MAX_STACK := by
  induction bs generalizing S pc with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    have hb := hbs b (by simp)
    have hpar : Parses (concatBytes (bs.map encodePush)) := by
      apply parses_concatBytes
      intro s hs; obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hs
      exact parses_push (hbs b' (by simp [hb']))
    rw [List.map_cons, concatBytes_cons, Runs.append_iff (parses_push hb) hpar] at hrun
    obtain ⟨st1, h1, h2⟩ := hrun
    obtain ⟨-, hlen1, rfl⟩ := (runs_push_iff hb).mp h1
    cases bs with
    | nil => simpa using hlen1
    | cons b2 bs2 =>
      have hrec := ih (fun b' hb' => hbs b' (by simp [hb'])) (by simp) h2
      simp only [List.length_cons] at hrec ⊢; omega

/-- Exact execution of `tagV2DualBankPool shared bank0 bank1`: pops branch selector `sel`,
pushes the active 114-commitment pool `(List.finRange 114).map (tagV2BankComs ... (castToBool sel))`,
and consumes 3 ops. -/
theorem runs_tagV2DualBankPool_iff {shared : Fin 73 → ByteArray} {bank0 bank1 : Fin 41 → ByteArray}
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    Runs ops ver script (tagV2DualBankPool shared bank0 bank1) (mkSt S n pc pb) st' ↔
      ∃ sel R, S = sel :: R ∧ n + 3 ≤ MAX_OPS ∧ R.length + 114 ≤ MAX_STACK ∧
        st' = mkSt ((List.finRange 114).map
            (tagV2BankComs shared bank0 bank1 (castToBool sel)) ++ R)
          (n + 3) (pc + (tagV2DualBankPool shared bank0 bank1).size) pb := by
  have hb0' : ∀ b ∈ (List.finRange 41).reverse.map bank0, b.size ≤ MAX_PUSH := by
    intro b hb; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb; rw [hb0]; decide
  have hb1' : ∀ b ∈ (List.finRange 41).reverse.map bank1, b.size ≤ MAX_PUSH := by
    intro b hb; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb; rw [hb1]; decide
  have hs' : ∀ b ∈ (List.finRange 73).reverse.map shared, b.size ≤ MAX_PUSH := by
    intro b hb; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb; rw [hs]; decide
  have hrev : ∀ (N : ℕ) (f : Fin N → ByteArray),
      ((List.finRange N).reverse.map f).reverse = (List.finRange N).map f := by
    intro N f; rw [← List.map_reverse, List.reverse_reverse]
  have hsz : (tagV2DualBankPool shared bank0 bank1).size =
      (dualBankIfElse ((List.finRange 41).reverse.map bank0)
        ((List.finRange 41).reverse.map bank1)).size + (segwitPushComs shared).size := by
    unfold tagV2DualBankPool; rw [ByteArray.size_append]
  rw [hsz]
  conv_lhs => unfold tagV2DualBankPool
  rw [Runs.append_iff (parses_dualBankIfElse hb0' hb1') (parses_pushComs hs)]
  constructor
  · rintro ⟨st1, h1, h2⟩
    rw [runs_dualBankIfElse_iff hb0' hb1'] at h1
    obtain ⟨sel, R, rfl, hn3, hlen1, rfl⟩ := h1
    rw [segwitPushComs_eq] at h2
    have hne73 : (List.finRange 73).reverse.map shared ≠ [] := by
      intro h0; have := congrArg List.length h0; simp at this
    have hlen2 := runs_pushes_stack_le hs' hne73 h2
    have h2' := runs_pushes_inv hs' h2
    rw [hrev 73 shared, hrev 41 bank0, hrev 41 bank1] at h2'
    have hlenR : R.length + 114 ≤ MAX_STACK := by
      cases hsel : castToBool sel <;> simp only [hsel, Bool.false_eq_true, ↓reduceIte,
        List.length_append, List.length_reverse, List.length_map, List.length_finRange] at hlen2 <;>
        omega
    refine ⟨sel, R, rfl, hn3, hlenR, ?_⟩
    rw [h2', tagV2BankComs_map_finRange, ← segwitPushComs_eq]
    cases hsel : castToBool sel <;> simp [List.append_assoc, Nat.add_assoc]
  · rintro ⟨sel, R, rfl, hn3, hlenR, rfl⟩
    have hlen1 : R.length + (if castToBool sel then ((List.finRange 41).reverse.map bank0).length
        else ((List.finRange 41).reverse.map bank1).length) ≤ MAX_STACK := by
      cases hsel : castToBool sel <;> simp <;> omega
    refine ⟨mkSt ((if castToBool sel then ((List.finRange 41).reverse.map bank0).reverse
        else ((List.finRange 41).reverse.map bank1).reverse) ++ R)
      (n + 3) (pc + (dualBankIfElse ((List.finRange 41).reverse.map bank0)
        ((List.finRange 41).reverse.map bank1)).size) pb, ?_, ?_⟩
    · exact (runs_dualBankIfElse_iff hb0' hb1').mpr ⟨sel, R, rfl, hn3, hlen1, rfl⟩
    · rw [segwitPushComs_eq]
      have hrun2 := runs_pushes (ops := ops) (ver := ver) (script := script) hs'
        (S := (if castToBool sel then ((List.finRange 41).reverse.map bank0).reverse
          else ((List.finRange 41).reverse.map bank1).reverse) ++ R)
        (n := n + 3)
        (pc := pc + (dualBankIfElse ((List.finRange 41).reverse.map bank0)
          ((List.finRange 41).reverse.map bank1)).size)
        (pb := pb) hn3 (by
          cases hsel : castToBool sel <;> simp <;> omega)
      have heq : ((List.finRange 73).reverse.map shared).reverse ++
          ((if castToBool sel then ((List.finRange 41).reverse.map bank0).reverse
            else ((List.finRange 41).reverse.map bank1).reverse) ++ R) =
          (List.finRange 114).map (tagV2BankComs shared bank0 bank1 (castToBool sel)) ++ R := by
        rw [hrev 73 shared, hrev 41 bank0, hrev 41 bank1, tagV2BankComs_map_finRange]
        cases hsel : castToBool sel <;> simp [List.append_assoc]
      rw [heq, Nat.add_assoc] at hrun2
      exact hrun2

/-- Five-phase execution decomposition of `tagV2Script`:
1. `starOwnerPrefix pub` (`<pub> OP_CHECKSIGVERIFY`),
2. `tagV2DualBankPool shared bank0 bank1` (`OP_IF <41> OP_ELSE <41> OP_ENDIF <73>`),
3. `tagV2PickPhase` (113-byte `Opt2212f`),
4. `tagV2GatesFrom limits 0` (8 star-topology gates + interleaved `OP_2DROP`s + 8 separators),
5. `starHub 1 12 3 pad` (`CSV OP_12 CMSV 3×CSV <pad>`). -/
theorem tagV2_run_phases {shared : Fin 73 → ByteArray} {bank0 bank1 : Fin 41 → ByteArray}
    {pub pad : ByteArray} {limits : Fin 8 → ℕ}
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagV2LimitsValid limits)
    {st0 st : ExecState} :
    Runs ops ver script (tagV2Script shared bank0 bank1 pub pad limits) st0 st ↔
      ∃ st1 st2 st3 st4,
        Runs ops ver script (starOwnerPrefix pub) st0 st1 ∧
        Runs ops ver script (tagV2DualBankPool shared bank0 bank1) st1 st2 ∧
        Runs ops ver script tagV2PickPhase st2 st3 ∧
        Runs ops ver script (tagV2GatesFrom limits 0) st3 st4 ∧
        Runs ops ver script (starHub 1 12 3 pad) st4 st := by
  have h1 := parses_starOwnerPrefix hpub
  have h2 := parses_tagV2DualBankPool hs hb0 hb1
  have h3 := parses_tagV2PickPhase
  have h4 := parses_tagV2GatesFrom hlim 0
  have h5 := parses_starHub (kPre := 1) (nk := 12) (kPost := 3) (by decide) hpad
  have hsc : tagV2Script shared bank0 bank1 pub pad limits =
      (((starOwnerPrefix pub ++ tagV2DualBankPool shared bank0 bank1) ++ tagV2PickPhase) ++
        tagV2GatesFrom limits 0) ++ starHub 1 12 3 pad := by
    unfold tagV2Script tagV2Body
    rw [← tagV2HubBody_append_pad pad]
    apply byteArray_eq_of_data_eq
    simp [ByteArray.data_append, Array.toList_append]
  rw [hsc, Runs.append_iff (((h1.append h2).append h3).append h4) h5]
  constructor
  · rintro ⟨st4, h, hE⟩
    rw [Runs.append_iff ((h1.append h2).append h3) h4] at h
    obtain ⟨st3, h, hD⟩ := h
    rw [Runs.append_iff (h1.append h2) h3] at h
    obtain ⟨st2, h, hC⟩ := h
    rw [Runs.append_iff h1 h2] at h
    obtain ⟨st1, hA, hB⟩ := h
    exact ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩
  · rintro ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩
    refine ⟨st4, ?_, hE⟩
    rw [Runs.append_iff ((h1.append h2).append h3) h4]
    refine ⟨st3, ?_, hD⟩
    rw [Runs.append_iff (h1.append h2) h3]
    refine ⟨st2, ?_, hC⟩
    rw [Runs.append_iff h1 h2]
    exact ⟨st1, hA, hB⟩

end Parsing

/-! ### Pick-phase specification predicates (`TagV2PickLen`, `TagV2PickSound`, `TagV2PickRun`) -/

/-- Every successful execution of `tagV2PickPhase` consumes 24 net stack items, requires
`S.length ≥ 160` (from `Free7`'s `145 OP_PICK`), counts 65 operations, advances `pc` by
`tagV2PickPhase.size` (113), and preserves `pbegincodehash`. -/
def TagV2PickLen : Prop :=
  ∀ (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (S : Stack) (n pc pb : ℕ) (st' : ExecState),
    Runs ops ver script tagV2PickPhase (mkSt S n pc pb) st' →
    160 ≤ S.length ∧
    ∃ S', st' = mkSt S' (n + 65) (pc + tagV2PickPhase.size) pb ∧
      S'.length + 24 = S.length

/-- **Pick-phase soundness for Standard Lock v2 (`tags-80-v2` / `tags-88-v2`).**
From any accepting SegWit v0 execution of `tagV2Script shared bank0 bank1 pub pad limits` on
witness `w` (requiring only 20-byte commitments and 20-byte RIPEMD-160 outputs, with no
collision or preimage assumptions):
* `w.length = 48` (forced by `Free7`'s `145 OP_PICK` lower bound and `starHub` `CLEANSTACK`
  upper bound);
* the leading owner signature `tagV2WitOwnerSig w` passes `checkSig` against `pub` at `pb = 0`;
* letting `branchIf := castToBool (tagV2WitBranch w)` and
  `coms := tagV2BankComs shared bank0 bank1 branchIf`, there exist 8 opening indices `es`,
  4 tag indices `tags`, 8 witness depths `nums`, and a surviving 102-item pool `rest` accepted
  by `PQSB.tagV2PoolRun (List.finRange 114) es tags = some (nums, rest)`;
* each witness number decodes to `nums i` (allowing nonminimal `CScriptNum` encodings);
* each opening `tagV2WitSigma w i` hashes via `HASH160` to `coms (es i)` and each tag
  `tagV2WitTag w k` hashes via `RIPEMD160` to `coms (tags k)`;
* entering `tagV2GatesFrom limits 0`, the stack is `rest.map coms ++ tagV2WitAfterPick w`
  at `nOpCount = 69`, `pc = (starOwnerPrefix pub).size + (tagV2DualBankPool ...).size +
  tagV2PickPhase.size`, `pbegincodehash = 0`, and runs through the gates and `starHub 1 12 3 pad`
  to a single truthy stack item. -/
def TagV2PickSound : Prop :=
  ∀ (ops : CryptoOps) (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ) (w : List ByteArray),
    (∀ b, (ops.ripemd160 b).size = 20) →
    (∀ j, (shared j).size = 20) →
    (∀ j, (bank0 j).size = 20) →
    (∀ j, (bank1 j).size = 20) →
    pub.size ≤ MAX_PUSH →
    pad.size ≤ MAX_PUSH →
    TagV2LimitsValid limits →
    evalSegwitV0 ops (tagV2Script shared bank0 bank1 pub pad limits) w = true →
    let sc := tagV2Script shared bank0 bank1 pub pad limits
    let branchIf := castToBool (tagV2WitBranch w)
    let coms := tagV2BankComs shared bank0 bank1 branchIf
    w.length = 48 ∧
    checkSig ops .witnessV0 (singleSigScriptCode .witnessV0 sc 0 (tagV2WitOwnerSig w))
      (tagV2WitOwnerSig w) pub = some true ∧
    ∃ (es : Fin 8 → Fin 114) (tags : Fin 4 → Fin 114) (nums : Fin 8 → ℕ)
      (rest : List (Fin 114)) (st4 st5 : ExecState) (top : ByteArray),
      PQSB.tagV2PoolRun (List.finRange 114) es tags = some (nums, rest) ∧
      rest.length = 102 ∧
      (∀ i : Fin 8, decodeNum (tagV2WitIdx w i) = some (Int.ofNat (nums i))) ∧
      (∀ i : Fin 8, ops.hash160 (tagV2WitSigma w i) = coms (es i)) ∧
      (∀ k : Fin 4, ops.ripemd160 (tagV2WitTag w k) = coms (tags k)) ∧
      Runs ops .witnessV0 sc (tagV2GatesFrom limits 0)
        (mkSt (rest.map coms ++ tagV2WitAfterPick w) 69
          ((starOwnerPrefix pub).size + (tagV2DualBankPool shared bank0 bank1).size +
            tagV2PickPhase.size) 0) st4 ∧
      Runs ops .witnessV0 sc (starHub 1 12 3 pad) st4 st5 ∧
      st5.stack = [top] ∧ castToBool top = true

/-- **Forward pick-phase execution for Standard Lock v2 completeness** (applies identically to
both Branch 0 / `OP_IF` and Branch 1 / `OP_ELSE` 114-commitment pools `coms`). -/
def TagV2PickRun : Prop :=
  ∀ (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (coms : Fin 114 → ByteArray) (w : List ByteArray)
    (es : Fin 8 → Fin 114) (ts : Fin 4 → Fin 114)
    (nums : Fin 8 → ℕ) (rest : List (Fin 114))
    (n pc pb : ℕ),
    w.length = 48 →
    PQSB.tagV2PoolRun (List.finRange 114) es ts = some (nums, rest) →
    (∀ i : Fin 8, decodeNum (tagV2WitIdx w i) = some (Int.ofNat (nums i))) →
    (∀ i : Fin 8, ops.hash160 (tagV2WitSigma w i) = coms (es i)) →
    (∀ k : Fin 4, ops.ripemd160 (tagV2WitTag w k) = coms (ts k)) →
    n + 65 ≤ MAX_OPS →
    Runs ops ver script tagV2PickPhase
      (mkSt ((List.finRange 114).map coms ++ w.drop 2) n pc pb)
      (mkSt (rest.map coms ++ tagV2WitAfterPick w)
        (n + 65) (pc + tagV2PickPhase.size) pb)

end PQSB.Script
