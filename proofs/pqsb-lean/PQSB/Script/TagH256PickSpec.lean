/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Interface specification for the 120-byte `OP_HASH256` + `OP_SHA256`
`[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]` pick phase shared by `tags-79-h256-turbo` and
`tags-87-h256` (`PQSB.Script.tagH256Script`):
* `OP_SHA256` and `OP_HASH256` single-step operational inversions (`step_sha256_h256_iff`,
  `step_hash256_h256_iff`);
* Window-profile validity for `tag79TurboD` and `tag87H256D` (`tag79TurboD_limitsValid`,
  `tag87H256D_limitsValid`);
* Single-bank 84-commitment `PUSH(32)` characterization (`runs_tagH256PushComs_iff`);
* Five-phase execution decomposition (`tagH256_run_phases`);
* Prop-valued pick-phase interfaces (`TagH256PickLen`, `TagH256PickSound`, `TagH256PickRun`)
  proved in `PQSB.Script.TagH256Pick` and consumed by `PQSB.Script.TagH256Soundness`.
-/
module

public import PQSB.Script.Tag87PickSpec
public import PQSB.Script.TagH256Bytecode

@[expose] public section

namespace PQSB.Script

/-! ### Self-contained `OP_SHA256` and `OP_HASH256` step inversions -/

section Hash256Steps

variable {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}

theorem step_sha256_h256_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_SHA256) = some st' ↔
      ∃ x R, S = x :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (ops.sha256 x :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_SHA256 =
      match S with
      | x :: rest => some (mkSt (ops.sha256 x :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x, R⟩ <;> simp at hev
    subst hev
    exact ⟨x, R, rfl, hn, by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (ops.sha256 x :: R) (n + 1) (pc + 1) pb, rfl,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

theorem step_hash256_h256_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_HASH256) = some st' ↔
      ∃ x R, S = x :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (ops.hash256 x :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_HASH256 =
      match S with
      | x :: rest => some (mkSt (ops.hash256 x :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x, R⟩ <;> simp at hev
    subst hev
    exact ⟨x, R, rfl, hn, by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (ops.hash256 x :: R) (n + 1) (pc + 1) pb, rfl,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

end Hash256Steps

/-! ### Window-profile validity for `tags-79-h256-turbo` and `tags-87-h256` -/

theorem tag79TurboD_limitsValid : Tag87LimitsValid tag79TurboD := by
  refine ⟨fun i => ?_, by decide⟩
  fin_cases i <;> decide

theorem tag87H256D_limitsValid : Tag87LimitsValid tag87H256D := by
  refine ⟨fun i => ?_, by decide⟩
  fin_cases i <;> decide

/-! ### Parsing and five-phase execution decomposition of `tagH256Script` -/

section Parsing

theorem parses_tagH256OpenCheck {d : ℕ} (hd : d < 2 ^ 31) : Parses (tagH256OpenCheck d) := by
  unfold tagH256OpenCheck
  exact ((parses_ops [OP_ROLL] (by decide)).append (parses_num hd)).append
    (parses_ops [OP_PICK, OP_HASH256, OP_EQUALVERIFY] (by decide))

theorem parses_tagH256TagCheck {d : ℕ} (hd : d < 2 ^ 31) : Parses (tagH256TagCheck d) := by
  unfold tagH256TagCheck
  exact ((parses_ops [OP_ROLL] (by decide)).append (parses_num hd)).append
    (parses_ops [OP_ROLL, OP_SHA256, OP_EQUALVERIFY] (by decide))

theorem parses_tagH256Group1 : Parses tagH256Group1 := by
  unfold tagH256Group1
  exact ((((((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL, OP_2DUP] (by decide))).append
    (parses_tagH256OpenCheck (by omega))).append (parses_tagH256OpenCheck (by omega))).append
    (parses_ops [OP_SUB, OP_ABS] (by decide))

theorem parses_tagH256Group2 : Parses tagH256Group2 := by
  unfold tagH256Group2
  exact ((((((((((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL, OP_3DUP] (by decide))).append
    (parses_tagH256OpenCheck (by omega))).append (parses_tagH256OpenCheck (by omega))).append
    (parses_tagH256OpenCheck (by omega))).append (parses_ops [OP_SUB, OP_ABS] (by decide))).append
    (parses_tagH256TagCheck (by omega))

theorem parses_tagH256Group3 : Parses tagH256Group3 := by
  unfold tagH256Group3
  exact ((((((((((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL, OP_3DUP] (by decide))).append
    (parses_tagH256OpenCheck (by omega))).append (parses_tagH256OpenCheck (by omega))).append
    (parses_tagH256OpenCheck (by omega))).append (parses_tagH256TagCheck (by omega))).append
    (parses_ops [OP_SUB, OP_ABS] (by decide))

theorem parses_tagH256Group4 : Parses tagH256Group4 := by
  unfold tagH256Group4
  exact ((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_tagH256OpenCheck (by omega))

theorem parses_tagH256DeferredTags : Parses tagH256DeferredTags := by
  unfold tagH256DeferredTags
  exact ((parses_tagH256TagCheck (by omega)).append (parses_tagH256TagCheck (by omega))).append
    (parses_tagH256TagCheck (by omega))

theorem parses_tagH256PickPhase : Parses tagH256PickPhase := by
  unfold tagH256PickPhase
  apply parses_concatBytes
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact parses_tagH256Group1
  · exact parses_tagH256Group2
  · exact parses_tagH256Group3
  · exact parses_tagH256Group4
  · exact parses_tagH256DeferredTags

theorem parses_pushComs32 {N : ℕ} {coms : Fin N → ByteArray}
    (hcoms : ∀ j, (coms j).size = 32) : Parses (segwitPushComs coms) := by
  rw [segwitPushComs_eq]
  apply parses_concatBytes
  intro s hs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
  exact parses_push (by rw [hcoms]; decide)

variable {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}

private theorem runs_pushes_stack_leH256 {bs : List ByteArray} (hbs : ∀ b ∈ bs, b.size ≤ MAX_PUSH)
    (hne : bs ≠ []) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (concatBytes (bs.map encodePush)) (mkSt S n pc pb) st') :
    n ≤ MAX_OPS ∧ S.length + bs.length ≤ MAX_STACK := by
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
    obtain ⟨hn1, hlen1, rfl⟩ := (runs_push_iff hb).mp h1
    cases bs with
    | nil => exact ⟨hn1, by simpa using hlen1⟩
    | cons b2 bs2 =>
      obtain ⟨-, hrec⟩ := ih (fun b' hb' => hbs b' (by simp [hb'])) (by simp) h2
      simp only [List.length_cons] at hrec ⊢
      exact ⟨hn1, by omega⟩

/-- Exact execution of `segwitPushComs coms` for 32-byte commitments `coms : Fin 84 → ByteArray`:
pushes `(List.finRange 84).map coms` onto the stack with 0 consensus ops. -/
theorem runs_tagH256PushComs_iff {coms : Fin 84 → ByteArray} (hc : ∀ j, (coms j).size = 32)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    Runs ops ver script (segwitPushComs coms) (mkSt S n pc pb) st' ↔
      n ≤ MAX_OPS ∧ S.length + 84 ≤ MAX_STACK ∧
        st' = mkSt ((List.finRange 84).map coms ++ S) n
          (pc + (segwitPushComs coms).size) pb := by
  have hc' : ∀ b ∈ (List.finRange 84).reverse.map coms, b.size ≤ MAX_PUSH := by
    intro b hb; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb; rw [hc]; decide
  have hrev : ((List.finRange 84).reverse.map coms).reverse = (List.finRange 84).map coms := by
    rw [← List.map_reverse, List.reverse_reverse]
  have hne : (List.finRange 84).reverse.map coms ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this
  rw [segwitPushComs_eq]
  constructor
  · intro hrun
    obtain ⟨hn, hlen⟩ := runs_pushes_stack_leH256 hc' hne hrun
    have hinv := runs_pushes_inv hc' hrun
    rw [hrev] at hinv
    simp only [List.length_map, List.length_reverse, List.length_finRange] at hlen
    exact ⟨hn, hlen, hinv⟩
  · rintro ⟨hn, hlen, rfl⟩
    have hrun := runs_pushes (ops := ops) (ver := ver) (script := script) hc'
      (S := S) (n := n) (pc := pc) (pb := pb) hn (by simp; omega)
    rwa [hrev] at hrun

/-- Five-phase execution decomposition of `tagH256Script`:
1. `starOwnerPrefix pub` (`<pub> OP_CHECKSIGVERIFY`),
2. `segwitPushComs coms` (`84` `PUSH(32)`s, 0 ops),
3. `tagH256PickPhase` (120-byte `OP_HASH256` + `OP_SHA256` schedule with `m = 5` margin),
4. `tag87GatesFrom limits 0` (9 star-topology gates + interleaved `OP_2DROP`s + 9 separators),
5. `starHub 0 15 3 pad` (`OP_15 CMSV 3×CSV <pad>`). -/
theorem tagH256_run_phases {coms : Fin 84 → ByteArray} {pub pad : ByteArray}
    {limits : Fin 9 → ℕ}
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    {st0 st : ExecState} :
    Runs ops ver script (tagH256Script coms pub pad limits) st0 st ↔
      ∃ st1 st2 st3 st4,
        Runs ops ver script (starOwnerPrefix pub) st0 st1 ∧
        Runs ops ver script (segwitPushComs coms) st1 st2 ∧
        Runs ops ver script tagH256PickPhase st2 st3 ∧
        Runs ops ver script (tag87GatesFrom limits 0) st3 st4 ∧
        Runs ops ver script (starHub 0 15 3 pad) st4 st := by
  have h1 := parses_starOwnerPrefix hpub
  have h2 := parses_pushComs32 hc
  have h3 := parses_tagH256PickPhase
  have h4 := parses_tag87GatesFrom hlim 0
  have h5 := parses_starHub (kPre := 0) (nk := 15) (kPost := 3) (by decide) hpad
  have hsc : tagH256Script coms pub pad limits =
      (((starOwnerPrefix pub ++ segwitPushComs coms) ++ tagH256PickPhase) ++
        tag87GatesFrom limits 0) ++ starHub 0 15 3 pad := by
    unfold tagH256Script tagH256Body
    rw [← tag87HubBody_append_pad pad]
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

/-! ### Pick-phase specification predicates (`TagH256PickLen`, `TagH256PickSound`, `TagH256PickRun`) -/

/-- Every successful execution of `tagH256PickPhase` consumes 28 net stack items, requires
`S.length ≥ 136`, counts 74 operations, advances `pc` by `tagH256PickPhase.size` (120), and
preserves `pbegincodehash`. -/
def TagH256PickLen : Prop :=
  ∀ (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (S : Stack) (n pc pb : ℕ) (st' : ExecState),
    Runs ops ver script tagH256PickPhase (mkSt S n pc pb) st' →
    136 ≤ S.length ∧
    ∃ S', st' = mkSt S' (n + 74) (pc + tagH256PickPhase.size) pb ∧
      S'.length + 28 = S.length

/-- **Pick-phase soundness for `OP_HASH256` + `OP_SHA256` single-bank 9-gate locks
(`tags-79-h256-turbo` and `tags-87-h256`).**
Requires only 32-byte commitments and 32-byte `SHA256` outputs, with zero collision or
preimage assumptions. -/
def TagH256PickSound : Prop :=
  ∀ (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) (w : List ByteArray),
    (∀ b, (ops.sha256 b).size = 32) →
    (∀ j, (coms j).size = 32) →
    pub.size ≤ MAX_PUSH →
    pad.size ≤ MAX_PUSH →
    Tag87LimitsValid limits →
    evalSegwitV0 ops (tagH256Script coms pub pad limits) w = true →
    let sc := tagH256Script coms pub pad limits
    w.length = 53 ∧
    checkSig ops .witnessV0 (singleSigScriptCode .witnessV0 sc 0 (tag87WitOwnerSig w))
      (tag87WitOwnerSig w) pub = some true ∧
    ∃ (es : Fin 9 → Fin 84) (tags : Fin 5 → Fin 84) (nums : Fin 9 → ℕ)
      (rest : List (Fin 84)) (st4 st5 : ExecState) (top : ByteArray),
      PQSB.tag87PoolRun (List.finRange 84) es tags = some (nums, rest) ∧
      rest.length = 70 ∧
      (∀ i : Fin 9, decodeNum (tag87WitIdx w i) = some (Int.ofNat (nums i))) ∧
      (∀ i : Fin 9, ops.hash256 (tag87WitSigma w i) = coms (es i)) ∧
      (∀ k : Fin 5, ops.sha256 (tag87WitTag w k) = coms (tags k)) ∧
      Runs ops .witnessV0 sc (tag87GatesFrom limits 0)
        (mkSt (rest.map coms ++ tag87WitAfterPick w) 75
          ((starOwnerPrefix pub).size + (segwitPushComs coms).size +
            tagH256PickPhase.size) 0) st4 ∧
      Runs ops .witnessV0 sc (starHub 0 15 3 pad) st4 st5 ∧
      st5.stack = [top] ∧ castToBool top = true

/-- **Forward pick-phase execution for `tags-79-h256-turbo` and `tags-87-h256` completeness.** -/
def TagH256PickRun : Prop :=
  ∀ (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (coms : Fin 84 → ByteArray) (w : List ByteArray)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84)
    (nums : Fin 9 → ℕ) (rest : List (Fin 84))
    (n pc pb : ℕ),
    w.length = 53 →
    PQSB.tag87PoolRun (List.finRange 84) es ts = some (nums, rest) →
    (∀ i : Fin 9, decodeNum (tag87WitIdx w i) = some (Int.ofNat (nums i))) →
    (∀ i : Fin 9, ops.hash256 (tag87WitSigma w i) = coms (es i)) →
    (∀ k : Fin 5, ops.sha256 (tag87WitTag w k) = coms (ts k)) →
    n + 74 ≤ MAX_OPS →
    Runs ops ver script tagH256PickPhase
      (mkSt ((List.finRange 84).map coms ++ w.drop 1) n pc pb)
      (mkSt (rest.map coms ++ tag87WitAfterPick w)
        (n + 74) (pc + tagH256PickPhase.size) pb)

end PQSB.Script
