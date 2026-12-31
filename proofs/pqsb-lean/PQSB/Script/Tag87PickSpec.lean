/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Interface specification for the 120-byte `[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]` pick phase
of Standard+ Lock (`tags-87`, `opt-87-1b-n84-d6d0`, `PQSB.Script.tag87Script`), mirroring
`TagV2PickSpec.lean`:
* Post-pick 38-item stack (`tag87WitAfterPick`) and window-profile validity (`Tag87LimitsValid`);
* Single-bank 84-commitment push characterization (`runs_tag87PushComs_iff`);
* Five-phase execution decomposition (`tag87_run_phases`);
* Prop-valued pick-phase interfaces (`Tag87PickLen`, `Tag87PickSound`, `Tag87PickRun`) proved
  in `PQSB.Script.Tag87Pick` and consumed by `PQSB.Script.Tag87Soundness`.
-/
module

public import PQSB.MultiPins84
public import PQSB.Script.Tag87Certificates

@[expose] public section

namespace PQSB.Script

/-! ### Post-pick 38-item stack and window-profile validity -/

/-- The 38-item top-first stack beneath the remaining 70-item commitment pool after
`tag87PickPhase` consumes `Idx(0..8)` and `Tag(0..4)` (exact reverse of `tag87BelowAfterPick`). -/
def tag87WitAfterPick (w : List ByteArray) : List ByteArray :=
  [ tag87WitA w 8, tag87WitA w 7, tag87WitA w 6, tag87WitA w 5, tag87WitA w 4,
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

theorem tag87WitAfterPick_length (w : List ByteArray) : (tag87WitAfterPick w).length = 38 := rfl

/-- Well-formedness of a window profile `limits : Fin 9 → ℕ` for `tag87GatesFrom limits 0`:
each gate's pool target is even, monotonically reachable from `70` via `OP_2DROP`s,
has `38 ≤ limits i + tag87PosB i`, and all gate `OP_PICK` depths fit in signed 32-bit `CScriptNum`. -/
def Tag87LimitsValid (limits : Fin 9 → ℕ) : Prop :=
  (∀ i : Fin 9,
    tag87GatePool limits i ≤ tag87GatePrevPool limits i ∧
    tag87GatePool limits i % 2 = 0 ∧
    38 ≤ limits i + tag87PosB i ∧
    tag87GateDepthSigma limits i < 2 ^ 31 ∧
    tag87GateDepthT limits i < 2 ^ 31 ∧
    tag87GateDepthA limits i < 2 ^ 31) ∧
  tag87GatePool limits 8 % 2 = 0

theorem tag87D87_limitsValid : Tag87LimitsValid tag87D87 := by
  refine ⟨fun i => ?_, by decide⟩
  fin_cases i <;> decide

theorem tag87DTest_limitsValid : Tag87LimitsValid tag87DTest := by
  refine ⟨fun i => ?_, by decide⟩
  fin_cases i <;> decide

/-! ### Parsing and five-phase execution decomposition of `tag87Script` -/

section Parsing

theorem parses_tag87OpenCheck {d : ℕ} (hd : d < 2 ^ 31) : Parses (tag87OpenCheck d) := by
  unfold tag87OpenCheck
  exact ((parses_ops [OP_ROLL] (by decide)).append (parses_num hd)).append
    (parses_ops [OP_PICK, OP_HASH160, OP_EQUALVERIFY] (by decide))

theorem parses_tag87TagCheck {d : ℕ} (hd : d < 2 ^ 31) : Parses (tag87TagCheck d) := by
  unfold tag87TagCheck
  exact ((parses_ops [OP_ROLL] (by decide)).append (parses_num hd)).append
    (parses_ops [OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY] (by decide))

theorem parses_tag87Group1 : Parses tag87Group1 := by
  unfold tag87Group1
  exact ((((((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL, OP_2DUP] (by decide))).append
    (parses_tag87OpenCheck (by omega))).append (parses_tag87OpenCheck (by omega))).append
    (parses_ops [OP_SUB, OP_ABS] (by decide))

theorem parses_tag87Group2 : Parses tag87Group2 := by
  unfold tag87Group2
  exact ((((((((((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL, OP_3DUP] (by decide))).append
    (parses_tag87OpenCheck (by omega))).append (parses_tag87OpenCheck (by omega))).append
    (parses_tag87OpenCheck (by omega))).append (parses_ops [OP_SUB, OP_ABS] (by decide))).append
    (parses_tag87TagCheck (by omega))

theorem parses_tag87Group3 : Parses tag87Group3 := by
  unfold tag87Group3
  exact ((((((((((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_num (by omega))).append (parses_ops [OP_ROLL, OP_3DUP] (by decide))).append
    (parses_tag87OpenCheck (by omega))).append (parses_tag87OpenCheck (by omega))).append
    (parses_tag87OpenCheck (by omega))).append (parses_tag87TagCheck (by omega))).append
    (parses_ops [OP_SUB, OP_ABS] (by decide))

theorem parses_tag87Group4 : Parses tag87Group4 := by
  unfold tag87Group4
  exact ((parses_num (by omega)).append (parses_ops [OP_ROLL] (by decide))).append
    (parses_tag87OpenCheck (by omega))

theorem parses_tag87DeferredTags : Parses tag87DeferredTags := by
  unfold tag87DeferredTags
  exact ((parses_tag87TagCheck (by omega)).append (parses_tag87TagCheck (by omega))).append
    (parses_tag87TagCheck (by omega))

theorem parses_tag87PickPhase : Parses tag87PickPhase := by
  unfold tag87PickPhase
  apply parses_concatBytes
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact parses_tag87Group1
  · exact parses_tag87Group2
  · exact parses_tag87Group3
  · exact parses_tag87Group4
  · exact parses_tag87DeferredTags

theorem parses_tag87GateSegment {limits : Fin 9 → ℕ} (hlim : Tag87LimitsValid limits)
    (i : Fin 9) : Parses (tag87GateSegment limits i) := by
  have hi := hlim.1 i
  unfold tag87GateSegment
  have hcore : Parses (segwitDropPool (2 * tag87GateDrops limits i) ++
      starGate (tag87GateSigmaFirst limits i)
        (tag87GateDepthSigma limits i)
        (tag87GateDepthT limits i)
        (tag87GateDepthA limits i)) :=
    Parses.append ⟨_, parse_dropPool _⟩ (parses_starGate hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2)
  split_ifs
  · exact hcore.append (parses_ops [OP_CODESEPARATOR] (by decide))
  · exact (hcore.append ⟨_, parse_dropPool _⟩).append (parses_ops [OP_CODESEPARATOR] (by decide))

theorem parses_tag87GatesRange {limits : Fin 9 → ℕ} (hlim : Tag87LimitsValid limits)
    (start stop : ℕ) : Parses (tag87GatesRange limits start stop) := by
  unfold tag87GatesRange
  apply parses_concatBytes
  intro s hs
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
  exact parses_tag87GateSegment hlim i

theorem parses_tag87GatesFrom {limits : Fin 9 → ℕ} (hlim : Tag87LimitsValid limits)
    (start : ℕ) : Parses (tag87GatesFrom limits start) :=
  parses_tag87GatesRange hlim start 9

variable {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}

private theorem runs_pushes_stack_le87 {bs : List ByteArray} (hbs : ∀ b ∈ bs, b.size ≤ MAX_PUSH)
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

/-- Exact execution of `segwitPushComs coms` for `coms : Fin 84 → ByteArray`: pushes the 84
commitments `(List.finRange 84).map coms` onto the stack with 0 consensus ops. -/
theorem runs_tag87PushComs_iff {coms : Fin 84 → ByteArray} (hc : ∀ j, (coms j).size = 20)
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
    obtain ⟨hn, hlen⟩ := runs_pushes_stack_le87 hc' hne hrun
    have hinv := runs_pushes_inv hc' hrun
    rw [hrev] at hinv
    simp only [List.length_map, List.length_reverse, List.length_finRange] at hlen
    exact ⟨hn, hlen, hinv⟩
  · rintro ⟨hn, hlen, rfl⟩
    have hrun := runs_pushes (ops := ops) (ver := ver) (script := script) hc'
      (S := S) (n := n) (pc := pc) (pb := pb) hn (by simp; omega)
    rwa [hrev] at hrun

/-- Five-phase execution decomposition of `tag87Script`:
1. `starOwnerPrefix pub` (`<pub> OP_CHECKSIGVERIFY`),
2. `segwitPushComs coms` (`84` `PUSH(20)`s, 0 ops),
3. `tag87PickPhase` (120-byte `[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]` with `m = 5` margin),
4. `tag87GatesFrom limits 0` (9 star-topology gates + interleaved `OP_2DROP`s + 9 separators),
5. `starHub 0 15 3 pad` (`OP_15 CMSV 3×CSV <pad>`). -/
theorem tag87_run_phases {coms : Fin 84 → ByteArray} {pub pad : ByteArray}
    {limits : Fin 9 → ℕ}
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    {st0 st : ExecState} :
    Runs ops ver script (tag87Script coms pub pad limits) st0 st ↔
      ∃ st1 st2 st3 st4,
        Runs ops ver script (starOwnerPrefix pub) st0 st1 ∧
        Runs ops ver script (segwitPushComs coms) st1 st2 ∧
        Runs ops ver script tag87PickPhase st2 st3 ∧
        Runs ops ver script (tag87GatesFrom limits 0) st3 st4 ∧
        Runs ops ver script (starHub 0 15 3 pad) st4 st := by
  have h1 := parses_starOwnerPrefix hpub
  have h2 := parses_pushComs hc
  have h3 := parses_tag87PickPhase
  have h4 := parses_tag87GatesFrom hlim 0
  have h5 := parses_starHub (kPre := 0) (nk := 15) (kPost := 3) (by decide) hpad
  have hsc : tag87Script coms pub pad limits =
      (((starOwnerPrefix pub ++ segwitPushComs coms) ++ tag87PickPhase) ++
        tag87GatesFrom limits 0) ++ starHub 0 15 3 pad := by
    unfold tag87Script tag87Body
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

/-! ### Pick-phase specification predicates (`Tag87PickLen`, `Tag87PickSound`, `Tag87PickRun`) -/

/-- Every successful execution of `tag87PickPhase` consumes 28 net stack items, requires
`S.length ≥ 136` (from Group 4's `117 OP_PICK`), counts 74 operations, advances `pc` by
`tag87PickPhase.size` (120), and preserves `pbegincodehash`. -/
def Tag87PickLen : Prop :=
  ∀ (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (S : Stack) (n pc pb : ℕ) (st' : ExecState),
    Runs ops ver script tag87PickPhase (mkSt S n pc pb) st' →
    136 ≤ S.length ∧
    ∃ S', st' = mkSt S' (n + 74) (pc + tag87PickPhase.size) pb ∧
      S'.length + 28 = S.length

/-- **Pick-phase soundness for Standard+ Lock (`tags-87`).**
From any accepting SegWit v0 execution of `tag87Script coms pub pad limits` on witness `w`
(requiring only 20-byte commitments and 20-byte RIPEMD-160 outputs, with no collision or
preimage assumptions):
* `w.length = 53` (forced by Group 4's `117 OP_PICK` lower bound and `starHub` `CLEANSTACK`
  upper bound);
* the leading owner signature `tag87WitOwnerSig w` passes `checkSig` against `pub` at `pb = 0`;
* there exist 9 opening indices `es`, 5 tag indices `tags`, 9 witness depths `nums`, and a
  surviving 70-item pool `rest` accepted by `PQSB.tag87PoolRun (List.finRange 84) es tags =
  some (nums, rest)`;
* each witness number decodes to `nums i` (allowing nonminimal `CScriptNum` encodings);
* each opening `tag87WitSigma w i` hashes via `HASH160` to `coms (es i)` and each tag
  `tag87WitTag w k` hashes via `RIPEMD160` to `coms (tags k)`;
* entering `tag87GatesFrom limits 0`, the stack is `rest.map coms ++ tag87WitAfterPick w`
  at `nOpCount = 75`, `pc = (starOwnerPrefix pub).size + (segwitPushComs coms).size +
  tag87PickPhase.size`, `pbegincodehash = 0`, and runs through the 9 gates and
  `starHub 0 15 3 pad` to a single truthy stack item. -/
def Tag87PickSound : Prop :=
  ∀ (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) (w : List ByteArray),
    (∀ b, (ops.ripemd160 b).size = 20) →
    (∀ j, (coms j).size = 20) →
    pub.size ≤ MAX_PUSH →
    pad.size ≤ MAX_PUSH →
    Tag87LimitsValid limits →
    evalSegwitV0 ops (tag87Script coms pub pad limits) w = true →
    let sc := tag87Script coms pub pad limits
    w.length = 53 ∧
    checkSig ops .witnessV0 (singleSigScriptCode .witnessV0 sc 0 (tag87WitOwnerSig w))
      (tag87WitOwnerSig w) pub = some true ∧
    ∃ (es : Fin 9 → Fin 84) (tags : Fin 5 → Fin 84) (nums : Fin 9 → ℕ)
      (rest : List (Fin 84)) (st4 st5 : ExecState) (top : ByteArray),
      PQSB.tag87PoolRun (List.finRange 84) es tags = some (nums, rest) ∧
      rest.length = 70 ∧
      (∀ i : Fin 9, decodeNum (tag87WitIdx w i) = some (Int.ofNat (nums i))) ∧
      (∀ i : Fin 9, ops.hash160 (tag87WitSigma w i) = coms (es i)) ∧
      (∀ k : Fin 5, ops.ripemd160 (tag87WitTag w k) = coms (tags k)) ∧
      Runs ops .witnessV0 sc (tag87GatesFrom limits 0)
        (mkSt (rest.map coms ++ tag87WitAfterPick w) 75
          ((starOwnerPrefix pub).size + (segwitPushComs coms).size +
            tag87PickPhase.size) 0) st4 ∧
      Runs ops .witnessV0 sc (starHub 0 15 3 pad) st4 st5 ∧
      st5.stack = [top] ∧ castToBool top = true

/-- **Forward pick-phase execution for Standard+ Lock (`tags-87`) completeness.** -/
def Tag87PickRun : Prop :=
  ∀ (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (coms : Fin 84 → ByteArray) (w : List ByteArray)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84)
    (nums : Fin 9 → ℕ) (rest : List (Fin 84))
    (n pc pb : ℕ),
    w.length = 53 →
    PQSB.tag87PoolRun (List.finRange 84) es ts = some (nums, rest) →
    (∀ i : Fin 9, decodeNum (tag87WitIdx w i) = some (Int.ofNat (nums i))) →
    (∀ i : Fin 9, ops.hash160 (tag87WitSigma w i) = coms (es i)) →
    (∀ k : Fin 5, ops.ripemd160 (tag87WitTag w k) = coms (ts k)) →
    n + 74 ≤ MAX_OPS →
    Runs ops ver script tag87PickPhase
      (mkSt ((List.finRange 84).map coms ++ w.drop 1) n pc pb)
      (mkSt (rest.map coms ++ tag87WitAfterPick w)
        (n + 74) (pc + tag87PickPhase.size) pb)

end PQSB.Script
