/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

End-to-end SegWit v0 soundness extraction, 9-spoke star-topology & Cross-Key Lemma 1
counting-bound bridge, disclosure multiplicity (`μ = 1`), explicit `BadHashOpening87`, and
wire-witness assembly completeness for Lygos's Standard+ Lock (`tags-87`,
`opt-87-1b-n84-d6d0`, `PQSB.Script.tag87Script`).

## Main Results

1. **Layer 1 (`Tag87Cert`, `Tag87Extracted`, `tag87_accept_extract`):** From any accepting
   SegWit v0 execution of `tag87Script coms pub pad limits` on an arbitrary witness `w`
   (assuming `CryptoSpec`, `Tag87PickSound`, `Tag87LimitsValid`, and zero dead-zone hits; no
   hash-collision or preimage assumptions), extracts a certificate `c` with:
   * `w.length = 53`,
   * leading owner ECDSA check against `pub` at `D_0`,
   * `PQSB.Tag87Accepts 84 c.es c.tags` and witness-depth decoding on the 84-entry pool,
   * HASH160 opening commitments and RIPEMD-160 tag commitments on `coms`,
   * `OP_15 OP_CHECKMULTISIGVERIFY` + `3× OP_CHECKSIGVERIFY` Hub verification at `D_9`
     (with `CLEANSTACK` forcing `m = 15`, `dummy = ""`, and truthy `pad`),
   * all 9 `OP_SIZE OP_PICK` star-gate checks at `D_0..D_8` with DER dead-zone `[64..=73]`
     excluded (`9 ≤ |T_i| ≤ 63`) and exact slot depth `|T_i| = tag87SlotDepth limits i (c.pkSlot i)`.
2. **Layer 2 (`tag87_extracted_counted_allkeys`, `tag87_extracted_counted_matched`,
   `tag87_forgery_87_matched_script`, `tag87_forgery_87_script`, `tag87_forgery_87_of_context`):**
   * Matched-key star density bound (`tag87_forgery_87_matched_script`): when every gate hits
     its matched key `B_i`, `α^1000 * 2^86994 < 1` (`α < 2^(-86.994)`).
   * Unconditional all-18-key script density bound (`tag87_forgery_87_script`,
     `tag87_forgery_87_of_context`): for ALL accepting witnesses outside `Bad`, over ALL 18
     pubkeys `{A_0..8, B_0..8}` at every gate and ALL 256 sighash bytes,
     `α^1000 * 2^82183 < 1` (`α < 2^(-82.183)`).
3. **Disclosure Multiplicity & `BadHashOpening87` (`published_tags87_count`,
   `extracted87_opening_or_bad`):** Derives exact `μ = 1` (`G.card = 9`, `Tg.card = 5`,
   `tag87ArrangementCount = 1`) for signer-released disclosures, and decomposes any violation
   of `Tag87OpeningBound` into `BadHashOpening87`.
4. **Assembly Completeness (`tag87_complete_generic`, `tag87_complete`, `tag87_complete_wire`):**
   The 54-item bottom-first wire witness (`53` payload items `≤ 80` B + `2,103 ≤ 3,600` B
   `tag87Script`) evaluates cleanly under `evalSegwitV0` to `[pad]` with `castToBool pad = true`.
-/
module

public import PQSB.Script.Tag87PickSpec
public import PQSB.Script.StarCrossKey
public import PQSB.Script.Tag113Soundness

@[expose] public section

set_option exponentiation.threshold 600
set_option linter.concreteInstances false

namespace PQSB.Script

open Finset

/-! ## Section 1: Pubkey Slots, Hub & Star-Gate Operational Extraction and Forward Execution -/

/-- Target pubkey slot picked by `OP_SIZE OP_PICK` at a gate of `tags-87`. -/
inductive Tag87PkSlot where
  | a (j : Fin 9)
  | b (j : Fin 9)
  deriving DecidableEq, Repr

/-- Bottom-indexed position of `slot` in `tag87BelowAfterPick`. -/
def Tag87PkSlot.pos : Tag87PkSlot → ℕ
  | .a j => tag87PosA j
  | .b j => tag87PosB j

/-- Exact `OP_SIZE OP_PICK` depth of `slot` at gate `i` under window profile `limits`. -/
def tag87SlotDepth (limits : Fin 9 → ℕ) (i : Fin 9) (slot : Tag87PkSlot) : ℕ :=
  limits i + tag87PosB i - slot.pos

theorem tag87SlotDepth_self (limits : Fin 9 → ℕ) (i : Fin 9) :
    tag87SlotDepth limits i (.b i) = limits i := by
  simp [tag87SlotDepth, Tag87PkSlot.pos]

/-- Access the public key byte array in witness `w` corresponding to `slot : Tag87PkSlot`. -/
def tag87WitPk (w : List ByteArray) : Tag87PkSlot → ByteArray
  | .a j => tag87WitA w j
  | .b j => tag87WitB w j

/-- Access the witness stack element corresponding to symbolic label `lab : Tag87Lab`. -/
def tag87WitOfLab (w : List ByteArray) : Tag87Lab → ByteArray
  | .sigma i => tag87WitSigma w i
  | .a i => tag87WitA w i
  | .b i => tag87WitB w i
  | .t i => tag87WitT w i
  | .dummy => tag87WitDummy w
  | .m15 => tag87WitM15 w
  | .tag k => tag87WitTag w k
  | .idx i => tag87WitIdx w i

theorem tag87WitAfterPick_eq_map (w : List ByteArray) :
    tag87WitAfterPick w = tag87BelowAfterPick.reverse.map (tag87WitOfLab w) := rfl

theorem tag87WitAfterPick_getElem? (w : List ByteArray) {idx : ℕ} (hidx : idx < 38) :
    (tag87WitAfterPick w)[idx]? =
      (tag87BelowAfterPick[37 - idx]?).map (tag87WitOfLab w) := by
  rw [tag87WitAfterPick_eq_map, List.getElem?_map, List.getElem?_reverse]
  · simp [tag87BelowAfterPick_length]
  · simp [tag87BelowAfterPick_length]; omega

theorem tag87_singleSigScriptCode (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) (k : Fin 10) (sig : ByteArray) :
    singleSigScriptCode .witnessV0 (tag87Script coms pub pad limits)
      (tag87SepOffset coms pub limits k) sig =
      tag87CodeAfterSep coms pub pad limits k :=
  tag87Script_extract_sep coms pub pad limits k

theorem tag87_multisigScriptCode (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) (k : Fin 10) (sigs : List ByteArray) :
    multisigScriptCode .witnessV0 (tag87Script coms pub pad limits)
      (tag87SepOffset coms pub limits k) sigs =
      tag87CodeAfterSep coms pub pad limits k :=
  tag87Script_extract_sep coms pub pad limits k

section HubChecks87

variable {ops : CryptoOps} {script : ByteArray}

/-- All 18 ECDSA signature checks verified at Star Hub `D_9` (`pb = tag87SepOffset ... (Fin.last 9)`),
together with `decodeNum m15 = some 15` and BIP-147 `NULLDUMMY` (`dummy.size = 0`). -/
def Tag87HubChecks (ops : CryptoOps) (script : ByteArray)
    (coms : Fin 84 → ByteArray) (pub : ByteArray) (limits : Fin 9 → ℕ) (w : List ByteArray) : Prop :=
  let sc9 := script.extract (tag87SepOffset coms pub limits (Fin.last 9)) script.size
  decodeNum (tag87WitM15 w) = some 15 ∧
  (tag87WitDummy w).size = 0 ∧
  (∀ i : Fin 9,
    checkSig ops .witnessV0 sc9 (tag87WitT w i) (tag87WitA w i) = some true ∧
    checkSig ops .witnessV0 sc9 (tag87WitSigma w i) (tag87WitB w i) = some true)

private def tag87HubKeys (w : List ByteArray) : List ByteArray :=
  [tag87WitA w 8, tag87WitA w 7, tag87WitA w 6, tag87WitA w 5, tag87WitA w 4,
   tag87WitA w 3, tag87WitA w 2, tag87WitA w 1, tag87WitA w 0,
   tag87WitB w 0, tag87WitB w 1, tag87WitB w 2, tag87WitB w 3, tag87WitB w 4, tag87WitB w 5]

private def tag87HubSigs (w : List ByteArray) : List ByteArray :=
  [tag87WitT w 8, tag87WitT w 7, tag87WitT w 6, tag87WitT w 5, tag87WitT w 4,
   tag87WitT w 3, tag87WitT w 2, tag87WitT w 1, tag87WitT w 0,
   tag87WitSigma w 0, tag87WitSigma w 1, tag87WitSigma w 2, tag87WitSigma w 3,
   tag87WitSigma w 4, tag87WitSigma w 5]

private def tag87HubPost (w : List ByteArray) : List ByteArray :=
  [tag87WitB w 6, tag87WitSigma w 6,
   tag87WitB w 7, tag87WitSigma w 7,
   tag87WitB w 8, tag87WitSigma w 8]

private theorem tag87WitAfterPick_eq_hub (w : List ByteArray) :
    tag87WitAfterPick w =
      [] ++ (tag87HubKeys w ++ (tag87WitM15 w ::
        (tag87HubSigs w ++ (tag87WitDummy w :: tag87HubPost w)))) := rfl

/-- **Hub inversion (`CLEANSTACK` forces `m = 15` and all 18 hub `checkSig`s):**
any accepting run of `starHub 0 15 3 pad` on `tag87WitAfterPick w` at `pb = tag87SepOffset ... 9`
establishes `Tag87HubChecks` and `castToBool pad = true`. -/
theorem tag87_hub_inv {coms : Fin 84 → ByteArray} {pub pad : ByteArray} {limits : Fin 9 → ℕ}
    (hpad : pad.size ≤ MAX_PUSH)
    {w : List ByteArray} {n pc : ℕ} {st : ExecState} {top : ByteArray}
    (hrun : Runs ops .witnessV0 script (starHub 0 15 3 pad)
      (mkSt (tag87WitAfterPick w) n pc (tag87SepOffset coms pub limits (Fin.last 9)))
      st)
    (hclean : st.stack = [top]) (htrue : castToBool top = true) :
    Tag87HubChecks ops script coms pub limits w ∧
    top = pad ∧ castToBool pad = true ∧ n + 19 ≤ MAX_OPS := by
  obtain ⟨prePairs, keys, nsBytes, ns, sigs, dummy, postPairs, hns_eq, hpreLen, hkeysLen, hns,
    hsigsLen, hdummy, hpostLen, hSeq, -, hmsOk, hpostOk, rfl, hpadTrue, hops, -⟩ :=
    cmsv_cleanstack_forces_m_eq_n (kPre := 0) (nk := 15) (kPost := 3) (by decide) hpad
      (tag87WitAfterPick_length w) hrun hclean htrue
  have hpreNil : prePairs = [] := List.eq_nil_of_length_eq_zero (by simpa using hpreLen)
  subst hpreNil
  rw [tag87WitAfterPick_eq_hub w] at hSeq
  simp only [List.nil_append] at hSeq
  obtain ⟨hkeysEq, hrest2⟩ := List.append_inj hSeq (by simp [tag87HubKeys, hkeysLen])
  obtain ⟨hm15Eq, hrest3⟩ := List.cons.inj hrest2
  obtain ⟨hsigsEq, hrest4⟩ := List.append_inj hrest3 (by simp [tag87HubSigs, hsigsLen])
  obtain ⟨hdummyEq, hpostEq⟩ := List.cons.inj hrest4
  subst hns_eq hkeysEq hm15Eq hsigsEq hdummyEq hpostEq
  refine ⟨⟨hns, hdummy, fun i => ?_⟩, rfl, hpadTrue, by omega⟩
  fin_cases i
  · exact ⟨by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨8, by decide⟩,
           by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨9, by decide⟩⟩
  · exact ⟨by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨7, by decide⟩,
           by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨10, by decide⟩⟩
  · exact ⟨by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨6, by decide⟩,
           by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨11, by decide⟩⟩
  · exact ⟨by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨5, by decide⟩,
           by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨12, by decide⟩⟩
  · exact ⟨by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨4, by decide⟩,
           by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨13, by decide⟩⟩
  · exact ⟨by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨3, by decide⟩,
           by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨14, by decide⟩⟩
  · exact ⟨by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨2, by decide⟩,
           by simpa [tag87HubPost, singleSigScriptCode] using hpostOk ⟨0, by decide⟩⟩
  · exact ⟨by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨1, by decide⟩,
           by simpa [tag87HubPost, singleSigScriptCode] using hpostOk ⟨1, by decide⟩⟩
  · exact ⟨by simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using hmsOk ⟨0, by decide⟩,
           by simpa [tag87HubPost, singleSigScriptCode] using hpostOk ⟨2, by decide⟩⟩

/-- **Forward Hub execution for completeness.** -/
theorem tag87_hub_run {coms : Fin 84 → ByteArray} {pub pad : ByteArray} {limits : Fin 9 → ℕ}
    (hpad : pad.size ≤ MAX_PUSH)
    {w : List ByteArray} {n pc : ℕ}
    (hhub : Tag87HubChecks ops script coms pub limits w)
    (hn : n + 19 ≤ MAX_OPS) :
    Runs ops .witnessV0 script (starHub 0 15 3 pad)
      (mkSt (tag87WitAfterPick w) n pc (tag87SepOffset coms pub limits (Fin.last 9)))
      (mkSt [pad] (n + 19) (pc + (starHub 0 15 3 pad).size)
        (tag87SepOffset coms pub limits (Fin.last 9))) := by
  obtain ⟨hm15, hdummy, hall⟩ := hhub
  rw [tag87WitAfterPick_eq_hub w]
  exact runs_starHub_complete (ops := ops) (ver := .witnessV0) (script := script)
    (kPre := 0) (nk := 15) (kPost := 3) (pad := pad) (by decide) hpad
    (prePairs := []) (keys := tag87HubKeys w) (sigs := tag87HubSigs w)
    (postPairs := tag87HubPost w) (nsBytes := tag87WitM15 w) (dummy := tag87WitDummy w)
    rfl rfl hm15 rfl hdummy rfl
    (n := n) (pc := pc) (pb := tag87SepOffset coms pub limits (Fin.last 9))
    (fun j => Fin.elim0 j)
    (fun i => by
      fin_cases i
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 8).1
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 7).1
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 6).1
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 5).1
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 4).1
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 3).1
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 2).1
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 1).1
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 0).1
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 0).2
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 1).2
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 2).2
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 3).2
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 4).2
      · simpa [tag87HubSigs, tag87HubKeys, multisigScriptCode] using (hall 5).2)
    (fun j => by
      fin_cases j
      · simpa [tag87HubPost, singleSigScriptCode] using (hall 6).2
      · simpa [tag87HubPost, singleSigScriptCode] using (hall 7).2
      · simpa [tag87HubPost, singleSigScriptCode] using (hall 8).2)
    (by omega) (by decide)

end HubChecks87

section GateChecks87

variable {ops : CryptoOps} {script : ByteArray}

/-- What gate `i : Fin 9` verifies at `pb = tag87SepOffset ... i.castSucc` (with `T_i` landing
on slot `slot : Tag87PkSlot` at depth `|T_i| = tag87SlotDepth limits i slot` in `[9..=63]`). -/
def Tag87GateChecks (ops : CryptoOps) (script : ByteArray)
    (coms : Fin 84 → ByteArray) (pub : ByteArray) (limits : Fin 9 → ℕ) (w : List ByteArray)
    (i : Fin 9) (slot : Tag87PkSlot) : Prop :=
  let sci := script.extract (tag87SepOffset coms pub limits i.castSucc) script.size
  9 ≤ (tag87WitT w i).size ∧
  (tag87WitT w i).size ≤ 63 ∧
  (tag87WitT w i).size = tag87SlotDepth limits i slot ∧
  checkSig ops .witnessV0 sci (tag87WitT w i) (tag87WitPk w slot) = some true ∧
  checkSig ops .witnessV0 sci (tag87WitSigma w i) (tag87WitA w i) = some true

private theorem dropPool87_inv_gen (k : ℕ) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops .witnessV0 script (segwitDropPool (2 * k)) (mkSt S n pc pb) st') :
    2 * k ≤ S.length ∧
      st' = mkSt (S.drop (2 * k)) (n + k) (pc + (segwitDropPool (2 * k)).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_dropPool (2 * k)), Nat.mul_div_cancel_left k (by decide),
    Nat.mul_mod_right, List.replicate_zero, List.append_nil] at hrun
  suffices ∀ (m : ℕ) (S0 : Stack) (n0 pc0 : ℕ) (st1 : ExecState),
      evalOps ops .witnessV0 script ((List.replicate m OP_2DROP).map opItem) (mkSt S0 n0 pc0 pb)
        = some st1 →
      2 * m ≤ S0.length ∧ st1 = mkSt (S0.drop (2 * m)) (n0 + m) (pc0 + m) pb by
    obtain ⟨h1, h3⟩ := this k S n pc st' hrun
    refine ⟨h1, h3.trans (mkSt_congr rfl ?_)⟩
    rw [h3] at hpc; exact hpc
  intro m
  induction m with
  | zero =>
    intro S0 n0 pc0 st1 h
    simp only [List.replicate_zero, List.map_nil, evalOps_nil, Option.some.injEq] at h
    subst h
    exact ⟨Nat.zero_le _, by simp⟩
  | succ m ih =>
    intro S0 n0 pc0 st1 h
    simp only [List.replicate_succ, List.map_cons, evalOps_cons, Option.bind_eq_some_iff] at h
    obtain ⟨stM, h1, h2⟩ := h
    obtain ⟨x0, x1, R, rfl, -, -, rfl⟩ := step_2drop_iff.mp h1
    obtain ⟨hS, rfl⟩ := ih R (n0 + 1) (pc0 + 1) st1 h2
    refine ⟨by simp; omega, ?_⟩
    have hdrop : (x0 :: x1 :: R).drop (2 * (m + 1)) = R.drop (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]; rfl
    rw [hdrop]
    exact mkSt_congr (by omega) (by omega)

private theorem dropPool87_run_gen (k : ℕ) {P R : Stack} {n pc pb : ℕ}
    (hP : P.length = 2 * k) (hn : n + k ≤ MAX_OPS) (hlen : (P ++ R).length ≤ MAX_STACK) :
    Runs ops .witnessV0 script (segwitDropPool (2 * k)) (mkSt (P ++ R) n pc pb)
      (mkSt R (n + k) (pc + (segwitDropPool (2 * k)).size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + k, ?_⟩
  rw [runs_iff_of_parse (parse_dropPool (2 * k)), Nat.mul_div_cancel_left k (by decide),
    Nat.mul_mod_right, List.replicate_zero, List.append_nil]
  exact evalOps_replicate_2drop_run (ops := ops) (ver := .witnessV0) (script := script) k hP hn hlen

private theorem tag87GatesFrom_zero_eq (limits : Fin 9 → ℕ) :
    tag87GatesFrom limits 0 = concatBytes ((List.finRange 9).map (tag87GateSegment limits)) := by
  unfold tag87GatesFrom tag87GatesRange
  congr 2

private theorem tag87GatesRange_zero_size (limits : Fin 9 → ℕ) :
    (tag87GatesRange limits 0 0).size = 0 := by
  unfold tag87GatesRange
  have h : (List.finRange 9).filter (fun i => decide (0 ≤ i.val) && decide (i.val < 0)) = [] := by
    decide
  rw [h]; rfl

private theorem tag87GatesRange_succ_size (limits : Fin 9 → ℕ) {k : ℕ} (hk : k < 9) :
    (tag87GatesRange limits 0 (k + 1)).size =
      (tag87GatesRange limits 0 k).size + (tag87GateSegment limits ⟨k, hk⟩).size := by
  unfold tag87GatesRange
  have hall : ∀ (m : ℕ) (hm : m < 9),
      (List.finRange 9).filter (fun i => decide (0 ≤ i.val) && decide (i.val < m + 1)) =
      (List.finRange 9).filter (fun i => decide (0 ≤ i.val) && decide (i.val < m)) ++
      [⟨m, hm⟩] := by decide
  rw [hall k hk, List.map_append, List.map_singleton, concatBytes_append, concatBytes_cons,
    concatBytes_nil, ByteArray.size_append, ByteArray.size_append, ByteArray.size_empty,
    Nat.add_zero]

private theorem tag87SepOffset_succ (coms : Fin 84 → ByteArray) (pub : ByteArray)
    (limits : Fin 9 → ℕ) {k : ℕ} (hk : k < 9) :
    tag87SepOffset coms pub limits ⟨k + 1, by omega⟩ =
      (starOwnerPrefix pub).size + (segwitPushComs coms).size +
        tag87PickPhase.size + (tag87GatesRange limits 0 k).size +
        (tag87GateSegment limits ⟨k, hk⟩).size := by
  simp only [tag87SepOffset, show k + 1 ≠ 0 by omega, ↓reduceIte,
    tag87GatesRange_succ_size limits hk, Nat.add_assoc]

private theorem tag87Pos_lt_38 (i : Fin 9) :
    tag87PosSigma i < 38 ∧ tag87PosT i < 38 ∧ tag87PosA i < 38 ∧ tag87PosB i < 38 := by
  fin_cases i <;> decide

private theorem tag87_stack_lookup_afterPick {P : Stack} (w : List ByteArray) {pos : ℕ}
    (hpos : pos < 38) :
    (P ++ tag87WitAfterPick w)[P.length + 37 - pos]? =
      (tag87BelowAfterPick[pos]?).map (tag87WitOfLab w) := by
  have hidx : P.length + 37 - pos = P.length + (37 - pos) := by omega
  rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hlt : 37 - pos < 38 := by omega
  rw [tag87WitAfterPick_getElem? w hlt, show 37 - (37 - pos) = pos by omega]

private theorem tag87_lookup_sigma {P : Stack} {limits : Fin 9 → ℕ} {i : Fin 9}
    (hP : P.length = tag87GatePool limits i) (w : List ByteArray) :
    (P ++ tag87WitAfterPick w)[tag87GateDepthSigma limits i]? = some (tag87WitSigma w i) := by
  unfold tag87GateDepthSigma
  rw [← hP, tag87_stack_lookup_afterPick w (tag87Pos_lt_38 i).1,
    (tag87BelowAfterPick_positions i).1]
  rfl

private theorem tag87_lookup_T {P : Stack} {limits : Fin 9 → ℕ} {i : Fin 9}
    (hP : P.length = tag87GatePool limits i) (w : List ByteArray) (x : ByteArray) :
    (if tag87GateSigmaFirst limits i then (x :: (P ++ tag87WitAfterPick w))[tag87GateDepthT limits i]?
     else (P ++ tag87WitAfterPick w)[tag87GateDepthT limits i]?) = some (tag87WitT w i) := by
  unfold tag87GateDepthT
  have hpos := (tag87Pos_lt_38 i).2.1
  cases hsf : tag87GateSigmaFirst limits i
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [← hP, tag87_stack_lookup_afterPick w hpos, (tag87BelowAfterPick_positions i).2.1]
    rfl
  · simp only [↓reduceIte]
    have heq : 1 + tag87GatePool limits i + 37 - tag87PosT i =
        (P.length + 37 - tag87PosT i) + 1 := by omega
    rw [heq, List.getElem?_cons_succ, tag87_stack_lookup_afterPick w hpos,
      (tag87BelowAfterPick_positions i).2.1]
    rfl

private theorem tag87_lookup_A {P : Stack} {limits : Fin 9 → ℕ} {i : Fin 9}
    (hP : P.length = tag87GatePool limits i) (w : List ByteArray) (x : ByteArray) :
    (x :: (P ++ tag87WitAfterPick w))[tag87GateDepthA limits i]? = some (tag87WitA w i) := by
  unfold tag87GateDepthA
  have hpos := (tag87Pos_lt_38 i).2.2.1
  have heq : 1 + tag87GatePool limits i + 37 - tag87PosA i =
      (P.length + 37 - tag87PosA i) + 1 := by omega
  rw [heq, List.getElem?_cons_succ, tag87_stack_lookup_afterPick w hpos,
    (tag87BelowAfterPick_positions i).2.2.1]
  rfl

/-- Raw per-gate extraction (before Hub inversion): for each gate `i : Fin 9`, records the
surviving 20-byte pool prefix `P_i` (`P_i.length = tag87GatePool limits i`), the `OP_SIZE OP_PICK`
lookup `pk` against `T_i` at `D_i`, and the `Sigma_i` check against `A_i` at `D_i`. -/
def Tag87RawGateCheck (ops : CryptoOps) (script : ByteArray)
    (coms : Fin 84 → ByteArray) (pub : ByteArray) (limits : Fin 9 → ℕ)
    (w : List ByteArray) (i : Fin 9) : Prop :=
  let sci := script.extract (tag87SepOffset coms pub limits i.castSucc) script.size
  ∃ (P : Stack) (pk : ByteArray),
    P.length = tag87GatePool limits i ∧
    (∀ x ∈ P, x.size = 20) ∧
    (tag87WitT w i ::
      (if tag87GateSigmaFirst limits i then tag87WitSigma w i :: (P ++ tag87WitAfterPick w)
       else P ++ tag87WitAfterPick w))[(tag87WitT w i).size]? = some pk ∧
    checkSig ops .witnessV0 sci (tag87WitT w i) pk = some true ∧
    checkSig ops .witnessV0 sci (tag87WitSigma w i) (tag87WitA w i) = some true

/-- **Raw backward gate inversion for `tag87Script`.** Walks all 9 gate segments of
`tag87GatesFrom limits 0`, verifying that every pool element stays 20 bytes, extracting
`Tag87RawGateCheck` for every `i : Fin 9`, and proving that entering `starHub 0 15 3 pad` the
stack is exactly `tag87WitAfterPick w` at `pb = tag87SepOffset ... (Fin.last 9)`. -/
theorem tag87_gates_inv_raw {coms : Fin 84 → ByteArray} {pub : ByteArray}
    {limits : Fin 9 → ℕ} (hlim : Tag87LimitsValid limits)
    {w : List ByteArray} {P0 : Stack} (hP0len : P0.length = 70)
    (hP0sz : ∀ x ∈ P0, x.size = 20) {n : ℕ} {st' : ExecState}
    (hrun : Runs ops .witnessV0 script (tag87GatesFrom limits 0)
      (mkSt (P0 ++ tag87WitAfterPick w) n
        ((starOwnerPrefix pub).size + (segwitPushComs coms).size +
          tag87PickPhase.size) 0) st') :
    (∃ n' pc', st' = mkSt (tag87WitAfterPick w) n' pc'
      (tag87SepOffset coms pub limits (Fin.last 9))) ∧
    ∀ i : Fin 9, Tag87RawGateCheck ops script coms pub limits w i := by
  rw [tag87GatesFrom_zero_eq] at hrun
  have hpar : ∀ s ∈ (List.finRange 9).map (tag87GateSegment limits), Parses s := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    exact parses_tag87GateSegment hlim i
  let pcBase := (starOwnerPrefix pub).size + (segwitPushComs coms).size + tag87PickPhase.size
  let Inv : ℕ → ExecState → Prop := fun k st =>
    ∃ (hk : k ≤ 9) (n' : ℕ) (Pk : Stack),
      (if h : k = 0 then Pk.length = 70
       else if h9 : k < 9 then Pk.length = tag87GatePool limits ⟨k - 1, by omega⟩
       else Pk = []) ∧
      (∀ x ∈ Pk, x.size = 20) ∧
      st = mkSt (Pk ++ tag87WitAfterPick w) n' (pcBase + (tag87GatesRange limits 0 k).size)
        (tag87SepOffset coms pub limits ⟨k, by omega⟩) ∧
      ∀ j : Fin 9, j.val < k → Tag87RawGateCheck ops script coms pub limits w j
  have hstep : ∀ k (hk : k < ((List.finRange 9).map (tag87GateSegment limits)).length) st1 st2,
      Inv k st1 →
      Runs ops .witnessV0 script (((List.finRange 9).map (tag87GateSegment limits))[k]'hk) st1 st2 →
      Inv (k + 1) st2 := by
    intro k hk st1 st2 ⟨hkh, n1, Pk, hPklen, hPksz, hst1, hch⟩ hr
    subst hst1
    have hk9 : k < 9 := by simpa using hk
    let ik : Fin 9 := ⟨k, hk9⟩
    rw [List.getElem_map, getElem_finRange' hk9] at hr
    have hprevLen : Pk.length = tag87GatePrevPool limits ik := by
      unfold tag87GatePrevPool
      by_cases hk0 : k = 0
      · simp [ik, hk0] at hPklen ⊢; exact hPklen
      · simp [ik, hk0, hk9] at hPklen ⊢; exact hPklen
    have hli := hlim.1 ik
    have hprevEven : tag87GatePrevPool limits ik % 2 = 0 := by
      unfold tag87GatePrevPool
      by_cases hk0 : k = 0
      · simp [ik, hk0]
      · simp [ik, hk0]; exact (hlim.1 ⟨k - 1, by omega⟩).2.1
    have hdrops2 : 2 * tag87GateDrops limits ik =
        tag87GatePrevPool limits ik - tag87GatePool limits ik := by
      unfold tag87GateDrops
      have := hli.1; have := hli.2.1; omega
    have hdrop_le : 2 * tag87GateDrops limits ik ≤ Pk.length := by omega
    have hpar_drop : Parses (segwitDropPool (2 * tag87GateDrops limits ik)) :=
      ⟨_, parse_dropPool _⟩
    have hpar_gate : Parses (starGate (tag87GateSigmaFirst limits ik)
        (tag87GateDepthSigma limits ik) (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)) :=
      parses_starGate hli.2.2.2.1 hli.2.2.2.2.1 hli.2.2.2.2.2
    have hpar_sep : Parses (ByteArray.mk #[OP_CODESEPARATOR]) :=
      parses_ops [OP_CODESEPARATOR] (by decide)
    let P' := Pk.drop (2 * tag87GateDrops limits ik)
    have hP'_len : P'.length = tag87GatePool limits ik := by
      simp only [P', List.length_drop]; omega
    have hP'_sz : ∀ x ∈ P', x.size = 20 := fun x hx => hPksz x (List.mem_of_mem_drop hx)
    have hdrop_eq : (Pk ++ tag87WitAfterPick w).drop (2 * tag87GateDrops limits ik) =
        P' ++ tag87WitAfterPick w :=
      List.drop_append_of_le_length hdrop_le
    by_cases hk8 : k < 8
    · unfold tag87GateSegment at hr
      simp only [hk8, ↓reduceIte] at hr
      rw [Runs.append_iff (hpar_drop.append hpar_gate) hpar_sep] at hr
      obtain ⟨stG, hdg, hsep⟩ := hr
      rw [Runs.append_iff hpar_drop hpar_gate] at hdg
      obtain ⟨stD, hdrop, hgate⟩ := hdg
      obtain ⟨-, rfl⟩ := dropPool87_inv_gen (tag87GateDrops limits ik) hdrop
      rw [hdrop_eq] at hgate
      obtain ⟨Sigma, T, A, pk, hS, hT, hA, hpk, -, hokT, hokS, -, -, rfl⟩ :=
        (runs_starGate_iff hli.2.2.2.1 hli.2.2.2.2.1 hli.2.2.2.2.2).mp hgate
      rw [runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))] at hsep
      simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
        Option.some.injEq, exists_eq_right, step_codesep_iff] at hsep
      obtain ⟨-, -, rfl⟩ := hsep
      rw [tag87_lookup_sigma hP'_len w] at hS; cases hS
      rw [tag87_lookup_T hP'_len w] at hT; cases hT
      rw [tag87_lookup_A hP'_len w] at hA; cases hA
      have hpc_next : pcBase + (tag87GatesRange limits 0 k).size +
          (segwitDropPool (2 * tag87GateDrops limits ik)).size +
          (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
            (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size + 1 =
          pcBase + (tag87GatesRange limits 0 (k + 1)).size := by
        rw [tag87GatesRange_succ_size limits hk9]
        have hseg_sz : (tag87GateSegment limits ⟨k, hk9⟩).size =
            (segwitDropPool (2 * tag87GateDrops limits ik)).size +
            (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
              (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size + 1 := by
          change (tag87GateSegment limits ik).size = _
          unfold tag87GateSegment
          simp only [ik, hk8, ↓reduceIte, ByteArray.size_append]
          rfl
        omega
      refine ⟨hk9, n1 + tag87GateDrops limits ik + 7 + 1, P', ?_, hP'_sz, ?_, ?_⟩
      · simp [show k + 1 < 9 by omega, hP'_len, ik]
      · refine mkSt_eq rfl rfl hpc_next ?_
        rw [hpc_next, tag87SepOffset_succ coms pub limits hk9,
          tag87GatesRange_succ_size limits hk9]
        omega
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact hch j hj
        · obtain rfl : j = ik := Fin.ext hj
          exact ⟨P', pk, hP'_len, hP'_sz, hpk, hokT, hokS⟩
    · have hk_eq8 : k = 8 := by omega
      subst hk_eq8
      unfold tag87GateSegment at hr
      simp only [show ¬ (8 < 8) by omega, ↓reduceIte] at hr
      have hpar_tail : Parses (segwitDropPool (tag87GatePool limits ik)) := ⟨_, parse_dropPool _⟩
      rw [Runs.append_iff ((hpar_drop.append hpar_gate).append hpar_tail) hpar_sep] at hr
      obtain ⟨stT, hdgt, hsep⟩ := hr
      rw [Runs.append_iff (hpar_drop.append hpar_gate) hpar_tail] at hdgt
      obtain ⟨stG, hdg, htail⟩ := hdgt
      rw [Runs.append_iff hpar_drop hpar_gate] at hdg
      obtain ⟨stD, hdrop, hgate⟩ := hdg
      obtain ⟨-, rfl⟩ := dropPool87_inv_gen (tag87GateDrops limits ik) hdrop
      rw [hdrop_eq] at hgate
      obtain ⟨Sigma, T, A, pk, hS, hT, hA, hpk, -, hokT, hokS, -, -, rfl⟩ :=
        (runs_starGate_iff hli.2.2.2.1 hli.2.2.2.2.1 hli.2.2.2.2.2).mp hgate
      have h2half : 2 * (tag87GatePool limits ik / 2) = tag87GatePool limits ik := by
        have := hli.2.1; omega
      rw [← h2half] at htail
      obtain ⟨-, rfl⟩ := dropPool87_inv_gen (tag87GatePool limits ik / 2) htail
      rw [h2half, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append] at hsep
      rw [runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))] at hsep
      simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
        Option.some.injEq, exists_eq_right, step_codesep_iff] at hsep
      obtain ⟨-, -, rfl⟩ := hsep
      rw [tag87_lookup_sigma hP'_len w] at hS; cases hS
      rw [tag87_lookup_T hP'_len w] at hT; cases hT
      rw [tag87_lookup_A hP'_len w] at hA; cases hA
      have hpc_next : pcBase + (tag87GatesRange limits 0 8).size +
          (segwitDropPool (2 * tag87GateDrops limits ik)).size +
          (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
            (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size +
          (segwitDropPool (2 * (tag87GatePool limits ik / 2))).size + 1 =
          pcBase + (tag87GatesRange limits 0 9).size := by
        rw [h2half, tag87GatesRange_succ_size limits hk9]
        have hseg_sz : (tag87GateSegment limits ⟨8, hk9⟩).size =
            (segwitDropPool (2 * tag87GateDrops limits ik)).size +
            (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
              (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size +
            (segwitDropPool (tag87GatePool limits ik)).size + 1 := by
          change (tag87GateSegment limits ik).size = _
          unfold tag87GateSegment
          simp only [ik, show ¬ (8 < 8) by omega, ↓reduceIte, ByteArray.size_append]
          rfl
        omega
      refine ⟨hk9, n1 + tag87GateDrops limits ik + 7 + tag87GatePool limits ik / 2 + 1, [],
        by simp, by simp, ?_, ?_⟩
      · refine mkSt_eq rfl rfl (by rw [h2half] at hpc_next; exact hpc_next) ?_
        rw [h2half] at hpc_next
        rw [hpc_next, tag87SepOffset_succ coms pub limits hk9,
          tag87GatesRange_succ_size limits hk9]
        omega
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact hch j hj
        · obtain rfl : j = ik := Fin.ext hj
          exact ⟨P', pk, hP'_len, hP'_sz, hpk, hokT, hokS⟩
  have key := runs_concat_inv (ops := ops) (ver := .witnessV0) (script := script) hpar Inv hstep
    (mkSt (P0 ++ tag87WitAfterPick w) n pcBase 0) st'
    ⟨Nat.zero_le _, n, P0, by simp [hP0len], hP0sz,
      mkSt_eq rfl rfl (by rw [tag87GatesRange_zero_size]; omega) (by simp [tag87SepOffset]),
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hrun
  simp only [List.length_map, List.length_finRange] at key
  obtain ⟨_, n', P9, hP9, -, hst, hch⟩ := key
  simp only [show (9 : ℕ) ≠ 0 by omega, show ¬ (9 < 9) by omega, ↓reduceDIte] at hP9
  subst hP9
  exact ⟨⟨n', _, hst.trans (mkSt_eq rfl rfl rfl rfl)⟩, fun i => hch i i.isLt⟩

/-- Classification of every label in `tag87BelowAfterPick` (`b < 38`). -/
private theorem tag87BelowAfterPick_classify (b : ℕ) (hb : b < 38) :
    match tag87BelowAfterPick[b]? with
    | some lab =>
      if lab.isPubkey then
        ∃ slot : Tag87PkSlot, slot.pos = b ∧
          ∀ w, tag87WitOfLab w lab = tag87WitPk w slot
      else
        lab = .dummy ∨ lab = .m15 ∨ (∃ j : Fin 9, lab = .sigma j) ∨ (∃ j : Fin 9, lab = .t j)
    | none => False := by
  interval_cases b
  · exact Or.inr (Or.inr (Or.inl ⟨8, rfl⟩))
  · exact ⟨.b 8, rfl, fun _ => rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨7, rfl⟩))
  · exact ⟨.b 7, rfl, fun _ => rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨6, rfl⟩))
  · exact ⟨.b 6, rfl, fun _ => rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨5, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨4, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨3, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨1, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨0, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨1, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨3, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨4, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨5, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨6, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨7, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨8, rfl⟩))
  · exact Or.inr (Or.inl rfl)
  · exact ⟨.b 5, rfl, fun _ => rfl⟩
  · exact ⟨.b 4, rfl, fun _ => rfl⟩
  · exact ⟨.b 3, rfl, fun _ => rfl⟩
  · exact ⟨.b 2, rfl, fun _ => rfl⟩
  · exact ⟨.b 1, rfl, fun _ => rfl⟩
  · exact ⟨.b 0, rfl, fun _ => rfl⟩
  · exact ⟨.a 0, rfl, fun _ => rfl⟩
  · exact ⟨.a 1, rfl, fun _ => rfl⟩
  · exact ⟨.a 2, rfl, fun _ => rfl⟩
  · exact ⟨.a 3, rfl, fun _ => rfl⟩
  · exact ⟨.a 4, rfl, fun _ => rfl⟩
  · exact ⟨.a 5, rfl, fun _ => rfl⟩
  · exact ⟨.a 6, rfl, fun _ => rfl⟩
  · exact ⟨.a 7, rfl, fun _ => rfl⟩
  · exact ⟨.a 8, rfl, fun _ => rfl⟩

private theorem tag87StLenAtSizePick_eq {limits : Fin 9 → ℕ} (hlim : Tag87LimitsValid limits)
    (i : Fin 9) :
    tag87StLenAtSizePick limits i =
      38 + tag87GatePool limits i + (if tag87GateSigmaFirst limits i then 2 else 1) ∧
    tag87StLenAtSizePick limits i = limits i + tag87PosB i + 1 := by
  have hge38 := (hlim.1 i).2.2.1
  have hst : tag87StLenAtSizePick limits i =
      38 + tag87GatePool limits i + (if tag87GateSigmaFirst limits i then 2 else 1) := by
    unfold tag87StLenAtSizePick
    rw [tag87BelowAfterPick_length]
  refine ⟨hst, ?_⟩
  rw [hst]
  unfold tag87GatePool tag87GateSigmaFirst tag87GateRaw
  have hmod : (limits i + tag87PosB i - 38) % 2 = 0 ∨ (limits i + tag87PosB i - 38) % 2 = 1 :=
    Nat.mod_two_eq_zero_or_one _
  rcases hmod with hm | hm <;> simp [hm] <;> omega

/-- **Dead-zone `[64..=73]` exclusion & unique pubkey-slot classification at gate `i`:**
combining `Tag87RawGateCheck` with `Tag87HubChecks` and zero dead-zone hits proves:
* `9 ≤ |T_i| ≤ 63` (dead-zone `[64..=73]` excluded!), and
* `T_i` verifies against a unique `slot : Tag87PkSlot` at exact depth
  `|T_i| = tag87SlotDepth limits i slot`. -/
theorem tag87_gate_classify {coms : Fin 84 → ByteArray} {pub : ByteArray}
    {limits : Fin 9 → ℕ} (hlim : Tag87LimitsValid limits)
    {i : Fin 9} (hdz : tag87GateDeadZoneHits limits i = 0)
    {w : List ByteArray}
    (hraw : Tag87RawGateCheck ops script coms pub limits w i)
    (hhub : Tag87HubChecks ops script coms pub limits w) :
    ∃ slot : Tag87PkSlot, Tag87GateChecks ops script coms pub limits w i slot := by
  obtain ⟨P, pk, hPlen, hPsz, hpk, hokT, hokS⟩ := hraw
  obtain ⟨⟨rsvT, hderT⟩, hvalidPk⟩ := checkSig_true_parse hokT
  have hge9 : 9 ≤ (tag87WitT w i).size := parseStrictDER_size_ge hderT
  have hle73 : (tag87WitT w i).size ≤ 73 := parseStrictDER_size_le hderT
  set S_sp := tag87WitT w i ::
    (if tag87GateSigmaFirst limits i then tag87WitSigma w i :: (P ++ tag87WitAfterPick w)
     else P ++ tag87WitAfterPick w)
  have hstEq := tag87StLenAtSizePick_eq hlim i
  have hSlen : S_sp.length = tag87StLenAtSizePick limits i := by
    rw [hstEq.1]
    cases hsf : tag87GateSigmaFirst limits i <;>
      simp [S_sp, hsf, hPlen, tag87WitAfterPick_length] <;> omega
  have hTlt : (tag87WitT w i).size < S_sp.length := by
    by_contra hge
    have hnone := List.getElem?_eq_none (by omega : S_sp.length ≤ (tag87WitT w i).size)
    rw [hnone] at hpk; cases hpk
  set hdrLen := if tag87GateSigmaFirst limits i then 2 else 1
  have hgeHdrPool : hdrLen + P.length ≤ (tag87WitT w i).size := by
    by_contra hlt
    have hmemP : pk ∈ P := by
      cases hsf : tag87GateSigmaFirst limits i
      · simp only [hdrLen, hsf, Bool.false_eq_true, ↓reduceIte] at hlt
        simp only [S_sp, hsf, Bool.false_eq_true, ↓reduceIte] at hpk
        have hpos : (tag87WitT w i).size = ((tag87WitT w i).size - 1) + 1 := by omega
        rw [hpos, List.getElem?_cons_succ, List.getElem?_append_left (by omega)] at hpk
        exact List.mem_of_getElem? hpk
      · simp only [hdrLen, hsf, ↓reduceIte] at hlt
        simp only [S_sp, hsf, ↓reduceIte] at hpk
        have hpos : (tag87WitT w i).size = ((tag87WitT w i).size - 2) + 2 := by omega
        rw [hpos, List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_append_left (by omega)] at hpk
        exact List.mem_of_getElem? hpk
    have h20 : pk.size = 20 := hPsz pk hmemP
    have hfalse := isValidPubkey_eq_false_of_size_20 h20
    rw [hfalse] at hvalidPk; cases hvalidPk
  let afterIdx : ℕ := (tag87WitT w i).size - (hdrLen + P.length)
  have hTlt' : (tag87WitT w i).size < 38 + P.length + hdrLen := by
    rw [hSlen, hstEq.1, ← hPlen] at hTlt; exact hTlt
  have haLt : afterIdx < 38 := by dsimp only [afterIdx]; omega
  have hpk_after : (tag87WitAfterPick w)[afterIdx]? = some pk := by
    dsimp only [afterIdx, hdrLen] at hgeHdrPool ⊢
    cases hsf : tag87GateSigmaFirst limits i
    · simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hgeHdrPool ⊢
      simp only [S_sp, hsf, Bool.false_eq_true, ↓reduceIte] at hpk
      have hpos : (tag87WitT w i).size = (P.length + ((tag87WitT w i).size - (1 + P.length))) + 1 := by
        omega
      rw [hpos, List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at hpk
      exact hpk
    · simp only [hsf, ↓reduceIte] at hgeHdrPool ⊢
      simp only [S_sp, hsf, ↓reduceIte] at hpk
      have hpos : (tag87WitT w i).size = (P.length + ((tag87WitT w i).size - (2 + P.length))) + 2 := by
        omega
      rw [hpos, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hpk
      exact hpk
  let bottomIdx : ℕ := 37 - afterIdx
  have hbLt : bottomIdx < 38 := by dsimp only [bottomIdx]; omega
  have hbot_eq : bottomIdx = tag87StLenAtSizePick limits i - 1 - (tag87WitT w i).size := by
    rw [hstEq.1]
    dsimp only [bottomIdx, afterIdx, hdrLen] at hgeHdrPool ⊢
    rw [hSlen, hstEq.1] at hTlt
    cases hsf : tag87GateSigmaFirst limits i <;>
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hTlt hgeHdrPool ⊢ <;> omega
  rw [tag87WitAfterPick_getElem? w haLt] at hpk_after
  change (tag87BelowAfterPick[bottomIdx]?).map (tag87WitOfLab w) = some pk at hpk_after
  have hcls := tag87BelowAfterPick_classify bottomIdx hbLt
  cases hlab : tag87BelowAfterPick[bottomIdx]? with
  | none => rw [hlab] at hcls; exact False.elim hcls
  | some lab =>
    rw [hlab] at hpk_after hcls
    dsimp only at hcls
    simp only [Option.map_some, Option.some.injEq] at hpk_after
    cases hispk : lab.isPubkey with
    | false =>
      rw [hispk] at hcls
      simp only [Bool.false_eq_true, ↓reduceIte] at hcls
      obtain ⟨hm15, hdummy, hhubSigs⟩ := hhub
      have hfalse : isValidPubkey pk = false := by
        rw [← hpk_after]
        rcases hcls with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact isValidPubkey_eq_false_of_size_ne (by simp [tag87WitOfLab]; omega)
            (by simp [tag87WitOfLab]; omega)
        · have h4 := decodeNum_size_le_four hm15
          exact isValidPubkey_eq_false_of_size_ne (by simp [tag87WitOfLab]; omega)
            (by simp [tag87WitOfLab]; omega)
        · exact isValidPubkey_eq_false_of_parseStrictDER
            (checkSig_true_parse (hhubSigs j).2).1.choose_spec
        · exact isValidPubkey_eq_false_of_parseStrictDER
            (checkSig_true_parse (hhubSigs j).1).1.choose_spec
      rw [hfalse] at hvalidPk; cases hvalidPk
    | true =>
      rw [hispk] at hcls
      simp only [↓reduceIte] at hcls
      obtain ⟨slot, hpos, hwit⟩ := hcls
      have hisPkDepth : tag87IsPkDepth limits i (tag87WitT w i).size = true := by
        unfold tag87IsPkDepth
        have hlt' : (tag87WitT w i).size < tag87StLenAtSizePick limits i := by
          rw [← hSlen]; exact hTlt
        simp only [hlt', ↓reduceIte, ← hbot_eq, hlab, hispk]
      have hle63 : (tag87WitT w i).size ≤ 63 := by
        by_contra hgt
        have hf := tag87IsPkDepth_eq_false_in_deadZone hdz (tag87WitT w i).size (by omega) hle73
        rw [hf] at hisPkDepth; cases hisPkDepth
      have hdepth_eq : (tag87WitT w i).size = tag87SlotDepth limits i slot := by
        unfold tag87SlotDepth
        rw [hpos, hbot_eq, hstEq.2]
        have hlt' : (tag87WitT w i).size < limits i + tag87PosB i + 1 := by
          rw [← hstEq.2, ← hSlen]; exact hTlt
        omega
      rw [hwit w] at hpk_after
      subst hpk_after
      exact ⟨slot, hge9, hle63, hdepth_eq, hokT, hokS⟩

/-- **Forward gate execution for completeness (honest matched `slot = .b i`, `|T_i| = limits i`).** -/
theorem tag87_gates_run {coms : Fin 84 → ByteArray} {pub : ByteArray}
    {limits : Fin 9 → ℕ} (hlim : Tag87LimitsValid limits)
    {w : List ByteArray} {P0 : Stack} (hP0len : P0.length = 70) {n : ℕ}
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops script coms pub limits w i (.b i))
    (hn : n + 107 ≤ MAX_OPS) :
    ∃ pc', Runs ops .witnessV0 script (tag87GatesFrom limits 0)
      (mkSt (P0 ++ tag87WitAfterPick w) n
        ((starOwnerPrefix pub).size + (segwitPushComs coms).size +
          tag87PickPhase.size) 0)
      (mkSt (tag87WitAfterPick w) (n + 107) pc'
        (tag87SepOffset coms pub limits (Fin.last 9))) := by
  rw [tag87GatesFrom_zero_eq]
  have hpar : ∀ s ∈ (List.finRange 9).map (tag87GateSegment limits), Parses s := by
    intro s hs; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs; exact parses_tag87GateSegment hlim i
  let pcBase := (starOwnerPrefix pub).size + (segwitPushComs coms).size + tag87PickPhase.size
  let remPool : ℕ → ℕ := fun k =>
    if h0 : k = 0 then 70
    else if h9 : k < 9 then tag87GatePool limits ⟨k - 1, by omega⟩
    else 0
  have hrem_even : ∀ k ≤ 9, remPool k % 2 = 0 := by
    intro k hk
    dsimp only [remPool]
    split_ifs with h0 h9
    · decide
    · exact (hlim.1 ⟨k - 1, by omega⟩).2.1
    · decide
  have hrem_le : ∀ k ≤ 9, remPool k ≤ 70 := by
    intro k
    induction k with
    | zero => intro _; simp [remPool]
    | succ k ih =>
      intro hk
      by_cases hk8 : k + 1 < 9
      · dsimp only [remPool]
        simp only [show k + 1 ≠ 0 by omega, hk8, ↓reduceDIte, Nat.add_sub_cancel]
        have hle := (hlim.1 ⟨k, by omega⟩).1
        have hprev : tag87GatePrevPool limits ⟨k, by omega⟩ = remPool k := by
          unfold tag87GatePrevPool; dsimp only [remPool]
          by_cases hk0 : k = 0
          · simp [hk0]
          · simp [hk0, show k < 9 by omega]
        rw [hprev] at hle
        exact hle.trans (ih (by omega))
      · dsimp only [remPool]
        simp [hk8]
  let opsAt : ℕ → ℕ := fun k => n + 8 * k + (70 - remPool k) / 2
  let Inv : ℕ → ExecState → Prop := fun k st =>
    ∃ (hk : k ≤ 9) (Pk : Stack),
      Pk.length = remPool k ∧
      st = mkSt (Pk ++ tag87WitAfterPick w) (opsAt k) (pcBase + (tag87GatesRange limits 0 k).size)
        (tag87SepOffset coms pub limits ⟨k, by omega⟩)
  have hstep : ∀ k (hk : k < ((List.finRange 9).map (tag87GateSegment limits)).length) st,
      Inv k st →
      ∃ st', Runs ops .witnessV0 script
        (((List.finRange 9).map (tag87GateSegment limits))[k]'hk) st st' ∧ Inv (k + 1) st' := by
    intro k hk st ⟨hkh, Pk, hPklen, hst⟩
    subst hst
    have hk9 : k < 9 := by simpa using hk
    let ik : Fin 9 := ⟨k, hk9⟩
    rw [List.getElem_map, getElem_finRange' hk9]
    have hprev_eq : tag87GatePrevPool limits ik = remPool k := by
      unfold tag87GatePrevPool; dsimp only [remPool]
      by_cases hk0 : k = 0
      · simp [ik, hk0]
      · simp [ik, hk0, hk9]
    have hli := hlim.1 ik
    have hremk_even := hrem_even k (by omega)
    have hremk_le := hrem_le k (by omega)
    have hdrops2 : 2 * tag87GateDrops limits ik = remPool k - tag87GatePool limits ik := by
      unfold tag87GateDrops; rw [hprev_eq]; have := hli.1; have := hli.2.1; omega
    have hle_rem : tag87GatePool limits ik ≤ remPool k := by rw [← hprev_eq]; exact hli.1
    set Ppre := Pk.take (2 * tag87GateDrops limits ik)
    set P' := Pk.drop (2 * tag87GateDrops limits ik)
    have hPk_split : Pk = Ppre ++ P' := (List.take_append_drop _ _).symm
    have hPpre_len : Ppre.length = 2 * tag87GateDrops limits ik := by
      simp only [Ppre, List.length_take]; omega
    have hP'_len : P'.length = tag87GatePool limits ik := by
      simp only [P', List.length_drop]; omega
    obtain ⟨hT9, hT63, hTsz, hokT, hokS⟩ := hgates ik
    rw [tag87SlotDepth_self] at hTsz
    have hpk_lookup :
        (tag87WitT w ik ::
          (if tag87GateSigmaFirst limits ik then tag87WitSigma w ik :: (P' ++ tag87WitAfterPick w)
           else P' ++ tag87WitAfterPick w))[(tag87WitT w ik).size]? = some (tag87WitPk w (.b ik)) := by
      rw [hTsz]
      have hstEq := tag87StLenAtSizePick_eq hlim ik
      have hposB := (tag87Pos_lt_38 ik).2.2.2
      have hge38 := hli.2.2.1
      cases hsf : tag87GateSigmaFirst limits ik
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlim_eq : limits ik = (P'.length + 37 - tag87PosB ik) + 1 := by
          have := hstEq.1.symm.trans hstEq.2
          simp only [hsf, Bool.false_eq_true, ↓reduceIte] at this
          omega
        rw [hlim_eq, List.getElem?_cons_succ, tag87_stack_lookup_afterPick w hposB,
          (tag87BelowAfterPick_positions ik).2.2.2]
        rfl
      · simp only [↓reduceIte]
        have hlim_eq : limits ik = (P'.length + 37 - tag87PosB ik) + 2 := by
          have := hstEq.1.symm.trans hstEq.2
          simp only [hsf, ↓reduceIte] at this
          omega
        rw [hlim_eq, List.getElem?_cons_succ, List.getElem?_cons_succ,
          tag87_stack_lookup_afterPick w hposB, (tag87BelowAfterPick_positions ik).2.2.2]
        rfl
    have hpar_drop : Parses (segwitDropPool (2 * tag87GateDrops limits ik)) :=
      ⟨_, parse_dropPool _⟩
    have hpar_gate : Parses (starGate (tag87GateSigmaFirst limits ik)
        (tag87GateDepthSigma limits ik) (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)) :=
      parses_starGate hli.2.2.2.1 hli.2.2.2.2.1 hli.2.2.2.2.2
    have hpar_sep : Parses (ByteArray.mk #[OP_CODESEPARATOR]) :=
      parses_ops [OP_CODESEPARATOR] (by decide)
    have hdrop_run : Runs ops .witnessV0 script (segwitDropPool (2 * tag87GateDrops limits ik))
        (mkSt (Pk ++ tag87WitAfterPick w) (opsAt k) (pcBase + (tag87GatesRange limits 0 k).size)
          (tag87SepOffset coms pub limits ⟨k, by omega⟩))
        (mkSt (P' ++ tag87WitAfterPick w) (opsAt k + tag87GateDrops limits ik)
          (pcBase + (tag87GatesRange limits 0 k).size +
            (segwitDropPool (2 * tag87GateDrops limits ik)).size)
          (tag87SepOffset coms pub limits ⟨k, by omega⟩)) := by
      rw [hPk_split, List.append_assoc]
      refine dropPool87_run_gen (tag87GateDrops limits ik) hPpre_len ?_ ?_
      · dsimp only [opsAt]; omega
      · simp only [List.length_append, hPpre_len, hP'_len, tag87WitAfterPick_length, MAX_STACK]
        omega
    have hgate_run : Runs ops .witnessV0 script
        (starGate (tag87GateSigmaFirst limits ik)
          (tag87GateDepthSigma limits ik) (tag87GateDepthT limits ik) (tag87GateDepthA limits ik))
        (mkSt (P' ++ tag87WitAfterPick w) (opsAt k + tag87GateDrops limits ik)
          (pcBase + (tag87GatesRange limits 0 k).size +
            (segwitDropPool (2 * tag87GateDrops limits ik)).size)
          (tag87SepOffset coms pub limits ⟨k, by omega⟩))
        (mkSt (P' ++ tag87WitAfterPick w) (opsAt k + tag87GateDrops limits ik + 7)
          (pcBase + (tag87GatesRange limits 0 k).size +
            (segwitDropPool (2 * tag87GateDrops limits ik)).size +
            (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
              (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size)
          (tag87SepOffset coms pub limits ⟨k, by omega⟩)) := by
      apply (runs_starGate_iff hli.2.2.2.1 hli.2.2.2.2.1 hli.2.2.2.2.2).mpr
      refine ⟨tag87WitSigma w ik, tag87WitT w ik, tag87WitA w ik, tag87WitPk w (.b ik),
        tag87_lookup_sigma hP'_len w, tag87_lookup_T hP'_len w _, tag87_lookup_A hP'_len w _,
        hpk_lookup, by omega, hokT, hokS, ?_, ?_, rfl⟩
      · dsimp only [opsAt]; omega
      · simp only [List.length_append, hP'_len, tag87WitAfterPick_length, MAX_STACK]
        split_ifs <;> omega
    by_cases hk8 : k < 8
    · unfold tag87GateSegment
      simp only [hk8, ↓reduceIte]
      have hrem_next : remPool (k + 1) = tag87GatePool limits ik := by
        dsimp only [remPool]
        simp [show k + 1 < 9 by omega, ik]
      have hops_next : opsAt k + tag87GateDrops limits ik + 7 + 1 = opsAt (k + 1) := by
        dsimp only [opsAt]
        rw [hrem_next]
        have := hli.2.1; omega
      have hpc_next : pcBase + (tag87GatesRange limits 0 k).size +
          (segwitDropPool (2 * tag87GateDrops limits ik)).size +
          (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
            (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size + 1 =
          pcBase + (tag87GatesRange limits 0 (k + 1)).size := by
        rw [tag87GatesRange_succ_size limits hk9]
        have hseg_sz : (tag87GateSegment limits ⟨k, hk9⟩).size =
            (segwitDropPool (2 * tag87GateDrops limits ik)).size +
            (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
              (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size + 1 := by
          change (tag87GateSegment limits ik).size = _
          unfold tag87GateSegment
          simp only [ik, hk8, ↓reduceIte, ByteArray.size_append]
          rfl
        omega
      have hsep_run : Runs ops .witnessV0 script (ByteArray.mk #[OP_CODESEPARATOR])
          (mkSt (P' ++ tag87WitAfterPick w) (opsAt k + tag87GateDrops limits ik + 7)
            (pcBase + (tag87GatesRange limits 0 k).size +
              (segwitDropPool (2 * tag87GateDrops limits ik)).size +
              (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
                (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size)
            (tag87SepOffset coms pub limits ⟨k, by omega⟩))
          (mkSt (P' ++ tag87WitAfterPick w) (opsAt (k + 1))
            (pcBase + (tag87GatesRange limits 0 (k + 1)).size)
            (tag87SepOffset coms pub limits ⟨k + 1, by omega⟩)) := by
        rw [runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))]
        simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
          Option.some.injEq, exists_eq_right, step_codesep_iff]
        refine ⟨by dsimp only [opsAt] at hops_next ⊢; omega,
          by simp only [List.length_append, hP'_len, tag87WitAfterPick_length, MAX_STACK]; omega, ?_⟩
        refine mkSt_eq rfl hops_next.symm hpc_next.symm ?_
        rw [hpc_next, tag87SepOffset_succ coms pub limits hk9,
          tag87GatesRange_succ_size limits hk9]
        omega
      refine ⟨_, (Runs.append_iff (hpar_drop.append hpar_gate) hpar_sep).mpr
        ⟨_, (Runs.append_iff hpar_drop hpar_gate).mpr ⟨_, hdrop_run, hgate_run⟩, hsep_run⟩,
        hk9, P', by rw [hrem_next, hP'_len], rfl⟩
    · have hk_eq8 : k = 8 := by omega
      subst hk_eq8
      unfold tag87GateSegment
      simp only [show ¬ (8 < 8) by omega, ↓reduceIte]
      have h2half : 2 * (tag87GatePool limits ik / 2) = tag87GatePool limits ik := by
        have := hli.2.1; omega
      have hrem9 : remPool 9 = 0 := by simp [remPool]
      have hpar_tail : Parses (segwitDropPool (tag87GatePool limits ik)) := ⟨_, parse_dropPool _⟩
      have htail_run : Runs ops .witnessV0 script (segwitDropPool (tag87GatePool limits ik))
          (mkSt (P' ++ tag87WitAfterPick w) (opsAt 8 + tag87GateDrops limits ik + 7)
            (pcBase + (tag87GatesRange limits 0 8).size +
              (segwitDropPool (2 * tag87GateDrops limits ik)).size +
              (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
                (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size)
            (tag87SepOffset coms pub limits ⟨8, by omega⟩))
          (mkSt (tag87WitAfterPick w) (opsAt 8 + tag87GateDrops limits ik + 7 + tag87GatePool limits ik / 2)
            (pcBase + (tag87GatesRange limits 0 8).size +
              (segwitDropPool (2 * tag87GateDrops limits ik)).size +
              (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
                (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size +
              (segwitDropPool (tag87GatePool limits ik)).size)
            (tag87SepOffset coms pub limits ⟨8, by omega⟩)) := by
        rw [← h2half, Nat.mul_div_cancel_left _ (by decide)]
        refine dropPool87_run_gen (tag87GatePool limits ik / 2) (P := P') (by omega) ?_ ?_
        · dsimp only [opsAt]; have := hli.2.1; omega
        · simp only [List.length_append, hP'_len, tag87WitAfterPick_length, MAX_STACK]; omega
      have hops_next : opsAt 8 + tag87GateDrops limits ik + 7 + tag87GatePool limits ik / 2 + 1 =
          opsAt 9 := by
        dsimp only [opsAt]
        rw [hrem9]
        have := hli.2.1; omega
      have hpc_next : pcBase + (tag87GatesRange limits 0 8).size +
          (segwitDropPool (2 * tag87GateDrops limits ik)).size +
          (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
            (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size +
          (segwitDropPool (tag87GatePool limits ik)).size + 1 =
          pcBase + (tag87GatesRange limits 0 9).size := by
        rw [tag87GatesRange_succ_size limits hk9]
        have hseg_sz : (tag87GateSegment limits ⟨8, hk9⟩).size =
            (segwitDropPool (2 * tag87GateDrops limits ik)).size +
            (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
              (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size +
            (segwitDropPool (tag87GatePool limits ik)).size + 1 := by
          change (tag87GateSegment limits ik).size = _
          unfold tag87GateSegment
          simp only [ik, show ¬ (8 < 8) by omega, ↓reduceIte, ByteArray.size_append]
          rfl
        omega
      have hsep_run : Runs ops .witnessV0 script (ByteArray.mk #[OP_CODESEPARATOR])
          (mkSt (tag87WitAfterPick w)
            (opsAt 8 + tag87GateDrops limits ik + 7 + tag87GatePool limits ik / 2)
            (pcBase + (tag87GatesRange limits 0 8).size +
              (segwitDropPool (2 * tag87GateDrops limits ik)).size +
              (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
                (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size +
              (segwitDropPool (tag87GatePool limits ik)).size)
            (tag87SepOffset coms pub limits ⟨8, by omega⟩))
          (mkSt (tag87WitAfterPick w) (opsAt 9)
            (pcBase + (tag87GatesRange limits 0 9).size)
            (tag87SepOffset coms pub limits ⟨9, by omega⟩)) := by
        rw [runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))]
        simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
          Option.some.injEq, exists_eq_right, step_codesep_iff]
        refine ⟨by dsimp only [opsAt] at hops_next ⊢; rw [hrem9] at hops_next; omega,
          by simp only [tag87WitAfterPick_length, MAX_STACK]; decide, ?_⟩
        refine mkSt_eq rfl hops_next.symm hpc_next.symm ?_
        rw [hpc_next, tag87SepOffset_succ coms pub limits hk9,
          tag87GatesRange_succ_size limits hk9]
        omega
      refine ⟨_, (Runs.append_iff ((hpar_drop.append hpar_gate).append hpar_tail) hpar_sep).mpr
        ⟨_, (Runs.append_iff (hpar_drop.append hpar_gate) hpar_tail).mpr
          ⟨_, (Runs.append_iff hpar_drop hpar_gate).mpr ⟨_, hdrop_run, hgate_run⟩, htail_run⟩,
          hsep_run⟩,
        hk9, [], by simp [hrem9], rfl⟩
  have hinit : Inv 0 (mkSt (P0 ++ tag87WitAfterPick w) n pcBase 0) :=
    ⟨Nat.zero_le _, P0, by simp [remPool, hP0len],
      mkSt_eq rfl (by simp [opsAt, remPool]) (by rw [tag87GatesRange_zero_size]; omega)
        (by simp [tag87SepOffset])⟩
  obtain ⟨st', hrun, hI⟩ := runs_concat_run (ops := ops) (ver := .witnessV0) (script := script)
    hpar Inv hstep _ hinit
  simp only [List.length_map, List.length_finRange] at hI
  obtain ⟨_, P9, hP9len, hst⟩ := hI
  have hP9nil : P9 = [] := List.eq_nil_of_length_eq_zero (by simpa [remPool] using hP9len)
  subst hP9nil
  have hops9 : opsAt 9 = n + 107 := by
    simp only [opsAt, remPool, show (9 : ℕ) ≠ 0 by decide, show ¬ (9 < 9) by decide, ↓reduceDIte]
  rw [hops9, List.nil_append] at hst
  exact ⟨_, hst ▸ hrun⟩

end GateChecks87

/-! ## Section 2: 9-Spoke Star Peeling & Cross-Key All-18-Key Secp256k1 Bounds -/

section StarPeel9

variable {q : ℕ} [Fact q.Prime]

private def unsplitStar9 (z9 : ZMod q) (spokes : Fin 9 → ZMod q) : Fin 10 → ZMod q :=
  Fin.snoc spokes z9

omit [Fact q.Prime] in
private theorem unsplitStar9_eq (z : Fin 10 → ZMod q) :
    unsplitStar9 (z (Fin.last 9)) (fun i : Fin 9 => z i.castSucc) = z := by
  funext k
  refine Fin.lastCases ?_ ?_ k
  · exact Fin.snoc_last _ _
  · intro i; exact Fin.snoc_castSucc _ _ i

open scoped Classical in
theorem card_star9_main (U : Fin 9 → ZMod q → Finset (ZMod q)) (u : Fin 9 → ℕ)
    (hU : ∀ i z9, (U i z9).card ≤ u i) :
    (univ.filter fun z : Fin 10 → ZMod q =>
      ∀ i : Fin 9, z i.castSucc ∈ U i (z (Fin.last 9))).card
      ≤ q * ∏ i : Fin 9, u i := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set S := univ.filter fun z : Fin 10 → ZMod q =>
    ∀ i : Fin 9, z i.castSucc ∈ U i (z (Fin.last 9))
  have hsub : S ⊆ (univ : Finset (ZMod q)).biUnion fun z9 =>
      (Fintype.piFinset fun i : Fin 9 => U i z9).image (unsplitStar9 z9) := by
    intro z hz
    have hmem := (mem_filter.mp hz).2
    rw [mem_biUnion]
    refine ⟨z (Fin.last 9), mem_univ _, mem_image.mpr ⟨fun i => z i.castSucc, ?_, unsplitStar9_eq z⟩⟩
    exact Fintype.mem_piFinset.mpr hmem
  calc S.card
      ≤ ∑ z9 : ZMod q, ((Fintype.piFinset fun i : Fin 9 => U i z9).image (unsplitStar9 z9)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _z9 : ZMod q, ∏ i : Fin 9, u i :=
        sum_le_sum fun z9 _ => card_image_le.trans (by
          rw [Fintype.card_piFinset]; exact Finset.prod_le_prod fun i _ => hU i z9)
    _ = q * ∏ i : Fin 9, u i := by
        rw [sum_const, card_univ, ZMod.card, smul_eq_mul]

open scoped Classical in
theorem card_star9_exc_step (π : Fin 9 ≃ Fin 9)
    (U : Fin 9 → ZMod q → Finset (ZMod q)) (E : Fin 9 → Finset (ZMod q × ZMod q))
    (u : Fin 9 → ℕ) (e : Fin 9 → ℕ)
    (hU : ∀ i z9, (U i z9).card ≤ u i) (hE : ∀ i, (E i).card ≤ e i) (k : Fin 9) :
    (univ.filter fun z : Fin 10 → ZMod q =>
      (∀ m : Fin 9, m < k → z (π m).castSucc ∈ U (π m) (z (Fin.last 9))) ∧
      (z (Fin.last 9), z (π k).castSucc) ∈ E (π k)).card
      ≤ (∏ m : Fin 9, if m < k then u (π m) else 1) * e (π k) * q ^ (8 - k.val) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set S := univ.filter fun z : Fin 10 → ZMod q =>
    (∀ m : Fin 9, m < k → z (π m).castSucc ∈ U (π m) (z (Fin.last 9))) ∧
    (z (Fin.last 9), z (π k).castSucc) ∈ E (π k)
  let box : (ZMod q × ZMod q) → Fin 9 → Finset (ZMod q) := fun p m =>
    if m < k then U (π m) p.1 else if m = k then {p.2} else univ
  let recon : (ZMod q × ZMod q) → (Fin 9 → ZMod q) → (Fin 10 → ZMod q) :=
    fun p v => unsplitStar9 p.1 (fun i => v (π.symm i))
  have hsub : S ⊆ (E (π k)).biUnion fun p => (Fintype.piFinset (box p)).image (recon p) := by
    intro z hz
    obtain ⟨hprev, hEk⟩ := (mem_filter.mp hz).2
    rw [mem_biUnion]
    refine ⟨(z (Fin.last 9), z (π k).castSucc), hEk, mem_image.mpr ⟨fun m => z (π m).castSucc, ?_, ?_⟩⟩
    · rw [Fintype.mem_piFinset]
      intro m; dsimp only [box]
      split_ifs with hlt heq
      · exact hprev m hlt
      · subst heq; exact mem_singleton_self _
      · exact mem_univ _
    · dsimp only [recon]
      have hsp : (fun i : Fin 9 => z (π (π.symm i)).castSucc) = fun i : Fin 9 => z i.castSucc := by
        funext i; simp
      rw [hsp, unsplitStar9_eq]
  have hbox_card : ∀ p : ZMod q × ZMod q,
      (Fintype.piFinset (box p)).card ≤
        (∏ m : Fin 9, if m < k then u (π m) else 1) * q ^ (8 - k.val) := by
    intro p
    rw [Fintype.card_piFinset]
    have hle : ∀ m : Fin 9, (box p m).card ≤
        (if m < k then u (π m) else 1) * (if k < m then q else 1) := by
      intro m; dsimp only [box]
      by_cases hlt : m < k
      · have hnot : ¬ k < m := not_lt.mpr (le_of_lt hlt)
        simp only [hlt, hnot, ↓reduceIte, mul_one]; exact hU (π m) p.1
      · by_cases heq : m = k
        · subst heq; simp
        · have hgt : k < m := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          simp only [hlt, heq, hgt, ↓reduceIte, one_mul, card_univ, ZMod.card, le_refl]
    calc ∏ m : Fin 9, (box p m).card
        ≤ ∏ m : Fin 9, ((if m < k then u (π m) else 1) * (if k < m then q else 1)) :=
          Finset.prod_le_prod fun m _ => hle m
      _ = (∏ m : Fin 9, if m < k then u (π m) else 1) * (∏ m : Fin 9, if k < m then q else 1) :=
          Finset.prod_mul_distrib
      _ = (∏ m : Fin 9, if m < k then u (π m) else 1) * q ^ (8 - k.val) := by
          congr 1
          rw [← Finset.prod_filter, Finset.prod_const]
          congr 1
          have hcard : (univ.filter fun m : Fin 9 => k < m).card = 8 - k.val := by
            fin_cases k <;> decide
          exact hcard
  calc S.card
      ≤ ∑ p ∈ E (π k), ((Fintype.piFinset (box p)).image (recon p)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ E (π k), (∏ m : Fin 9, if m < k then u (π m) else 1) * q ^ (8 - k.val) :=
        sum_le_sum fun p _ => card_image_le.trans (hbox_card p)
    _ = (E (π k)).card * ((∏ m : Fin 9, if m < k then u (π m) else 1) * q ^ (8 - k.val)) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ e (π k) * ((∏ m : Fin 9, if m < k then u (π m) else 1) * q ^ (8 - k.val)) :=
        Nat.mul_le_mul_right _ (hE (π k))
    _ = (∏ m : Fin 9, if m < k then u (π m) else 1) * e (π k) * q ^ (8 - k.val) := by ring

open scoped Classical in
theorem star9_peel_bound (π : Fin 9 ≃ Fin 9)
    (U : Fin 9 → ZMod q → Finset (ZMod q)) (E : Fin 9 → Finset (ZMod q × ZMod q))
    (u : Fin 9 → ℕ) (e : Fin 9 → ℕ)
    (hU : ∀ i z9, (U i z9).card ≤ u i) (hE : ∀ i, (E i).card ≤ e i) :
    (univ.filter fun z : Fin 10 → ZMod q =>
      ∀ i : Fin 9, z i.castSucc ∈ U i (z (Fin.last 9)) ∨
        (z (Fin.last 9), z i.castSucc) ∈ E i).card
      ≤ q * (∏ i : Fin 9, u i) +
        ∑ k : Fin 9, (∏ m : Fin 9, if m < k then u (π m) else 1) * e (π k) * q ^ (8 - k.val) := by
  set S := univ.filter fun z : Fin 10 → ZMod q =>
    ∀ i : Fin 9, z i.castSucc ∈ U i (z (Fin.last 9)) ∨
      (z (Fin.last 9), z i.castSucc) ∈ E i
  set SMain := univ.filter fun z : Fin 10 → ZMod q =>
    ∀ i : Fin 9, z i.castSucc ∈ U i (z (Fin.last 9))
  let SExc : Fin 9 → Finset (Fin 10 → ZMod q) := fun k =>
    univ.filter fun z : Fin 10 → ZMod q =>
      (∀ m : Fin 9, m < k → z (π m).castSucc ∈ U (π m) (z (Fin.last 9))) ∧
      (z (Fin.last 9), z (π k).castSucc) ∈ E (π k)
  have hsub : S ⊆ SMain ∪ univ.biUnion SExc := by
    intro z hz
    have hall := (mem_filter.mp hz).2
    rw [mem_union]
    by_cases hm : ∀ k : Fin 9, z (π k).castSucc ∈ U (π k) (z (Fin.last 9))
    · left; rw [mem_filter]; refine ⟨mem_univ _, fun i => ?_⟩; simpa using hm (π.symm i)
    · right
      push Not at hm
      set bad := univ.filter fun k : Fin 9 => z (π k).castSucc ∉ U (π k) (z (Fin.last 9))
      have hne : bad.Nonempty := by
        obtain ⟨k, hk⟩ := hm; exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
      let k0 := bad.min' hne
      have hk0_mem : k0 ∈ bad := min'_mem bad hne
      have hk0_notU : z (π k0).castSucc ∉ U (π k0) (z (Fin.last 9)) := (mem_filter.mp hk0_mem).2
      have hk0_E : (z (Fin.last 9), z (π k0).castSucc) ∈ E (π k0) :=
        (hall (π k0)).resolve_left hk0_notU
      have hprev : ∀ m : Fin 9, m < k0 → z (π m).castSucc ∈ U (π m) (z (Fin.last 9)) := by
        intro m hm'
        by_contra hnot
        exact not_le_of_gt hm' (min'_le bad m (mem_filter.mpr ⟨mem_univ _, hnot⟩))
      rw [mem_biUnion]
      exact ⟨k0, mem_univ _, mem_filter.mpr ⟨mem_univ _, hprev, hk0_E⟩⟩
  calc S.card
      ≤ (SMain ∪ univ.biUnion SExc).card := card_le_card hsub
    _ ≤ SMain.card + (univ.biUnion SExc).card := card_union_le _ _
    _ ≤ SMain.card + ∑ k : Fin 9, (SExc k).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ q * (∏ i : Fin 9, u i) +
          ∑ k : Fin 9, (∏ m : Fin 9, if m < k then u (π m) else 1) * e (π k) * q ^ (8 - k.val) :=
        Nat.add_le_add (card_star9_main U u hU)
          (sum_le_sum fun k _ => card_star9_exc_step π U E u e hU hE k)

open scoped Classical in
theorem card_star9_triple_lift {i j : Fin 9} (hij : j ≠ i)
    (T : Finset (ZMod q × ZMod q × ZMod q)) :
    (univ.filter fun z : Fin 10 → ZMod q =>
      (z (Fin.last 9), z i.castSucc, z j.castSucc) ∈ T).card
      ≤ T.card * q ^ 7 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set S := univ.filter fun z : Fin 10 → ZMod q =>
    (z (Fin.last 9), z i.castSucc, z j.castSucc) ∈ T
  let box : (ZMod q × ZMod q × ZMod q) → Fin 9 → Finset (ZMod q) := fun t m =>
    if m = i then {t.2.1} else if m = j then {t.2.2} else univ
  have hsub : S ⊆ T.biUnion fun t => (Fintype.piFinset (box t)).image (unsplitStar9 t.1) := by
    intro z hz
    have ht := (mem_filter.mp hz).2
    rw [mem_biUnion]
    refine ⟨(z (Fin.last 9), z i.castSucc, z j.castSucc), ht,
      mem_image.mpr ⟨fun m => z m.castSucc, ?_, unsplitStar9_eq z⟩⟩
    rw [Fintype.mem_piFinset]
    intro m; dsimp only [box]
    split_ifs with h1 h2
    · subst h1; exact mem_singleton_self _
    · subst h2; exact mem_singleton_self _
    · exact mem_univ _
  have hbox : ∀ t : ZMod q × ZMod q × ZMod q, (Fintype.piFinset (box t)).card = q ^ 7 := by
    intro t
    rw [Fintype.card_piFinset]
    have hcard_m : ∀ m : Fin 9, (box t m).card = if m ≠ i ∧ m ≠ j then q else 1 := by
      intro m; dsimp only [box]
      by_cases h1 : m = i
      · subst h1; simp
      · by_cases h2 : m = j
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hcard_m]
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    have hfc : (univ.filter fun m : Fin 9 => m ≠ i ∧ m ≠ j).card = 7 := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    exact hfc
  calc S.card
      ≤ ∑ t ∈ T, ((Fintype.piFinset (box t)).image (unsplitStar9 t.1)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _t ∈ T, q ^ 7 := sum_le_sum fun t _ => card_image_le.trans (le_of_eq (hbox t))
    _ = T.card * q ^ 7 := by rw [sum_const, smul_eq_mul]

private def unsplitStar9RO (z9 : ZMod q) (spokes : Fin 9 → ZMod q × (Fin 256 → ZMod q)) :
    (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) :=
  (unsplitStar9 z9 (fun i => (spokes i).1), fun i => (spokes i).2)

omit [Fact q.Prime] in
private theorem unsplitStar9RO_eq (p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q)) :
    unsplitStar9RO (p.1 (Fin.last 9)) (fun i : Fin 9 => (p.1 i.castSucc, p.2 i)) = p :=
  Prod.ext (unsplitStar9_eq p.1) rfl

open scoped Classical in
theorem card_star9_main_ro
    (U : Fin 9 → ZMod q → Finset (ZMod q × (Fin 256 → ZMod q))) (u : Fin 9 → ℕ)
    (hU : ∀ i z9, (U i z9).card ≤ u i * q ^ 255) :
    (univ.filter fun p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) =>
      ∀ i : Fin 9, (p.1 i.castSucc, p.2 i) ∈ U i (p.1 (Fin.last 9))).card
      ≤ (q * ∏ i : Fin 9, u i) * (q ^ 255) ^ 9 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set S := univ.filter fun p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) =>
    ∀ i : Fin 9, (p.1 i.castSucc, p.2 i) ∈ U i (p.1 (Fin.last 9))
  have hsub : S ⊆ (univ : Finset (ZMod q)).biUnion fun z9 =>
      (Fintype.piFinset fun i : Fin 9 => U i z9).image (unsplitStar9RO z9) := by
    intro p hp
    have hmem := (mem_filter.mp hp).2
    rw [mem_biUnion]
    refine ⟨p.1 (Fin.last 9), mem_univ _,
      mem_image.mpr ⟨fun i => (p.1 i.castSucc, p.2 i), Fintype.mem_piFinset.mpr hmem,
        unsplitStar9RO_eq p⟩⟩
  calc S.card
      ≤ ∑ z9 : ZMod q, ((Fintype.piFinset fun i : Fin 9 => U i z9).image (unsplitStar9RO z9)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _z9 : ZMod q, (∏ i : Fin 9, (u i * q ^ 255)) := by
        refine sum_le_sum fun z9 _ => card_image_le.trans ?_
        rw [Fintype.card_piFinset]
        exact Finset.prod_le_prod fun i _ => hU i z9
    _ = q * ((∏ i : Fin 9, u i) * (q ^ 255) ^ 9) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
          sum_const, card_univ, ZMod.card, smul_eq_mul]
    _ = (q * ∏ i : Fin 9, u i) * (q ^ 255) ^ 9 := by ring

open scoped Classical in
theorem card_star9_exc_step_ro (π : Fin 9 ≃ Fin 9)
    (U : Fin 9 → ZMod q → Finset (ZMod q × (Fin 256 → ZMod q)))
    (E : Fin 9 → Finset (ZMod q × ZMod q))
    (u : Fin 9 → ℕ) (e : Fin 9 → ℕ)
    (hU : ∀ i z9, (U i z9).card ≤ u i * q ^ 255) (hE : ∀ i, (E i).card ≤ e i) (k : Fin 9) :
    (univ.filter fun p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) =>
      (∀ m : Fin 9, m < k → (p.1 (π m).castSucc, p.2 (π m)) ∈ U (π m) (p.1 (Fin.last 9))) ∧
      (p.1 (Fin.last 9), p.1 (π k).castSucc) ∈ E (π k)).card
      ≤ ((∏ m : Fin 9, if m < k then u (π m) else 1) * e (π k) * q ^ (17 - 2 * k.val)) *
          (q ^ 255) ^ 9 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set S := univ.filter fun p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) =>
    (∀ m : Fin 9, m < k → (p.1 (π m).castSucc, p.2 (π m)) ∈ U (π m) (p.1 (Fin.last 9))) ∧
    (p.1 (Fin.last 9), p.1 (π k).castSucc) ∈ E (π k)
  let box : (ZMod q × ZMod q) → Fin 9 → Finset (ZMod q × (Fin 256 → ZMod q)) := fun pr m =>
    if m < k then U (π m) pr.1
    else if m = k then ({pr.2} : Finset (ZMod q)) ×ˢ univ
    else univ
  let recon : (ZMod q × ZMod q) → (Fin 9 → ZMod q × (Fin 256 → ZMod q)) →
      (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) :=
    fun pr v => unsplitStar9RO pr.1 (fun i => v (π.symm i))
  have hsub : S ⊆ (E (π k)).biUnion fun pr => (Fintype.piFinset (box pr)).image (recon pr) := by
    intro p hp
    obtain ⟨hprev, hEk⟩ := (mem_filter.mp hp).2
    rw [mem_biUnion]
    refine ⟨(p.1 (Fin.last 9), p.1 (π k).castSucc), hEk,
      mem_image.mpr ⟨fun m => (p.1 (π m).castSucc, p.2 (π m)), ?_, ?_⟩⟩
    · rw [Fintype.mem_piFinset]
      intro m; dsimp only [box]
      split_ifs with hlt heq
      · exact hprev m hlt
      · subst heq; exact mem_product.mpr ⟨mem_singleton_self _, mem_univ _⟩
      · exact mem_univ _
    · dsimp only [recon]
      have hsp : (fun i : Fin 9 => (p.1 (π (π.symm i)).castSucc, p.2 (π (π.symm i)))) =
          fun i : Fin 9 => (p.1 i.castSucc, p.2 i) := by funext i; simp
      rw [hsp, unsplitStar9RO_eq]
  have hbox_card : ∀ pr : ZMod q × ZMod q,
      (Fintype.piFinset (box pr)).card ≤
        ((∏ m : Fin 9, if m < k then u (π m) else 1) * q ^ (17 - 2 * k.val)) * (q ^ 255) ^ 9 := by
    intro pr
    rw [Fintype.card_piFinset]
    have hle : ∀ m : Fin 9, (box pr m).card ≤
        ((if m < k then u (π m) else 1) * (if m = k then q else if k < m then q ^ 2 else 1)) *
          q ^ 255 := by
      intro m; dsimp only [box]
      by_cases hlt : m < k
      · have hne : m ≠ k := ne_of_lt hlt
        have hnot : ¬ k < m := not_lt.mpr (le_of_lt hlt)
        simp only [hlt, hne, hnot, ↓reduceIte, mul_one]
        exact hU (π m) pr.1
      · by_cases heq : m = k
        · subst heq
          simp only [lt_irrefl, ↓reduceIte, one_mul, card_product, card_singleton, card_univ,
            Fintype.card_fun, ZMod.card, Fintype.card_fin]
          have : q ^ 256 = q * q ^ 255 := by ring
          omega
        · have hgt : k < m := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          simp only [hlt, heq, hgt, ↓reduceIte, one_mul, card_univ, Fintype.card_prod,
            Fintype.card_fun, ZMod.card, Fintype.card_fin]
          have : q * q ^ 256 = q ^ 2 * q ^ 255 := by ring
          omega
    have hqpow : (∏ m : Fin 9, if m = k then q else if k < m then q ^ 2 else 1) =
        q ^ (17 - 2 * k.val) := by
      have hsplit : ∀ m : Fin 9,
          (if m = k then q else if k < m then q ^ 2 else 1) =
          (if m = k then q else 1) * (if k < m then q ^ 2 else 1) := by
        intro m; by_cases h1 : m = k
        · subst h1; simp
        · by_cases h2 : k < m <;> simp [h1, h2]
      simp_rw [hsplit, Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]
      have h1 : (univ.filter fun m : Fin 9 => m = k).card = 1 := by
        rw [Finset.filter_eq', ite_eq_left (mem_univ k), card_singleton]
      have h2 : (univ.filter fun m : Fin 9 => k < m).card = 8 - k.val := by
        fin_cases k <;> decide
      rw [h1, h2, ← pow_mul, ← pow_add]
      congr 1; omega
    calc ∏ m : Fin 9, (box pr m).card
        ≤ ∏ m : Fin 9,
            (((if m < k then u (π m) else 1) * (if m = k then q else if k < m then q ^ 2 else 1)) *
              q ^ 255) := Finset.prod_le_prod fun m _ => hle m
      _ = ((∏ m : Fin 9, if m < k then u (π m) else 1) *
            (∏ m : Fin 9, if m = k then q else if k < m then q ^ 2 else 1)) * (q ^ 255) ^ 9 := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, card_univ,
            Fintype.card_fin]
      _ = ((∏ m : Fin 9, if m < k then u (π m) else 1) * q ^ (17 - 2 * k.val)) * (q ^ 255) ^ 9 := by
          rw [hqpow]
  calc S.card
      ≤ ∑ pr ∈ E (π k), ((Fintype.piFinset (box pr)).image (recon pr)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _pr ∈ E (π k),
          (((∏ m : Fin 9, if m < k then u (π m) else 1) * q ^ (17 - 2 * k.val)) * (q ^ 255) ^ 9) :=
        sum_le_sum fun pr _ => card_image_le.trans (hbox_card pr)
    _ = (E (π k)).card *
          (((∏ m : Fin 9, if m < k then u (π m) else 1) * q ^ (17 - 2 * k.val)) * (q ^ 255) ^ 9) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ e (π k) *
          (((∏ m : Fin 9, if m < k then u (π m) else 1) * q ^ (17 - 2 * k.val)) * (q ^ 255) ^ 9) :=
        Nat.mul_le_mul_right _ (hE (π k))
    _ = ((∏ m : Fin 9, if m < k then u (π m) else 1) * e (π k) * q ^ (17 - 2 * k.val)) *
          (q ^ 255) ^ 9 := by ring

open scoped Classical in
theorem card_star9_triple_lift_plain_ro {i j : Fin 9} (hij : j ≠ i)
    (T : (Fin 256 → ZMod q) → Finset (ZMod q × ZMod q × ZMod q)) (B : ℕ)
    (hT : ∀ yGi, (T yGi).card ≤ B * q) :
    (univ.filter fun p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) =>
      (p.1 (Fin.last 9), p.1 i.castSucc, p.1 j.castSucc) ∈ T (p.2 i)).card
      ≤ (B * q ^ 17) * (q ^ 255) ^ 9 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set S := univ.filter fun p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) =>
    (p.1 (Fin.last 9), p.1 i.castSucc, p.1 j.castSucc) ∈ T (p.2 i)
  have hsub : S ⊆ (univ : Finset (Fin 9 → Fin 256 → ZMod q)).biUnion fun yG =>
      (univ.filter fun z : Fin 10 → ZMod q =>
        (z (Fin.last 9), z i.castSucc, z j.castSucc) ∈ T (yG i)).image fun z => (z, yG) := by
    intro p hp
    rw [mem_biUnion]
    exact ⟨p.2, mem_univ _, mem_image.mpr ⟨p.1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩⟩
  calc S.card
      ≤ ∑ yG : Fin 9 → Fin 256 → ZMod q,
          ((univ.filter fun z : Fin 10 → ZMod q =>
            (z (Fin.last 9), z i.castSucc, z j.castSucc) ∈ T (yG i)).image fun z => (z, yG)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _yG : Fin 9 → Fin 256 → ZMod q, (B * q * q ^ 7) :=
        sum_le_sum fun yG _ => card_image_le.trans
          ((card_star9_triple_lift hij (T (yG i))).trans (Nat.mul_le_mul_right _ (hT (yG i))))
    _ = (q ^ 256) ^ 9 * (B * q * q ^ 7) := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]
    _ = (B * q ^ 17) * (q ^ 255) ^ 9 := by
        have : (q ^ 256) ^ 9 = q ^ 9 * (q ^ 255) ^ 9 := by
          rw [show q ^ 256 = q * q ^ 255 by ring, mul_pow]
        rw [this]; ring

open scoped Classical in
theorem card_star9_triple_lift_peel_ro {i j g0 : Fin 9} (hij : j ≠ i) (hgi : g0 ≠ i) (hgj : g0 ≠ j)
    (T : (Fin 256 → ZMod q) → Finset (ZMod q × ZMod q × ZMod q)) (B : ℕ)
    (hT : ∀ yGi, (T yGi).card ≤ B * q)
    (U0 : ZMod q → Finset (ZMod q × (Fin 256 → ZMod q))) (u0 : ℕ)
    (hU0 : ∀ z9, (U0 z9).card ≤ u0 * q ^ 255) :
    (univ.filter fun p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) =>
      (p.1 (Fin.last 9), p.1 i.castSucc, p.1 j.castSucc) ∈ T (p.2 i) ∧
      (p.1 g0.castSucc, p.2 g0) ∈ U0 (p.1 (Fin.last 9))).card
      ≤ (B * u0 * q ^ 15) * (q ^ 255) ^ 9 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set S := univ.filter fun p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) =>
    (p.1 (Fin.last 9), p.1 i.castSucc, p.1 j.castSucc) ∈ T (p.2 i) ∧
    (p.1 g0.castSucc, p.2 g0) ∈ U0 (p.1 (Fin.last 9))
  let YOther := {m : Fin 9 // m ≠ g0} → Fin 256 → ZMod q
  let boxZ : (ZMod q × ZMod q × ZMod q) → ZMod q → Fin 9 → Finset (ZMod q) := fun t zg0 m =>
    if m = i then {t.2.1} else if m = j then {t.2.2} else if m = g0 then {zg0} else univ
  let recon : YOther → (ZMod q × ZMod q × ZMod q) → (ZMod q × (Fin 256 → ZMod q)) →
      (Fin 9 → ZMod q) → (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) :=
    fun yO t ug sp =>
      (unsplitStar9 t.1 sp, fun m => if hm : m = g0 then ug.2 else yO ⟨m, hm⟩)
  have hsub : S ⊆ (univ : Finset YOther).biUnion fun yO =>
      (T (yO ⟨i, hgi.symm⟩)).biUnion fun t =>
        (U0 t.1).biUnion fun ug =>
          (Fintype.piFinset (boxZ t ug.1)).image (recon yO t ug) := by
    intro p hp
    obtain ⟨hTm, hU0m⟩ := (mem_filter.mp hp).2
    let yO : YOther := fun m => p.2 m.1
    rw [mem_biUnion]
    refine ⟨yO, mem_univ _, mem_biUnion.mpr ⟨(p.1 (Fin.last 9), p.1 i.castSucc, p.1 j.castSucc),
      hTm, mem_biUnion.mpr ⟨(p.1 g0.castSucc, p.2 g0), hU0m,
        mem_image.mpr ⟨fun m => p.1 m.castSucc, ?_, ?_⟩⟩⟩⟩
    · rw [Fintype.mem_piFinset]
      intro m; dsimp only [boxZ]
      split_ifs with h1 h2 h3
      · subst h1; exact mem_singleton_self _
      · subst h2; exact mem_singleton_self _
      · subst h3; exact mem_singleton_self _
      · exact mem_univ _
    · dsimp only [recon]
      refine Prod.ext (unsplitStar9_eq p.1) (funext fun m => ?_)
      dsimp only
      split_ifs with hm
      · subst hm; rfl
      · rfl
  have hbox : ∀ t ug, (Fintype.piFinset (boxZ t ug)).card = q ^ 6 := by
    intro t ug
    rw [Fintype.card_piFinset]
    have hcard_m : ∀ m : Fin 9, (boxZ t ug m).card =
        if m ≠ i ∧ m ≠ j ∧ m ≠ g0 then q else 1 := by
      intro m; dsimp only [boxZ]
      by_cases h1 : m = i
      · subst h1; simp
      · by_cases h2 : m = j
        · subst h2; simp [h1]
        · by_cases h3 : m = g0
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
    simp_rw [hcard_m, ← Finset.prod_filter, Finset.prod_const]
    congr 1
    have heq : (univ.filter fun m : Fin 9 => m ≠ i ∧ m ≠ j ∧ m ≠ g0) =
        (univ : Finset (Fin 9)) \ {i, j, g0} := by
      ext m; simp
    have hc3 : ({i, j, g0} : Finset (Fin 9)).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hgj.symm]
      · simp [hij.symm, hgi.symm]
    rw [heq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hc3]
  have hcardY : Fintype.card YOther = (q ^ 256) ^ 8 := by
    dsimp only [YOther]
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype]
    have hfilt : (univ.filter fun m : Fin 9 => m ≠ g0) = univ.erase g0 := by
      ext m; simp [mem_erase]
    rw [hfilt, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  calc S.card
      ≤ ∑ yO : YOther,
          ((T (yO ⟨i, hgi.symm⟩)).biUnion fun t =>
            (U0 t.1).biUnion fun ug =>
              (Fintype.piFinset (boxZ t ug.1)).image (recon yO t ug)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _yO : YOther, (B * q * (u0 * q ^ 255 * q ^ 6)) := by
        refine sum_le_sum fun yO _ => ?_
        calc _ ≤ ∑ t ∈ T (yO ⟨i, hgi.symm⟩),
                ((U0 t.1).biUnion fun ug =>
                  (Fintype.piFinset (boxZ t ug.1)).image (recon yO t ug)).card := card_biUnion_le
          _ ≤ ∑ _t ∈ T (yO ⟨i, hgi.symm⟩), (u0 * q ^ 255 * q ^ 6) := by
              refine sum_le_sum fun t _ => ?_
              calc _ ≤ ∑ ug ∈ U0 t.1,
                      ((Fintype.piFinset (boxZ t ug.1)).image (recon yO t ug)).card :=
                    card_biUnion_le
                _ ≤ ∑ _ug ∈ U0 t.1, q ^ 6 :=
                    sum_le_sum fun ug _ => card_image_le.trans (le_of_eq (hbox t ug.1))
                _ = (U0 t.1).card * q ^ 6 := by rw [sum_const, smul_eq_mul]
                _ ≤ (u0 * q ^ 255) * q ^ 6 := Nat.mul_le_mul_right _ (hU0 t.1)
          _ = (T (yO ⟨i, hgi.symm⟩)).card * (u0 * q ^ 255 * q ^ 6) := by
              rw [sum_const, smul_eq_mul]
          _ ≤ (B * q) * (u0 * q ^ 255 * q ^ 6) := Nat.mul_le_mul_right _ (hT _)
    _ = (q ^ 256) ^ 8 * (B * q * (u0 * q ^ 255 * q ^ 6)) := by
        rw [sum_const, card_univ, hcardY, smul_eq_mul]
    _ = (B * u0 * q ^ 15) * (q ^ 255) ^ 9 := by
        have : (q ^ 256) ^ 8 = q ^ 8 * (q ^ 255) ^ 8 := by
          rw [show q ^ 256 = q * q ^ 255 by ring, mul_pow]
        rw [this]; ring

end StarPeel9

section AllKeysSecp87

/-- Peeling permutation placing `tags-87` gates in sorted order `[57, 58, 59×7]`:
`π = ![6, 0, 1, 2, 3, 4, 5, 7, 8]`. -/
def tag87SortedPerm : Fin 9 ≃ Fin 9 where
  toFun := ![6, 0, 1, 2, 3, 4, 5, 7, 8]
  invFun := ![1, 2, 3, 4, 5, 6, 0, 7, 8]
  left_inv := by decide
  right_inv := by decide

theorem tag87D87_comp_sortedPerm (k : Fin 9) :
    tag87D87 (tag87SortedPerm k) = PQSB.tags87D87Sorted k := by
  fin_cases k <;> rfl

/-- Smith-optimal peeling permutation `π = ![8, 5, 4, 6, 7, 3, 2, 0, 1]` for the unconditional
all-18-key bound on `tags-87`. -/
def tag87AllKeysPerm : Fin 9 ≃ Fin 9 where
  toFun := ![8, 5, 4, 6, 7, 3, 2, 0, 1]
  invFun := ![7, 8, 6, 5, 2, 1, 3, 4, 0]
  left_inv := by decide
  right_inv := by decide

/-- Per-gate uniform-per-`z_9` upper bound `U_i` for `tags-87` (`tag87D87`). -/
def tag87AllKeysU (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth tag87D87 i (.a i)
  4 * PQSB.Lmax (tag87D87 i - 28) +
  4 * PQSB.Lmax (tag87D87 i - 40) +
  (3 + 4 * PQSB.Lmax (diA - 40) +
    255 * 2 * (16 * (PQSB.secpP - PQSB.secpQ) + 3 * PQSB.Lmax ((diA - 7) / 2))) +
  ∑ j : Fin 9,
    if j ≠ i ∧ tag87SlotDepth tag87D87 i (.b j) ≤ 63 then
      8 + 4 * PQSB.Lmax (tag87SlotDepth tag87D87 i (.b j) - 40)
    else 0

/-- Per-gate non-uniform pair upper bound `E_i` for `tags-87` (`tag87D87`). -/
def tag87AllKeysE (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth tag87D87 i (.a i)
  genOtherSecp (tag87D87 i) +
  (16 * PQSB.KDc PQSB.secpQ diA + 48 * PQSB.JDc PQSB.secpQ (PQSB.secpP - PQSB.secpQ) diA) +
  ∑ j : Fin 9,
    if j ≠ i ∧ tag87SlotDepth tag87D87 i (.b j) ≤ 63 then
      genOtherSecp (tag87SlotDepth tag87D87 i (.b j))
    else 0

/-- Total 3-variable cross-key `A_j` (`j ≠ i`) numerator across all 72 pairs `(i, j)`. -/
def tag87AllKeysT : ℕ :=
  ∑ i : Fin 9, ∑ j : Fin 9,
    if j ≠ i then
      let d := tag87SlotDepth tag87D87 i (.a j)
      (16 * PQSB.Lmax (d - 28) + 16 * PQSB.Lmax (d - 40) + genOtherSecp d) * PQSB.secpQ ^ 8
    else 0

/-- Total unconditional all-18-key secp256k1 numerator for `tags-87` (`μ = 1`), peeling in
order `![8, 5, 4, 6, 7, 3, 2, 0, 1]`. -/
def tag87AllKeysNum : ℕ :=
  PQSB.secpQ * (∏ i : Fin 9, tag87AllKeysU i) +
  (∑ k : Fin 9,
    (∏ m : Fin 9, if m < k then tag87AllKeysU (tag87AllKeysPerm m) else 1) *
    tag87AllKeysE (tag87AllKeysPerm k) * PQSB.secpQ ^ (8 - k.val)) +
  tag87AllKeysT

set_option maxRecDepth 200000 in
/-- **Kernel-checked unconditional all-18-key density bound for `tags-87` (`μ = 1`):**
`α^1000 * 2^82183 < 1` (i.e., `α < 2^(-82.183)`, covering ALL 18 pubkeys `{A_0..8, B_0..8}` at
every gate and ALL 256 sighash bytes with zero random-oracle assumptions on `v ≠ 1`). -/
theorem tag87AllKeys_target_82 :
    tag87AllKeysNum ^ 1000 * 2 ^ 82183 < (PQSB.secpQ ^ 10) ^ 1000 := by decide +kernel

/-- Gate `i` accepts under `slot : Tag87PkSlot` at depth `tag87SlotDepth limits i slot` (`≤ 63`). -/
def Star87GateAllKeysAccepts {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 9 → ℕ) (s : Fin N → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (f : Fin 9 → Fin N) (i : Fin 9) (slot : Tag87PkSlot) (z : Fin 10 → ZMod q) : Prop :=
  tag87SlotDepth limits i slot ≤ 63 ∧
  match slot with
  | .b j =>
    if j = i then
      RelaxedAccepts C (limits i) (s (f i)) yHub (yGate i) (z (Fin.last 9)) (z i.castSucc)
    else
      CrossKeyBAccepts C (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)) yHub (yGate i)
        (z (Fin.last 9)) (z i.castSucc)
  | .a j =>
    if j = i then
      CrossKeyAiAccepts C (tag87SlotDepth limits i (.a i)) (s (f i)) yHub (yGate i)
        (z (Fin.last 9)) (z i.castSucc)
    else
      CrossKeyAjAccepts C (tag87SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub (yGate i)
        (z (Fin.last 9)) (z i.castSucc) (z j.castSucc)

/-- All-18-key acceptance predicate on `z : Fin 10 → ZMod q` for a fixed arrangement `f`. -/
def Star87AllKeysForF {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 9 → ℕ) (s : Fin N → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (f : Fin 9 → Fin N) (z : Fin 10 → ZMod q) : Prop :=
  ∃ pkSlot : Fin 9 → Tag87PkSlot,
    ∀ i : Fin 9, Star87GateAllKeysAccepts C limits s yHub yGate f i (pkSlot i) z

/-- All-18-key acceptance predicate on `z : Fin 10 → ZMod q` across all valid `tags-87`
arrangements `(f, g)` of `(G, Tg)`. -/
def Star87AllKeysEvent {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 9 → ℕ) (s : Fin N → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (G Tg : Finset (Fin N)) (z : Fin 10 → ZMod q) : Prop :=
  ∃ f : Fin 9 → Fin N, ∃ g : Fin 5 → Fin N,
    PQSB.IsTag87Arrangement N G Tg f g ∧ Star87AllKeysForF C limits s yHub yGate f z

open scoped Classical in
theorem card_star9_validF_biUnion {N q : ℕ} [Fact q.Prime]
    (G Tg : Finset (Fin N))
    (Ev : (Fin 10 → ZMod q) → Prop) [DecidablePred Ev]
    (P : (Fin 9 → Fin N) → (Fin 10 → ZMod q) → Prop) [∀ f, DecidablePred (P f)]
    (hEv : ∀ z, Ev z → ∃ f : Fin 9 → Fin N, ∃ g : Fin 5 → Fin N,
      PQSB.IsTag87Arrangement N G Tg f g ∧ P f z)
    (B : ℕ)
    (hB : ∀ f : Fin 9 → Fin N, (∃ g : Fin 5 → Fin N, PQSB.IsTag87Arrangement N G Tg f g) →
      (univ.filter (P f)).card ≤ B) :
    (univ.filter Ev).card ≤ PQSB.tag87ArrangementCount N G Tg * B := by
  let validF : Finset (Fin 9 → Fin N) :=
    univ.filter fun f : Fin 9 → Fin N => ∃ g : Fin 5 → Fin N, PQSB.IsTag87Arrangement N G Tg f g
  have hsub : univ.filter Ev ⊆ validF.biUnion fun f => univ.filter (P f) := by
    intro z hz
    obtain ⟨f, g, hfg, hp⟩ := hEv z (mem_filter.mp hz).2
    rw [mem_biUnion]
    exact ⟨f, mem_filter.mpr ⟨mem_univ _, g, hfg⟩, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  have hcard : validF.card = PQSB.tag87ArrangementCount N G Tg := by
    rw [← PQSB.tag87OrderCount_eq G Tg]
    unfold PQSB.tag87OrderCount validF
    congr 1
  calc _ ≤ ∑ f ∈ validF, (univ.filter (P f)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _f ∈ validF, B := sum_le_sum fun f hf => hB f (mem_filter.mp hf).2
    _ = validF.card * B := by rw [sum_const, smul_eq_mul]
    _ = PQSB.tag87ArrangementCount N G Tg * B := by rw [hcard]

open scoped Classical in
theorem star9_matched_gen {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) (limits : Fin 9 → ℕ)
    (hL : ∀ i, 2 * Lmax (limits i - 7 - derLen C.r.val) < q)
    (π : Fin 9 ≃ Fin 9)
    (s : Fin N → ZMod q) (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin 10 → ZMod q =>
      ∃ f : Fin 9 → Fin N, ∃ g : Fin 5 → Fin N,
        PQSB.IsTag87Arrangement N G Tg f g ∧
        ∀ i : Fin 9, RelaxedAccepts C (limits i) (s (f i)) yHub (yGate i)
          (z (Fin.last 9)) (z i.castSucc)).card
      ≤ PQSB.tag87ArrangementCount N G Tg *
        (q * (∏ i : Fin 9, 4 * Lmax (limits i - 7 - derLen C.r.val)) +
          ∑ k : Fin 9,
            (∏ m : Fin 9, if m < k then 4 * Lmax (limits (π m) - 7 - derLen C.r.val) else 1) *
            excCount C (limits (π k)) * q ^ (8 - k.val)) := by
  refine card_star9_validF_biUnion G Tg _ _ (fun _ h => h) _ (fun f _ => ?_)
  let U : Fin 9 → ZMod q → Finset (ZMod q) := fun i =>
    starMatchedU (Lmax (limits i - 7 - derLen C.r.val)) (s (f i))
  let Exc : Fin 9 → Finset (ZMod q × ZMod q) := fun i =>
    excSet C (limits i) (s (f i)) yHub (yGate i)
  have hsub : (univ.filter fun z : Fin 10 → ZMod q =>
      ∀ i : Fin 9, RelaxedAccepts C (limits i) (s (f i)) yHub (yGate i)
        (z (Fin.last 9)) (z i.castSucc)) ⊆
      univ.filter fun z : Fin 10 → ZMod q =>
        ∀ i : Fin 9, z i.castSucc ∈ U i (z (Fin.last 9)) ∨
          (z (Fin.last 9), z i.castSucc) ∈ Exc i := by
    intro z hz
    rw [mem_filter] at hz ⊢
    refine ⟨mem_univ _, fun i => ?_⟩
    rcases relaxed_imp C hq hfr (hL i) (hz.2 i) with hd | he
    · exact Or.inl (mem_starMatchedU_of_distPred hq (hL i) hd)
    · exact Or.inr he
  exact (card_le_card hsub).trans
    (star9_peel_bound π U Exc
      (fun i => 4 * Lmax (limits i - 7 - derLen C.r.val)) (fun i => excCount C (limits i))
      (fun i z9 => card_starMatchedU_le _ _ _)
      (fun i => card_excSet_le C hneg (limits i) (s (f i)) yHub (yGate i)))

def star9AllKeysUGen {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth limits i (.a i)
  4 * PQSB.Lmax (limits i - 7 - derLen C.r.val) +
  4 * PQSB.Lmax (limits i - 7 - derLen (-C.r).val) +
  (3 + 4 * PQSB.Lmax (diA - 7 - derLen (-C.r).val) +
    255 * 2 * (16 * C.c + 3 * PQSB.Lmax ((diA - 7) / 2))) +
  ∑ j : Fin 9,
    if j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63 then
      8 + 4 * PQSB.Lmax (tag87SlotDepth limits i (.b j) - 7 - derLen (-C.r).val)
    else 0

def star9AllKeysEGen {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth limits i (.a i)
  256 * (16 * PQSB.KD q (limits i) + 48 * PQSB.JD q C.c (limits i)) +
  (16 * PQSB.KD q diA + 48 * PQSB.JD q C.c diA) +
  ∑ j : Fin 9,
    if j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63 then
      256 * (16 * PQSB.KD q (tag87SlotDepth limits i (.b j)) +
        48 * PQSB.JD q C.c (tag87SlotDepth limits i (.b j)))
    else 0

def star9AllKeysTGen {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 9 → ℕ) : ℕ :=
  ∑ i : Fin 9, ∑ j : Fin 9,
    if j ≠ i then
      let d := tag87SlotDepth limits i (.a j)
      (16 * PQSB.Lmax (d - 7 - derLen C.r.val) + 16 * PQSB.Lmax (d - 7 - derLen (-C.r).val) +
        256 * (16 * PQSB.KD q d + 48 * PQSB.JD q C.c d)) * q ^ 8
    else 0

open scoped Classical in
theorem star9_allkeys_gen {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) (limits : Fin 9 → ℕ)
    (hL : ∀ i : Fin 9, 2 * PQSB.Lmax (limits i - 7 - derLen C.r.val) < q)
    (π : Fin 9 ≃ Fin 9)
    (s : Fin N → ZMod q)
    (hs_dist : ∀ a b : Fin N, a ≠ b → s a ≠ s b ∧ s a ≠ -s b)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (G Tg : Finset (Fin N)) :
    (univ.filter (Star87AllKeysEvent C limits s yHub yGate G Tg)).card
      ≤ PQSB.tag87ArrangementCount N G Tg *
        (q * (∏ i : Fin 9, star9AllKeysUGen C limits i) +
          (∑ k : Fin 9,
            (∏ m : Fin 9, if m < k then star9AllKeysUGen C limits (π m) else 1) *
            star9AllKeysEGen C limits (π k) * q ^ (8 - k.val)) +
          star9AllKeysTGen C limits) := by
  have hperF : ∀ f : Fin 9 → Fin N,
      (∃ g : Fin 5 → Fin N, PQSB.IsTag87Arrangement N G Tg f g) →
      (univ.filter (Star87AllKeysForF C limits s yHub yGate f)).card ≤
        q * (∏ i : Fin 9, star9AllKeysUGen C limits i) +
          (∑ k : Fin 9,
            (∏ m : Fin 9, if m < k then star9AllKeysUGen C limits (π m) else 1) *
            star9AllKeysEGen C limits (π k) * q ^ (8 - k.val)) +
          star9AllKeysTGen C limits := by
    intro f hf
    obtain ⟨g, hinj, -⟩ := hf
    let U : Fin 9 → ZMod q → Finset (ZMod q) := fun i z9 =>
      starMatchedU (PQSB.Lmax (limits i - 7 - derLen C.r.val)) (s (f i)) z9 ∪
      ((sumsNeg C (limits i) (s (f i))).image fun sm => sm - z9) ∪
      crossAiU C (tag87SlotDepth limits i (.a i)) (s (f i)) yHub (yGate i) z9 ∪
      ((univ.filter fun j : Fin 9 => j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63).biUnion
        fun j => crossBU C (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)) z9)
    let E2 : Fin 9 → Finset (ZMod q × ZMod q) := fun i =>
      (excGen C (limits i) (s (f i)) ∪ excOther C (limits i) (s (f i)) yHub (yGate i)) ∪
      crossAiE C (tag87SlotDepth limits i (.a i)) (s (f i)) ∪
      ((univ.filter fun j : Fin 9 => j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63).biUnion
        fun j => crossBE C (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)) yHub (yGate i))
    let S2 := univ.filter fun z : Fin 10 → ZMod q =>
      ∀ i : Fin 9, z i.castSucc ∈ U i (z (Fin.last 9)) ∨
        (z (Fin.last 9), z i.castSucc) ∈ E2 i
    let SAj := (univ : Finset (Fin 9)).biUnion fun i =>
      (univ.filter fun j : Fin 9 => j ≠ i).biUnion fun j =>
        univ.filter fun z : Fin 10 → ZMod q =>
          (z (Fin.last 9), z i.castSucc, z j.castSucc) ∈
            crossAjT C (tag87SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub (yGate i)
    have hsplit : univ.filter (Star87AllKeysForF C limits s yHub yGate f) ⊆ S2 ∪ SAj := by
      intro z hz
      obtain ⟨pkSlot, hacc⟩ := (mem_filter.mp hz).2
      rw [mem_union]
      by_cases hAj : ∃ i j : Fin 9, j ≠ i ∧ pkSlot i = .a j
      · right
        obtain ⟨i, j, hij, hslot⟩ := hAj
        have hi := hacc i
        rw [hslot] at hi
        dsimp only [Star87GateAllKeysAccepts] at hi
        rw [ite_eq_right hij] at hi
        rw [mem_biUnion]
        refine ⟨i, mem_univ _, mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hij⟩,
          mem_filter.mpr ⟨mem_univ _, crossAj_imp C hq hfr hi.2⟩⟩⟩
      · left
        push Not at hAj
        rw [mem_filter]
        refine ⟨mem_univ _, fun i => ?_⟩
        obtain ⟨hdep, hpred⟩ := hacc i
        cases hslot : pkSlot i with
        | a j =>
          have hji : j = i := by by_contra hne; exact hAj i j hne hslot
          subst j
          rw [hslot] at hpred
          dsimp only at hpred
          rw [ite_eq_left rfl] at hpred
          rcases crossAi_imp C hq hfr (hdiff i) hpred with hu | he'
          · left; dsimp only [U]; rw [mem_union, mem_union]; exact Or.inl (Or.inr hu)
          · right; dsimp only [E2]; rw [mem_union, mem_union]; exact Or.inl (Or.inr he')
        | b j =>
          rw [hslot] at hdep hpred
          dsimp only at hpred
          by_cases hji : j = i
          · subst j
            rw [ite_eq_left rfl] at hpred
            rcases relaxed_imp C hq hfr (hL i) hpred with hd | he'
            · left; dsimp only [U]
              rw [mem_union, mem_union, mem_union]
              exact Or.inl (Or.inl (Or.inl (mem_starMatchedU_of_distPred hq (hL i) hd)))
            · unfold excSet at he'
              rw [mem_union] at he'
              rcases he' with hneg_m | hgo
              · left
                unfold excNeg at hneg_m
                obtain ⟨⟨sm, z1'⟩, hsm, heq_pair⟩ := mem_image.mp hneg_m
                obtain ⟨hsm', -⟩ := mem_product.mp hsm
                simp only [Prod.mk.injEq] at heq_pair
                have hzi_eq : sm - z (Fin.last 9) = z i.castSucc := by
                  rw [← heq_pair.1, ← heq_pair.2]; ring
                dsimp only [U]
                rw [mem_union, mem_union, mem_union]
                exact Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨sm, hsm', hzi_eq⟩)))
              · right
                dsimp only [E2]
                rw [mem_union, mem_union]
                exact Or.inl (Or.inl hgo)
          · rw [ite_eq_right hji] at hpred
            have hne_f : f i ≠ f j := fun heq => hji (hinj heq).symm
            obtain ⟨hne1, hne2⟩ := hs_dist (f i) (f j) hne_f
            rcases crossB_imp C hq hfr hne1 hne2 hpred with hu | he'
            · left; dsimp only [U]; rw [mem_union]
              exact Or.inr (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hji, hdep⟩, hu⟩)
            · right; dsimp only [E2]; rw [mem_union]
              exact Or.inr (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hji, hdep⟩, he'⟩)
    have hU_card : ∀ i z9, (U i z9).card ≤ star9AllKeysUGen C limits i := by
      intro i z9; dsimp only [U]
      have h1 : (starMatchedU (PQSB.Lmax (limits i - 7 - derLen C.r.val)) (s (f i)) z9).card
          ≤ 4 * PQSB.Lmax (limits i - 7 - derLen C.r.val) := card_starMatchedU_le _ _ _
      have h2 : (((sumsNeg C (limits i) (s (f i))).image fun sm => sm - z9)).card
          ≤ 4 * PQSB.Lmax (limits i - 7 - derLen (-C.r).val) := by
        have hfib_nr : (C.fib (-C.r)).card ≤ 2 := by
          have := C.card_fib (-C.r); rwa [ite_eq_right (by omega)] at this
        refine card_image_le.trans ?_
        unfold sumsNeg
        refine card_image_le.trans ?_
        rw [card_product, card_product, Nat.card_Icc, Nat.add_sub_cancel]
        calc PQSB.Lmax (limits i - 7 - derLen (-C.r).val) * ((C.fib (-C.r)).card * (signs q).card)
            ≤ PQSB.Lmax (limits i - 7 - derLen (-C.r).val) * (2 * 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hfib_nr (card_signs_le _))
          _ = 4 * PQSB.Lmax (limits i - 7 - derLen (-C.r).val) := by ring
      have h3 := card_crossAiU_le C hneg (tag87SlotDepth limits i (.a i)) (s (f i)) yHub (yGate i) z9
      have h4 : ((univ.filter fun j : Fin 9 => j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63).biUnion
            fun j => crossBU C (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)) z9).card
          ≤ ∑ j : Fin 9,
              if j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63 then
                8 + 4 * PQSB.Lmax (tag87SlotDepth limits i (.b j) - 7 - derLen (-C.r).val)
              else 0 := by
        rw [← Finset.sum_filter]
        exact card_biUnion_le.trans (sum_le_sum fun j _ =>
          card_crossBU_le C hneg (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)) z9)
      unfold star9AllKeysUGen
      exact (card_union_le _ _).trans
        (Nat.add_le_add
          ((card_union_le _ _).trans
            (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3))
          h4)
    have hE_card : ∀ i, (E2 i).card ≤ star9AllKeysEGen C limits i := by
      intro i; dsimp only [E2]
      have h1 : (excGen C (limits i) (s (f i)) ∪ excOther C (limits i) (s (f i)) yHub (yGate i)).card
          ≤ 256 * (16 * PQSB.KD q (limits i) + 48 * PQSB.JD q C.c (limits i)) := by
        have ha := card_excGen_le C (limits i) (s (f i))
        have hb := card_excOther_le C (limits i) (s (f i)) yHub (yGate i)
        exact (card_union_le _ _).trans (by omega)
      have h2 := card_crossAiE_le C (tag87SlotDepth limits i (.a i)) (s (f i))
      have h3 : ((univ.filter fun j : Fin 9 => j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63).biUnion
            fun j => crossBE C (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)) yHub (yGate i)).card
          ≤ ∑ j : Fin 9,
              if j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63 then
                256 * (16 * PQSB.KD q (tag87SlotDepth limits i (.b j)) +
                  48 * PQSB.JD q C.c (tag87SlotDepth limits i (.b j)))
              else 0 := by
        rw [← Finset.sum_filter]
        exact card_biUnion_le.trans (sum_le_sum fun j _ =>
          card_crossBE_le C (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)) yHub (yGate i))
      unfold star9AllKeysEGen
      exact (card_union_le _ _).trans
        (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)
    have hSAj_card : SAj.card ≤ star9AllKeysTGen C limits := by
      unfold SAj star9AllKeysTGen
      refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
      rw [← Finset.sum_filter]
      refine card_biUnion_le.trans (sum_le_sum fun j hj => ?_)
      have hij : j ≠ i := (mem_filter.mp hj).2
      have h1 := card_star9_triple_lift hij
        (crossAjT C (tag87SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub (yGate i))
      have h2 := card_crossAjT_le C hneg (tag87SlotDepth limits i (.a j))
        (s (f i)) (s (f j)) yHub (yGate i)
      have hmul := Nat.mul_le_mul_right (q ^ 7) h2
      calc _ ≤ (crossAjT C (tag87SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub (yGate i)).card *
              q ^ 7 := h1
        _ ≤ _ := hmul
        _ = (16 * PQSB.Lmax (tag87SlotDepth limits i (.a j) - 7 - derLen C.r.val) +
              16 * PQSB.Lmax (tag87SlotDepth limits i (.a j) - 7 - derLen (-C.r).val) +
              256 * (16 * PQSB.KD q (tag87SlotDepth limits i (.a j)) +
                48 * PQSB.JD q C.c (tag87SlotDepth limits i (.a j)))) * q ^ 8 := by ring
    have hS2_card := star9_peel_bound π U E2 (star9AllKeysUGen C limits) (star9AllKeysEGen C limits)
      hU_card hE_card
    exact (card_le_card hsplit).trans ((card_union_le _ _).trans (Nat.add_le_add hS2_card hSAj_card))
  exact card_star9_validF_biUnion G Tg (Star87AllKeysEvent C limits s yHub yGate G Tg)
    (Star87AllKeysForF C limits s yHub yGate) (fun _ h => h) _ hperF

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- **Matched-key star-topology secp256k1 density bound for `tags-87`:**
`card ≤ PQSB.arrNum 1 PQSB.tags87D87Sorted`, hence `α^1000 * 2^86994 < 1` (`α < 2^(-86.994)`). -/
theorem star9_matched_tags87_secp
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (s : Fin 84 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (G Tg : Finset (Fin 84)) (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1) :
    (univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
      ∃ f : Fin 9 → Fin 84, ∃ g : Fin 5 → Fin 84,
        PQSB.IsTag87Arrangement 84 G Tg f g ∧
        ∀ i : Fin 9, RelaxedAccepts C (tag87D87 i) (s (f i)) yHub (yGate i)
          (z (Fin.last 9)) (z i.castSucc)).card
      ≤ PQSB.arrNum 1 PQSB.tags87D87Sorted := by
  have hfr := C.fiber_r PQSB.secpQ_ne_two (by rw [hc, hr]; exact PQSB.secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, PQSB.neg_r_val C hr]; exact PQSB.secpR_ge.2
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have hD59 : ∀ i : Fin 9, tag87D87 i ≤ 59 := by intro i; fin_cases i <;> decide
  have hL : ∀ i, 2 * Lmax (tag87D87 i - 7 - derLen C.r.val) < PQSB.secpQ := by
    intro i; rw [hr, PQSB.derLen_secpR, he]; exact PQSB.two_Lmax_lt_secpQ (hD59 i)
  have h1 := star9_matched_gen C PQSB.secpQ_ne_two hfr hneg tag87D87 hL tag87SortedPerm s yHub yGate G Tg
  refine h1.trans ?_
  have h2 : PQSB.tag87ArrangementCount 84 G Tg *
      (PQSB.secpQ * (∏ i : Fin 9, 4 * Lmax (tag87D87 i - 7 - derLen C.r.val)) +
        ∑ k : Fin 9,
          (∏ m : Fin 9, if m < k then 4 * Lmax (tag87D87 (tag87SortedPerm m) - 7 - derLen C.r.val) else 1) *
          excCount C (tag87D87 (tag87SortedPerm k)) * PQSB.secpQ ^ (8 - k.val))
      ≤ 1 * PQSB.arrNum 1 PQSB.tags87D87Sorted := by
    apply Nat.mul_le_mul hA
    simp only [hr, PQSB.derLen_secpR, he, PQSB.excCount_secp C hr hc, tag87D87_comp_sortedPerm]
    have hprod_eq : (∏ i : Fin 9, 4 * Lmax (tag87D87 i - 28)) =
        ∏ k : Fin 9, 4 * Lmax (PQSB.tags87D87Sorted k - 28) :=
      (Fintype.prod_equiv tag87SortedPerm
        (fun k => 4 * Lmax (PQSB.tags87D87Sorted k - 28))
        (fun i => 4 * Lmax (tag87D87 i - 28))
        (fun k => by rw [tag87D87_comp_sortedPerm])).symm
    rw [hprod_eq]
    unfold PQSB.arrNum PQSB.arrMain PQSB.arrExc
    apply Nat.add_le_add
    · rw [one_mul, mul_comm]
    · apply Finset.sum_le_sum
      intro k _
      have hdesc : 1 ≤ Nat.descFactorial 9 (k.val + 1) := by fin_cases k <;> decide
      have h1' : (∏ m : Fin 9, if m < k then 4 * Lmax (PQSB.tags87D87Sorted m - 28) else 1) *
            PQSB.excNum (PQSB.tags87D87Sorted k) * PQSB.secpQ ^ (8 - k.val)
          = 1 * (∏ m : Fin 9, if m < k then 4 * Lmax (PQSB.tags87D87Sorted m - 28) else 1) *
            PQSB.excNum (PQSB.tags87D87Sorted k) * PQSB.secpQ ^ (8 - k.val) := by ring
      rw [h1']
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdesc))
  simpa using h2

open scoped Classical in
/-- **Unconditional all-18-key secp256k1 density bound for `tags-87`:**
`card ≤ tag87AllKeysNum`, hence `α^1000 * 2^82183 < 1` (`α < 2^(-82.183)`). -/
theorem star9_allkeys_tags87_secp
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (s : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → s a ≠ s b ∧ s a ≠ -s b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (G Tg : Finset (Fin 84)) (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1) :
    (univ.filter (Star87AllKeysEvent C tag87D87 s yHub yGate G Tg)).card
      ≤ tag87AllKeysNum := by
  have hfr := C.fiber_r PQSB.secpQ_ne_two (by rw [hc, hr]; exact PQSB.secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, PQSB.neg_r_val C hr]; exact PQSB.secpR_ge.2
  have hqle : PQSB.secpQ ≤ 2 ^ 256 := PQSB.secpQ_range.2.le
  have hcq : PQSB.secpP - PQSB.secpQ ≤ PQSB.secpQ := by decide +kernel
  have he28 : ∀ d : ℕ, d - 7 - derLen C.r.val = d - 28 := fun d => by
    rw [hr, PQSB.derLen_secpR]; omega
  have he40 : ∀ d : ℕ, d - 7 - derLen (-C.r).val = d - 40 := fun d => by
    rw [PQSB.neg_r_val C hr, PQSB.derLen_secpQ_sub_secpR]; omega
  have hKD : ∀ d : ℕ, PQSB.KD PQSB.secpQ d = PQSB.KDc PQSB.secpQ d := fun d =>
    PQSB.KD_eq_KDc hqle d
  have hJD : ∀ d : ℕ, PQSB.JD PQSB.secpQ C.c d = PQSB.JDc PQSB.secpQ (PQSB.secpP - PQSB.secpQ) d :=
    fun d => by rw [hc, PQSB.JD_eq_JDc hqle hcq d]
  have hD59 : ∀ i : Fin 9, tag87D87 i ≤ 59 := by intro i; fin_cases i <;> decide
  have hL : ∀ i : Fin 9, 2 * PQSB.Lmax (tag87D87 i - 7 - derLen C.r.val) < PQSB.secpQ := by
    intro i; rw [he28]; exact PQSB.two_Lmax_lt_secpQ (hD59 i)
  have h1 := star9_allkeys_gen C PQSB.secpQ_ne_two hfr hneg tag87D87 hL tag87AllKeysPerm
    s hs_dist yHub yGate hdiff G Tg
  have hU_eq : ∀ i, star9AllKeysUGen C tag87D87 i = tag87AllKeysU i := fun i => by
    simp only [star9AllKeysUGen, tag87AllKeysU, he28, he40, hc]
  have hE_eq : ∀ i, star9AllKeysEGen C tag87D87 i = tag87AllKeysE i := fun i => by
    simp only [star9AllKeysEGen, tag87AllKeysE, genOtherSecp, hKD, hJD]
  have hT_eq : star9AllKeysTGen C tag87D87 = tag87AllKeysT := by
    simp only [star9AllKeysTGen, tag87AllKeysT, genOtherSecp, he28, he40, hKD, hJD]
  simp only [hU_eq, hE_eq, hT_eq] at h1
  calc _ ≤ PQSB.tag87ArrangementCount 84 G Tg * tag87AllKeysNum := h1
    _ ≤ 1 * tag87AllKeysNum := Nat.mul_le_mul_right _ hA
    _ = tag87AllKeysNum := one_mul _

end AllKeysSecp87

/-! ## Section 2b: 9-Spoke RO-Averaged All-18-Key Bounds (Zero `hdiff` Hypothesis) -/

section StarPeel9RO

/-- RO-averaged all-18-key acceptance event on `(z, yGate)` for fixed `yHub` (NO `hdiff`). -/
def Star87AllKeysROEvent {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 9 → ℕ) (s : Fin N → ZMod q)
    (yHub : Fin 256 → ZMod q) (G Tg : Finset (Fin N))
    (p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q)) : Prop :=
  Star87AllKeysEvent C limits s yHub p.2 G Tg p.1

/-- Polymorphic 9-spoke RO-averaged per-gate uniform upper bound `u_ro(i)`. -/
def star9AllKeysUROGen {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth limits i (.a i)
  let uBase :=
    4 * PQSB.Lmax (limits i - 7 - derLen C.r.val) +
    4 * PQSB.Lmax (limits i - 7 - derLen (-C.r).val) +
    (3 + 4 * PQSB.Lmax (diA - 7 - derLen (-C.r).val) +
      255 * 2 * (16 * C.c + 3 * PQSB.Lmax ((diA - 7) / 2))) +
    255 +
    ∑ j : Fin 9,
      if j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63 then
        8 + 4 * PQSB.Lmax (tag87SlotDepth limits i (.b j) - 7 - derLen (-C.r).val)
      else 0
  let eVne1 :=
    (16 * PQSB.KD q (limits i) + 48 * PQSB.JD q C.c (limits i)) +
    ∑ j : Fin 9,
      if j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63 then
        16 * PQSB.KD q (tag87SlotDepth limits i (.b j)) +
          48 * PQSB.JD q C.c (tag87SlotDepth limits i (.b j))
      else 0
  uBase * q + 255 * eVne1

/-- Polymorphic 9-spoke RO-averaged per-gate `v = 1, x ∉ {±r}` non-uniform pair upper bound. -/
def star9AllKeysEROGen {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 9 → ℕ) (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth limits i (.a i)
  (16 * PQSB.KD q (limits i) + 48 * PQSB.JD q C.c (limits i)) +
  (16 * PQSB.KD q diA + 48 * PQSB.JD q C.c diA) +
  ∑ j : Fin 9,
    if j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63 then
      16 * PQSB.KD q (tag87SlotDepth limits i (.b j)) +
        48 * PQSB.JD q C.c (tag87SlotDepth limits i (.b j))
    else 0

/-- Polymorphic 9-spoke RO-averaged 3-variable cross-key `A_j` (`j ≠ i`) numerator peeled on
gate `g0 = π 0`. -/
def star9AllKeysTROGen {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (limits : Fin 9 → ℕ) (g0 : Fin 9) : ℕ :=
  ∑ i : Fin 9, ∑ j : Fin 9,
    if j ≠ i then
      let d := tag87SlotDepth limits i (.a j)
      let base := 16 * PQSB.Lmax (d - 7 - derLen C.r.val) +
        16 * PQSB.Lmax (d - 7 - derLen (-C.r).val) +
        256 * (16 * PQSB.KD q d + 48 * PQSB.JD q C.c d)
      if i = g0 ∨ j = g0 then base * q ^ 17
      else base * star9AllKeysUROGen C limits g0 * q ^ 15
    else 0

open scoped Classical in
theorem card_star9_ro_validF_biUnion {N q : ℕ} [Fact q.Prime]
    (G Tg : Finset (Fin N))
    (Ev : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) → Prop) [DecidablePred Ev]
    (P : (Fin 9 → Fin N) → (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) → Prop)
    [∀ f, DecidablePred (P f)]
    (hEv : ∀ p, Ev p → ∃ f : Fin 9 → Fin N, ∃ g : Fin 5 → Fin N,
      PQSB.IsTag87Arrangement N G Tg f g ∧ P f p)
    (B : ℕ)
    (hB : ∀ f : Fin 9 → Fin N, (∃ g : Fin 5 → Fin N, PQSB.IsTag87Arrangement N G Tg f g) →
      (univ.filter (P f)).card ≤ B) :
    (univ.filter Ev).card ≤ PQSB.tag87ArrangementCount N G Tg * B := by
  let validF : Finset (Fin 9 → Fin N) :=
    univ.filter fun f : Fin 9 → Fin N => ∃ g : Fin 5 → Fin N, PQSB.IsTag87Arrangement N G Tg f g
  have hsub : univ.filter Ev ⊆ validF.biUnion fun f => univ.filter (P f) := by
    intro p hp
    obtain ⟨f, g, hfg, hpf⟩ := hEv p (mem_filter.mp hp).2
    rw [mem_biUnion]
    exact ⟨f, mem_filter.mpr ⟨mem_univ _, g, hfg⟩, mem_filter.mpr ⟨mem_univ _, hpf⟩⟩
  have hcard : validF.card = PQSB.tag87ArrangementCount N G Tg := by
    rw [← PQSB.tag87OrderCount_eq G Tg]; rfl
  calc _ ≤ ∑ f ∈ validF, (univ.filter (P f)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _f ∈ validF, B := sum_le_sum fun f hf => hB f (mem_filter.mp hf).2
    _ = PQSB.tag87ArrangementCount N G Tg * B := by rw [sum_const, smul_eq_mul, hcard]

open scoped Classical in
private noncomputable def star9ROU {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (C : CurveData q E) (limits : Fin 9 → ℕ) (s : Fin N → ZMod q)
    (yHub : Fin 256 → ZMod q) (f : Fin 9 → Fin N) (i : Fin 9) (z9 : ZMod q) :
    Finset (ZMod q × (Fin 256 → ZMod q)) :=
  ((starMatchedU (PQSB.Lmax (limits i - 7 - derLen C.r.val)) (s (f i)) z9 ×ˢ univ) ∪
   (((sumsNeg C (limits i) (s (f i))).image fun sm => sm - z9) ×ˢ univ) ∪
   crossAiURO C (tag87SlotDepth limits i (.a i)) (s (f i)) yHub z9 ∪
   badHubGateEq yHub ∪
   ((univ.filter fun j : Fin 9 => j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63).biUnion
     fun j => crossBU C (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)) z9 ×ˢ univ)) ∪
  (pairVne1RO C (limits i) (s (f i)) (s (f i)) yHub z9 ∪
   ((univ.filter fun j : Fin 9 => j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63).biUnion
     fun j => pairVne1RO C (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)) yHub z9))

open scoped Classical in
private noncomputable def star9ROE2 {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (C : CurveData q E) (limits : Fin 9 → ℕ) (s : Fin N → ZMod q)
    (f : Fin 9 → Fin N) (i : Fin 9) : Finset (ZMod q × ZMod q) :=
  excGen C (limits i) (s (f i)) ∪
  crossAiE C (tag87SlotDepth limits i (.a i)) (s (f i)) ∪
  ((univ.filter fun j : Fin 9 => j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63).biUnion
    fun j => crossBE_v1 C (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)))

open scoped Classical in
private theorem card_star9ROU_le {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (C : CurveData q E) (hneg : C.c ≤ (-C.r).val) (limits : Fin 9 → ℕ)
    (s : Fin N → ZMod q) (yHub : Fin 256 → ZMod q) (f : Fin 9 → Fin N) (i : Fin 9) (z9 : ZMod q) :
    (star9ROU C limits s yHub f i z9).card ≤ star9AllKeysUROGen C limits i * q ^ 255 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hpow256 : (univ : Finset (Fin 256 → ZMod q)).card = q * q ^ 255 := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; ring
  have h1 : (starMatchedU (PQSB.Lmax (limits i - 7 - derLen C.r.val)) (s (f i)) z9 ×ˢ
        (univ : Finset (Fin 256 → ZMod q))).card
      ≤ 4 * PQSB.Lmax (limits i - 7 - derLen C.r.val) * q * q ^ 255 := by
    rw [card_product, hpow256, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_starMatchedU_le _ _ _))
  have h2 : (((sumsNeg C (limits i) (s (f i))).image fun sm => sm - z9) ×ˢ
        (univ : Finset (Fin 256 → ZMod q))).card
      ≤ 4 * PQSB.Lmax (limits i - 7 - derLen (-C.r).val) * q * q ^ 255 := by
    have hfib_nr : (C.fib (-C.r)).card ≤ 2 := by
      have := C.card_fib (-C.r); rwa [ite_eq_right (by omega)] at this
    have hsn : (((sumsNeg C (limits i) (s (f i))).image fun sm => sm - z9)).card
        ≤ 4 * PQSB.Lmax (limits i - 7 - derLen (-C.r).val) := by
      refine card_image_le.trans (card_image_le.trans ?_)
      rw [card_product, card_product, Nat.card_Icc, Nat.add_sub_cancel]
      calc PQSB.Lmax (limits i - 7 - derLen (-C.r).val) * ((C.fib (-C.r)).card * (signs q).card)
          ≤ PQSB.Lmax (limits i - 7 - derLen (-C.r).val) * (2 * 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hfib_nr (card_signs_le _))
        _ = 4 * PQSB.Lmax (limits i - 7 - derLen (-C.r).val) := by ring
    rw [card_product, hpow256, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsn)
  have h3 := card_crossAiURO_le C hneg (tag87SlotDepth limits i (.a i)) (s (f i)) yHub z9
  have h4 := card_badHubGateEq_le yHub
  have h5 : ((univ.filter fun j : Fin 9 => j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63).biUnion
        fun j => crossBU C (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)) z9 ×ˢ
          (univ : Finset (Fin 256 → ZMod q))).card
      ≤ (∑ j : Fin 9,
          if j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63 then
            8 + 4 * PQSB.Lmax (tag87SlotDepth limits i (.b j) - 7 - derLen (-C.r).val)
          else 0) * q * q ^ 255 := by
    rw [← Finset.sum_filter, Finset.sum_mul, Finset.sum_mul]
    refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
    rw [card_product, hpow256, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (card_crossBU_le C hneg (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)) z9))
  have h6 := card_pairVne1RO_le C (limits i) (s (f i)) (s (f i)) yHub z9
  have h7 : ((univ.filter fun j : Fin 9 => j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63).biUnion
        fun j => pairVne1RO C (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)) yHub z9).card
      ≤ 255 * (∑ j : Fin 9,
          if j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63 then
            16 * PQSB.KD q (tag87SlotDepth limits i (.b j)) +
              48 * PQSB.JD q C.c (tag87SlotDepth limits i (.b j))
          else 0) * q ^ 255 := by
    rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    exact card_biUnion_le.trans (sum_le_sum fun j _ =>
      card_pairVne1RO_le C (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)) yHub z9)
  unfold star9ROU star9AllKeysUROGen
  dsimp only
  have huA := (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)) h4)) h5)
  have huB := (card_union_le _ _).trans (Nat.add_le_add h6 h7)
  have huAll := (card_union_le _ _).trans (Nat.add_le_add huA huB)
  refine huAll.trans (le_of_eq ?_)
  ring

open scoped Classical in
private theorem card_star9ROE2_le {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (C : CurveData q E) (limits : Fin 9 → ℕ)
    (s : Fin N → ZMod q) (f : Fin 9 → Fin N) (i : Fin 9) :
    (star9ROE2 C limits s f i).card ≤ star9AllKeysEROGen C limits i := by
  unfold star9ROE2 star9AllKeysEROGen
  have h1 := card_excGen_le C (limits i) (s (f i))
  have h2 := card_crossAiE_le C (tag87SlotDepth limits i (.a i)) (s (f i))
  have h3 : ((univ.filter fun j : Fin 9 => j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63).biUnion
        fun j => crossBE_v1 C (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j))).card
      ≤ ∑ j : Fin 9,
          if j ≠ i ∧ tag87SlotDepth limits i (.b j) ≤ 63 then
            16 * PQSB.KD q (tag87SlotDepth limits i (.b j)) +
              48 * PQSB.JD q C.c (tag87SlotDepth limits i (.b j))
          else 0 := by
    rw [← Finset.sum_filter]
    exact card_biUnion_le.trans (sum_le_sum fun j _ =>
      card_crossBE_v1_le C (tag87SlotDepth limits i (.b j)) (s (f i)) (s (f j)))
  exact (card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)

open scoped Classical in
/-- **Polymorphic 9-spoke RO-averaged all-18-key star bound** over any prime `q`, pool size `N`,
and fixed `yHub` (averaging over `(z, yGate)`, ZERO `hdiff` hypothesis needed). -/
theorem star9_allkeys_ro_gen {q N : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) (limits : Fin 9 → ℕ)
    (hL : ∀ i : Fin 9, 2 * PQSB.Lmax (limits i - 7 - derLen C.r.val) < q)
    (π : Fin 9 ≃ Fin 9)
    (s : Fin N → ZMod q)
    (hs_dist : ∀ a b : Fin N, a ≠ b → s a ≠ s b ∧ s a ≠ -s b)
    (yHub : Fin 256 → ZMod q)
    (G Tg : Finset (Fin N)) :
    (univ.filter (Star87AllKeysROEvent C limits s yHub G Tg)).card
      ≤ PQSB.tag87ArrangementCount N G Tg *
        ((q * (∏ i : Fin 9, star9AllKeysUROGen C limits i) +
          (∑ k : Fin 9,
            (∏ m : Fin 9, if m < k then star9AllKeysUROGen C limits (π m) else 1) *
            star9AllKeysEROGen C limits (π k) * q ^ (17 - 2 * k.val)) +
          star9AllKeysTROGen C limits (π 0)) * (q ^ 255) ^ 9) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let g0 : Fin 9 := π 0
  have hperF : ∀ f : Fin 9 → Fin N,
      (∃ g : Fin 5 → Fin N, PQSB.IsTag87Arrangement N G Tg f g) →
      (univ.filter fun p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) =>
          Star87AllKeysForF C limits s yHub p.2 f p.1).card ≤
        (q * (∏ i : Fin 9, star9AllKeysUROGen C limits i) +
          (∑ k : Fin 9,
            (∏ m : Fin 9, if m < k then star9AllKeysUROGen C limits (π m) else 1) *
            star9AllKeysEROGen C limits (π k) * q ^ (17 - 2 * k.val)) +
          star9AllKeysTROGen C limits g0) * (q ^ 255) ^ 9 := by
    intro f hf
    obtain ⟨g, hinj, -⟩ := hf
    have hgate_mem : ∀ (p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q)) (i : Fin 9)
        (slot : Tag87PkSlot),
        (∀ j : Fin 9, j ≠ i → slot ≠ .a j) →
        Star87GateAllKeysAccepts C limits s yHub p.2 f i slot p.1 →
        (p.1 i.castSucc, p.2 i) ∈ star9ROU C limits s yHub f i (p.1 (Fin.last 9)) ∨
          (p.1 (Fin.last 9), p.1 i.castSucc) ∈ star9ROE2 C limits s f i := by
      intro p i slot hnoAj ⟨hdep, hpred⟩
      cases slot with
      | a j =>
        have hji : j = i := by by_contra hne; exact hnoAj j hne rfl
        subst j; dsimp only at hpred; rw [ite_eq_left rfl] at hpred
        by_cases hbad : (p.1 i.castSucc, p.2 i) ∈ badHubGateEq yHub
        · left; unfold star9ROU
          rw [mem_union, mem_union, mem_union]; exact Or.inl (Or.inl (Or.inr hbad))
        · rcases crossAi_imp C hq hfr (hdiff_of_not_mem_badHubGateEq hbad) hpred with hu | he'
          · left; unfold star9ROU
            rw [mem_union, mem_union, mem_union, mem_union]
            exact Or.inl (Or.inl (Or.inl (Or.inr (mem_crossAiURO_of_mem C hu))))
          · right; unfold star9ROE2
            rw [mem_union, mem_union]; exact Or.inl (Or.inr he')
      | b j =>
        dsimp only at hpred
        by_cases hji : j = i
        · subst j; rw [ite_eq_left rfl] at hpred
          rcases relaxed_imp_ro C hq hfr (hL i) hpred with hm | hneg_m | hvne | hgen
          · left; unfold star9ROU
            rw [mem_union, mem_union, mem_union, mem_union, mem_union]
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_product.mpr ⟨hm, mem_univ _⟩)))))
          · left; unfold star9ROU
            rw [mem_union, mem_union, mem_union, mem_union, mem_union]
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_product.mpr ⟨hneg_m, mem_univ _⟩)))))
          · left; unfold star9ROU
            rw [mem_union]; right; rw [mem_union]; exact Or.inl hvne
          · right; unfold star9ROE2
            rw [mem_union, mem_union]; exact Or.inl (Or.inl hgen)
        · rw [ite_eq_right hji] at hpred
          have hne_f : f i ≠ f j := fun heq => hji (hinj heq).symm
          obtain ⟨hne1, hne2⟩ := hs_dist (f i) (f j) hne_f
          rcases crossB_imp_ro C hq hfr hne1 hne2 hpred with hu | hvne | he'
          · left; unfold star9ROU
            rw [mem_union, mem_union]
            exact Or.inl (Or.inr (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hji, hdep⟩,
              mem_product.mpr ⟨hu, mem_univ _⟩⟩))
          · left; unfold star9ROU
            rw [mem_union]; right; rw [mem_union]
            exact Or.inr (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hji, hdep⟩, hvne⟩)
          · right; unfold star9ROE2
            rw [mem_union]
            exact Or.inr (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hji, hdep⟩, he'⟩)
    let SMain := univ.filter fun p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) =>
      ∀ i : Fin 9, (p.1 i.castSucc, p.2 i) ∈ star9ROU C limits s yHub f i (p.1 (Fin.last 9))
    let SExc : Fin 9 → Finset ((Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q)) := fun k =>
      univ.filter fun p =>
        (∀ m : Fin 9, m < k →
          (p.1 (π m).castSucc, p.2 (π m)) ∈ star9ROU C limits s yHub f (π m) (p.1 (Fin.last 9))) ∧
        (p.1 (Fin.last 9), p.1 (π k).castSucc) ∈ star9ROE2 C limits s f (π k)
    let SAj : Finset ((Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q)) :=
      (univ : Finset (Fin 9)).biUnion fun i =>
        (univ.filter fun j : Fin 9 => j ≠ i).biUnion fun j =>
          if i = g0 ∨ j = g0 then
            univ.filter fun p =>
              (p.1 (Fin.last 9), p.1 i.castSucc, p.1 j.castSucc) ∈
                crossAjT C (tag87SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub (p.2 i)
          else
            univ.filter fun p =>
              (p.1 (Fin.last 9), p.1 i.castSucc, p.1 j.castSucc) ∈
                crossAjT C (tag87SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub (p.2 i) ∧
              (p.1 g0.castSucc, p.2 g0) ∈ star9ROU C limits s yHub f g0 (p.1 (Fin.last 9))
    have hsplit : (univ.filter fun p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) =>
        Star87AllKeysForF C limits s yHub p.2 f p.1) ⊆ SMain ∪ univ.biUnion SExc ∪ SAj := by
      intro p hp
      obtain ⟨pkSlot, hacc⟩ := (mem_filter.mp hp).2
      by_cases hAj : ∃ i j : Fin 9, j ≠ i ∧ pkSlot i = .a j
      · obtain ⟨i, j, hij, hslot⟩ := hAj
        by_cases h0 : i = g0 ∨ j = g0
        · rw [mem_union]; right
          have hi := hacc i; rw [hslot] at hi
          dsimp only [Star87GateAllKeysAccepts] at hi; rw [ite_eq_right hij] at hi
          rw [mem_biUnion]
          refine ⟨i, mem_univ _, mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hij⟩, ?_⟩⟩
          rw [ite_eq_left h0]
          exact mem_filter.mpr ⟨mem_univ _, crossAj_imp C hq hfr hi.2⟩
        · by_cases hg0Aj : ∃ m : Fin 9, m ≠ g0 ∧ pkSlot g0 = .a m
          · obtain ⟨m, hmg0, hslot0⟩ := hg0Aj
            rw [mem_union]; right
            have hg0 := hacc g0; rw [hslot0] at hg0
            dsimp only [Star87GateAllKeysAccepts] at hg0; rw [ite_eq_right hmg0] at hg0
            rw [mem_biUnion]
            refine ⟨g0, mem_univ _, mem_biUnion.mpr ⟨m, mem_filter.mpr ⟨mem_univ _, hmg0⟩, ?_⟩⟩
            rw [ite_eq_left (Or.inl rfl)]
            exact mem_filter.mpr ⟨mem_univ _, crossAj_imp C hq hfr hg0.2⟩
          · push Not at hg0Aj
            rcases hgate_mem p g0 (pkSlot g0) hg0Aj (hacc g0) with hu0 | he0
            · rw [mem_union]; right
              have hi := hacc i; rw [hslot] at hi
              dsimp only [Star87GateAllKeysAccepts] at hi; rw [ite_eq_right hij] at hi
              rw [mem_biUnion]
              refine ⟨i, mem_univ _, mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hij⟩, ?_⟩⟩
              rw [ite_eq_right h0]
              exact mem_filter.mpr ⟨mem_univ _, crossAj_imp C hq hfr hi.2, hu0⟩
            · rw [mem_union, mem_union]; left; right
              rw [mem_biUnion]
              exact ⟨0, mem_univ _, mem_filter.mpr ⟨mem_univ _, fun m hm => absurd hm (by omega), he0⟩⟩
      · push Not at hAj
        have hall : ∀ i : Fin 9,
            (p.1 i.castSucc, p.2 i) ∈ star9ROU C limits s yHub f i (p.1 (Fin.last 9)) ∨
            (p.1 (Fin.last 9), p.1 i.castSucc) ∈ star9ROE2 C limits s f i :=
          fun i => hgate_mem p i (pkSlot i) (fun j hj => hAj i j hj) (hacc i)
        rw [mem_union, mem_union]; left
        by_cases hm : ∀ k : Fin 9,
            (p.1 (π k).castSucc, p.2 (π k)) ∈ star9ROU C limits s yHub f (π k) (p.1 (Fin.last 9))
        · left
          refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
          have hmi := hm (π.symm i)
          rwa [Equiv.apply_symm_apply] at hmi
        · right
          push Not at hm
          set bad := univ.filter fun k : Fin 9 =>
            (p.1 (π k).castSucc, p.2 (π k)) ∉ star9ROU C limits s yHub f (π k) (p.1 (Fin.last 9))
          have hne : bad.Nonempty := by
            obtain ⟨k, hk⟩ := hm; exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
          let k0 := bad.min' hne
          have hk0_notU :
              (p.1 (π k0).castSucc, p.2 (π k0)) ∉ star9ROU C limits s yHub f (π k0) (p.1 (Fin.last 9)) :=
            (mem_filter.mp (min'_mem bad hne)).2
          have hk0_E : (p.1 (Fin.last 9), p.1 (π k0).castSucc) ∈ star9ROE2 C limits s f (π k0) :=
            (hall (π k0)).resolve_left hk0_notU
          have hprev : ∀ m : Fin 9, m < k0 →
              (p.1 (π m).castSucc, p.2 (π m)) ∈ star9ROU C limits s yHub f (π m) (p.1 (Fin.last 9)) := by
            intro m hm'; by_contra hnot
            exact not_le_of_gt hm' (min'_le bad m (mem_filter.mpr ⟨mem_univ _, hnot⟩))
          rw [mem_biUnion]
          exact ⟨k0, mem_univ _, mem_filter.mpr ⟨mem_univ _, hprev, hk0_E⟩⟩
    have hU_card : ∀ i z9,
        (star9ROU C limits s yHub f i z9).card ≤ star9AllKeysUROGen C limits i * q ^ 255 :=
      fun i z9 => card_star9ROU_le C hneg limits s yHub f i z9
    have hE_card : ∀ i, (star9ROE2 C limits s f i).card ≤ star9AllKeysEROGen C limits i :=
      fun i => card_star9ROE2_le C limits s f i
    have hSAj_card : SAj.card ≤ star9AllKeysTROGen C limits g0 * (q ^ 255) ^ 9 := by
      unfold SAj star9AllKeysTROGen
      rw [Finset.sum_mul]
      refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_mul]
      refine card_biUnion_le.trans (sum_le_sum fun j hj => ?_)
      have hij : j ≠ i := (mem_filter.mp hj).2
      split_ifs with h0
      · exact card_star9_triple_lift_plain_ro hij
          (fun yGi => crossAjT C (tag87SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub yGi)
          _ (fun yGi => card_crossAjT_le C hneg (tag87SlotDepth limits i (.a j))
              (s (f i)) (s (f j)) yHub yGi)
      · push Not at h0
        exact card_star9_triple_lift_peel_ro hij (Ne.symm h0.1) (Ne.symm h0.2)
          (fun yGi => crossAjT C (tag87SlotDepth limits i (.a j)) (s (f i)) (s (f j)) yHub yGi)
          _ (fun yGi => card_crossAjT_le C hneg (tag87SlotDepth limits i (.a j))
              (s (f i)) (s (f j)) yHub yGi)
          (star9ROU C limits s yHub f g0) (star9AllKeysUROGen C limits g0) (hU_card g0)
    have hSMain_card := card_star9_main_ro (star9ROU C limits s yHub f) (star9AllKeysUROGen C limits) hU_card
    have hSExc_card : (univ.biUnion SExc).card ≤
        (∑ k : Fin 9,
          (∏ m : Fin 9, if m < k then star9AllKeysUROGen C limits (π m) else 1) *
          star9AllKeysEROGen C limits (π k) * q ^ (17 - 2 * k.val)) * (q ^ 255) ^ 9 := by
      rw [Finset.sum_mul]
      exact card_biUnion_le.trans (sum_le_sum fun k _ =>
        card_star9_exc_step_ro π (star9ROU C limits s yHub f) (star9ROE2 C limits s f)
          (star9AllKeysUROGen C limits) (star9AllKeysEROGen C limits) hU_card hE_card k)
    calc (univ.filter fun p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q) =>
            Star87AllKeysForF C limits s yHub p.2 f p.1).card
        ≤ (SMain ∪ univ.biUnion SExc ∪ SAj).card := card_le_card hsplit
      _ ≤ SMain.card + (univ.biUnion SExc).card + SAj.card :=
          (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ (q * (∏ i : Fin 9, star9AllKeysUROGen C limits i)) * (q ^ 255) ^ 9 +
          (∑ k : Fin 9,
            (∏ m : Fin 9, if m < k then star9AllKeysUROGen C limits (π m) else 1) *
            star9AllKeysEROGen C limits (π k) * q ^ (17 - 2 * k.val)) * (q ^ 255) ^ 9 +
          star9AllKeysTROGen C limits g0 * (q ^ 255) ^ 9 :=
          Nat.add_le_add (Nat.add_le_add hSMain_card hSExc_card) hSAj_card
      _ = _ := by ring
  exact card_star9_ro_validF_biUnion G Tg (Star87AllKeysROEvent C limits s yHub G Tg)
    (fun f p => Star87AllKeysForF C limits s yHub p.2 f p.1) (fun _ h => h) _ hperF

/-- RO-averaged per-gate uniform upper bound `u_ro(i)` for `tags-87`. -/
def tag87AllKeysURO (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth tag87D87 i (.a i)
  let uBase :=
    4 * PQSB.Lmax (tag87D87 i - 28) +
    4 * PQSB.Lmax (tag87D87 i - 40) +
    (3 + 4 * PQSB.Lmax (diA - 40) +
      255 * 2 * (16 * (PQSB.secpP - PQSB.secpQ) + 3 * PQSB.Lmax ((diA - 7) / 2))) +
    255 +
    ∑ j : Fin 9,
      if j ≠ i ∧ tag87SlotDepth tag87D87 i (.b j) ≤ 63 then
        8 + 4 * PQSB.Lmax (tag87SlotDepth tag87D87 i (.b j) - 40)
      else 0
  let eVne1 :=
    exc1Secp (tag87D87 i) +
    ∑ j : Fin 9,
      if j ≠ i ∧ tag87SlotDepth tag87D87 i (.b j) ≤ 63 then
        exc1Secp (tag87SlotDepth tag87D87 i (.b j))
      else 0
  uBase * PQSB.secpQ + 255 * eVne1

/-- RO-averaged per-gate `v = 1, x ∉ {±r}` pair upper bound `e_ro(i)` for `tags-87`. -/
def tag87AllKeysERO (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth tag87D87 i (.a i)
  exc1Secp (tag87D87 i) + exc1Secp diA +
  ∑ j : Fin 9,
    if j ≠ i ∧ tag87SlotDepth tag87D87 i (.b j) ≤ 63 then
      exc1Secp (tag87SlotDepth tag87D87 i (.b j))
    else 0

/-- RO-averaged 3-variable cross-key `A_j` (`j ≠ i`) numerator for `tags-87` peeled on `g0 = 8`. -/
def tag87AllKeysTRO : ℕ :=
  ∑ i : Fin 9, ∑ j : Fin 9,
    if j ≠ i then
      let d := tag87SlotDepth tag87D87 i (.a j)
      let base := 16 * PQSB.Lmax (d - 28) + 16 * PQSB.Lmax (d - 40) + genOtherSecp d
      if i = tag87AllKeysPerm 0 ∨ j = tag87AllKeysPerm 0 then base * PQSB.secpQ ^ 17
      else base * tag87AllKeysURO (tag87AllKeysPerm 0) * PQSB.secpQ ^ 15
    else 0

/-- Total RO-averaged unconditional all-18-key numerator for `tags-87` (divided by `secpQ^19`
after cancelling `(secpQ^255)^9`). -/
def tag87AllKeysRONum : ℕ :=
  PQSB.secpQ * (∏ i : Fin 9, tag87AllKeysURO i) +
  (∑ k : Fin 9,
    (∏ m : Fin 9, if m < k then tag87AllKeysURO (tag87AllKeysPerm m) else 1) *
    tag87AllKeysERO (tag87AllKeysPerm k) * PQSB.secpQ ^ (17 - 2 * k.val)) +
  tag87AllKeysTRO

set_option maxRecDepth 200000 in
/-- Kernel-checked scaled bound for `tags-87` RO-averaged all-18-key numerator:
`tag87AllKeysRONum / secpQ^19 < 9279494 / 2^110 ≈ 2^(-86.854385)` (`+4.671` b free over `82.183`). -/
theorem tag87AllKeysRO_scaled :
    tag87AllKeysRONum * 2 ^ 110 < 9279494 * PQSB.secpQ ^ 19 := by decide +kernel

set_option maxRecDepth 200000 in
/-- Kernel-checked bit-security certificates for `tags-87` RO-averaged bound:
`< 2^(-86.854)` (`α^1000 * 2^86854 < 1`) and `< 2^(-86.8543)` (`α^10000 * 2^868543 < 1`). -/
theorem tag87AllKeysRO_target_86 :
    9279494 ^ 1000 * 2 ^ 86854 < (2 ^ 110) ^ 1000 ∧
    9279494 ^ 10000 * 2 ^ 868543 < (2 ^ 110) ^ 10000 := by decide +kernel

theorem tag87AllKeysRO_ratio_lt :
    ((tag87AllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ 1000 * 2 ^ 86854 < 1 ∧
    ((tag87AllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ 10000 * 2 ^ 868543 < 1 := by
  have hD : 0 < PQSB.secpQ ^ 19 := pow_pos PQSB.secpQ_pos 19
  have hcast : ((PQSB.secpQ ^ 19 : ℕ) : ℚ) = (PQSB.secpQ : ℚ) ^ 19 := by push_cast; rfl
  rw [← hcast]
  exact ⟨ratio_pow_lt_one_of_scaled hD (by decide) tag87AllKeysRO_scaled tag87AllKeysRO_target_86.1,
         ratio_pow_lt_one_of_scaled hD (by decide) tag87AllKeysRO_scaled tag87AllKeysRO_target_86.2⟩

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- **RO-averaged unconditional all-18-key secp256k1 density bound for `tags-87`** (NO `hdiff`
hypothesis): lifts `tags-87` from `< 2^(-82.183)` to `< 2^(-86.854)` (`+4.671` b free) on the
exact unchanged shipped script. -/
theorem star9_allkeys_tags87_ro_secp
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (s : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → s a ≠ s b ∧ s a ≠ -s b)
    (yHub : Fin 256 → ZMod PQSB.secpQ)
    (G Tg : Finset (Fin 84)) (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1) :
    (univ.filter (Star87AllKeysROEvent C tag87D87 s yHub G Tg)).card
      ≤ tag87AllKeysRONum * (PQSB.secpQ ^ 255) ^ 9 := by
  have hfr := C.fiber_r PQSB.secpQ_ne_two (by rw [hc, hr]; exact PQSB.secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, PQSB.neg_r_val C hr]; exact PQSB.secpR_ge.2
  have hqle : PQSB.secpQ ≤ 2 ^ 256 := PQSB.secpQ_range.2.le
  have hcq : PQSB.secpP - PQSB.secpQ ≤ PQSB.secpQ := by decide +kernel
  have he28 : ∀ d : ℕ, d - 7 - derLen C.r.val = d - 28 := fun d => by
    rw [hr, PQSB.derLen_secpR]; omega
  have he40 : ∀ d : ℕ, d - 7 - derLen (-C.r).val = d - 40 := fun d => by
    rw [PQSB.neg_r_val C hr, PQSB.derLen_secpQ_sub_secpR]; omega
  have hKD : ∀ d : ℕ, PQSB.KD PQSB.secpQ d = PQSB.KDc PQSB.secpQ d := fun d =>
    PQSB.KD_eq_KDc hqle d
  have hJD : ∀ d : ℕ, PQSB.JD PQSB.secpQ (PQSB.secpP - PQSB.secpQ) d =
      PQSB.JDc PQSB.secpQ (PQSB.secpP - PQSB.secpQ) d :=
    fun d => PQSB.JD_eq_JDc hqle hcq d
  have hD59 : ∀ i : Fin 9, tag87D87 i ≤ 59 := by intro i; fin_cases i <;> decide
  have hL : ∀ i : Fin 9, 2 * PQSB.Lmax (tag87D87 i - 7 - derLen C.r.val) < PQSB.secpQ := by
    intro i; rw [he28]; exact PQSB.two_Lmax_lt_secpQ (hD59 i)
  have h1 := star9_allkeys_ro_gen C PQSB.secpQ_ne_two hfr hneg tag87D87 hL tag87AllKeysPerm
    s hs_dist yHub G Tg
  have hU_eq : ∀ i, star9AllKeysUROGen C tag87D87 i = tag87AllKeysURO i := fun i => by
    simp only [star9AllKeysUROGen, tag87AllKeysURO, exc1Secp, he28, he40, hc, hKD, hJD]
  have hE_eq : ∀ i, star9AllKeysEROGen C tag87D87 i = tag87AllKeysERO i := fun i => by
    simp only [star9AllKeysEROGen, tag87AllKeysERO, exc1Secp, hc, hKD, hJD]
  have hT_eq : star9AllKeysTROGen C tag87D87 (tag87AllKeysPerm 0) = tag87AllKeysTRO := by
    simp only [star9AllKeysTROGen, tag87AllKeysTRO, genOtherSecp, he28, he40, hc, hKD, hJD, hU_eq]
  simp only [hU_eq, hE_eq, hT_eq] at h1
  calc _ ≤ PQSB.tag87ArrangementCount 84 G Tg * (tag87AllKeysRONum * (PQSB.secpQ ^ 255) ^ 9) := h1
    _ ≤ 1 * (tag87AllKeysRONum * (PQSB.secpQ ^ 255) ^ 9) := Nat.mul_le_mul_right _ hA
    _ = tag87AllKeysRONum * (PQSB.secpQ ^ 255) ^ 9 := one_mul _

end StarPeel9RO

/-! ## Section 3: Layer 1 — Arbitrary Witness Extraction (No Hash Assumptions) -/

/-- The selection certificate of an accepted `tags-87` spend: 9 opened commitment indices `es`,
5 tag commitment indices `tags`, and the exact pubkey slot `pkSlot i : Tag87PkSlot` hit by
`OP_SIZE OP_PICK` at each gate `i : Fin 9`. -/
structure Tag87Cert where
  es     : Fin 9 → Fin 84
  tags   : Fin 5 → Fin 84
  pkSlot : Fin 9 → Tag87PkSlot

/-- **What an accepted spend of `tag87Script` proves about its witness `w`** without any hash
collision or preimage assumption. -/
structure Tag87Extracted {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (w : List ByteArray) (c : Tag87Cert) : Prop where
  w_len              : w.length = 53
  accepts            : PQSB.Tag87Accepts 84 c.es c.tags
  picks_from_witness : ∃ nums rest,
    PQSB.tag87PoolRun (List.finRange 84) c.es c.tags = some (nums, rest) ∧
    ∀ i : Fin 9, decodeNum (tag87WitIdx w i) = some (Int.ofNat (nums i))
  sigma_commit       : ∀ i : Fin 9, ops.hash160 (tag87WitSigma w i) = coms (c.es i)
  tag_commit         : ∀ k : Fin 5, ops.ripemd160 (tag87WitTag w k) = coms (c.tags k)
  m15_ok             : decodeNum (tag87WitM15 w) = some 15
  dummy_empty        : (tag87WitDummy w).size = 0
  pad_true           : castToBool pad = true
  owner_ecv          : ∃ (P : E) (rO sO : ℕ) (vO : Fin 256),
    decodePt pub = some P ∧
    parseStrictDER (tag87WitOwnerSig w) = some (rO, sO, vO) ∧
    0 < rO ∧ rO < q ∧ 0 < sO ∧ sO < q ∧
    ECV C.G C.xc P
      (dig .witnessV0 (tag87CodeAfterSep coms pub pad limits 0) vO)
      (rO : ZMod q) (sO : ZMod q)
  Sigma_sig          : ∀ i : Fin 9, ∃ r s v,
    parseStrictDER (tag87WitSigma w i) = some (r, s, v) ∧ 0 < r ∧ r < q ∧ 0 < s ∧ s < q
  T_sig              : ∀ i : Fin 9, ∃ x t v,
    parseStrictDER (tag87WitT w i) = some (x, t, v) ∧
    0 < x ∧ x < q ∧ 0 < t ∧ t < q ∧
    9 ≤ (tag87WitT w i).size ∧ (tag87WitT w i).size ≤ 63 ∧
    ¬ (64 ≤ (tag87WitT w i).size ∧ (tag87WitT w i).size ≤ 73) ∧
    (tag87WitT w i).size = tag87SlotDepth limits i (c.pkSlot i) ∧
    derLen x + derLen t + 7 ≤ tag87SlotDepth limits i (c.pkSlot i)
  star_ecv           :
    ∃ (A B : Fin 9 → E) (rS sS : Fin 9 → ℕ) (vS : Fin 9 → Fin 256)
      (xT tT : Fin 9 → ℕ) (vT : Fin 9 → Fin 256),
      ∀ i : Fin 9,
        decodePt (tag87WitA w i) = some (A i) ∧ decodePt (tag87WitB w i) = some (B i) ∧
        parseStrictDER (tag87WitSigma w i) = some (rS i, sS i, vS i) ∧
        parseStrictDER (tag87WitT w i) = some (xT i, tT i, vT i) ∧
        0 < rS i ∧ rS i < q ∧ 0 < sS i ∧ sS i < q ∧
        0 < xT i ∧ xT i < q ∧ 0 < tT i ∧ tT i < q ∧
        derLen (xT i) + derLen (tT i) + 7 ≤ tag87SlotDepth limits i (c.pkSlot i) ∧
        ECV C.G C.xc (A i)
          (dig .witnessV0 (tag87CodeAfterSep coms pub pad limits i.castSucc) (vS i))
          (rS i : ZMod q) (sS i : ZMod q) ∧
        ECV C.G C.xc (B i)
          (dig .witnessV0 (tag87CodeAfterSep coms pub pad limits (Fin.last 9)) (vS i))
          (rS i : ZMod q) (sS i : ZMod q) ∧
        ECV C.G C.xc (A i)
          (dig .witnessV0 (tag87CodeAfterSep coms pub pad limits (Fin.last 9)) (vT i))
          (xT i : ZMod q) (tT i : ZMod q) ∧
        ECV C.G C.xc (match c.pkSlot i with | .a j => A j | .b j => B j)
          (dig .witnessV0 (tag87CodeAfterSep coms pub pad limits i.castSucc) (vT i))
          (xT i : ZMod q) (tT i : ZMod q)

section Layer1_87

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- **Layer 1 extraction for `tags-87`.** Given `Tag87PickSound`, `CryptoSpec`, valid window
profile `limits`, and zero dead-zone hits, any witness accepted by `evalSegwitV0` on
`tag87Script coms pub pad limits` yields a certificate `c : Tag87Cert` satisfying
`Tag87Extracted`. -/
theorem tag87_accept_extract
    (hpick : Tag87PickSound)
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (hspec : CryptoSpec ops C dig decodePt)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (w : List ByteArray)
    (hacc : evalSegwitV0 ops (tag87Script coms pub pad limits) w = true) :
    ∃ c : Tag87Cert, Tag87Extracted ops C dig decodePt coms pub pad limits w c := by
  set sc := tag87Script coms pub pad limits
  obtain ⟨hwlen, hown, es, tags, nums, rest, st4, st5, top, hpool, hrestLen, hnums, hSigCom,
    hTagCom, hgates, hhubRun, hstk5, htop5⟩ :=
    hpick ops coms pub pad limits w hspec.ripemd160_size hc hpub hpad hlim hacc
  have hP0sz : ∀ x ∈ rest.map coms, x.size = 20 := by
    intro x hx; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact hc j
  obtain ⟨⟨n4, pc4, rfl⟩, hrawGates⟩ :=
    tag87_gates_inv_raw hlim (by rw [List.length_map, hrestLen]) hP0sz hgates
  obtain ⟨hhub, -, hpadTrue, -⟩ := tag87_hub_inv hpad hhubRun hstk5 htop5
  have hslot_ex : ∀ i : Fin 9,
      ∃ slot : Tag87PkSlot, Tag87GateChecks ops sc coms pub limits w i slot :=
    fun i => tag87_gate_classify hlim (hdz i) (hrawGates i) hhub
  choose pkSlot hgateChecks using hslot_ex
  have hcode : ∀ (k : Fin 10) (sig : ByteArray),
      singleSigScriptCode .witnessV0 sc (tag87SepOffset coms pub limits k) sig =
        tag87CodeAfterSep coms pub pad limits k :=
    fun k _ => tag87Script_extract_sep coms pub pad limits k
  have hcode' : ∀ (k : Fin 10),
      sc.extract (tag87SepOffset coms pub limits k) sc.size =
        tag87CodeAfterSep coms pub pad limits k :=
    fun k => tag87Script_extract_sep coms pub pad limits k
  rw [show (0 : ℕ) = tag87SepOffset coms pub limits 0 from rfl, hcode 0] at hown
  obtain ⟨rO, sO, vO, hpO, -, hrO0, hrOq, hsO0, hsOq, PO, hPO, eOwn⟩ :=
    checkSig_eq_some_true hspec hown
  have hhubDec : ∀ i : Fin 9,
      ∃ (Ai Bi : E) (rSi sSi : ℕ) (vSi : Fin 256) (xTi tTi : ℕ) (vTi : Fin 256),
        decodePt (tag87WitA w i) = some Ai ∧ decodePt (tag87WitB w i) = some Bi ∧
        parseStrictDER (tag87WitSigma w i) = some (rSi, sSi, vSi) ∧
        parseStrictDER (tag87WitT w i) = some (xTi, tTi, vTi) ∧
        0 < rSi ∧ rSi < q ∧ 0 < sSi ∧ sSi < q ∧
        0 < xTi ∧ xTi < q ∧ 0 < tTi ∧ tTi < q ∧
        ECV C.G C.xc Ai (dig .witnessV0 (tag87CodeAfterSep coms pub pad limits (Fin.last 9)) vTi)
          (xTi : ZMod q) (tTi : ZMod q) ∧
        ECV C.G C.xc Bi (dig .witnessV0 (tag87CodeAfterSep coms pub pad limits (Fin.last 9)) vSi)
          (rSi : ZMod q) (sSi : ZMod q) := by
    intro i
    obtain ⟨hTA, hSB⟩ := hhub.2.2 i
    rw [hcode' (Fin.last 9)] at hTA hSB
    obtain ⟨xTi, tTi, vTi, hpT, -, hx0, hxq, ht0, htq, Ai, hAi, eTA⟩ :=
      checkSig_eq_some_true hspec hTA
    obtain ⟨rSi, sSi, vSi, hpS, -, hr0, hrq, hs0, hsq, Bi, hBi, eSB⟩ :=
      checkSig_eq_some_true hspec hSB
    exact ⟨Ai, Bi, rSi, sSi, vSi, xTi, tTi, vTi, hAi, hBi, hpS, hpT,
      hr0, hrq, hs0, hsq, hx0, hxq, ht0, htq, eTA, eSB⟩
  choose A B rS sS vS xT tT vT hHubAll using hhubDec
  refine ⟨⟨es, tags, pkSlot⟩, hwlen, PQSB.tag87Accepts_iff.mpr ⟨nums, rest, hpool⟩,
    ⟨nums, rest, hpool, hnums⟩, hSigCom, hTagCom, hhub.1, hhub.2.1, hpadTrue,
    ⟨PO, rO, sO, vO, hPO, hpO, hrO0, hrOq, hsO0, hsOq, eOwn⟩, ?_, ?_,
    ⟨A, B, rS, sS, vS, xT, tT, vT, ?_⟩⟩
  · intro i
    obtain ⟨-, -, hpS, -, hr0, hrq, hs0, hsq, -⟩ := hHubAll i
    exact ⟨rS i, sS i, vS i, hpS, hr0, hrq, hs0, hsq⟩
  · intro i
    obtain ⟨-, -, -, hpT, -, -, -, -, hx0, hxq, ht0, htq, -⟩ := hHubAll i
    obtain ⟨h9, h63, hdep, -⟩ := hgateChecks i
    have hsz := parseStrictDER_size hpT hx0 ht0
    exact ⟨xT i, tT i, vT i, hpT, hx0, hxq, ht0, htq, h9, h63, by omega, hdep,
      by dsimp only; omega⟩
  · intro i
    obtain ⟨hAi, hBi, hpS, hpT, hr0, hrq, hs0, hsq, hx0, hxq, ht0, htq, eTA, eSB⟩ := hHubAll i
    obtain ⟨h9, h63, hdep, hokT, hokS⟩ := hgateChecks i
    rw [hcode' i.castSucc] at hokT hokS
    obtain ⟨rS', sS', vS', hpS', -, -, -, -, -, Ai', hAi', eSA⟩ := checkSig_eq_some_true hspec hokS
    rw [hpS] at hpS'; obtain ⟨rfl, rfl, rfl⟩ : rS i = rS' ∧ sS i = sS' ∧ vS i = vS' := by simpa using hpS'
    rw [hAi] at hAi'; obtain rfl := Option.some.inj hAi'
    obtain ⟨xT', tT', vT', hpT', -, -, -, -, -, Pk', hPk', eTPk⟩ := checkSig_eq_some_true hspec hokT
    rw [hpT] at hpT'; obtain ⟨rfl, rfl, rfl⟩ : xT i = xT' ∧ tT i = tT' ∧ vT i = vT' := by simpa using hpT'
    have hPk_eq : Pk' = match pkSlot i with | .a j => A j | .b j => B j := by
      cases hsp : pkSlot i with
      | a j =>
        rw [hsp] at hPk'; simp only [tag87WitPk] at hPk'
        rw [(hHubAll j).1] at hPk'; exact (Option.some.inj hPk').symm
      | b j =>
        rw [hsp] at hPk'; simp only [tag87WitPk] at hPk'
        rw [(hHubAll j).2.1] at hPk'; exact (Option.some.inj hPk').symm
    rw [hPk_eq] at eTPk
    have hsz := parseStrictDER_size hpT hx0 ht0
    exact ⟨hAi, hBi, hpS, hpT, hr0, hrq, hs0, hsq, hx0, hxq, ht0, htq, by dsimp only; omega,
      eSA, eSB, eTA, eTPk⟩

end Layer1_87

/-! ## Section 4: Layer 2 — Star & All-18-Key Density Bounds -/

section Layer2_87

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- **Opening-binding hypothesis for one `tags-87` execution** relative to disclosed sets
`(G, Tg)` on the 84-commitment pool and scalar table `sPool : Fin 84 → ZMod q`. -/
def Tag87OpeningBound (C : CurveData q E) (G Tg : Finset (Fin 84))
    (sPool : Fin 84 → ZMod q) (w : List ByteArray) (c : Tag87Cert) : Prop :=
  (∀ i : Fin 9, c.es i ∈ G) ∧
  (∀ k : Fin 5, c.tags k ∈ G ∪ Tg) ∧
  (∀ i : Fin 9, ∃ r s, parseStrictDER (tag87WitSigma w i) = some (r, s, 1) ∧
    (r : ZMod q) = C.r ∧ (s : ZMod q) = sPool (c.es i))

/-- **Deterministic all-18-key bridge theorem for `tags-87`:**
maps any extracted bound witness into `Star87AllKeysEvent` (with forward-hashed openings
eliminated by `PQSB.isTag87Arrangement_iff_union`). -/
theorem tag87_extracted_counted_allkeys
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (z : Fin 10 → ZMod q)
    (hz : ∀ k : Fin 10, dig .witnessV0 (tag87CodeAfterSep coms pub pad limits k) 1 = z k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tag87CodeAfterSep coms pub pad limits (Fin.last 9)) v = yHub v)
    (hyGate : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tag87CodeAfterSep coms pub pad limits i.castSucc) v = yGate i v)
    (w : List ByteArray) (c : Tag87Cert)
    (he : Tag87Extracted ops C dig decodePt coms pub pad limits w c)
    (hb : Tag87OpeningBound C G Tg sPool w c) :
    Star87AllKeysEvent C limits sPool yHub yGate G Tg z := by
  have hinj : Function.Injective c.es := PQSB.injective_of_tag87Accepts he.accepts
  have htinj : Function.Injective c.tags := PQSB.injective_tags_of_tag87Accepts he.accepts
  have himg : Finset.univ.image c.es = G := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e hme; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hme; exact hb.1 i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hGcard]
  have harr : PQSB.IsTag87Arrangement 84 G Tg c.es c.tags :=
    (PQSB.isTag87Arrangement_iff_union c.es c.tags).mpr ⟨hinj, himg, htinj, hb.2.1, he.accepts⟩
  refine ⟨c.es, c.tags, harr, c.pkSlot, ?_⟩
  obtain ⟨A, B, rS, sS, vS, xT, tT, vT, hAll⟩ := he.star_ecv
  have hOpen : ∀ j : Fin 9,
      ECV C.G C.xc (A j) (z j.castSucc) C.r (sPool (c.es j)) ∧
      ECV C.G C.xc (B j) (z (Fin.last 9)) C.r (sPool (c.es j)) := by
    intro j
    obtain ⟨-, -, hpS, -, -, -, -, -, -, -, -, -, -, eSA, eSB, -, -⟩ := hAll j
    obtain ⟨r, s, hp', hr, hs⟩ := hb.2.2 j
    rw [hpS] at hp'
    obtain ⟨hrEq, hsEq, hvEq⟩ : rS j = r ∧ sS j = s ∧ vS j = 1 := by simpa using hp'
    rw [hvEq, hrEq, hsEq, hz, hr, hs] at eSA eSB
    exact ⟨eSA, eSB⟩
  have hdigHub : ∀ (v : Fin 256),
      dig .witnessV0 (tag87CodeAfterSep coms pub pad limits (Fin.last 9)) v =
        PQSB.dig yHub v (z (Fin.last 9)) := by
    intro v
    by_cases hv : v = 1
    · subst hv; rw [hz, PQSB.dig, ite_eq_left rfl]
    · rw [hyHub v hv, PQSB.dig, ite_eq_right hv]
  have hdigGate : ∀ (i : Fin 9) (v : Fin 256),
      dig .witnessV0 (tag87CodeAfterSep coms pub pad limits i.castSucc) v =
        PQSB.dig (yGate i) v (z i.castSucc) := by
    intro i v
    by_cases hv : v = 1
    · subst hv; rw [hz, PQSB.dig, ite_eq_left rfl]
    · rw [hyGate i v hv, PQSB.dig, ite_eq_right hv]
  intro i
  obtain ⟨-, -, -, -, -, -, -, -, hx0, hxq, ht0, htq, hlen, -, -, eTA, eTPk⟩ := hAll i
  obtain ⟨_, _, _, -, -, -, -, -, -, h63, -, hdep, -⟩ := he.T_sig i
  have hdep63 : tag87SlotDepth limits i (c.pkSlot i) ≤ 63 := by omega
  rw [hdigHub] at eTA
  rw [hdigGate] at eTPk
  refine ⟨hdep63, ?_⟩
  cases hslot : c.pkSlot i with
  | b j =>
    rw [hslot] at hlen eTPk
    dsimp only
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl]
      rw [tag87SlotDepth_self] at hlen
      exact ⟨A i, B i, xT i, tT i, vT i, hx0, hxq, ht0, htq, hlen,
        (hOpen i).1, (hOpen i).2, eTPk, eTA⟩
    · rw [ite_eq_right hji]
      exact ⟨A i, B j, xT i, tT i, vT i, hx0, hxq, ht0, htq, hlen,
        (hOpen i).1, (hOpen j).2, eTPk, eTA⟩
  | a j =>
    rw [hslot] at hlen eTPk
    dsimp only
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact ⟨A i, xT i, tT i, vT i, hx0, hxq, ht0, htq, hlen,
        (hOpen i).1, eTPk, eTA⟩
    · rw [ite_eq_right hji]
      exact ⟨A i, A j, xT i, tT i, vT i, hx0, hxq, ht0, htq, hlen,
        (hOpen i).1, (hOpen j).1, eTPk, eTA⟩

/-- **Deterministic matched-key bridge theorem for `tags-87`:**
when every gate hits its matched key `c.pkSlot i = .b i`, `z` lands in the matched-key star
event `IsTag87Arrangement ∧ ∀ i, RelaxedAccepts`. -/
theorem tag87_extracted_counted_matched
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (z : Fin 10 → ZMod q)
    (hz : ∀ k : Fin 10, dig .witnessV0 (tag87CodeAfterSep coms pub pad limits k) 1 = z k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tag87CodeAfterSep coms pub pad limits (Fin.last 9)) v = yHub v)
    (hyGate : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tag87CodeAfterSep coms pub pad limits i.castSucc) v = yGate i v)
    (w : List ByteArray) (c : Tag87Cert)
    (he : Tag87Extracted ops C dig decodePt coms pub pad limits w c)
    (hb : Tag87OpeningBound C G Tg sPool w c)
    (hmatch : ∀ i : Fin 9, c.pkSlot i = .b i) :
    PQSB.IsTag87Arrangement 84 G Tg c.es c.tags ∧
    ∀ i : Fin 9,
      PQSB.RelaxedAccepts C (limits i) (sPool (c.es i)) yHub (yGate i)
        (z (Fin.last 9)) (z i.castSucc) := by
  have hinj : Function.Injective c.es := PQSB.injective_of_tag87Accepts he.accepts
  have htinj : Function.Injective c.tags := PQSB.injective_tags_of_tag87Accepts he.accepts
  have himg : Finset.univ.image c.es = G := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e hme; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hme; exact hb.1 i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hGcard]
  have harr : PQSB.IsTag87Arrangement 84 G Tg c.es c.tags :=
    (PQSB.isTag87Arrangement_iff_union c.es c.tags).mpr ⟨hinj, himg, htinj, hb.2.1, he.accepts⟩
  refine ⟨harr, fun i => ?_⟩
  obtain ⟨A, B, rS, sS, vS, xT, tT, vT, hAll⟩ := he.star_ecv
  obtain ⟨-, -, hpS, -, -, -, -, -, hx0, hxq, ht0, htq, hlen, eSA, eSB, eTA, eTPk⟩ := hAll i
  obtain ⟨r, s, hp', hr, hs⟩ := hb.2.2 i
  rw [hpS] at hp'
  obtain ⟨hrEq, hsEq, hvEq⟩ : rS i = r ∧ sS i = s ∧ vS i = 1 := by simpa using hp'
  rw [hvEq, hrEq, hsEq, hz, hr, hs] at eSA eSB
  rw [hmatch i, tag87SlotDepth_self] at hlen
  rw [hmatch i] at eTPk
  refine ⟨A i, B i, xT i, tT i, vT i, hx0, hxq, ht0, htq, hlen, eSA, eSB, ?_, ?_⟩
  · by_cases hv : vT i = 1
    · rw [PQSB.dig, ite_eq_left hv, ← hz, ← hv]; exact eTPk
    · rw [PQSB.dig, ite_eq_right hv, ← hyGate i (vT i) hv]; exact eTPk
  · by_cases hv : vT i = 1
    · rw [PQSB.dig, ite_eq_left hv, ← hz, ← hv]; exact eTA
    · rw [PQSB.dig, ite_eq_right hv, ← hyHub (vT i) hv]; exact eTA

/-- **Universal binding-run event (`Tag87BindingRun`).** -/
def Tag87BindingRun (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (G Tg : Finset (Fin 84)) (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (z : Fin 10 → ZMod q) : Prop :=
  ∃ (ops : CryptoOps) (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E) (w : List ByteArray),
    CryptoSpec ops C dig decodePt ∧
    (∀ k : Fin 10, dig .witnessV0 (tag87CodeAfterSep coms pub pad limits k) 1 = z k) ∧
    (∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tag87CodeAfterSep coms pub pad limits (Fin.last 9)) v = yHub v) ∧
    (∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tag87CodeAfterSep coms pub pad limits i.castSucc) v = yGate i v) ∧
    evalSegwitV0 ops (tag87Script coms pub pad limits) w = true ∧
    ∀ c : Tag87Cert, Tag87Extracted ops C dig decodePt coms pub pad limits w c →
      Tag87OpeningBound C G Tg sPool w c

/-- **Matched-key binding-run event (`Tag87MatchedBindingRun`).** -/
def Tag87MatchedBindingRun (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (G Tg : Finset (Fin 84)) (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (z : Fin 10 → ZMod q) : Prop :=
  ∃ (ops : CryptoOps) (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E) (w : List ByteArray),
    CryptoSpec ops C dig decodePt ∧
    (∀ k : Fin 10, dig .witnessV0 (tag87CodeAfterSep coms pub pad limits k) 1 = z k) ∧
    (∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tag87CodeAfterSep coms pub pad limits (Fin.last 9)) v = yHub v) ∧
    (∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tag87CodeAfterSep coms pub pad limits i.castSucc) v = yGate i v) ∧
    evalSegwitV0 ops (tag87Script coms pub pad limits) w = true ∧
    ∀ c : Tag87Cert, Tag87Extracted ops C dig decodePt coms pub pad limits w c →
      Tag87OpeningBound C G Tg sPool w c ∧ (∀ i : Fin 9, c.pkSlot i = .b i)

open scoped Classical in
theorem tag87_accept_event_subset_of_binding (hpick : Tag87PickSound)
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        Tag87BindingRun C coms pub pad limits G Tg sPool yHub yGate z) ⊆
      Finset.univ.filter (Star87AllKeysEvent C limits sPool yHub yGate G Tg) := by
  intro z hz
  rw [Finset.mem_filter] at hz ⊢
  obtain ⟨-, ops, dig, decodePt, w, hspec, hzd, hyH, hyG, hacc, hall⟩ := hz
  obtain ⟨c, hext⟩ := tag87_accept_extract hpick ops C dig decodePt hspec coms pub pad limits
    hc hpub hpad hlim hdz w hacc
  exact ⟨Finset.mem_univ _,
    tag87_extracted_counted_allkeys ops C dig decodePt coms pub pad limits G Tg hGcard
      sPool yHub yGate z hzd hyH hyG w c hext (hall c hext)⟩

open scoped Classical in
theorem tag87_matched_event_subset_of_binding (hpick : Tag87PickSound)
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        Tag87MatchedBindingRun C coms pub pad limits G Tg sPool yHub yGate z) ⊆
      Finset.univ.filter fun z : Fin 10 → ZMod q =>
        ∃ f : Fin 9 → Fin 84, ∃ g : Fin 5 → Fin 84,
          PQSB.IsTag87Arrangement 84 G Tg f g ∧
          ∀ i : Fin 9, PQSB.RelaxedAccepts C (limits i) (sPool (f i)) yHub (yGate i)
            (z (Fin.last 9)) (z i.castSucc) := by
  intro z hz
  rw [Finset.mem_filter] at hz ⊢
  obtain ⟨-, ops, dig, decodePt, w, hspec, hzd, hyH, hyG, hacc, hall⟩ := hz
  obtain ⟨c, hext⟩ := tag87_accept_extract hpick ops C dig decodePt hspec coms pub pad limits
    hc hpub hpad hlim hdz w hacc
  obtain ⟨hbind, hmatch⟩ := hall c hext
  exact ⟨Finset.mem_univ _, c.es, c.tags,
    tag87_extracted_counted_matched ops C dig decodePt coms pub pad limits G Tg hGcard
      sPool yHub yGate z hzd hyH hyG w c hext hbind hmatch⟩

open scoped Classical in
theorem tag87_context_accept_event_subset (hpick : Tag87PickSound)
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (opsOf : (Fin 10 → ZMod q) → CryptoOps)
    (digOf : (Fin 10 → ZMod q) → SigVersion → ByteArray → Fin 256 → ZMod q)
    (decOf : (Fin 10 → ZMod q) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 10),
      digOf z .witnessV0 (tag87CodeAfterSep coms pub pad limits k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tag87CodeAfterSep coms pub pad limits (Fin.last 9)) v = yHub v)
    (hyGate : ∀ z (i : Fin 9) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tag87CodeAfterSep coms pub pad limits i.castSucc) v = yGate i v)
    (Bad : (Fin 10 → ZMod q) → Prop)
    (hbad : ∀ z w c,
      Tag87Extracted (opsOf z) C (digOf z) (decOf z) coms pub pad limits w c →
      Tag87OpeningBound C G Tg sPool w c ∨ Bad z) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        (∃ w, evalSegwitV0 (opsOf z) (tag87Script coms pub pad limits) w = true) ∧
          ¬ Bad z) ⊆
      Finset.univ.filter (Star87AllKeysEvent C limits sPool yHub yGate G Tg) := by
  intro z hmem
  rw [Finset.mem_filter] at hmem ⊢
  obtain ⟨-, ⟨w, hacc⟩, hnbad⟩ := hmem
  obtain ⟨c, hext⟩ := tag87_accept_extract hpick (opsOf z) C (digOf z) (decOf z) (hspec z)
    coms pub pad limits hc hpub hpad hlim hdz w hacc
  have hbind := (hbad z w c hext).resolve_right hnbad
  exact ⟨Finset.mem_univ _,
    tag87_extracted_counted_allkeys (opsOf z) C (digOf z) (decOf z) coms pub pad limits
      G Tg hGcard sPool yHub yGate z (hz z) (hyHub z) (hyGate z) w c hext hbind⟩

end Layer2_87

private theorem ratio_pow_lt_of_card_le10 {n B k e : ℕ}
    (hle : n ≤ B) (hnum : B ^ k * 2 ^ e < (PQSB.secpQ ^ 10) ^ k) :
    ((n : ℚ) / (PQSB.secpQ : ℚ) ^ 10) ^ k * 2 ^ e < 1 := by
  have hb : 0 < PQSB.secpQ ^ 10 := pow_pos PQSB.secpQ_pos _
  have e' : ((PQSB.secpQ ^ 10 : ℕ) : ℚ) = (PQSB.secpQ : ℚ) ^ 10 := by push_cast; rfl
  rw [← e']
  exact PQSB.ratio_pow_lt_one hb (lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle k)) hnum)

section Secp87

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- **Script-level 86.994-bit matched-key density bound for `tags-87`:**
`α^1000 * 2^86994 < 1` (`α < 2^(-86.994)`). -/
theorem tag87_forgery_87_matched_script (hpick : Tag87PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        Tag87MatchedBindingRun C coms pub pad tag87D87 G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86994 < 1 := by
  have hsub := tag87_matched_event_subset_of_binding hpick C coms pub pad tag87D87
    hcoms hpub hpad tag87D87_limitsValid Tag87Certificates.tag87D87_deadZone_zero_hits
    G Tg hGcard sPool yHub yGate
  have hcnt := star9_matched_tags87_secp C hr hc sPool yHub yGate G Tg hA
  exact ratio_pow_lt_of_card_le10 ((Finset.card_le_card hsub).trans hcnt) PQSB.tags87_target_87.1

open scoped Classical in
/-- **Unconditional script-level density bound for `tags-87` (ALL 18 pubkeys `{A_0..8, B_0..8}`,
ALL 256 sighash bytes):**
`α^1000 * 2^82183 < 1` (`α < 2^(-82.183)`). -/
theorem tag87_forgery_87_script (hpick : Tag87PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        Tag87BindingRun C coms pub pad tag87D87 G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 82183 < 1 := by
  have hsub := tag87_accept_event_subset_of_binding hpick C coms pub pad tag87D87
    hcoms hpub hpad tag87D87_limitsValid Tag87Certificates.tag87D87_deadZone_zero_hits
    G Tg hGcard sPool yHub yGate
  have hcnt := star9_allkeys_tags87_secp C hr hc sPool hs_dist yHub yGate hdiff G Tg hA
  exact ratio_pow_lt_of_card_le10 ((Finset.card_le_card hsub).trans hcnt) tag87AllKeys_target_82

open scoped Classical in
/-- Same unconditional all-18-key density bound (`α^1000 * 2^82183 < 1`) for the real-context
event of **every** accepting witness outside `Bad`. -/
theorem tag87_forgery_87_of_context (hpick : Tag87PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (opsOf : (Fin 10 → ZMod PQSB.secpQ) → CryptoOps)
    (digOf : (Fin 10 → ZMod PQSB.secpQ) → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decOf : (Fin 10 → ZMod PQSB.secpQ) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 10),
      digOf z .witnessV0 (tag87CodeAfterSep coms pub pad tag87D87 k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tag87CodeAfterSep coms pub pad tag87D87 (Fin.last 9)) v = yHub v)
    (hyGate : ∀ z (i : Fin 9) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tag87CodeAfterSep coms pub pad tag87D87 i.castSucc) v = yGate i v)
    (Bad : (Fin 10 → ZMod PQSB.secpQ) → Prop)
    (hbad : ∀ z w c,
      Tag87Extracted (opsOf z) C (digOf z) (decOf z) coms pub pad tag87D87 w c →
      Tag87OpeningBound C G Tg sPool w c ∨ Bad z) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        (∃ w, evalSegwitV0 (opsOf z) (tag87Script coms pub pad tag87D87) w = true) ∧
          ¬ Bad z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 82183 < 1 := by
  have hsub := tag87_context_accept_event_subset hpick C coms pub pad tag87D87
    hcoms hpub hpad tag87D87_limitsValid Tag87Certificates.tag87D87_deadZone_zero_hits
    G Tg hGcard sPool yHub yGate opsOf digOf decOf hspec hz hyHub hyGate Bad hbad
  have hcnt := star9_allkeys_tags87_secp C hr hc sPool hs_dist yHub yGate hdiff G Tg hA
  exact ratio_pow_lt_of_card_le10 ((Finset.card_le_card hsub).trans hcnt) tag87AllKeys_target_82

end Secp87

/-- RO-averaged binding-run event on `(z, yGate)` for `tags-87` (NO `hdiff` hypothesis). -/
def Tag87ROBindingRun {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (G Tg : Finset (Fin 84)) (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q)
    (p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q)) : Prop :=
  Tag87BindingRun C coms pub pad limits G Tg sPool yHub p.2 p.1

open scoped Classical in
theorem tag87_ro_event_subset_of_binding {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (hpick : Tag87PickSound)
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) :
    (Finset.univ.filter (Tag87ROBindingRun C coms pub pad limits G Tg sPool yHub)) ⊆
      Finset.univ.filter (Star87AllKeysROEvent C limits sPool yHub G Tg) := by
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  have h1 := tag87_accept_event_subset_of_binding hpick C coms pub pad limits
    hc hpub hpad hlim hdz G Tg hGcard sPool yHub p.2
  have hmem := h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩)
  exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩

theorem ratio_pow_lt_of_card_le_ro9 {n B k e : ℕ} (_hk : 0 < k)
    (hle : n ≤ B * (PQSB.secpQ ^ 255) ^ 9)
    (hrat : ((B : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ k * 2 ^ e < 1) :
    ((n : ℚ) / ((PQSB.secpQ : ℚ) ^ 10 * ((PQSB.secpQ : ℚ) ^ 256) ^ 9)) ^ k * 2 ^ e < 1 := by
  have hq : (0 : ℚ) < PQSB.secpQ := Nat.cast_pos.mpr PQSB.secpQ_pos
  have hden : (PQSB.secpQ : ℚ) ^ 10 * ((PQSB.secpQ : ℚ) ^ 256) ^ 9 =
      (PQSB.secpQ : ℚ) ^ 19 * ((PQSB.secpQ : ℚ) ^ 255) ^ 9 := by ring
  have hleQ : (n : ℚ) ≤ (B : ℚ) * ((PQSB.secpQ : ℚ) ^ 255) ^ 9 := by exact_mod_cast hle
  have hdiv : (n : ℚ) / ((PQSB.secpQ : ℚ) ^ 10 * ((PQSB.secpQ : ℚ) ^ 256) ^ 9) ≤
      (B : ℚ) / (PQSB.secpQ : ℚ) ^ 19 := by
    rw [hden]
    have hpos : (0 : ℚ) < ((PQSB.secpQ : ℚ) ^ 255) ^ 9 := by positivity
    calc (n : ℚ) / ((PQSB.secpQ : ℚ) ^ 19 * ((PQSB.secpQ : ℚ) ^ 255) ^ 9)
        ≤ ((B : ℚ) * ((PQSB.secpQ : ℚ) ^ 255) ^ 9) /
            ((PQSB.secpQ : ℚ) ^ 19 * ((PQSB.secpQ : ℚ) ^ 255) ^ 9) :=
          div_le_div_of_nonneg_right hleQ (by positivity)
      _ = (B : ℚ) / (PQSB.secpQ : ℚ) ^ 19 := by
          rw [mul_div_mul_right _ _ hpos.ne']
  have hpow : ((n : ℚ) / ((PQSB.secpQ : ℚ) ^ 10 * ((PQSB.secpQ : ℚ) ^ 256) ^ 9)) ^ k ≤
      ((B : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ k :=
    pow_le_pow_left₀ (by positivity) hdiv k
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow (by positivity)) hrat

section Secp87RO

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- **RO-averaged unconditional script-level density bound for `tags-87`** (ALL 18 pubkeys,
ALL 256 sighash bytes, ZERO `hdiff` hypothesis): averaging over `(z, yGate)` gives
`α < 2^(-86.854)` (`α^1000 * 2^86854 < 1` and `α^10000 * 2^868543 < 1`, **`+4.671` b free**
over `2^(-82.183)` on the exact unchanged shipped script). -/
theorem tag87_forgery_87_ro_script (hpick : Tag87PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) :
    let α : ℚ := ((Finset.univ.filter (Tag87ROBindingRun C coms pub pad tag87D87
        G Tg sPool yHub)).card : ℚ) /
      ((PQSB.secpQ : ℚ) ^ 10 * ((PQSB.secpQ : ℚ) ^ 256) ^ 9)
    α ^ 1000 * 2 ^ 86854 < 1 ∧ α ^ 10000 * 2 ^ 868543 < 1 := by
  have hsub := tag87_ro_event_subset_of_binding hpick C coms pub pad tag87D87
    hcoms hpub hpad tag87D87_limitsValid Tag87Certificates.tag87D87_deadZone_zero_hits
    G Tg hGcard sPool yHub
  have hcnt := star9_allkeys_tags87_ro_secp C hr hc sPool hs_dist yHub G Tg hA
  have hle := (Finset.card_le_card hsub).trans hcnt
  exact ⟨ratio_pow_lt_of_card_le_ro9 (by decide) hle tag87AllKeysRO_ratio_lt.1,
         ratio_pow_lt_of_card_le_ro9 (by decide) hle tag87AllKeysRO_ratio_lt.2⟩

end Secp87RO

/-! ## Section 5: Disclosure Multiplicity (`μ = 1`) and Explicit `BadHashOpening87` -/

/-- A single disclosed `tags-87` spend: 9 disclosed gate entries `G` and 5 disclosed tag entries `Tg`. -/
structure Tag87Disclosure where
  G  : Finset (Fin 84)
  Tg : Finset (Fin 84)

/-- Checks enforced by the `tags-87` signer (`src/tags_87.rs`) before releasing
a single spend disclosure `d` for `(es, ts)`: `Tag87Accepts`, exact image disclosure, and
`μ ≤ 1` (`tag87ArrangementCount ≤ 1`). -/
structure Tags87SignerReleased (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84)
    (d : Tag87Disclosure) : Prop where
  pool_accepts : PQSB.Tag87Accepts 84 es ts
  G_eq         : d.G = Finset.univ.image es
  Tg_eq        : d.Tg = Finset.univ.image ts
  cap_check    : PQSB.tag87ArrangementCount 84 d.G d.Tg ≤ 1

/-- **Exact multiplicity `μ = 1` for a signer-released `tags-87` disclosure.** -/
theorem published_tags87_count {es : Fin 9 → Fin 84} {ts : Fin 5 → Fin 84}
    {d : Tag87Disclosure} (h : Tags87SignerReleased es ts d) :
    d.G.card = 9 ∧ d.Tg.card = 5 ∧ PQSB.tag87ArrangementCount 84 d.G d.Tg = 1 := by
  have hG : d.G.card = 9 := by rw [h.G_eq]; exact PQSB.card_gates_of_tag87Accepts h.pool_accepts
  have hTg : d.Tg.card = 5 := by rw [h.Tg_eq]; exact PQSB.card_tags_of_tag87Accepts h.pool_accepts
  have hge : 1 ≤ PQSB.tag87ArrangementCount 84 d.G d.Tg := by
    rw [h.G_eq, h.Tg_eq]; exact PQSB.one_le_tag87ArrangementCount h.pool_accepts
  exact ⟨hG, hTg, le_antisymm h.cap_check hge⟩

section BadEvent87

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- Concrete execution context linking all 84 pool commitments to canonical openings, tags, and
scalars. -/
structure Tag87Execution (q : ℕ) [Fact q.Prime] (E : Type*) [AddCommGroup E]
    [Module (ZMod q) E] where
  ops          : CryptoOps
  curve        : CurveData q E
  dig          : SigVersion → ByteArray → Fin 256 → ZMod q
  decodePt     : ByteArray → Option E
  coms         : Fin 84 → ByteArray
  pub          : ByteArray
  pad          : ByteArray
  limits       : Fin 9 → ℕ
  sPool        : Fin 84 → ZMod q
  openingBytes : Fin 84 → ByteArray
  tagBytes     : Fin 84 → ByteArray

/-- Real single-disclosure commitment provenance across all 84 pool entries. -/
structure RealSingleDisclosure87Execution (tr : Tag87Execution q E)
    (d : Tag87Disclosure) : Prop where
  coms_eq     : ∀ e : Fin 84, tr.coms e = tr.ops.hash160 (tr.openingBytes e)
  tags_eq     : ∀ e : Fin 84, tr.tagBytes e = tr.ops.sha256 (tr.openingBytes e)
  opening_der : ∀ e : Fin 84, ∃ r s,
    parseStrictDER (tr.openingBytes e) = some (r, s, 1) ∧
    (r : ZMod q) = tr.curve.r ∧ (s : ZMod q) = tr.sPool e

/-- **Explicit named bad-opening event for `tags-87`:**
decomposes every violation of `Tag87OpeningBound` into:
1. HASH160 alternate opening (collision / second preimage),
2. Undisclosed opening shown outside `d.G`, or
3. RIPEMD-160 alternate or undisclosed tag outside `d.G ∪ d.Tg`. -/
def BadHashOpening87 (tr : Tag87Execution q E) (d : Tag87Disclosure)
    (w : List ByteArray) (c : Tag87Cert) : Prop :=
  (∃ i : Fin 9,
    tag87WitSigma w i ≠ tr.openingBytes (c.es i) ∧
    tr.ops.hash160 (tag87WitSigma w i) = tr.ops.hash160 (tr.openingBytes (c.es i))) ∨
  (∃ i : Fin 9,
    c.es i ∉ d.G ∧ tag87WitSigma w i = tr.openingBytes (c.es i)) ∨
  (∃ k : Fin 5,
    c.tags k ∉ d.G ∪ d.Tg ∧
    ((tag87WitTag w k ≠ tr.tagBytes (c.tags k) ∧
        tr.ops.ripemd160 (tag87WitTag w k) = tr.ops.ripemd160 (tr.tagBytes (c.tags k))) ∨
      tag87WitTag w k = tr.tagBytes (c.tags k)))

/-- **Binding trichotomy for `tags-87`:** in any `RealSingleDisclosure87Execution`, every
extracted certificate `(w, c)` either satisfies `Tag87OpeningBound` or triggers
`BadHashOpening87`. -/
theorem extracted87_opening_or_bad {tr : Tag87Execution q E} {d : Tag87Disclosure}
    {w : List ByteArray} {c : Tag87Cert}
    (ht : RealSingleDisclosure87Execution tr d)
    (he : Tag87Extracted tr.ops tr.curve tr.dig tr.decodePt tr.coms tr.pub tr.pad tr.limits w c) :
    Tag87OpeningBound tr.curve d.G d.Tg tr.sPool w c ∨ BadHashOpening87 tr d w c := by
  by_cases hS : ∀ i : Fin 9, tag87WitSigma w i = tr.openingBytes (c.es i)
  · by_cases hG : ∀ i : Fin 9, c.es i ∈ d.G
    · by_cases hT : ∀ k : Fin 5, c.tags k ∈ d.G ∪ d.Tg
      · refine Or.inl ⟨hG, hT, fun i => ?_⟩
        rw [hS i]
        exact ht.opening_der (c.es i)
      · push Not at hT
        obtain ⟨k, hk⟩ := hT
        right; right; right
        refine ⟨k, hk, ?_⟩
        by_cases hteq : tag87WitTag w k = tr.tagBytes (c.tags k)
        · exact Or.inr hteq
        · left
          refine ⟨hteq, ?_⟩
          have hcom := he.tag_commit k
          rw [ht.coms_eq, CryptoOps.hash160, ← ht.tags_eq] at hcom
          exact hcom
    · push Not at hG
      obtain ⟨i, hi⟩ := hG
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, hS i⟩))
  · push Not at hS
    obtain ⟨i, hi⟩ := hS
    refine Or.inr (Or.inl ⟨i, hi, ?_⟩)
    rw [he.sigma_commit i, ht.coms_eq]

end BadEvent87

/-! ## Section 6: Assembly Completeness (`54`-item wire witness, `2,103 B` script) -/

/-- Witness-order adapter theorem for `tags-87`: the 54-item wire witness emitted by
`mkTag87WireWitness` ends in `sc`, and reversing its 53-item payload (`wire.dropLast.reverse`)
yields the exact top-first stack `mkTag87Witness`. -/
theorem mkTag87WireWitness_adapter (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sc : ByteArray) :
    (mkTag87WireWitness ownerSig wNums tags Sigma B A T sc).getLast? = some sc ∧
    (mkTag87WireWitness ownerSig wNums tags Sigma B A T sc).dropLast.reverse =
      mkTag87Witness ownerSig wNums tags Sigma B A T := by
  unfold mkTag87WireWitness mkTag87Witness
  exact ⟨List.getLast?_concat, by simp⟩

theorem tag87WitOwnerSig_mk (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray) (Sigma B A T : Fin 9 → ByteArray) :
    tag87WitOwnerSig (mkTag87Witness ownerSig wNums tags Sigma B A T) = ownerSig := rfl

theorem tag87WitIdx_mk (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray) (Sigma B A T : Fin 9 → ByteArray) (i : Fin 9) :
    tag87WitIdx (mkTag87Witness ownerSig wNums tags Sigma B A T) i =
      encodeNum (wNums i : ℤ) := by
  fin_cases i <;> rfl

theorem tag87WitTag_mk (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray) (Sigma B A T : Fin 9 → ByteArray) (k : Fin 5) :
    tag87WitTag (mkTag87Witness ownerSig wNums tags Sigma B A T) k = tags k := by
  fin_cases k <;> rfl

theorem tag87WitSigma_mk (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray) (Sigma B A T : Fin 9 → ByteArray) (i : Fin 9) :
    tag87WitSigma (mkTag87Witness ownerSig wNums tags Sigma B A T) i = Sigma i := by
  fin_cases i <;> rfl

theorem tag87WitB_mk (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray) (Sigma B A T : Fin 9 → ByteArray) (i : Fin 9) :
    tag87WitB (mkTag87Witness ownerSig wNums tags Sigma B A T) i = B i := by
  fin_cases i <;> rfl

theorem tag87WitA_mk (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray) (Sigma B A T : Fin 9 → ByteArray) (i : Fin 9) :
    tag87WitA (mkTag87Witness ownerSig wNums tags Sigma B A T) i = A i := by
  fin_cases i <;> rfl

theorem tag87WitT_mk (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray) (Sigma B A T : Fin 9 → ByteArray) (i : Fin 9) :
    tag87WitT (mkTag87Witness ownerSig wNums tags Sigma B A T) i = T i := by
  fin_cases i <;> rfl

theorem tag87WitM15_mk (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray) (Sigma B A T : Fin 9 → ByteArray) :
    tag87WitM15 (mkTag87Witness ownerSig wNums tags Sigma B A T) = encodeNum 15 := rfl

theorem tag87WitDummy_mk (ownerSig : ByteArray)
    (wNums : Fin 9 → ℕ) (tags : Fin 5 → ByteArray) (Sigma B A T : Fin 9 → ByteArray) :
    tag87WitDummy (mkTag87Witness ownerSig wNums tags Sigma B A T) = ByteArray.empty := rfl

private theorem mem_mkTag87Witness_iff {ownerSig : ByteArray}
    {wNums : Fin 9 → ℕ} {tags : Fin 5 → ByteArray} {Sigma B A T : Fin 9 → ByteArray}
    {b : ByteArray} :
    b ∈ mkTag87Witness ownerSig wNums tags Sigma B A T ↔
      b = ownerSig ∨ b = ByteArray.empty ∨ b = encodeNum 15 ∨
      (∃ i : Fin 9, b = encodeNum (wNums i : ℤ) ∨ b = Sigma i ∨ b = B i ∨ b = A i ∨ b = T i) ∨
      (∃ k : Fin 5, b = tags k) := by
  unfold mkTag87Witness mkTag87WirePayload
  rw [List.mem_reverse]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨8, Or.inr (Or.inl rfl)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨8, Or.inr (Or.inr (Or.inl rfl))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨7, Or.inr (Or.inl rfl)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨7, Or.inr (Or.inr (Or.inl rfl))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨6, Or.inr (Or.inl rfl)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨6, Or.inr (Or.inr (Or.inl rfl))⟩)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨5, Or.inr (Or.inl rfl)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨4, Or.inr (Or.inl rfl)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨3, Or.inr (Or.inl rfl)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, Or.inr (Or.inl rfl)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, Or.inr (Or.inl rfl)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, Or.inr (Or.inl rfl)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨3, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨4, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨5, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨6, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨7, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨8, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨5, Or.inr (Or.inr (Or.inl rfl))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨4, Or.inr (Or.inr (Or.inl rfl))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨3, Or.inr (Or.inr (Or.inl rfl))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, Or.inr (Or.inr (Or.inl rfl))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, Or.inr (Or.inr (Or.inl rfl))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, Or.inr (Or.inr (Or.inl rfl))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨3, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨4, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨3, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨2, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨4, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨5, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨6, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨7, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨8, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨8, Or.inl rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨7, Or.inl rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨6, Or.inl rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨5, Or.inl rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨4, Or.inl rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨3, Or.inl rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, Or.inl rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, Or.inl rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, Or.inl rfl⟩)))
    · exact Or.inl rfl
  · rintro (rfl | rfl | rfl | ⟨i, hbi⟩ | ⟨k, rfl⟩)
    · simp
    · simp
    · simp
    · rcases hbi with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> simp
    · fin_cases k <;> simp

/-- **Generic assembly completeness for `tag87Script`** over any valid window profile `limits`. -/
theorem tag87_complete_generic (hpickRun : Tag87PickRun)
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hpadTrue : castToBool pad = true)
    (hlim : Tag87LimitsValid limits)
    (hscript : (tag87Script coms pub pad limits).size ≤ MAX_SCRIPT)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray) (Sigma B A T : Fin 9 → ByteArray)
    (hS : ∀ i, ops.hash160 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = coms (ts k))
    (hpush : ownerSig.size ≤ MAX_PUSH ∧
      (∀ i, (Sigma i).size ≤ MAX_PUSH ∧ (B i).size ≤ MAX_PUSH ∧
        (A i).size ≤ MAX_PUSH ∧ (T i).size ≤ MAX_PUSH) ∧
      (∀ k, (tags k).size ≤ MAX_PUSH))
    (hown : checkSig ops .witnessV0 (tag87CodeAfterSep coms pub pad limits 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tag87Script coms pub pad limits) coms pub limits
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tag87Script coms pub pad limits) coms pub limits
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    evalSegwitV0 ops (tag87Script coms pub pad limits)
      (mkTag87Witness ownerSig wNums tags Sigma B A T) = true := by
  set sc := tag87Script coms pub pad limits
  set w := mkTag87Witness ownerSig wNums tags Sigma B A T
  have hwlen : w.length = 53 := mkTag87Witness_length _ _ _ _ _ _ _
  have hnums_lt : ∀ i : Fin 9, wNums i < 128 := fun i => (PQSB.tag87_84_numbers_le hrun i).2
  have hnums_dec : ∀ i : Fin 9, decodeNum (tag87WitIdx w i) = some (Int.ofNat (wNums i)) := by
    intro i
    rw [tag87WitIdx_mk]
    exact decodeNum_encodeNum_nat (by have := hnums_lt i; omega)
  have hS' : ∀ i : Fin 9, ops.hash160 (tag87WitSigma w i) = coms (es i) := by
    intro i; rw [tag87WitSigma_mk]; exact hS i
  have hT' : ∀ k : Fin 5, ops.ripemd160 (tag87WitTag w k) = coms (ts k) := by
    intro k; rw [tag87WitTag_mk]; exact hT k
  have hrest_len : rest.length = 70 := PQSB.rest_length_of_tag87Accepts hrun
  have hw_cons : w = ownerSig :: w.drop 1 := by
    unfold w mkTag87Witness mkTag87WirePayload; rfl
  -- Phase 1: Owner signature check (1 op)
  have hown' : checkSig ops .witnessV0 (singleSigScriptCode .witnessV0 sc 0 ownerSig)
      ownerSig pub = some true := by
    rw [show (0 : ℕ) = tag87SepOffset coms pub limits 0 from rfl,
      tag87_singleSigScriptCode coms pub pad limits 0]
    exact hown
  have hA : Runs ops .witnessV0 sc (starOwnerPrefix pub) (mkSt w 0 0 0)
      (mkSt (w.drop 1) 1 (0 + (starOwnerPrefix pub).size) 0) := by
    conv_lhs => rw [hw_cons]
    exact (runs_starOwnerPrefix_iff hpub).mpr
      ⟨ownerSig, w.drop 1, rfl, hown', by decide, by simp [hwlen, MAX_STACK], rfl⟩
  -- Phase 2: 84 commitment pushes (0 ops)
  have hB : Runs ops .witnessV0 sc (segwitPushComs coms)
      (mkSt (w.drop 1) 1 (0 + (starOwnerPrefix pub).size) 0)
      (mkSt ((List.finRange 84).map coms ++ w.drop 1) 1
        ((starOwnerPrefix pub).size + (segwitPushComs coms).size) 0) := by
    have hr := (runs_tag87PushComs_iff (ops := ops) (ver := .witnessV0) (script := sc)
      (S := w.drop 1) (n := 1) (pc := 0 + (starOwnerPrefix pub).size) (pb := 0) hc).mpr
      ⟨by decide, by simp [hwlen, MAX_STACK], rfl⟩
    simpa using hr
  -- Phase 3: 120-byte pick phase (74 ops)
  have hC := hpickRun ops .witnessV0 sc coms w es ts wNums rest 1
    ((starOwnerPrefix pub).size + (segwitPushComs coms).size) 0
    hwlen hrun hnums_dec hS' hT' (by decide)
  -- Phase 4: 9 star-topology gates + interleaved OP_2DROPs (107 ops)
  obtain ⟨pcD, hD⟩ := tag87_gates_run (ops := ops) (script := sc) (coms := coms) (pub := pub) hlim
    (w := w) (P0 := rest.map coms) (by rw [List.length_map, hrest_len]) (n := 75)
    hgates (by decide)
  -- Phase 5: Star Hub `D_9` (`OP_15 CMSV + 3× CSV`) + trailing truthy pad (19 ops)
  have hE := tag87_hub_run (ops := ops) (script := sc) (coms := coms) (pub := pub) (pad := pad)
    (limits := limits) hpad (w := w) (n := 182) (pc := pcD) hhub (by decide)
  have htot : Runs ops .witnessV0 sc sc (mkSt w 0 0 0)
      (mkSt [pad] 201 (pcD + (starHub 0 15 3 pad).size)
        (tag87SepOffset coms pub limits (Fin.last 9))) :=
    (tag87_run_phases hc hpub hpad hlim).mpr ⟨_, _, _, _, hA, hB, hC, hD, hE⟩
  rw [evalSegwitV0_true_iff]
  refine ⟨hscript, by rw [hwlen]; decide, ?_, _, _, htot, rfl, rfl, hpadTrue⟩
  intro b hb
  rcases mem_mkTag87Witness_iff.mp hb with (rfl | rfl | rfl | ⟨i, hbi⟩ | ⟨k, rfl⟩)
  · exact hpush.1
  · decide
  · exact le_trans (encodeNum_tag113_size_le_one (w := 15) (by decide)) (by decide)
  · rcases hbi with rfl | rfl | rfl | rfl | rfl
    · exact le_trans (encodeNum_tag113_size_le_one (hnums_lt i)) (by decide)
    · exact (hpush.2.1 i).1
    · exact (hpush.2.1 i).2.1
    · exact (hpush.2.1 i).2.2.1
    · exact (hpush.2.1 i).2.2.2
  · exact hpush.2.2 k

/-- **Assembly completeness for `tags-87` (`tag87D87`):**
53 payload items all `≤ 80` B, `2,103 ≤ 3,600` B witnessScript, and clean `evalSegwitV0`
acceptance to `[pad]` (`castToBool pad = true`). -/
theorem tag87_complete (hpickRun : Tag87PickRun)
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash160 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag87D87 i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tag87CodeAfterSep coms pub pad tag87D87 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tag87Script coms pub pad tag87D87) coms pub tag87D87
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tag87Script coms pub pad tag87D87) coms pub tag87D87
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    let w := mkTag87Witness ownerSig wNums tags Sigma B A T
    evalSegwitV0 ops (tag87Script coms pub pad tag87D87) w = true ∧
    w.length = 53 ∧ w.length ≤ 100 ∧ (∀ b ∈ w, b.size ≤ 80) ∧
    (tag87Script coms pub pad tag87D87).size = 2103 := by
  have hS_sz : ∀ i, (Sigma i).size ≤ 60 := fun i =>
    opening_size_le_60_of_lowS (hS_open i).1 (hS_open i).2.1 (hS_open i).2.2
  have hT_le : ∀ i, (T i).size ≤ 59 := fun i => by
    rw [(hstd.2.1 i).2.2]; fin_cases i <;> decide
  have hsc_sz := (Tag87Certificates.tag87Script_d87_size coms pub pad hc hpub hpad).1
  have hnums_lt : ∀ i : Fin 9, wNums i < 128 := fun i => (PQSB.tag87_84_numbers_le hrun i).2
  have hacc := tag87_complete_generic hpickRun ops coms pub pad tag87D87
    hc (by rw [hpub]; decide) (by rw [hpad]; decide) hpadTrue tag87D87_limitsValid
    (by rw [hsc_sz]; decide) es ts wNums rest hrun ownerSig tags Sigma B A T hS hT
    ⟨le_trans hstd.1 (by decide),
      fun i => ⟨le_trans (hS_sz i) (by decide), by rw [(hstd.2.1 i).1]; decide,
        by rw [(hstd.2.1 i).2.1]; decide, le_trans (hT_le i) (by decide)⟩,
      fun k => by rw [hstd.2.2 k]; decide⟩
    hown hgates hhub
  refine ⟨hacc, mkTag87Witness_length _ _ _ _ _ _ _,
    by rw [mkTag87Witness_length]; decide, ?_, hsc_sz⟩
  intro b hb
  rcases mem_mkTag87Witness_iff.mp hb with (rfl | rfl | rfl | ⟨i, hbi⟩ | ⟨k, rfl⟩)
  · exact le_trans hstd.1 (by decide)
  · decide
  · exact le_trans (encodeNum_tag113_size_le_one (w := 15) (by decide)) (by decide)
  · rcases hbi with rfl | rfl | rfl | rfl | rfl
    · exact le_trans (encodeNum_tag113_size_le_one (hnums_lt i)) (by decide)
    · exact le_trans (hS_sz i) (by decide)
    · rw [(hstd.2.1 i).1]; decide
    · rw [(hstd.2.1 i).2.1]; decide
    · exact le_trans (hT_le i) (by decide)
  · rw [hstd.2.2 k]; decide

/-- **Wire-witness completeness for `tags-87` (`54` items = `53` payload `≤ 80` B + `2,103` B
`witnessScript`):** evaluates cleanly to `[pad]` (`castToBool pad = true`) under `evalSegwitV0`. -/
theorem tag87_complete_wire (hpickRun : Tag87PickRun)
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 20) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash160 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag87D87 i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tag87CodeAfterSep coms pub pad tag87D87 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tag87Script coms pub pad tag87D87) coms pub tag87D87
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tag87Script coms pub pad tag87D87) coms pub tag87D87
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    let sc := tag87Script coms pub pad tag87D87
    let wire := mkTag87WireWitness ownerSig wNums tags Sigma B A T sc
    wire.length = 54 ∧
    wire.getLast? = some sc ∧
    evalSegwitV0 ops sc wire.dropLast.reverse = true ∧
    wire.dropLast.reverse.length = 53 ∧ wire.dropLast.reverse.length ≤ 100 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧ sc.size = 2103 := by
  have hadapt := mkTag87WireWitness_adapter ownerSig wNums tags Sigma B A T
    (tag87Script coms pub pad tag87D87)
  have hcomp := tag87_complete hpickRun ops coms pub pad hc hpub hpad hpadTrue
    es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub
  dsimp only
  rw [hadapt.2]
  exact ⟨mkTag87WireWitness_length _ _ _ _ _ _ _ _, hadapt.1, hcomp⟩

end PQSB.Script
