/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

End-to-end SegWit v0 soundness extraction, dual-bank non-replay, star-topology & Cross-Key
Lemma 1 counting-bound bridge, disclosure multiplicity (`μ = 1`), explicit `BadHashOpeningV2`,
and dual-branch assembly completeness for Lygos's Standard Lock v2 (`tags-80-v2`,
`opt-v2-57-58-d5d6`, `PQSB.Script.tagV2Script`).

## Main Results

1. **Layer 1 (`TagV2Cert`, `TagV2Extracted`, `tagV2_accept_extract`):** From any accepting
   SegWit v0 execution of `tagV2Script shared bank0 bank1 pub pad limits` on an arbitrary
   witness `w` (assuming `CryptoSpec`, `TagV2PickSound`, `TagV2LimitsValid`, and zero dead-zone
   hits; no hash-collision or preimage assumptions), extracts a certificate `c` with:
   * `w.length = 48`, selected bank `c.branchIf = castToBool (tagV2WitBranch w)`,
   * leading owner ECDSA check against `pub` at `D_0`,
   * `PQSB.TagV2Accepts 114 c.es c.tags` and witness-depth decoding on Bank `c.branchIf`,
   * HASH160 opening commitments and RIPEMD-160 tag commitments on `tagV2BankComs`,
   * `OP_12 OP_CHECKMULTISIGVERIFY` + `4× OP_CHECKSIGVERIFY` Hub verification at `D_8`
     (with `CLEANSTACK` forcing `m = 12`, `dummy = ""`, and truthy `pad`),
   * all 8 `OP_SIZE OP_PICK` star-gate checks at `D_0..D_7` with DER dead-zone `[64..=73]`
     excluded (`9 ≤ |T_i| ≤ 63`) and exact slot depth `|T_i| = tagV2SlotDepth limits i (c.pkSlot i)`.
2. **Layer 2 (`tagV2_branch_eq_honest`, `tagV2_extracted_counted_allkeys`,
   `tagV2_extracted_counted_matched`, `tagV2_forgery_80_matched_script`,
   `tagV2_forgery_80_script`, `tagV2_forgery_80_of_context`):**
   * Dual-bank cross-replay impossibility: `PQSB.dualBank_no_cross_replay_hasPrivate` forces
     `c.branchIf = bHonest` for any bound witness against a `hasPrivate 73` disclosure.
   * Unconditional all-16-key script density bound (`tagV2_forgery_80_script`,
     `tagV2_forgery_80_of_context`): for ALL accepting witnesses outside `Bad`, over ALL 16
     pubkeys `{A_0..7, B_0..7}` at every gate and ALL 256 sighash bytes, `α^1000 * 2^79725 < 1`
     (`α < 2^(-79.725)`).
   * Matched-key star density bound (`tagV2_forgery_80_matched_script`): when every gate hits
     its matched key `B_i`, `α^1000 * 2^79999 < 1` (`α < 2^(-79.999)`).
3. **Disclosure Multiplicity & `BadHashOpeningV2` (`published_tags80v2_count`,
   `extractedV2_opening_or_bad`):** Derives exact `μ = 1` (`G.card = 8`, `Tg.card = 4`,
   `tagV2ArrangementCount = 1`, `hasPrivate 73`) for signer-released disclosures, and decomposes
   any violation of `TagV2OpeningBound` (including any cross-bank replay attempt) into
   `BadHashOpeningV2`.
4. **Dual-Branch Assembly Completeness (`tagV2_complete_generic`, `tagV2_complete`,
   `tagV2_complete_wire`):** For BOTH Branch 0 (`OP_IF`, `#[0x01]`) and Branch 1 (`OP_ELSE`,
   `#[]`), the 49-item wire witness ends in `tagV2Script`, satisfies `MINIMALIF` and P2WSH
   numerical limits (`48 ≤ 100` items, every item `≤ 80` B, `3,592 ≤ 3,600` B script), and
   evaluates cleanly under `evalSegwitV0` to `[pad]` with `castToBool pad = true`.
-/
module

public import PQSB.Script.TagV2PickSpec
public import PQSB.Script.StarCrossKey
public import PQSB.Script.Tag113Soundness

@[expose] public section

set_option linter.concreteInstances false

namespace PQSB.Script

/-! ## Section 1: Hub & Star-Gate Operational Extraction and Forward Execution -/

/-- Access the public key byte array in witness `w` corresponding to `slot : TagV2PkSlot`. -/
def tagV2WitPk (w : List ByteArray) : TagV2PkSlot → ByteArray
  | .a j => tagV2WitA w j
  | .b j => tagV2WitB w j

/-- Access the witness stack element corresponding to symbolic label `lab : TagV2Lab`. -/
def tagV2WitOfLab (w : List ByteArray) : TagV2Lab → ByteArray
  | .sigma i => tagV2WitSigma w i
  | .a i => tagV2WitA w i
  | .b i => tagV2WitB w i
  | .t i => tagV2WitT w i
  | .dummy => tagV2WitDummy w
  | .m12 => tagV2WitM12 w
  | .tag k => tagV2WitTag w k
  | .idx i => tagV2WitIdx w i

theorem tagV2WitAfterPick_eq_map (w : List ByteArray) :
    tagV2WitAfterPick w = tagV2BelowAfterPick.reverse.map (tagV2WitOfLab w) := rfl

theorem tagV2WitAfterPick_getElem? (w : List ByteArray) {idx : ℕ} (hidx : idx < 34) :
    (tagV2WitAfterPick w)[idx]? =
      (tagV2BelowAfterPick[33 - idx]?).map (tagV2WitOfLab w) := by
  rw [tagV2WitAfterPick_eq_map, List.getElem?_map, List.getElem?_reverse]
  · simp [tagV2BelowAfterPick_length]
  · simp [tagV2BelowAfterPick_length]; omega

theorem tagV2_singleSigScriptCode (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ) (k : Fin 9) (sig : ByteArray) :
    singleSigScriptCode .witnessV0 (tagV2Script shared bank0 bank1 pub pad limits)
      (tagV2SepOffset shared bank0 bank1 pub limits k) sig =
      tagV2CodeAfterSep shared bank0 bank1 pub pad limits k :=
  tagV2Script_extract_sep shared bank0 bank1 pub pad limits k

theorem tagV2_multisigScriptCode (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ) (k : Fin 9) (sigs : List ByteArray) :
    multisigScriptCode .witnessV0 (tagV2Script shared bank0 bank1 pub pad limits)
      (tagV2SepOffset shared bank0 bank1 pub limits k) sigs =
      tagV2CodeAfterSep shared bank0 bank1 pub pad limits k :=
  tagV2Script_extract_sep shared bank0 bank1 pub pad limits k

section HubChecks

variable {ops : CryptoOps} {script : ByteArray}

/-- All 16 ECDSA signature checks verified at Star Hub `D_8` (`pb = tagV2SepOffset ... (Fin.last 8)`),
together with `decodeNum m12 = some 12` and BIP-147 `NULLDUMMY` (`dummy.size = 0`). -/
def TagV2HubChecks (ops : CryptoOps) (script : ByteArray)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub : ByteArray) (limits : Fin 8 → ℕ) (w : List ByteArray) : Prop :=
  let sc8 := script.extract (tagV2SepOffset shared bank0 bank1 pub limits (Fin.last 8)) script.size
  decodeNum (tagV2WitM12 w) = some 12 ∧
  (tagV2WitDummy w).size = 0 ∧
  (∀ i : Fin 8,
    checkSig ops .witnessV0 sc8 (tagV2WitT w i) (tagV2WitA w i) = some true ∧
    checkSig ops .witnessV0 sc8 (tagV2WitSigma w i) (tagV2WitB w i) = some true)

private def tagV2HubPre (w : List ByteArray) : List ByteArray :=
  [tagV2WitA w 7, tagV2WitT w 7]

private def tagV2HubKeys (w : List ByteArray) : List ByteArray :=
  [tagV2WitA w 6, tagV2WitA w 5, tagV2WitA w 4, tagV2WitA w 3, tagV2WitA w 2,
   tagV2WitA w 1, tagV2WitA w 0,
   tagV2WitB w 0, tagV2WitB w 1, tagV2WitB w 2, tagV2WitB w 3, tagV2WitB w 4]

private def tagV2HubSigs (w : List ByteArray) : List ByteArray :=
  [tagV2WitT w 6, tagV2WitT w 5, tagV2WitT w 4, tagV2WitT w 3, tagV2WitT w 2,
   tagV2WitT w 1, tagV2WitT w 0,
   tagV2WitSigma w 0, tagV2WitSigma w 1, tagV2WitSigma w 2, tagV2WitSigma w 3,
   tagV2WitSigma w 4]

private def tagV2HubPost (w : List ByteArray) : List ByteArray :=
  [tagV2WitB w 5, tagV2WitSigma w 5,
   tagV2WitB w 6, tagV2WitSigma w 6,
   tagV2WitB w 7, tagV2WitSigma w 7]

private theorem tagV2WitAfterPick_eq_hub (w : List ByteArray) :
    tagV2WitAfterPick w =
      tagV2HubPre w ++ (tagV2HubKeys w ++ (tagV2WitM12 w ::
        (tagV2HubSigs w ++ (tagV2WitDummy w :: tagV2HubPost w)))) := rfl

/-- **Hub inversion (`CLEANSTACK` forces `m = 12` and all 16 hub `checkSig`s):**
any accepting run of `starHub 1 12 3 pad` on `tagV2WitAfterPick w` at `pb = tagV2SepOffset ... 8`
establishes `TagV2HubChecks` and `castToBool pad = true`. -/
theorem tagV2_hub_inv {shared : Fin 73 → ByteArray} {bank0 bank1 : Fin 41 → ByteArray}
    {pub pad : ByteArray} {limits : Fin 8 → ℕ} (hpad : pad.size ≤ MAX_PUSH)
    {w : List ByteArray} {n pc : ℕ} {st : ExecState} {top : ByteArray}
    (hrun : Runs ops .witnessV0 script (starHub 1 12 3 pad)
      (mkSt (tagV2WitAfterPick w) n pc (tagV2SepOffset shared bank0 bank1 pub limits (Fin.last 8)))
      st)
    (hclean : st.stack = [top]) (htrue : castToBool top = true) :
    TagV2HubChecks ops script shared bank0 bank1 pub limits w ∧
    top = pad ∧ castToBool pad = true ∧ n + 17 ≤ MAX_OPS := by
  obtain ⟨prePairs, keys, nsBytes, ns, sigs, dummy, postPairs, hns_eq, hpreLen, hkeysLen, hns,
    hsigsLen, hdummy, hpostLen, hSeq, hpreOk, hmsOk, hpostOk, rfl, hpadTrue, hops, -⟩ :=
    cmsv_cleanstack_forces_m_eq_n (kPre := 1) (nk := 12) (kPost := 3) (by decide) hpad
      (tagV2WitAfterPick_length w) hrun hclean htrue
  rw [tagV2WitAfterPick_eq_hub w] at hSeq
  obtain ⟨hpreEq, hrest1⟩ := List.append_inj hSeq (by simp [tagV2HubPre, hpreLen])
  obtain ⟨hkeysEq, hrest2⟩ := List.append_inj hrest1 (by simp [tagV2HubKeys, hkeysLen])
  obtain ⟨hm12Eq, hrest3⟩ := List.cons.inj hrest2
  obtain ⟨hsigsEq, hrest4⟩ := List.append_inj hrest3 (by simp [tagV2HubSigs, hsigsLen])
  obtain ⟨hdummyEq, hpostEq⟩ := List.cons.inj hrest4
  subst hns_eq hpreEq hkeysEq hm12Eq hsigsEq hdummyEq hpostEq
  refine ⟨⟨hns, hdummy, fun i => ?_⟩, rfl, hpadTrue, by omega⟩
  fin_cases i
  · exact ⟨by simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using hmsOk ⟨6, by decide⟩,
           by simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using hmsOk ⟨7, by decide⟩⟩
  · exact ⟨by simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using hmsOk ⟨5, by decide⟩,
           by simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using hmsOk ⟨8, by decide⟩⟩
  · exact ⟨by simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using hmsOk ⟨4, by decide⟩,
           by simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using hmsOk ⟨9, by decide⟩⟩
  · exact ⟨by simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using hmsOk ⟨3, by decide⟩,
           by simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using hmsOk ⟨10, by decide⟩⟩
  · exact ⟨by simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using hmsOk ⟨2, by decide⟩,
           by simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using hmsOk ⟨11, by decide⟩⟩
  · exact ⟨by simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using hmsOk ⟨1, by decide⟩,
           by simpa [tagV2HubPost, singleSigScriptCode] using hpostOk ⟨0, by decide⟩⟩
  · exact ⟨by simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using hmsOk ⟨0, by decide⟩,
           by simpa [tagV2HubPost, singleSigScriptCode] using hpostOk ⟨1, by decide⟩⟩
  · exact ⟨by simpa [tagV2HubPre, singleSigScriptCode] using hpreOk ⟨0, by decide⟩,
           by simpa [tagV2HubPost, singleSigScriptCode] using hpostOk ⟨2, by decide⟩⟩

/-- **Forward Hub execution for completeness.** -/
theorem tagV2_hub_run {shared : Fin 73 → ByteArray} {bank0 bank1 : Fin 41 → ByteArray}
    {pub pad : ByteArray} {limits : Fin 8 → ℕ} (hpad : pad.size ≤ MAX_PUSH)
    {w : List ByteArray} {n pc : ℕ}
    (hhub : TagV2HubChecks ops script shared bank0 bank1 pub limits w)
    (hn : n + 17 ≤ MAX_OPS) :
    Runs ops .witnessV0 script (starHub 1 12 3 pad)
      (mkSt (tagV2WitAfterPick w) n pc (tagV2SepOffset shared bank0 bank1 pub limits (Fin.last 8)))
      (mkSt [pad] (n + 17) (pc + (starHub 1 12 3 pad).size)
        (tagV2SepOffset shared bank0 bank1 pub limits (Fin.last 8))) := by
  obtain ⟨hm12, hdummy, hall⟩ := hhub
  rw [tagV2WitAfterPick_eq_hub w]
  exact runs_starHub_complete (ops := ops) (ver := .witnessV0) (script := script)
    (kPre := 1) (nk := 12) (kPost := 3) (pad := pad) (by decide) hpad
    (prePairs := tagV2HubPre w) (keys := tagV2HubKeys w) (sigs := tagV2HubSigs w)
    (postPairs := tagV2HubPost w) (nsBytes := tagV2WitM12 w) (dummy := tagV2WitDummy w)
    rfl rfl hm12 rfl hdummy rfl
    (n := n) (pc := pc) (pb := tagV2SepOffset shared bank0 bank1 pub limits (Fin.last 8))
    (fun j => by fin_cases j; simpa [tagV2HubPre, singleSigScriptCode] using (hall 7).1)
    (fun i => by
      fin_cases i
      · simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using (hall 6).1
      · simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using (hall 5).1
      · simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using (hall 4).1
      · simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using (hall 3).1
      · simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using (hall 2).1
      · simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using (hall 1).1
      · simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using (hall 0).1
      · simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using (hall 0).2
      · simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using (hall 1).2
      · simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using (hall 2).2
      · simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using (hall 3).2
      · simpa [tagV2HubSigs, tagV2HubKeys, multisigScriptCode] using (hall 4).2)
    (fun j => by
      fin_cases j
      · simpa [tagV2HubPost, singleSigScriptCode] using (hall 5).2
      · simpa [tagV2HubPost, singleSigScriptCode] using (hall 6).2
      · simpa [tagV2HubPost, singleSigScriptCode] using (hall 7).2)
    (by omega) (by decide)

end HubChecks

section GateChecks

variable {ops : CryptoOps} {script : ByteArray}

/-- What gate `i : Fin 8` verifies at `pb = tagV2SepOffset ... i.castSucc` (with `T_i` landing
on slot `slot : TagV2PkSlot` at depth `|T_i| = tagV2SlotDepth limits i slot` in `[9..=63]`). -/
def TagV2GateChecks (ops : CryptoOps) (script : ByteArray)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub : ByteArray) (limits : Fin 8 → ℕ) (w : List ByteArray)
    (i : Fin 8) (slot : TagV2PkSlot) : Prop :=
  let sci := script.extract (tagV2SepOffset shared bank0 bank1 pub limits i.castSucc) script.size
  9 ≤ (tagV2WitT w i).size ∧
  (tagV2WitT w i).size ≤ 63 ∧
  (tagV2WitT w i).size = tagV2SlotDepth limits i slot ∧
  checkSig ops .witnessV0 sci (tagV2WitT w i) (tagV2WitPk w slot) = some true ∧
  checkSig ops .witnessV0 sci (tagV2WitSigma w i) (tagV2WitA w i) = some true

private theorem dropPool_inv_gen (k : ℕ) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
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

private theorem dropPool_run_gen (k : ℕ) {P R : Stack} {n pc pb : ℕ}
    (hP : P.length = 2 * k) (hn : n + k ≤ MAX_OPS) (hlen : (P ++ R).length ≤ MAX_STACK) :
    Runs ops .witnessV0 script (segwitDropPool (2 * k)) (mkSt (P ++ R) n pc pb)
      (mkSt R (n + k) (pc + (segwitDropPool (2 * k)).size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + k, ?_⟩
  rw [runs_iff_of_parse (parse_dropPool (2 * k)), Nat.mul_div_cancel_left k (by decide),
    Nat.mul_mod_right, List.replicate_zero, List.append_nil]
  exact evalOps_replicate_2drop_run (ops := ops) (ver := .witnessV0) (script := script) k hP hn hlen

private theorem tagV2GatesFrom_zero_eq (limits : Fin 8 → ℕ) :
    tagV2GatesFrom limits 0 = concatBytes ((List.finRange 8).map (tagV2GateSegment limits)) := by
  unfold tagV2GatesFrom tagV2GatesRange
  congr 2

private theorem tagV2GatesRange_zero_size (limits : Fin 8 → ℕ) :
    (tagV2GatesRange limits 0 0).size = 0 := by
  unfold tagV2GatesRange
  have h : (List.finRange 8).filter (fun i => decide (0 ≤ i.val) && decide (i.val < 0)) = [] := by
    decide
  rw [h]; rfl

private theorem tagV2GatesRange_succ_size (limits : Fin 8 → ℕ) {k : ℕ} (hk : k < 8) :
    (tagV2GatesRange limits 0 (k + 1)).size =
      (tagV2GatesRange limits 0 k).size + (tagV2GateSegment limits ⟨k, hk⟩).size := by
  unfold tagV2GatesRange
  have hall : ∀ (m : ℕ) (hm : m < 8),
      (List.finRange 8).filter (fun i => decide (0 ≤ i.val) && decide (i.val < m + 1)) =
      (List.finRange 8).filter (fun i => decide (0 ≤ i.val) && decide (i.val < m)) ++
      [⟨m, hm⟩] := by decide
  rw [hall k hk, List.map_append, List.map_singleton, concatBytes_append, concatBytes_cons,
    concatBytes_nil, ByteArray.size_append, ByteArray.size_append, ByteArray.size_empty,
    Nat.add_zero]

private theorem tagV2SepOffset_succ (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub : ByteArray) (limits : Fin 8 → ℕ) {k : ℕ} (hk : k < 8) :
    tagV2SepOffset shared bank0 bank1 pub limits ⟨k + 1, by omega⟩ =
      (starOwnerPrefix pub).size + (tagV2DualBankPool shared bank0 bank1).size +
        tagV2PickPhase.size + (tagV2GatesRange limits 0 k).size +
        (tagV2GateSegment limits ⟨k, hk⟩).size := by
  simp only [tagV2SepOffset, show k + 1 ≠ 0 by omega, ↓reduceIte,
    tagV2GatesRange_succ_size limits hk, Nat.add_assoc]

private theorem tagV2Pos_lt_34 (i : Fin 8) :
    tagV2PosSigma i < 34 ∧ tagV2PosT i < 34 ∧ tagV2PosA i < 34 ∧ tagV2PosB i < 34 := by
  fin_cases i <;> decide

private theorem tagV2_stack_lookup_afterPick {P : Stack} (w : List ByteArray) {pos : ℕ}
    (hpos : pos < 34) :
    (P ++ tagV2WitAfterPick w)[P.length + 33 - pos]? =
      (tagV2BelowAfterPick[pos]?).map (tagV2WitOfLab w) := by
  have hidx : P.length + 33 - pos = P.length + (33 - pos) := by omega
  rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hlt : 33 - pos < 34 := by omega
  rw [tagV2WitAfterPick_getElem? w hlt, show 33 - (33 - pos) = pos by omega]

private theorem tagV2_lookup_sigma {P : Stack} {limits : Fin 8 → ℕ} {i : Fin 8}
    (hP : P.length = tagV2GatePool limits i) (w : List ByteArray) :
    (P ++ tagV2WitAfterPick w)[tagV2GateDepthSigma limits i]? = some (tagV2WitSigma w i) := by
  unfold tagV2GateDepthSigma
  rw [← hP, tagV2_stack_lookup_afterPick w (tagV2Pos_lt_34 i).1,
    (tagV2BelowAfterPick_positions i).1]
  rfl

private theorem tagV2_lookup_T {P : Stack} {limits : Fin 8 → ℕ} {i : Fin 8}
    (hP : P.length = tagV2GatePool limits i) (w : List ByteArray) (x : ByteArray) :
    (if tagV2GateSigmaFirst limits i then (x :: (P ++ tagV2WitAfterPick w))[tagV2GateDepthT limits i]?
     else (P ++ tagV2WitAfterPick w)[tagV2GateDepthT limits i]?) = some (tagV2WitT w i) := by
  unfold tagV2GateDepthT
  have hpos := (tagV2Pos_lt_34 i).2.1
  cases hsf : tagV2GateSigmaFirst limits i
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [← hP, tagV2_stack_lookup_afterPick w hpos, (tagV2BelowAfterPick_positions i).2.1]
    rfl
  · simp only [↓reduceIte]
    have heq : 1 + tagV2GatePool limits i + 33 - tagV2PosT i =
        (P.length + 33 - tagV2PosT i) + 1 := by omega
    rw [heq, List.getElem?_cons_succ, tagV2_stack_lookup_afterPick w hpos,
      (tagV2BelowAfterPick_positions i).2.1]
    rfl

private theorem tagV2_lookup_A {P : Stack} {limits : Fin 8 → ℕ} {i : Fin 8}
    (hP : P.length = tagV2GatePool limits i) (w : List ByteArray) (x : ByteArray) :
    (x :: (P ++ tagV2WitAfterPick w))[tagV2GateDepthA limits i]? = some (tagV2WitA w i) := by
  unfold tagV2GateDepthA
  have hpos := (tagV2Pos_lt_34 i).2.2.1
  have heq : 1 + tagV2GatePool limits i + 33 - tagV2PosA i =
      (P.length + 33 - tagV2PosA i) + 1 := by omega
  rw [heq, List.getElem?_cons_succ, tagV2_stack_lookup_afterPick w hpos,
    (tagV2BelowAfterPick_positions i).2.2.1]
  rfl

/-- Raw per-gate extraction (before Hub inversion): for each gate `i : Fin 8`, records the
surviving 20-byte pool prefix `P_i` (`P_i.length = tagV2GatePool limits i`), the `OP_SIZE OP_PICK`
lookup `pk` against `T_i` at `D_i`, and the `Sigma_i` check against `A_i` at `D_i`. -/
def TagV2RawGateCheck (ops : CryptoOps) (script : ByteArray)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub : ByteArray) (limits : Fin 8 → ℕ) (w : List ByteArray) (i : Fin 8) : Prop :=
  let sci := script.extract (tagV2SepOffset shared bank0 bank1 pub limits i.castSucc) script.size
  ∃ (P : Stack) (pk : ByteArray),
    P.length = tagV2GatePool limits i ∧
    (∀ x ∈ P, x.size = 20) ∧
    (tagV2WitT w i ::
      (if tagV2GateSigmaFirst limits i then tagV2WitSigma w i :: (P ++ tagV2WitAfterPick w)
       else P ++ tagV2WitAfterPick w))[(tagV2WitT w i).size]? = some pk ∧
    checkSig ops .witnessV0 sci (tagV2WitT w i) pk = some true ∧
    checkSig ops .witnessV0 sci (tagV2WitSigma w i) (tagV2WitA w i) = some true

/-- **Raw backward gate inversion for `tagV2Script`.** Walks all 8 gate segments of
`tagV2GatesFrom limits 0`, verifying that every pool element stays 20 bytes, extracting
`TagV2RawGateCheck` for every `i : Fin 8`, and proving that entering `starHub 1 12 3 pad` the
stack is exactly `tagV2WitAfterPick w` at `pb = tagV2SepOffset ... (Fin.last 8)`. -/
theorem tagV2_gates_inv_raw {shared : Fin 73 → ByteArray} {bank0 bank1 : Fin 41 → ByteArray}
    {pub : ByteArray} {limits : Fin 8 → ℕ} (hlim : TagV2LimitsValid limits)
    {w : List ByteArray} {P0 : Stack} (hP0len : P0.length = 102)
    (hP0sz : ∀ x ∈ P0, x.size = 20) {n : ℕ} {st' : ExecState}
    (hrun : Runs ops .witnessV0 script (tagV2GatesFrom limits 0)
      (mkSt (P0 ++ tagV2WitAfterPick w) n
        ((starOwnerPrefix pub).size + (tagV2DualBankPool shared bank0 bank1).size +
          tagV2PickPhase.size) 0) st') :
    (∃ n' pc', st' = mkSt (tagV2WitAfterPick w) n' pc'
      (tagV2SepOffset shared bank0 bank1 pub limits (Fin.last 8))) ∧
    ∀ i : Fin 8, TagV2RawGateCheck ops script shared bank0 bank1 pub limits w i := by
  rw [tagV2GatesFrom_zero_eq] at hrun
  have hpar : ∀ s ∈ (List.finRange 8).map (tagV2GateSegment limits), Parses s := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    exact parses_tagV2GateSegment hlim i
  let pcBase := (starOwnerPrefix pub).size + (tagV2DualBankPool shared bank0 bank1).size +
    tagV2PickPhase.size
  let Inv : ℕ → ExecState → Prop := fun k st =>
    ∃ (hk : k ≤ 8) (n' : ℕ) (Pk : Stack),
      (if h : k = 0 then Pk.length = 102
       else if h8 : k < 8 then Pk.length = tagV2GatePool limits ⟨k - 1, by omega⟩
       else Pk = []) ∧
      (∀ x ∈ Pk, x.size = 20) ∧
      st = mkSt (Pk ++ tagV2WitAfterPick w) n' (pcBase + (tagV2GatesRange limits 0 k).size)
        (tagV2SepOffset shared bank0 bank1 pub limits ⟨k, by omega⟩) ∧
      ∀ j : Fin 8, j.val < k → TagV2RawGateCheck ops script shared bank0 bank1 pub limits w j
  have hstep : ∀ k (hk : k < ((List.finRange 8).map (tagV2GateSegment limits)).length) st1 st2,
      Inv k st1 →
      Runs ops .witnessV0 script (((List.finRange 8).map (tagV2GateSegment limits))[k]'hk) st1 st2 →
      Inv (k + 1) st2 := by
    intro k hk st1 st2 ⟨hkh, n1, Pk, hPklen, hPksz, hst1, hch⟩ hr
    subst hst1
    have hk8 : k < 8 := by simpa using hk
    let ik : Fin 8 := ⟨k, hk8⟩
    rw [List.getElem_map, getElem_finRange' hk8] at hr
    have hprevLen : Pk.length = tagV2GatePrevPool limits ik := by
      unfold tagV2GatePrevPool
      by_cases hk0 : k = 0
      · simp [ik, hk0] at hPklen ⊢; exact hPklen
      · simp [ik, hk0, hk8] at hPklen ⊢; exact hPklen
    have hli := hlim.1 ik
    have hprevEven : tagV2GatePrevPool limits ik % 2 = 0 := by
      unfold tagV2GatePrevPool
      by_cases hk0 : k = 0
      · simp [ik, hk0]
      · simp [ik, hk0]; exact (hlim.1 ⟨k - 1, by omega⟩).2.1
    have hdrops2 : 2 * tagV2GateDrops limits ik =
        tagV2GatePrevPool limits ik - tagV2GatePool limits ik := by
      unfold tagV2GateDrops
      have := hli.1; have := hli.2.1; omega
    have hdrop_le : 2 * tagV2GateDrops limits ik ≤ Pk.length := by omega
    have hpar_drop : Parses (segwitDropPool (2 * tagV2GateDrops limits ik)) :=
      ⟨_, parse_dropPool _⟩
    have hpar_gate : Parses (starGate (tagV2GateSigmaFirst limits ik)
        (tagV2GateDepthSigma limits ik) (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)) :=
      parses_starGate hli.2.2.2.1 hli.2.2.2.2.1 hli.2.2.2.2.2
    have hpar_sep : Parses (ByteArray.mk #[OP_CODESEPARATOR]) :=
      parses_ops [OP_CODESEPARATOR] (by decide)
    have hpc_hr := hr.pc
    -- Split `tagV2GateSegment limits ik` depending on `k < 7` vs `k = 7`
    let P' := Pk.drop (2 * tagV2GateDrops limits ik)
    have hP'_len : P'.length = tagV2GatePool limits ik := by
      simp only [P', List.length_drop]; omega
    have hP'_sz : ∀ x ∈ P', x.size = 20 := fun x hx => hPksz x (List.mem_of_mem_drop hx)
    have hdrop_eq : (Pk ++ tagV2WitAfterPick w).drop (2 * tagV2GateDrops limits ik) =
        P' ++ tagV2WitAfterPick w :=
      List.drop_append_of_le_length hdrop_le
    by_cases hk7 : k < 7
    · unfold tagV2GateSegment at hr
      simp only [hk7, ↓reduceIte] at hr
      rw [Runs.append_iff (hpar_drop.append hpar_gate) hpar_sep] at hr
      obtain ⟨stG, hdg, hsep⟩ := hr
      rw [Runs.append_iff hpar_drop hpar_gate] at hdg
      obtain ⟨stD, hdrop, hgate⟩ := hdg
      obtain ⟨-, rfl⟩ := dropPool_inv_gen (tagV2GateDrops limits ik) hdrop
      rw [hdrop_eq] at hgate
      obtain ⟨Sigma, T, A, pk, hS, hT, hA, hpk, -, hokT, hokS, -, -, rfl⟩ :=
        (runs_starGate_iff hli.2.2.2.1 hli.2.2.2.2.1 hli.2.2.2.2.2).mp hgate
      rw [runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))] at hsep
      simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
        Option.some.injEq, exists_eq_right, step_codesep_iff] at hsep
      obtain ⟨-, -, rfl⟩ := hsep
      rw [tagV2_lookup_sigma hP'_len w] at hS; cases hS
      rw [tagV2_lookup_T hP'_len w] at hT; cases hT
      rw [tagV2_lookup_A hP'_len w] at hA; cases hA
      have hpc_next : pcBase + (tagV2GatesRange limits 0 k).size +
          (segwitDropPool (2 * tagV2GateDrops limits ik)).size +
          (starGate (tagV2GateSigmaFirst limits ik) (tagV2GateDepthSigma limits ik)
            (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)).size + 1 =
          pcBase + (tagV2GatesRange limits 0 (k + 1)).size := by
        rw [tagV2GatesRange_succ_size limits hk8]
        have hseg_sz : (tagV2GateSegment limits ⟨k, hk8⟩).size =
            (segwitDropPool (2 * tagV2GateDrops limits ik)).size +
            (starGate (tagV2GateSigmaFirst limits ik) (tagV2GateDepthSigma limits ik)
              (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)).size + 1 := by
          change (tagV2GateSegment limits ik).size = _
          unfold tagV2GateSegment
          simp only [ik, hk7, ↓reduceIte, ByteArray.size_append]
          rfl
        omega
      refine ⟨hk8, n1 + tagV2GateDrops limits ik + 7 + 1, P', ?_, hP'_sz, ?_, ?_⟩
      · simp [show k + 1 < 8 by omega, hP'_len, ik]
      · refine mkSt_eq rfl rfl hpc_next ?_
        rw [hpc_next, tagV2SepOffset_succ shared bank0 bank1 pub limits hk8,
          tagV2GatesRange_succ_size limits hk8]
        omega
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact hch j hj
        · obtain rfl : j = ik := Fin.ext hj
          exact ⟨P', pk, hP'_len, hP'_sz, hpk, hokT, hokS⟩
    · have hk_eq7 : k = 7 := by omega
      subst hk_eq7
      unfold tagV2GateSegment at hr
      simp only [show ¬ (7 < 7) by omega, ↓reduceIte] at hr
      have hpar_tail : Parses (segwitDropPool (tagV2GatePool limits ik)) := ⟨_, parse_dropPool _⟩
      rw [Runs.append_iff ((hpar_drop.append hpar_gate).append hpar_tail) hpar_sep] at hr
      obtain ⟨stT, hdgt, hsep⟩ := hr
      rw [Runs.append_iff (hpar_drop.append hpar_gate) hpar_tail] at hdgt
      obtain ⟨stG, hdg, htail⟩ := hdgt
      rw [Runs.append_iff hpar_drop hpar_gate] at hdg
      obtain ⟨stD, hdrop, hgate⟩ := hdg
      obtain ⟨-, rfl⟩ := dropPool_inv_gen (tagV2GateDrops limits ik) hdrop
      rw [hdrop_eq] at hgate
      obtain ⟨Sigma, T, A, pk, hS, hT, hA, hpk, -, hokT, hokS, -, -, rfl⟩ :=
        (runs_starGate_iff hli.2.2.2.1 hli.2.2.2.2.1 hli.2.2.2.2.2).mp hgate
      have h2half : 2 * (tagV2GatePool limits ik / 2) = tagV2GatePool limits ik := by
        have := hli.2.1; omega
      rw [← h2half] at htail
      obtain ⟨-, rfl⟩ := dropPool_inv_gen (tagV2GatePool limits ik / 2) htail
      rw [h2half, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append] at hsep
      rw [runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))] at hsep
      simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
        Option.some.injEq, exists_eq_right, step_codesep_iff] at hsep
      obtain ⟨-, -, rfl⟩ := hsep
      rw [tagV2_lookup_sigma hP'_len w] at hS; cases hS
      rw [tagV2_lookup_T hP'_len w] at hT; cases hT
      rw [tagV2_lookup_A hP'_len w] at hA; cases hA
      have hpc_next : pcBase + (tagV2GatesRange limits 0 7).size +
          (segwitDropPool (2 * tagV2GateDrops limits ik)).size +
          (starGate (tagV2GateSigmaFirst limits ik) (tagV2GateDepthSigma limits ik)
            (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)).size +
          (segwitDropPool (2 * (tagV2GatePool limits ik / 2))).size + 1 =
          pcBase + (tagV2GatesRange limits 0 8).size := by
        rw [h2half, tagV2GatesRange_succ_size limits hk8]
        have hseg_sz : (tagV2GateSegment limits ⟨7, hk8⟩).size =
            (segwitDropPool (2 * tagV2GateDrops limits ik)).size +
            (starGate (tagV2GateSigmaFirst limits ik) (tagV2GateDepthSigma limits ik)
              (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)).size +
            (segwitDropPool (tagV2GatePool limits ik)).size + 1 := by
          change (tagV2GateSegment limits ik).size = _
          unfold tagV2GateSegment
          simp only [ik, show ¬ (7 < 7) by omega, ↓reduceIte, ByteArray.size_append]
          rfl
        omega
      refine ⟨hk8, n1 + tagV2GateDrops limits ik + 7 + tagV2GatePool limits ik / 2 + 1, [],
        by simp, by simp, ?_, ?_⟩
      · refine mkSt_eq rfl rfl (by rw [h2half] at hpc_next; exact hpc_next) ?_
        rw [h2half] at hpc_next
        rw [hpc_next, tagV2SepOffset_succ shared bank0 bank1 pub limits hk8,
          tagV2GatesRange_succ_size limits hk8]
        omega
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact hch j hj
        · obtain rfl : j = ik := Fin.ext hj
          exact ⟨P', pk, hP'_len, hP'_sz, hpk, hokT, hokS⟩
  have key := runs_concat_inv (ops := ops) (ver := .witnessV0) (script := script) hpar Inv hstep
    (mkSt (P0 ++ tagV2WitAfterPick w) n pcBase 0) st'
    ⟨Nat.zero_le _, n, P0, by simp [hP0len], hP0sz,
      mkSt_eq rfl rfl (by rw [tagV2GatesRange_zero_size]; omega) (by simp [tagV2SepOffset]),
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hrun
  simp only [List.length_map, List.length_finRange] at key
  obtain ⟨_, n', P8, hP8, -, hst, hch⟩ := key
  simp only [show (8 : ℕ) ≠ 0 by omega, show ¬ (8 < 8) by omega, ↓reduceDIte] at hP8
  subst hP8
  exact ⟨⟨n', _, hst.trans (mkSt_eq rfl rfl rfl rfl)⟩, fun i => hch i i.isLt⟩

/-- Classification of every label in `tagV2BelowAfterPick` (`b < 34`): either `isPubkey = true`
and it corresponds to a unique `slot : TagV2PkSlot` with `slot.pos = b`, or `isPubkey = false`
and it is `.dummy`, `.m12`, `.sigma j`, or `.t j`. -/
private theorem tagV2BelowAfterPick_classify (b : ℕ) (hb : b < 34) :
    match tagV2BelowAfterPick[b]? with
    | some lab =>
      if lab.isPubkey then
        ∃ slot : TagV2PkSlot, slot.pos = b ∧
          ∀ w, tagV2WitOfLab w lab = tagV2WitPk w slot
      else
        lab = .dummy ∨ lab = .m12 ∨ (∃ j : Fin 8, lab = .sigma j) ∨ (∃ j : Fin 8, lab = .t j)
    | none => False := by
  interval_cases b
  · exact Or.inr (Or.inr (Or.inl ⟨7, rfl⟩))
  · exact ⟨.b 7, rfl, fun _ => rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨6, rfl⟩))
  · exact ⟨.b 6, rfl, fun _ => rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨5, rfl⟩))
  · exact ⟨.b 5, rfl, fun _ => rfl⟩
  · exact Or.inl rfl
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
  · exact Or.inr (Or.inl rfl)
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
  · exact Or.inr (Or.inr (Or.inr ⟨7, rfl⟩))
  · exact ⟨.a 7, rfl, fun _ => rfl⟩

private theorem tagV2StLenAtSizePick_eq {limits : Fin 8 → ℕ} (hlim : TagV2LimitsValid limits)
    (branchIf : Bool) (i : Fin 8) :
    tagV2StLenAtSizePick limits branchIf i =
      34 + tagV2GatePool limits i + (if tagV2GateSigmaFirst limits i then 2 else 1) ∧
    tagV2StLenAtSizePick limits branchIf i = limits i + tagV2PosB i + 1 := by
  have h102 : tagV2ActivePoolLen branchIf - tagV2Gates - tagV2Tags = 102 := by
    cases branchIf <;> decide
  have hle102 : tagV2GatePool limits i ≤ 102 := by
    have hstep : ∀ k : ℕ, (hk : k ≤ 7) → tagV2GatePool limits ⟨k, by omega⟩ ≤ 102 := by
      intro k
      induction k with
      | zero => intro _; exact (hlim.1 ⟨0, by omega⟩).1
      | succ k ih =>
        intro hk
        have hle := (hlim.1 ⟨k + 1, by omega⟩).1
        unfold tagV2GatePrevPool at hle
        simp only [show k + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel] at hle
        exact hle.trans (ih (by omega))
    exact hstep i.val (by omega)
  have hge34 := (hlim.1 i).2.2.1
  have hst : tagV2StLenAtSizePick limits branchIf i =
      34 + tagV2GatePool limits i + (if tagV2GateSigmaFirst limits i then 2 else 1) := by
    unfold tagV2StLenAtSizePick
    dsimp only
    rw [h102, tagV2BelowAfterPick_length]
    omega
  refine ⟨hst, ?_⟩
  rw [hst]
  unfold tagV2GatePool tagV2GateSigmaFirst tagV2GateRaw
  have hmod : (limits i + tagV2PosB i - 34) % 2 = 0 ∨ (limits i + tagV2PosB i - 34) % 2 = 1 :=
    Nat.mod_two_eq_zero_or_one _
  rcases hmod with hm | hm <;> simp [hm] <;> omega

/-- **Dead-zone `[64..=73]` exclusion & unique pubkey-slot classification at gate `i`:**
combining `TagV2RawGateCheck` with `TagV2HubChecks` and zero dead-zone hits proves:
* `9 ≤ |T_i| ≤ 63` (dead-zone `[64..=73]` excluded!), and
* `T_i` verifies against a unique `slot : TagV2PkSlot` at exact depth
  `|T_i| = tagV2SlotDepth limits i slot`. -/
theorem tagV2_gate_classify {shared : Fin 73 → ByteArray} {bank0 bank1 : Fin 41 → ByteArray}
    {pub : ByteArray} {limits : Fin 8 → ℕ} (hlim : TagV2LimitsValid limits)
    {branchIf : Bool} {i : Fin 8} (hdz : tagV2GateDeadZoneHits limits branchIf i = 0)
    {w : List ByteArray}
    (hraw : TagV2RawGateCheck ops script shared bank0 bank1 pub limits w i)
    (hhub : TagV2HubChecks ops script shared bank0 bank1 pub limits w) :
    ∃ slot : TagV2PkSlot, TagV2GateChecks ops script shared bank0 bank1 pub limits w i slot := by
  obtain ⟨P, pk, hPlen, hPsz, hpk, hokT, hokS⟩ := hraw
  obtain ⟨⟨rsvT, hderT⟩, hvalidPk⟩ := checkSig_true_parse hokT
  have hge9 : 9 ≤ (tagV2WitT w i).size := parseStrictDER_size_ge hderT
  have hle73 : (tagV2WitT w i).size ≤ 73 := parseStrictDER_size_le hderT
  set S_sp := tagV2WitT w i ::
    (if tagV2GateSigmaFirst limits i then tagV2WitSigma w i :: (P ++ tagV2WitAfterPick w)
     else P ++ tagV2WitAfterPick w)
  have hstEq := tagV2StLenAtSizePick_eq hlim branchIf i
  have hSlen : S_sp.length = tagV2StLenAtSizePick limits branchIf i := by
    rw [hstEq.1]
    cases hsf : tagV2GateSigmaFirst limits i <;>
      simp [S_sp, hsf, hPlen, tagV2WitAfterPick_length] <;> omega
  have hTlt : (tagV2WitT w i).size < S_sp.length := by
    by_contra hge
    have hnone := List.getElem?_eq_none (by omega : S_sp.length ≤ (tagV2WitT w i).size)
    rw [hnone] at hpk; cases hpk
  -- Show `(tagV2WitT w i).size` MUST hit the `tagV2WitAfterPick` region (`bottomIdx < 34`)
  set hdrLen := if tagV2GateSigmaFirst limits i then 2 else 1
  have hgeHdrPool : hdrLen + P.length ≤ (tagV2WitT w i).size := by
    by_contra hlt
    have hne0 : (tagV2WitT w i).size ≥ 2 := by omega
    have hmemP : pk ∈ P := by
      cases hsf : tagV2GateSigmaFirst limits i
      · simp only [hdrLen, hsf, Bool.false_eq_true, ↓reduceIte] at hlt
        simp only [S_sp, hsf, Bool.false_eq_true, ↓reduceIte] at hpk
        have hpos : (tagV2WitT w i).size = ((tagV2WitT w i).size - 1) + 1 := by omega
        rw [hpos, List.getElem?_cons_succ, List.getElem?_append_left (by omega)] at hpk
        exact List.mem_of_getElem? hpk
      · simp only [hdrLen, hsf, ↓reduceIte] at hlt
        simp only [S_sp, hsf, ↓reduceIte] at hpk
        have hpos : (tagV2WitT w i).size = ((tagV2WitT w i).size - 2) + 2 := by omega
        rw [hpos, List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_append_left (by omega)] at hpk
        exact List.mem_of_getElem? hpk
    have h20 : pk.size = 20 := hPsz pk hmemP
    have hfalse := isValidPubkey_eq_false_of_size_20 h20
    rw [hfalse] at hvalidPk; cases hvalidPk
  -- Now `(tagV2WitT w i).size` indexes into `tagV2WitAfterPick w` at `afterIdx < 34`
  let afterIdx : ℕ := (tagV2WitT w i).size - (hdrLen + P.length)
  have hTlt' : (tagV2WitT w i).size < 34 + P.length + hdrLen := by
    rw [hSlen, hstEq.1, ← hPlen] at hTlt; exact hTlt
  have haLt : afterIdx < 34 := by dsimp only [afterIdx]; omega
  have hpk_after : (tagV2WitAfterPick w)[afterIdx]? = some pk := by
    dsimp only [afterIdx, hdrLen] at hgeHdrPool ⊢
    cases hsf : tagV2GateSigmaFirst limits i
    · simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hgeHdrPool ⊢
      simp only [S_sp, hsf, Bool.false_eq_true, ↓reduceIte] at hpk
      have hpos : (tagV2WitT w i).size = (P.length + ((tagV2WitT w i).size - (1 + P.length))) + 1 := by
        omega
      rw [hpos, List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at hpk
      exact hpk
    · simp only [hsf, ↓reduceIte] at hgeHdrPool ⊢
      simp only [S_sp, hsf, ↓reduceIte] at hpk
      have hpos : (tagV2WitT w i).size = (P.length + ((tagV2WitT w i).size - (2 + P.length))) + 2 := by
        omega
      rw [hpos, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hpk
      exact hpk
  let bottomIdx : ℕ := 33 - afterIdx
  have hbLt : bottomIdx < 34 := by dsimp only [bottomIdx]; omega
  have hbot_eq : bottomIdx = tagV2StLenAtSizePick limits branchIf i - 1 - (tagV2WitT w i).size := by
    rw [hstEq.1]
    dsimp only [bottomIdx, afterIdx, hdrLen] at hgeHdrPool ⊢
    rw [hSlen, hstEq.1] at hTlt
    cases hsf : tagV2GateSigmaFirst limits i <;>
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hTlt hgeHdrPool ⊢ <;> omega
  rw [tagV2WitAfterPick_getElem? w haLt] at hpk_after
  change (tagV2BelowAfterPick[bottomIdx]?).map (tagV2WitOfLab w) = some pk at hpk_after
  have hcls := tagV2BelowAfterPick_classify bottomIdx hbLt
  cases hlab : tagV2BelowAfterPick[bottomIdx]? with
  | none => rw [hlab] at hcls; exact False.elim hcls
  | some lab =>
    rw [hlab] at hpk_after hcls
    dsimp only at hcls
    simp only [Option.map_some, Option.some.injEq] at hpk_after
    -- Non-pubkey labels are ruled out by `TagV2HubChecks`
    cases hispk : lab.isPubkey with
    | false =>
      rw [hispk] at hcls
      simp only [Bool.false_eq_true, ↓reduceIte] at hcls
      obtain ⟨hm12, hdummy, hhubSigs⟩ := hhub
      have hfalse : isValidPubkey pk = false := by
        rw [← hpk_after]
        rcases hcls with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact isValidPubkey_eq_false_of_size_ne (by simp [tagV2WitOfLab]; omega)
            (by simp [tagV2WitOfLab]; omega)
        · have h4 := decodeNum_size_le_four hm12
          exact isValidPubkey_eq_false_of_size_ne (by simp [tagV2WitOfLab]; omega)
            (by simp [tagV2WitOfLab]; omega)
        · exact isValidPubkey_eq_false_of_parseStrictDER
            (checkSig_true_parse (hhubSigs j).2).1.choose_spec
        · exact isValidPubkey_eq_false_of_parseStrictDER
            (checkSig_true_parse (hhubSigs j).1).1.choose_spec
      rw [hfalse] at hvalidPk; cases hvalidPk
    | true =>
      rw [hispk] at hcls
      simp only [↓reduceIte] at hcls
      obtain ⟨slot, hpos, hwit⟩ := hcls
      -- Dead-zone exclusion: `tagV2IsPkDepth ... |T_i| = true`, so `|T_i| ∉ [64..=73]`!
      have hisPkDepth : tagV2IsPkDepth limits branchIf i (tagV2WitT w i).size = true := by
        unfold tagV2IsPkDepth
        have hlt' : (tagV2WitT w i).size < tagV2StLenAtSizePick limits branchIf i := by
          rw [← hSlen]; exact hTlt
        simp only [hlt', ↓reduceIte, ← hbot_eq, hlab, hispk]
      have hle63 : (tagV2WitT w i).size ≤ 63 := by
        by_contra hgt
        have hf := tagV2IsPkDepth_eq_false_in_deadZone hdz (tagV2WitT w i).size (by omega) hle73
        rw [hf] at hisPkDepth; cases hisPkDepth
      have hdepth_eq : (tagV2WitT w i).size = tagV2SlotDepth limits i slot := by
        unfold tagV2SlotDepth
        rw [hpos, hbot_eq, hstEq.2]
        have hlt' : (tagV2WitT w i).size < limits i + tagV2PosB i + 1 := by
          rw [← hstEq.2, ← hSlen]; exact hTlt
        omega
      rw [hwit w] at hpk_after
      subst hpk_after
      exact ⟨slot, hge9, hle63, hdepth_eq, hokT, hokS⟩

/-- **Forward gate execution for completeness (honest matched `slot = .b i`, `|T_i| = limits i`).** -/
theorem tagV2_gates_run {shared : Fin 73 → ByteArray} {bank0 bank1 : Fin 41 → ByteArray}
    {pub : ByteArray} {limits : Fin 8 → ℕ} (hlim : TagV2LimitsValid limits)
    {w : List ByteArray} {P0 : Stack} (hP0len : P0.length = 102) {n : ℕ}
    (hgates : ∀ i : Fin 8,
      TagV2GateChecks ops script shared bank0 bank1 pub limits w i (.b i))
    (hn : n + 115 ≤ MAX_OPS) :
    ∃ pc', Runs ops .witnessV0 script (tagV2GatesFrom limits 0)
      (mkSt (P0 ++ tagV2WitAfterPick w) n
        ((starOwnerPrefix pub).size + (tagV2DualBankPool shared bank0 bank1).size +
          tagV2PickPhase.size) 0)
      (mkSt (tagV2WitAfterPick w) (n + 115) pc'
        (tagV2SepOffset shared bank0 bank1 pub limits (Fin.last 8))) := by
  rw [tagV2GatesFrom_zero_eq]
  have hpar : ∀ s ∈ (List.finRange 8).map (tagV2GateSegment limits), Parses s := by
    intro s hs; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs; exact parses_tagV2GateSegment hlim i
  let pcBase := (starOwnerPrefix pub).size + (tagV2DualBankPool shared bank0 bank1).size +
    tagV2PickPhase.size
  -- Remaining pool at step `k : ℕ` (`k ≤ 8`): `102` at `k = 0`, `tagV2GatePool (k - 1)` for `1 ≤ k ≤ 7`, `0` at `k = 8`.
  let remPool : ℕ → ℕ := fun k =>
    if h0 : k = 0 then 102
    else if h8 : k < 8 then tagV2GatePool limits ⟨k - 1, by omega⟩
    else 0
  have hrem_even : ∀ k ≤ 8, remPool k % 2 = 0 := by
    intro k hk
    dsimp only [remPool]
    split_ifs with h0 h8
    · decide
    · exact (hlim.1 ⟨k - 1, by omega⟩).2.1
    · decide
  have hrem_le : ∀ k ≤ 8, remPool k ≤ 102 := by
    intro k
    induction k with
    | zero => intro _; simp [remPool]
    | succ k ih =>
      intro hk
      by_cases hk7 : k + 1 < 8
      · dsimp only [remPool]
        simp only [show k + 1 ≠ 0 by omega, hk7, ↓reduceDIte, Nat.add_sub_cancel]
        have hle := (hlim.1 ⟨k, by omega⟩).1
        have hprev : tagV2GatePrevPool limits ⟨k, by omega⟩ = remPool k := by
          unfold tagV2GatePrevPool; dsimp only [remPool]
          by_cases hk0 : k = 0
          · simp [hk0]
          · simp [hk0, show k < 8 by omega]
        rw [hprev] at hle
        exact hle.trans (ih (by omega))
      · dsimp only [remPool]
        simp [hk7]
  -- Op count after `k` gates: `8 * k + (102 - remPool k) / 2` (at `k = 8`: `64 + 51 = 115`!).
  let opsAt : ℕ → ℕ := fun k => n + 8 * k + (102 - remPool k) / 2
  let Inv : ℕ → ExecState → Prop := fun k st =>
    ∃ (hk : k ≤ 8) (Pk : Stack),
      Pk.length = remPool k ∧
      st = mkSt (Pk ++ tagV2WitAfterPick w) (opsAt k) (pcBase + (tagV2GatesRange limits 0 k).size)
        (tagV2SepOffset shared bank0 bank1 pub limits ⟨k, by omega⟩)
  have hstep : ∀ k (hk : k < ((List.finRange 8).map (tagV2GateSegment limits)).length) st,
      Inv k st →
      ∃ st', Runs ops .witnessV0 script
        (((List.finRange 8).map (tagV2GateSegment limits))[k]'hk) st st' ∧ Inv (k + 1) st' := by
    intro k hk st ⟨hkh, Pk, hPklen, hst⟩
    subst hst
    have hk8 : k < 8 := by simpa using hk
    let ik : Fin 8 := ⟨k, hk8⟩
    rw [List.getElem_map, getElem_finRange' hk8]
    have hprev_eq : tagV2GatePrevPool limits ik = remPool k := by
      unfold tagV2GatePrevPool; dsimp only [remPool]
      by_cases hk0 : k = 0
      · simp [ik, hk0]
      · simp [ik, hk0, hk8]
    have hli := hlim.1 ik
    have hremk_even := hrem_even k (by omega)
    have hremk_le := hrem_le k (by omega)
    have hdrops2 : 2 * tagV2GateDrops limits ik = remPool k - tagV2GatePool limits ik := by
      unfold tagV2GateDrops; rw [hprev_eq]; have := hli.1; have := hli.2.1; omega
    have hle_rem : tagV2GatePool limits ik ≤ remPool k := by rw [← hprev_eq]; exact hli.1
    set Ppre := Pk.take (2 * tagV2GateDrops limits ik)
    set P' := Pk.drop (2 * tagV2GateDrops limits ik)
    have hPk_split : Pk = Ppre ++ P' := (List.take_append_drop _ _).symm
    have hPpre_len : Ppre.length = 2 * tagV2GateDrops limits ik := by
      simp only [Ppre, List.length_take]; omega
    have hP'_len : P'.length = tagV2GatePool limits ik := by
      simp only [P', List.length_drop]; omega
    obtain ⟨hT9, hT63, hTsz, hokT, hokS⟩ := hgates ik
    rw [tagV2SlotDepth_self] at hTsz
    -- Verify `B_i` sits at depth `(tagV2WitT w ik).size = limits ik` in `T_i :: (if sf then Sigma_i :: S else S)`
    have hpk_lookup :
        (tagV2WitT w ik ::
          (if tagV2GateSigmaFirst limits ik then tagV2WitSigma w ik :: (P' ++ tagV2WitAfterPick w)
           else P' ++ tagV2WitAfterPick w))[(tagV2WitT w ik).size]? = some (tagV2WitPk w (.b ik)) := by
      rw [hTsz]
      have hstEq := tagV2StLenAtSizePick_eq hlim true ik
      have hposB := (tagV2Pos_lt_34 ik).2.2.2
      have hge34 := hli.2.2.1
      cases hsf : tagV2GateSigmaFirst limits ik
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlim_eq : limits ik = (P'.length + 33 - tagV2PosB ik) + 1 := by
          have := hstEq.1.symm.trans hstEq.2
          simp only [hsf, Bool.false_eq_true, ↓reduceIte] at this
          omega
        rw [hlim_eq, List.getElem?_cons_succ, tagV2_stack_lookup_afterPick w hposB,
          (tagV2BelowAfterPick_positions ik).2.2.2]
        rfl
      · simp only [↓reduceIte]
        have hlim_eq : limits ik = (P'.length + 33 - tagV2PosB ik) + 2 := by
          have := hstEq.1.symm.trans hstEq.2
          simp only [hsf, ↓reduceIte] at this
          omega
        rw [hlim_eq, List.getElem?_cons_succ, List.getElem?_cons_succ,
          tagV2_stack_lookup_afterPick w hposB, (tagV2BelowAfterPick_positions ik).2.2.2]
        rfl
    have hpar_drop : Parses (segwitDropPool (2 * tagV2GateDrops limits ik)) :=
      ⟨_, parse_dropPool _⟩
    have hpar_gate : Parses (starGate (tagV2GateSigmaFirst limits ik)
        (tagV2GateDepthSigma limits ik) (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)) :=
      parses_starGate hli.2.2.2.1 hli.2.2.2.2.1 hli.2.2.2.2.2
    have hpar_sep : Parses (ByteArray.mk #[OP_CODESEPARATOR]) :=
      parses_ops [OP_CODESEPARATOR] (by decide)
    have hdrop_run : Runs ops .witnessV0 script (segwitDropPool (2 * tagV2GateDrops limits ik))
        (mkSt (Pk ++ tagV2WitAfterPick w) (opsAt k) (pcBase + (tagV2GatesRange limits 0 k).size)
          (tagV2SepOffset shared bank0 bank1 pub limits ⟨k, by omega⟩))
        (mkSt (P' ++ tagV2WitAfterPick w) (opsAt k + tagV2GateDrops limits ik)
          (pcBase + (tagV2GatesRange limits 0 k).size +
            (segwitDropPool (2 * tagV2GateDrops limits ik)).size)
          (tagV2SepOffset shared bank0 bank1 pub limits ⟨k, by omega⟩)) := by
      rw [hPk_split, List.append_assoc]
      refine dropPool_run_gen (tagV2GateDrops limits ik) hPpre_len ?_ ?_
      · dsimp only [opsAt]; omega
      · simp only [List.length_append, hPpre_len, hP'_len, tagV2WitAfterPick_length, MAX_STACK]
        omega
    have hgate_run : Runs ops .witnessV0 script
        (starGate (tagV2GateSigmaFirst limits ik)
          (tagV2GateDepthSigma limits ik) (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik))
        (mkSt (P' ++ tagV2WitAfterPick w) (opsAt k + tagV2GateDrops limits ik)
          (pcBase + (tagV2GatesRange limits 0 k).size +
            (segwitDropPool (2 * tagV2GateDrops limits ik)).size)
          (tagV2SepOffset shared bank0 bank1 pub limits ⟨k, by omega⟩))
        (mkSt (P' ++ tagV2WitAfterPick w) (opsAt k + tagV2GateDrops limits ik + 7)
          (pcBase + (tagV2GatesRange limits 0 k).size +
            (segwitDropPool (2 * tagV2GateDrops limits ik)).size +
            (starGate (tagV2GateSigmaFirst limits ik) (tagV2GateDepthSigma limits ik)
              (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)).size)
          (tagV2SepOffset shared bank0 bank1 pub limits ⟨k, by omega⟩)) := by
      apply (runs_starGate_iff hli.2.2.2.1 hli.2.2.2.2.1 hli.2.2.2.2.2).mpr
      refine ⟨tagV2WitSigma w ik, tagV2WitT w ik, tagV2WitA w ik, tagV2WitPk w (.b ik),
        tagV2_lookup_sigma hP'_len w, tagV2_lookup_T hP'_len w _, tagV2_lookup_A hP'_len w _,
        hpk_lookup, by omega, hokT, hokS, ?_, ?_, rfl⟩
      · dsimp only [opsAt]; omega
      · simp only [List.length_append, hP'_len, tagV2WitAfterPick_length, MAX_STACK]
        split_ifs <;> omega
    by_cases hk7 : k < 7
    · unfold tagV2GateSegment
      simp only [hk7, ↓reduceIte]
      have hrem_next : remPool (k + 1) = tagV2GatePool limits ik := by
        dsimp only [remPool]
        simp [show k + 1 < 8 by omega, ik]
      have hops_next : opsAt k + tagV2GateDrops limits ik + 7 + 1 = opsAt (k + 1) := by
        dsimp only [opsAt]
        rw [hrem_next]
        have := hli.2.1; omega
      have hpc_next : pcBase + (tagV2GatesRange limits 0 k).size +
          (segwitDropPool (2 * tagV2GateDrops limits ik)).size +
          (starGate (tagV2GateSigmaFirst limits ik) (tagV2GateDepthSigma limits ik)
            (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)).size + 1 =
          pcBase + (tagV2GatesRange limits 0 (k + 1)).size := by
        rw [tagV2GatesRange_succ_size limits hk8]
        have hseg_sz : (tagV2GateSegment limits ⟨k, hk8⟩).size =
            (segwitDropPool (2 * tagV2GateDrops limits ik)).size +
            (starGate (tagV2GateSigmaFirst limits ik) (tagV2GateDepthSigma limits ik)
              (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)).size + 1 := by
          change (tagV2GateSegment limits ik).size = _
          unfold tagV2GateSegment
          simp only [ik, hk7, ↓reduceIte, ByteArray.size_append]
          rfl
        omega
      have hsep_run : Runs ops .witnessV0 script (ByteArray.mk #[OP_CODESEPARATOR])
          (mkSt (P' ++ tagV2WitAfterPick w) (opsAt k + tagV2GateDrops limits ik + 7)
            (pcBase + (tagV2GatesRange limits 0 k).size +
              (segwitDropPool (2 * tagV2GateDrops limits ik)).size +
              (starGate (tagV2GateSigmaFirst limits ik) (tagV2GateDepthSigma limits ik)
                (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)).size)
            (tagV2SepOffset shared bank0 bank1 pub limits ⟨k, by omega⟩))
          (mkSt (P' ++ tagV2WitAfterPick w) (opsAt (k + 1))
            (pcBase + (tagV2GatesRange limits 0 (k + 1)).size)
            (tagV2SepOffset shared bank0 bank1 pub limits ⟨k + 1, by omega⟩)) := by
        rw [runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))]
        simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
          Option.some.injEq, exists_eq_right, step_codesep_iff]
        refine ⟨by dsimp only [opsAt] at hops_next ⊢; omega,
          by simp only [List.length_append, hP'_len, tagV2WitAfterPick_length, MAX_STACK]; omega, ?_⟩
        refine mkSt_eq rfl hops_next.symm hpc_next.symm ?_
        rw [hpc_next, tagV2SepOffset_succ shared bank0 bank1 pub limits hk8,
          tagV2GatesRange_succ_size limits hk8]
        omega
      refine ⟨_, (Runs.append_iff (hpar_drop.append hpar_gate) hpar_sep).mpr
        ⟨_, (Runs.append_iff hpar_drop hpar_gate).mpr ⟨_, hdrop_run, hgate_run⟩, hsep_run⟩,
        hk8, P', by rw [hrem_next, hP'_len], rfl⟩
    · have hk_eq7 : k = 7 := by omega
      subst hk_eq7
      unfold tagV2GateSegment
      simp only [show ¬ (7 < 7) by omega, ↓reduceIte]
      have h2half : 2 * (tagV2GatePool limits ik / 2) = tagV2GatePool limits ik := by
        have := hli.2.1; omega
      have hrem8 : remPool 8 = 0 := by simp [remPool]
      have hpar_tail : Parses (segwitDropPool (tagV2GatePool limits ik)) := ⟨_, parse_dropPool _⟩
      have htail_run : Runs ops .witnessV0 script (segwitDropPool (tagV2GatePool limits ik))
          (mkSt (P' ++ tagV2WitAfterPick w) (opsAt 7 + tagV2GateDrops limits ik + 7)
            (pcBase + (tagV2GatesRange limits 0 7).size +
              (segwitDropPool (2 * tagV2GateDrops limits ik)).size +
              (starGate (tagV2GateSigmaFirst limits ik) (tagV2GateDepthSigma limits ik)
                (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)).size)
            (tagV2SepOffset shared bank0 bank1 pub limits ⟨7, by omega⟩))
          (mkSt (tagV2WitAfterPick w) (opsAt 7 + tagV2GateDrops limits ik + 7 + tagV2GatePool limits ik / 2)
            (pcBase + (tagV2GatesRange limits 0 7).size +
              (segwitDropPool (2 * tagV2GateDrops limits ik)).size +
              (starGate (tagV2GateSigmaFirst limits ik) (tagV2GateDepthSigma limits ik)
                (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)).size +
              (segwitDropPool (tagV2GatePool limits ik)).size)
            (tagV2SepOffset shared bank0 bank1 pub limits ⟨7, by omega⟩)) := by
        rw [← h2half, Nat.mul_div_cancel_left _ (by decide)]
        refine dropPool_run_gen (tagV2GatePool limits ik / 2) (P := P') (by omega) ?_ ?_
        · dsimp only [opsAt]; have := hli.2.1; omega
        · simp only [List.length_append, hP'_len, tagV2WitAfterPick_length, MAX_STACK]; omega
      have hops_next : opsAt 7 + tagV2GateDrops limits ik + 7 + tagV2GatePool limits ik / 2 + 1 =
          opsAt 8 := by
        dsimp only [opsAt]
        rw [hrem8]
        have := hli.2.1; omega
      have hpc_next : pcBase + (tagV2GatesRange limits 0 7).size +
          (segwitDropPool (2 * tagV2GateDrops limits ik)).size +
          (starGate (tagV2GateSigmaFirst limits ik) (tagV2GateDepthSigma limits ik)
            (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)).size +
          (segwitDropPool (tagV2GatePool limits ik)).size + 1 =
          pcBase + (tagV2GatesRange limits 0 8).size := by
        rw [tagV2GatesRange_succ_size limits hk8]
        have hseg_sz : (tagV2GateSegment limits ⟨7, hk8⟩).size =
            (segwitDropPool (2 * tagV2GateDrops limits ik)).size +
            (starGate (tagV2GateSigmaFirst limits ik) (tagV2GateDepthSigma limits ik)
              (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)).size +
            (segwitDropPool (tagV2GatePool limits ik)).size + 1 := by
          change (tagV2GateSegment limits ik).size = _
          unfold tagV2GateSegment
          simp only [ik, show ¬ (7 < 7) by omega, ↓reduceIte, ByteArray.size_append]
          rfl
        omega
      have hsep_run : Runs ops .witnessV0 script (ByteArray.mk #[OP_CODESEPARATOR])
          (mkSt (tagV2WitAfterPick w)
            (opsAt 7 + tagV2GateDrops limits ik + 7 + tagV2GatePool limits ik / 2)
            (pcBase + (tagV2GatesRange limits 0 7).size +
              (segwitDropPool (2 * tagV2GateDrops limits ik)).size +
              (starGate (tagV2GateSigmaFirst limits ik) (tagV2GateDepthSigma limits ik)
                (tagV2GateDepthT limits ik) (tagV2GateDepthA limits ik)).size +
              (segwitDropPool (tagV2GatePool limits ik)).size)
            (tagV2SepOffset shared bank0 bank1 pub limits ⟨7, by omega⟩))
          (mkSt (tagV2WitAfterPick w) (opsAt 8)
            (pcBase + (tagV2GatesRange limits 0 8).size)
            (tagV2SepOffset shared bank0 bank1 pub limits ⟨8, by omega⟩)) := by
        rw [runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))]
        simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
          Option.some.injEq, exists_eq_right, step_codesep_iff]
        refine ⟨by dsimp only [opsAt] at hops_next ⊢; rw [hrem8] at hops_next; omega,
          by simp only [tagV2WitAfterPick_length, MAX_STACK]; decide, ?_⟩
        refine mkSt_eq rfl hops_next.symm hpc_next.symm ?_
        rw [hpc_next, tagV2SepOffset_succ shared bank0 bank1 pub limits hk8,
          tagV2GatesRange_succ_size limits hk8]
        omega
      refine ⟨_, (Runs.append_iff ((hpar_drop.append hpar_gate).append hpar_tail) hpar_sep).mpr
        ⟨_, (Runs.append_iff (hpar_drop.append hpar_gate) hpar_tail).mpr
          ⟨_, (Runs.append_iff hpar_drop hpar_gate).mpr ⟨_, hdrop_run, hgate_run⟩, htail_run⟩,
          hsep_run⟩,
        hk8, [], by simp [hrem8], rfl⟩
  have hinit : Inv 0 (mkSt (P0 ++ tagV2WitAfterPick w) n pcBase 0) :=
    ⟨Nat.zero_le _, P0, by simp [remPool, hP0len],
      mkSt_eq rfl (by simp [opsAt, remPool]) (by rw [tagV2GatesRange_zero_size]; omega)
        (by simp [tagV2SepOffset])⟩
  obtain ⟨st', hrun, hI⟩ := runs_concat_run (ops := ops) (ver := .witnessV0) (script := script)
    hpar Inv hstep _ hinit
  simp only [List.length_map, List.length_finRange] at hI
  obtain ⟨_, P8, hP8len, hst⟩ := hI
  have hP8nil : P8 = [] := List.eq_nil_of_length_eq_zero (by simpa [remPool] using hP8len)
  subst hP8nil
  have hops8 : opsAt 8 = n + 115 := by
    simp only [opsAt, remPool, show (8 : ℕ) ≠ 0 by decide, show ¬ (8 < 8) by decide, ↓reduceDIte]
  rw [hops8, List.nil_append] at hst
  exact ⟨_, hst ▸ hrun⟩

end GateChecks

/-! ## Section 2: Layer 1 — Arbitrary Witness Extraction (No Hash Assumptions) -/

/-- The selection certificate of an accepted `tags-80-v2` spend: selected dual-bank branch
`branchIf` (`true` = `OP_IF`/Bank 0, `false` = `OP_ELSE`/Bank 1), 8 opened commitment indices
`es`, 4 tag commitment indices `tags`, and the exact pubkey slot `pkSlot i : TagV2PkSlot` hit
by `OP_SIZE OP_PICK` at each gate `i : Fin 8`. -/
structure TagV2Cert where
  branchIf : Bool
  es       : Fin 8 → Fin 114
  tags     : Fin 4 → Fin 114
  pkSlot   : Fin 8 → TagV2PkSlot

/-- **What an accepted spend of `tagV2Script` proves about its witness `w`** without any hash
collision or preimage assumption.

All 8 star-topology gates (`D_0..D_7`) and Hub `D_8` share the exact same decoded public key
points `A : Fin 8 → E`, `B : Fin 8 → E` and parsed strict-DER signatures `(rS, sS, vS)` and
`(xT, tT, vT)`, with DER dead-zone `[64..=73]` excluded (`9 ≤ |T_i| ≤ 63`). -/
structure TagV2Extracted {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ) (w : List ByteArray) (c : TagV2Cert) : Prop where
  w_len              : w.length = 48
  branch_eq          : c.branchIf = castToBool (tagV2WitBranch w)
  accepts            : PQSB.TagV2Accepts 114 c.es c.tags
  picks_from_witness : ∃ nums rest,
    PQSB.tagV2PoolRun (List.finRange 114) c.es c.tags = some (nums, rest) ∧
    ∀ i : Fin 8, decodeNum (tagV2WitIdx w i) = some (Int.ofNat (nums i))
  sigma_commit       : ∀ i : Fin 8,
    ops.hash160 (tagV2WitSigma w i) = tagV2BankComs shared bank0 bank1 c.branchIf (c.es i)
  tag_commit         : ∀ k : Fin 4,
    ops.ripemd160 (tagV2WitTag w k) = tagV2BankComs shared bank0 bank1 c.branchIf (c.tags k)
  m12_ok             : decodeNum (tagV2WitM12 w) = some 12
  dummy_empty        : (tagV2WitDummy w).size = 0
  pad_true           : castToBool pad = true
  owner_ecv          : ∃ (P : E) (rO sO : ℕ) (vO : Fin 256),
    decodePt pub = some P ∧
    parseStrictDER (tagV2WitOwnerSig w) = some (rO, sO, vO) ∧
    0 < rO ∧ rO < q ∧ 0 < sO ∧ sO < q ∧
    ECV C.G C.xc P
      (dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits 0) vO)
      (rO : ZMod q) (sO : ZMod q)
  Sigma_sig          : ∀ i : Fin 8, ∃ r s v,
    parseStrictDER (tagV2WitSigma w i) = some (r, s, v) ∧ 0 < r ∧ r < q ∧ 0 < s ∧ s < q
  T_sig              : ∀ i : Fin 8, ∃ x t v,
    parseStrictDER (tagV2WitT w i) = some (x, t, v) ∧
    0 < x ∧ x < q ∧ 0 < t ∧ t < q ∧
    9 ≤ (tagV2WitT w i).size ∧ (tagV2WitT w i).size ≤ 63 ∧
    ¬ (64 ≤ (tagV2WitT w i).size ∧ (tagV2WitT w i).size ≤ 73) ∧
    (tagV2WitT w i).size = tagV2SlotDepth limits i (c.pkSlot i) ∧
    derLen x + derLen t + 7 ≤ tagV2SlotDepth limits i (c.pkSlot i)
  star_ecv           :
    ∃ (A B : Fin 8 → E) (rS sS : Fin 8 → ℕ) (vS : Fin 8 → Fin 256)
      (xT tT : Fin 8 → ℕ) (vT : Fin 8 → Fin 256),
      ∀ i : Fin 8,
        decodePt (tagV2WitA w i) = some (A i) ∧ decodePt (tagV2WitB w i) = some (B i) ∧
        parseStrictDER (tagV2WitSigma w i) = some (rS i, sS i, vS i) ∧
        parseStrictDER (tagV2WitT w i) = some (xT i, tT i, vT i) ∧
        0 < rS i ∧ rS i < q ∧ 0 < sS i ∧ sS i < q ∧
        0 < xT i ∧ xT i < q ∧ 0 < tT i ∧ tT i < q ∧
        derLen (xT i) + derLen (tT i) + 7 ≤ tagV2SlotDepth limits i (c.pkSlot i) ∧
        ECV C.G C.xc (A i)
          (dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits i.castSucc) (vS i))
          (rS i : ZMod q) (sS i : ZMod q) ∧
        ECV C.G C.xc (B i)
          (dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits (Fin.last 8)) (vS i))
          (rS i : ZMod q) (sS i : ZMod q) ∧
        ECV C.G C.xc (A i)
          (dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits (Fin.last 8)) (vT i))
          (xT i : ZMod q) (tT i : ZMod q) ∧
        ECV C.G C.xc (match c.pkSlot i with | .a j => A j | .b j => B j)
          (dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits i.castSucc) (vT i))
          (xT i : ZMod q) (tT i : ZMod q)

section Layer1

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- **Layer 1 extraction for `tags-80-v2`.** Given `TagV2PickSound`, `CryptoSpec` (hash sizes
and ECDSA verification soundness only; no collision or preimage assumptions), valid window
profile `limits`, and zero dead-zone hits, any witness accepted by `evalSegwitV0` on
`tagV2Script shared bank0 bank1 pub pad limits` yields a certificate `c : TagV2Cert` satisfying
`TagV2Extracted`. -/
theorem tagV2_accept_extract
    (hpick : TagV2PickSound)
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (hspec : CryptoSpec ops C dig decodePt)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagV2LimitsValid limits)
    (hdz : ∀ (b : Bool) (i : Fin 8), tagV2GateDeadZoneHits limits b i = 0)
    (w : List ByteArray)
    (hacc : evalSegwitV0 ops (tagV2Script shared bank0 bank1 pub pad limits) w = true) :
    ∃ c : TagV2Cert, TagV2Extracted ops C dig decodePt shared bank0 bank1 pub pad limits w c := by
  set sc := tagV2Script shared bank0 bank1 pub pad limits
  set b := castToBool (tagV2WitBranch w)
  set coms := tagV2BankComs shared bank0 bank1 b
  obtain ⟨hwlen, hown, es, tags, nums, rest, st4, st5, top, hpool, hrestLen, hnums, hSigCom,
    hTagCom, hgates, hhubRun, hstk5, htop5⟩ :=
    hpick ops shared bank0 bank1 pub pad limits w hspec.ripemd160_size hs hb0 hb1 hpub hpad hlim hacc
  have hP0sz : ∀ x ∈ rest.map coms, x.size = 20 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact tagV2BankComs_size hs hb0 hb1 b j
  obtain ⟨⟨n4, pc4, rfl⟩, hrawGates⟩ :=
    tagV2_gates_inv_raw hlim (by rw [List.length_map, hrestLen]) hP0sz hgates
  obtain ⟨hhub, -, hpadTrue, -⟩ := tagV2_hub_inv hpad hhubRun hstk5 htop5
  -- Classify every gate's `OP_SIZE OP_PICK` slot with dead-zone exclusion
  have hslot_ex : ∀ i : Fin 8,
      ∃ slot : TagV2PkSlot, TagV2GateChecks ops sc shared bank0 bank1 pub limits w i slot :=
    fun i => tagV2_gate_classify hlim (hdz b i) (hrawGates i) hhub
  choose pkSlot hgateChecks using hslot_ex
  -- Decode hub checks into uniform `A, B, (rS, sS, vS), (xT, tT, vT)` arrays
  have hcode : ∀ (k : Fin 9) (sig : ByteArray),
      singleSigScriptCode .witnessV0 sc (tagV2SepOffset shared bank0 bank1 pub limits k) sig =
        tagV2CodeAfterSep shared bank0 bank1 pub pad limits k :=
    fun k _ => tagV2Script_extract_sep shared bank0 bank1 pub pad limits k
  have hcode' : ∀ (k : Fin 9),
      sc.extract (tagV2SepOffset shared bank0 bank1 pub limits k) sc.size =
        tagV2CodeAfterSep shared bank0 bank1 pub pad limits k :=
    fun k => tagV2Script_extract_sep shared bank0 bank1 pub pad limits k
  -- Owner check
  rw [show (0 : ℕ) = tagV2SepOffset shared bank0 bank1 pub limits 0 from rfl, hcode 0] at hown
  obtain ⟨rO, sO, vO, hpO, -, hrO0, hrOq, hsO0, hsOq, PO, hPO, eOwn⟩ :=
    checkSig_eq_some_true hspec hown
  -- Per-position Hub checks (gives `A i, B i, rS i, sS i, vS i, xT i, tT i, vT i`)
  have hhubDec : ∀ i : Fin 8,
      ∃ (Ai Bi : E) (rSi sSi : ℕ) (vSi : Fin 256) (xTi tTi : ℕ) (vTi : Fin 256),
        decodePt (tagV2WitA w i) = some Ai ∧ decodePt (tagV2WitB w i) = some Bi ∧
        parseStrictDER (tagV2WitSigma w i) = some (rSi, sSi, vSi) ∧
        parseStrictDER (tagV2WitT w i) = some (xTi, tTi, vTi) ∧
        0 < rSi ∧ rSi < q ∧ 0 < sSi ∧ sSi < q ∧
        0 < xTi ∧ xTi < q ∧ 0 < tTi ∧ tTi < q ∧
        ECV C.G C.xc Ai (dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits (Fin.last 8)) vTi)
          (xTi : ZMod q) (tTi : ZMod q) ∧
        ECV C.G C.xc Bi (dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits (Fin.last 8)) vSi)
          (rSi : ZMod q) (sSi : ZMod q) := by
    intro i
    obtain ⟨hTA, hSB⟩ := hhub.2.2 i
    rw [hcode' (Fin.last 8)] at hTA hSB
    obtain ⟨xTi, tTi, vTi, hpT, -, hx0, hxq, ht0, htq, Ai, hAi, eTA⟩ :=
      checkSig_eq_some_true hspec hTA
    obtain ⟨rSi, sSi, vSi, hpS, -, hr0, hrq, hs0, hsq, Bi, hBi, eSB⟩ :=
      checkSig_eq_some_true hspec hSB
    exact ⟨Ai, Bi, rSi, sSi, vSi, xTi, tTi, vTi, hAi, hBi, hpS, hpT,
      hr0, hrq, hs0, hsq, hx0, hxq, ht0, htq, eTA, eSB⟩
  choose A B rS sS vS xT tT vT hHubAll using hhubDec
  refine ⟨⟨b, es, tags, pkSlot⟩, hwlen, rfl, PQSB.tagV2Accepts_iff.mpr ⟨nums, rest, hpool⟩,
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
        rw [hsp] at hPk'; simp only [tagV2WitPk] at hPk'
        rw [(hHubAll j).1] at hPk'; exact (Option.some.inj hPk').symm
      | b j =>
        rw [hsp] at hPk'; simp only [tagV2WitPk] at hPk'
        rw [(hHubAll j).2.1] at hPk'; exact (Option.some.inj hPk').symm
    rw [hPk_eq] at eTPk
    have hsz := parseStrictDER_size hpT hx0 ht0
    exact ⟨hAi, hBi, hpS, hpT, hr0, hrq, hs0, hsq, hx0, hxq, ht0, htq, by dsimp only; omega,
      eSA, eSB, eTA, eTPk⟩

end Layer1

/-! ## Section 3: Layer 2 — Dual-Bank Non-Replay + Star & All-16-Key Density Bounds -/

section Layer2

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- **Opening-binding hypothesis for one `tags-80-v2` execution** relative to an honest
single-disclosure bank `bHonest`, disclosed bank-local sets `(G, Tg)`, and global 155-entry
scalar table `sGlobal : PQSB.BankEntry 73 41 → ZMod q`.

Every opened commitment on the witness's chosen bank `c.branchIf` maps into `G` on `bHonest`;
every tag commitment maps into `G ∪ Tg` on `bHonest` (explicitly permitting forward-hashing
disclosed openings into tags); and each `Sigma_i` parses as `(C.r, sGlobal (bankEmbed ...), 1)`. -/
def TagV2OpeningBound (C : CurveData q E) (bHonest : Bool) (G Tg : Finset (Fin 114))
    (sGlobal : PQSB.BankEntry 73 41 → ZMod q) (w : List ByteArray) (c : TagV2Cert) : Prop :=
  (∀ i : Fin 8,
    PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.es i) ∈
      G.image (PQSB.bankEmbed (nShared := 73) (kPriv := 41) bHonest)) ∧
  (∀ k : Fin 4,
    PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.tags k) ∈
      (G ∪ Tg).image (PQSB.bankEmbed (nShared := 73) (kPriv := 41) bHonest)) ∧
  (∀ i : Fin 8, ∃ r s, parseStrictDER (tagV2WitSigma w i) = some (r, s, 1) ∧
    (r : ZMod q) = C.r ∧
    (s : ZMod q) = sGlobal (PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.es i)))

/-- **Dual-bank cross-replay impossibility at script level:**
if `(G, Tg)` is an honest Bank `bHonest` disclosure (`G = image esH`, `Tg = image tsH` with
`TagV2Accepts 114 esH tsH` and `hasPrivate 73 G Tg`), then ANY extracted bound witness `(w, c)`
is **forced** onto `c.branchIf = bHonest`, with `c.es i ∈ G` and `c.tags k ∈ G ∪ Tg`. -/
theorem tagV2_branch_eq_honest
    {ops : CryptoOps} {C : CurveData q E}
    {dig : SigVersion → ByteArray → Fin 256 → ZMod q} {decodePt : ByteArray → Option E}
    {shared : Fin 73 → ByteArray} {bank0 bank1 : Fin 41 → ByteArray}
    {pub pad : ByteArray} {limits : Fin 8 → ℕ}
    {bHonest : Bool} {esH : Fin 8 → Fin 114} {tsH : Fin 4 → Fin 114}
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    {sGlobal : PQSB.BankEntry 73 41 → ZMod q} {w : List ByteArray} {c : TagV2Cert}
    (he : TagV2Extracted ops C dig decodePt shared bank0 bank1 pub pad limits w c)
    (hb : TagV2OpeningBound C bHonest (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal w c) :
    c.branchIf = bHonest ∧
    (∀ i : Fin 8, c.es i ∈ Finset.univ.image esH) ∧
    (∀ k : Fin 4, c.tags k ∈ Finset.univ.image esH ∪ Finset.univ.image tsH) := by
  have hbEq : c.branchIf = bHonest := by
    by_contra hne
    have hnot : c.branchIf = !bHonest := by
      cases hcb : c.branchIf <;> cases hbh : bHonest <;> simp_all
    have hno := (PQSB.dualBank_no_cross_replay_hasPrivate (nShared := 73) (kPriv := 41)
      bHonest haccH hpriv).2 c.es c.tags he.accepts
    rcases hno with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact hi (hnot ▸ hb.1 i)
    · exact hk (hnot ▸ hb.2.1 k)
  refine ⟨hbEq, fun i => ?_, fun k => ?_⟩
  · have hmem := hb.1 i
    rw [hbEq] at hmem
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hmem
    exact (PQSB.bankEmbed_injective bHonest heq) ▸ hx
  · have hmem := hb.2.1 k
    rw [hbEq] at hmem
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hmem
    exact (PQSB.bankEmbed_injective bHonest heq) ▸ hx

/-- **Deterministic all-16-key bridge theorem:** from an extracted certificate `he`, opening
binding `hb`, `hasPrivate 73` honest disclosure `(G, Tg)` on Bank `bHonest`, and digest-table
equalities for Hub `D_8` and Gates `D_0..D_7`, the canonical `SIGHASH_ALL` digest vector
`z : Fin 9 → ZMod q` lands in `StarAllKeysEvent` (with forward-hashed openings eliminated by
`PQSB.isTagV2Arrangement_iff_union` and cross-bank replay eliminated by `tagV2_branch_eq_honest`). -/
theorem tagV2_extracted_counted_allkeys
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (sGlobal : PQSB.BankEntry 73 41 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q)
    (z : Fin 9 → ZMod q)
    (hz : ∀ k : Fin 9, dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits k) 1 = z k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits (Fin.last 8)) v = yHub v)
    (hyGate : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits i.castSucc) v = yGate i v)
    (w : List ByteArray) (c : TagV2Cert)
    (he : TagV2Extracted ops C dig decodePt shared bank0 bank1 pub pad limits w c)
    (hb : TagV2OpeningBound C bHonest (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal w c) :
    StarAllKeysEvent C limits (fun j => sGlobal (PQSB.bankEmbed bHonest j)) yHub yGate
      (Finset.univ.image esH) (Finset.univ.image tsH) z := by
  set G := Finset.univ.image esH
  set Tg := Finset.univ.image tsH
  set sBank : Fin 114 → ZMod q := fun j => sGlobal (PQSB.bankEmbed bHonest j)
  obtain ⟨hbEq, hmemG, hmemU⟩ := tagV2_branch_eq_honest haccH hpriv he hb
  have hinj : Function.Injective c.es := PQSB.injective_of_tagV2Accepts he.accepts
  have htinj : Function.Injective c.tags := PQSB.injective_tags_of_tagV2Accepts he.accepts
  have hGcard : G.card = 8 := PQSB.card_gates_of_tagV2Accepts haccH
  have himg : Finset.univ.image c.es = G := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e hme; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hme; exact hmemG i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hGcard]
  have harr : PQSB.IsTagV2Arrangement 114 G Tg c.es c.tags :=
    (PQSB.isTagV2Arrangement_iff_union c.es c.tags).mpr ⟨hinj, himg, htinj, hmemU, he.accepts⟩
  refine ⟨c.es, c.tags, harr, c.pkSlot, ?_⟩
  obtain ⟨A, B, rS, sS, vS, xT, tT, vT, hAll⟩ := he.star_ecv
  -- Extract canonical opening equations for every `j : Fin 8`
  have hOpen : ∀ j : Fin 8,
      ECV C.G C.xc (A j) (z j.castSucc) C.r (sBank (c.es j)) ∧
      ECV C.G C.xc (B j) (z (Fin.last 8)) C.r (sBank (c.es j)) := by
    intro j
    obtain ⟨-, -, hpS, -, -, -, -, -, -, -, -, -, -, eSA, eSB, -, -⟩ := hAll j
    obtain ⟨r, s, hp', hr, hs⟩ := hb.2.2 j
    rw [hpS] at hp'
    obtain ⟨hrEq, hsEq, hvEq⟩ : rS j = r ∧ sS j = s ∧ vS j = 1 := by simpa using hp'
    rw [hvEq, hrEq, hsEq, hz, hr, hs, hbEq] at eSA eSB
    exact ⟨eSA, eSB⟩
  have hdigHub : ∀ (v : Fin 256),
      dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits (Fin.last 8)) v =
        PQSB.dig yHub v (z (Fin.last 8)) := by
    intro v
    by_cases hv : v = 1
    · subst hv; rw [hz, PQSB.dig, ite_eq_left rfl]
    · rw [hyHub v hv, PQSB.dig, ite_eq_right hv]
  have hdigGate : ∀ (i : Fin 8) (v : Fin 256),
      dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits i.castSucc) v =
        PQSB.dig (yGate i) v (z i.castSucc) := by
    intro i v
    by_cases hv : v = 1
    · subst hv; rw [hz, PQSB.dig, ite_eq_left rfl]
    · rw [hyGate i v hv, PQSB.dig, ite_eq_right hv]
  intro i
  obtain ⟨-, -, -, -, -, -, -, -, hx0, hxq, ht0, htq, hlen, -, -, eTA, eTPk⟩ := hAll i
  obtain ⟨_, _, _, -, -, -, -, -, -, h63, -, hdep, -⟩ := he.T_sig i
  have hdep63 : tagV2SlotDepth limits i (c.pkSlot i) ≤ 63 := by omega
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
      rw [tagV2SlotDepth_self] at hlen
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

/-- **Deterministic matched-key bridge theorem:** when every gate hits its matched key
`c.pkSlot i = .b i`, `z` lands in the matched-key star event `IsTagV2Arrangement ∧ ∀ i, RelaxedAccepts`. -/
theorem tagV2_extracted_counted_matched
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (sGlobal : PQSB.BankEntry 73 41 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q)
    (z : Fin 9 → ZMod q)
    (hz : ∀ k : Fin 9, dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits k) 1 = z k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits (Fin.last 8)) v = yHub v)
    (hyGate : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits i.castSucc) v = yGate i v)
    (w : List ByteArray) (c : TagV2Cert)
    (he : TagV2Extracted ops C dig decodePt shared bank0 bank1 pub pad limits w c)
    (hb : TagV2OpeningBound C bHonest (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal w c)
    (hmatch : ∀ i : Fin 8, c.pkSlot i = .b i) :
    PQSB.IsTagV2Arrangement 114 (Finset.univ.image esH) (Finset.univ.image tsH) c.es c.tags ∧
    ∀ i : Fin 8,
      PQSB.RelaxedAccepts C (limits i) (sGlobal (PQSB.bankEmbed bHonest (c.es i))) yHub (yGate i)
        (z (Fin.last 8)) (z i.castSucc) := by
  have hall := tagV2_extracted_counted_allkeys ops C dig decodePt shared bank0 bank1 pub pad limits
    bHonest esH tsH haccH hpriv sGlobal yHub yGate z hz hyHub hyGate w c he hb
  obtain ⟨hbEq, hmemG, hmemU⟩ := tagV2_branch_eq_honest haccH hpriv he hb
  have hinj : Function.Injective c.es := PQSB.injective_of_tagV2Accepts he.accepts
  have htinj : Function.Injective c.tags := PQSB.injective_tags_of_tagV2Accepts he.accepts
  have hGcard : (Finset.univ.image esH).card = 8 := PQSB.card_gates_of_tagV2Accepts haccH
  have himg : Finset.univ.image c.es = Finset.univ.image esH := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e hme; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hme; exact hmemG i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hGcard]
  have harr : PQSB.IsTagV2Arrangement 114 (Finset.univ.image esH) (Finset.univ.image tsH)
      c.es c.tags :=
    (PQSB.isTagV2Arrangement_iff_union c.es c.tags).mpr ⟨hinj, himg, htinj, hmemU, he.accepts⟩
  refine ⟨harr, fun i => ?_⟩
  obtain ⟨A, B, rS, sS, vS, xT, tT, vT, hAll⟩ := he.star_ecv
  obtain ⟨-, -, hpS, -, -, -, -, -, hx0, hxq, ht0, htq, hlen, eSA, eSB, eTA, eTPk⟩ := hAll i
  obtain ⟨r, s, hp', hr, hs⟩ := hb.2.2 i
  rw [hpS] at hp'
  obtain ⟨hrEq, hsEq, hvEq⟩ : rS i = r ∧ sS i = s ∧ vS i = 1 := by simpa using hp'
  rw [hvEq, hrEq, hsEq, hz, hr, hs, hbEq] at eSA eSB
  rw [hmatch i, tagV2SlotDepth_self] at hlen
  rw [hmatch i] at eTPk
  refine ⟨A i, B i, xT i, tT i, vT i, hx0, hxq, ht0, htq, hlen, eSA, eSB, ?_, ?_⟩
  · by_cases hv : vT i = 1
    · rw [PQSB.dig, ite_eq_left hv, ← hz, ← hv]; exact eTPk
    · rw [PQSB.dig, ite_eq_right hv, ← hyGate i (vT i) hv]; exact eTPk
  · by_cases hv : vT i = 1
    · rw [PQSB.dig, ite_eq_left hv, ← hz, ← hv]; exact eTA
    · rw [PQSB.dig, ite_eq_right hv, ← hyHub (vT i) hv]; exact eTA

/-- **Universal binding-run event (`TagV2BindingRun`):**
the canonical `SIGHASH_ALL` digest vector `z : Fin 9 → ZMod q` is accepted by `tagV2Script` under
some `CryptoSpec` context agreeing with `(z, yHub, yGate)`, and every extracted certificate
satisfies `TagV2OpeningBound`. -/
def TagV2BindingRun (C : CurveData q E)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (bHonest : Bool) (G Tg : Finset (Fin 114))
    (sGlobal : PQSB.BankEntry 73 41 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q)
    (z : Fin 9 → ZMod q) : Prop :=
  ∃ (ops : CryptoOps) (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E) (w : List ByteArray),
    CryptoSpec ops C dig decodePt ∧
    (∀ k : Fin 9, dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits k) 1 = z k) ∧
    (∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits (Fin.last 8)) v = yHub v) ∧
    (∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits i.castSucc) v = yGate i v) ∧
    evalSegwitV0 ops (tagV2Script shared bank0 bank1 pub pad limits) w = true ∧
    ∀ c : TagV2Cert, TagV2Extracted ops C dig decodePt shared bank0 bank1 pub pad limits w c →
      TagV2OpeningBound C bHonest G Tg sGlobal w c

/-- **Matched-key binding-run event (`TagV2MatchedBindingRun`):**
same as `TagV2BindingRun` restricted to witnesses hitting matched keys `c.pkSlot i = .b i`. -/
def TagV2MatchedBindingRun (C : CurveData q E)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (bHonest : Bool) (G Tg : Finset (Fin 114))
    (sGlobal : PQSB.BankEntry 73 41 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q)
    (z : Fin 9 → ZMod q) : Prop :=
  ∃ (ops : CryptoOps) (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E) (w : List ByteArray),
    CryptoSpec ops C dig decodePt ∧
    (∀ k : Fin 9, dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits k) 1 = z k) ∧
    (∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits (Fin.last 8)) v = yHub v) ∧
    (∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits i.castSucc) v = yGate i v) ∧
    evalSegwitV0 ops (tagV2Script shared bank0 bank1 pub pad limits) w = true ∧
    ∀ c : TagV2Cert, TagV2Extracted ops C dig decodePt shared bank0 bank1 pub pad limits w c →
      TagV2OpeningBound C bHonest G Tg sGlobal w c ∧ (∀ i : Fin 8, c.pkSlot i = .b i)

open scoped Classical in
/-- Event inclusion for `TagV2BindingRun` into `StarAllKeysEvent`. -/
theorem tagV2_accept_event_subset_of_binding (hpick : TagV2PickSound)
    (C : CurveData q E)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagV2LimitsValid limits)
    (hdz : ∀ (b : Bool) (i : Fin 8), tagV2GateDeadZoneHits limits b i = 0)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (sGlobal : PQSB.BankEntry 73 41 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 9 → ZMod q =>
        TagV2BindingRun C shared bank0 bank1 pub pad limits bHonest
          (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal yHub yGate z) ⊆
      Finset.univ.filter
        (StarAllKeysEvent C limits (fun j => sGlobal (PQSB.bankEmbed bHonest j)) yHub yGate
          (Finset.univ.image esH) (Finset.univ.image tsH)) := by
  intro z hz
  rw [Finset.mem_filter] at hz ⊢
  obtain ⟨-, ops, dig, decodePt, w, hspec, hzd, hyH, hyG, hacc, hall⟩ := hz
  obtain ⟨c, hext⟩ := tagV2_accept_extract hpick ops C dig decodePt hspec shared bank0 bank1
    pub pad limits hs hb0 hb1 hpub hpad hlim hdz w hacc
  exact ⟨Finset.mem_univ _,
    tagV2_extracted_counted_allkeys ops C dig decodePt shared bank0 bank1 pub pad limits
      bHonest esH tsH haccH hpriv sGlobal yHub yGate z hzd hyH hyG w c hext (hall c hext)⟩

open scoped Classical in
/-- Event inclusion for `TagV2MatchedBindingRun` into the matched-key star event. -/
theorem tagV2_matched_event_subset_of_binding (hpick : TagV2PickSound)
    (C : CurveData q E)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagV2LimitsValid limits)
    (hdz : ∀ (b : Bool) (i : Fin 8), tagV2GateDeadZoneHits limits b i = 0)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (sGlobal : PQSB.BankEntry 73 41 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 9 → ZMod q =>
        TagV2MatchedBindingRun C shared bank0 bank1 pub pad limits bHonest
          (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal yHub yGate z) ⊆
      Finset.univ.filter fun z : Fin 9 → ZMod q =>
        ∃ f : Fin 8 → Fin 114, ∃ g : Fin 4 → Fin 114,
          PQSB.IsTagV2Arrangement 114 (Finset.univ.image esH) (Finset.univ.image tsH) f g ∧
          ∀ i : Fin 8, PQSB.RelaxedAccepts C (limits i)
            (sGlobal (PQSB.bankEmbed bHonest (f i))) yHub (yGate i)
            (z (Fin.last 8)) (z i.castSucc) := by
  intro z hz
  rw [Finset.mem_filter] at hz ⊢
  obtain ⟨-, ops, dig, decodePt, w, hspec, hzd, hyH, hyG, hacc, hall⟩ := hz
  obtain ⟨c, hext⟩ := tagV2_accept_extract hpick ops C dig decodePt hspec shared bank0 bank1
    pub pad limits hs hb0 hb1 hpub hpad hlim hdz w hacc
  obtain ⟨hbind, hmatch⟩ := hall c hext
  exact ⟨Finset.mem_univ _, c.es, c.tags,
    tagV2_extracted_counted_matched ops C dig decodePt shared bank0 bank1 pub pad limits
      bHonest esH tsH haccH hpriv sGlobal yHub yGate z hzd hyH hyG w c hext hbind hmatch⟩

open scoped Classical in
/-- **Event inclusion for EVERY accepting witness in a fixed context family outside `Bad`:**
no matched-key assumption, covering ALL 16 pubkeys `{A_0..7, B_0..7}` and both dual-bank
branches. -/
theorem tagV2_context_accept_event_subset (hpick : TagV2PickSound)
    (C : CurveData q E)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagV2LimitsValid limits)
    (hdz : ∀ (b : Bool) (i : Fin 8), tagV2GateDeadZoneHits limits b i = 0)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (sGlobal : PQSB.BankEntry 73 41 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 8 → Fin 256 → ZMod q)
    (opsOf : (Fin 9 → ZMod q) → CryptoOps)
    (digOf : (Fin 9 → ZMod q) → SigVersion → ByteArray → Fin 256 → ZMod q)
    (decOf : (Fin 9 → ZMod q) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 9),
      digOf z .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits (Fin.last 8)) v =
        yHub v)
    (hyGate : ∀ z (i : Fin 8) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits i.castSucc) v =
        yGate i v)
    (Bad : (Fin 9 → ZMod q) → Prop)
    (hbad : ∀ z w c,
      TagV2Extracted (opsOf z) C (digOf z) (decOf z) shared bank0 bank1 pub pad limits w c →
      TagV2OpeningBound C bHonest (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal w c ∨
        Bad z) :
    (Finset.univ.filter fun z : Fin 9 → ZMod q =>
        (∃ w, evalSegwitV0 (opsOf z) (tagV2Script shared bank0 bank1 pub pad limits) w = true) ∧
          ¬ Bad z) ⊆
      Finset.univ.filter
        (StarAllKeysEvent C limits (fun j => sGlobal (PQSB.bankEmbed bHonest j)) yHub yGate
          (Finset.univ.image esH) (Finset.univ.image tsH)) := by
  intro z hmem
  rw [Finset.mem_filter] at hmem ⊢
  obtain ⟨-, ⟨w, hacc⟩, hnbad⟩ := hmem
  obtain ⟨c, hext⟩ := tagV2_accept_extract hpick (opsOf z) C (digOf z) (decOf z) (hspec z)
    shared bank0 bank1 pub pad limits hs hb0 hb1 hpub hpad hlim hdz w hacc
  have hbind := (hbad z w c hext).resolve_right hnbad
  exact ⟨Finset.mem_univ _,
    tagV2_extracted_counted_allkeys (opsOf z) C (digOf z) (decOf z) shared bank0 bank1 pub pad
      limits bHonest esH tsH haccH hpriv sGlobal yHub yGate z (hz z) (hyHub z) (hyGate z)
      w c hext hbind⟩

end Layer2

private theorem ratio_pow_lt_of_card_le {n B k e : ℕ}
    (hle : n ≤ B) (hnum : B ^ k * 2 ^ e < (PQSB.secpQ ^ 9) ^ k) :
    ((n : ℚ) / (PQSB.secpQ : ℚ) ^ 9) ^ k * 2 ^ e < 1 := by
  have hb : 0 < PQSB.secpQ ^ 9 := pow_pos PQSB.secpQ_pos _
  have e' : ((PQSB.secpQ ^ 9 : ℕ) : ℚ) = (PQSB.secpQ : ℚ) ^ 9 := by push_cast; rfl
  rw [← e']
  exact PQSB.ratio_pow_lt_one hb (lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle k)) hnum)

section Secp80V2

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- **Script-level 80.00-bit matched-key density bound for `tags-80-v2`:**
for any `μ ≤ 1`, `hasPrivate 73` disclosure `(esH, tsH)` on Bank `bHonest`, the fraction `α`
of canonical `SIGHASH_ALL` digest vectors `z : Fin 9 → ZMod secpQ` in `TagV2MatchedBindingRun`
satisfies `α^1000 * 2^79999 < 1` (i.e., `α < 2^(-79.999)`). -/
theorem tagV2_forgery_80_matched_script (hpick : TagV2PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (hA : PQSB.tagV2ArrangementCount 114 (Finset.univ.image esH) (Finset.univ.image tsH) ≤ 1)
    (sGlobal : PQSB.BankEntry 73 41 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 8 → Fin 256 → ZMod PQSB.secpQ) :
    (((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
        TagV2MatchedBindingRun C shared bank0 bank1 pub pad tagV2D80 bHonest
          (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 < 1 := by
  have hsub := tagV2_matched_event_subset_of_binding hpick C shared bank0 bank1 pub pad tagV2D80
    hs hb0 hb1 hpub hpad tagV2D80_limitsValid TagV2Certificates.tagV2D80_deadZone_zero_hits
    bHonest esH tsH haccH hpriv sGlobal yHub yGate
  have hcnt := star_matched_tags80v2_secp C hr hc (fun j => sGlobal (PQSB.bankEmbed bHonest j))
    yHub yGate (Finset.univ.image esH) (Finset.univ.image tsH) hA
  exact ratio_pow_lt_of_card_le ((Finset.card_le_card hsub).trans hcnt) PQSB.tagsV2_target_80.1

open scoped Classical in
/-- **Unconditional script-level density bound for `tags-80-v2` (ALL 16 pubkeys `{A_0..7, B_0..7}`,
ALL 256 sighash bytes, BOTH dual-bank branches):**
for any `μ ≤ 1`, `hasPrivate 73` disclosure `(esH, tsH)` on Bank `bHonest`, distinct low-S
scalars on Bank `bHonest`, and distinct non-`0x01` hub/gate digests, the fraction `α` of
canonical `SIGHASH_ALL` digest vectors `z : Fin 9 → ZMod secpQ` in `TagV2BindingRun` satisfies
`α^1000 * 2^79725 < 1` (i.e., `α < 2^(-79.725)`). -/
theorem tagV2_forgery_80_script (hpick : TagV2PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (hA : PQSB.tagV2ArrangementCount 114 (Finset.univ.image esH) (Finset.univ.image tsH) ≤ 1)
    (sGlobal : PQSB.BankEntry 73 41 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 114, a ≠ b →
      sGlobal (PQSB.bankEmbed bHonest a) ≠ sGlobal (PQSB.bankEmbed bHonest b) ∧
      sGlobal (PQSB.bankEmbed bHonest a) ≠ -sGlobal (PQSB.bankEmbed bHonest b))
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 8 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    (((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
        TagV2BindingRun C shared bank0 bank1 pub pad tagV2D80 bHonest
          (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79725 < 1 := by
  have hsub := tagV2_accept_event_subset_of_binding hpick C shared bank0 bank1 pub pad tagV2D80
    hs hb0 hb1 hpub hpad tagV2D80_limitsValid TagV2Certificates.tagV2D80_deadZone_zero_hits
    bHonest esH tsH haccH hpriv sGlobal yHub yGate
  have hcnt := star_allkeys_tags80v2_secp C hr hc (fun j => sGlobal (PQSB.bankEmbed bHonest j))
    hs_dist yHub yGate hdiff (Finset.univ.image esH) (Finset.univ.image tsH) hA
  exact ratio_pow_lt_of_card_le ((Finset.card_le_card hsub).trans hcnt) tagV2AllKeys_target_80

open scoped Classical in
/-- Same unconditional all-16-key density bound (`α^1000 * 2^79725 < 1`) for the real-context
event of **every** accepting witness outside `Bad` (`tagV2_context_accept_event_subset`). -/
theorem tagV2_forgery_80_of_context (hpick : TagV2PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (hA : PQSB.tagV2ArrangementCount 114 (Finset.univ.image esH) (Finset.univ.image tsH) ≤ 1)
    (sGlobal : PQSB.BankEntry 73 41 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 114, a ≠ b →
      sGlobal (PQSB.bankEmbed bHonest a) ≠ sGlobal (PQSB.bankEmbed bHonest b) ∧
      sGlobal (PQSB.bankEmbed bHonest a) ≠ -sGlobal (PQSB.bankEmbed bHonest b))
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 8 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (opsOf : (Fin 9 → ZMod PQSB.secpQ) → CryptoOps)
    (digOf : (Fin 9 → ZMod PQSB.secpQ) → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decOf : (Fin 9 → ZMod PQSB.secpQ) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 9),
      digOf z .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D80 k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D80 (Fin.last 8)) v =
        yHub v)
    (hyGate : ∀ z (i : Fin 8) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D80 i.castSucc) v =
        yGate i v)
    (Bad : (Fin 9 → ZMod PQSB.secpQ) → Prop)
    (hbad : ∀ z w c,
      TagV2Extracted (opsOf z) C (digOf z) (decOf z) shared bank0 bank1 pub pad tagV2D80 w c →
      TagV2OpeningBound C bHonest (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal w c ∨
        Bad z) :
    (((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
        (∃ w, evalSegwitV0 (opsOf z) (tagV2Script shared bank0 bank1 pub pad tagV2D80) w = true) ∧
          ¬ Bad z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79725 < 1 := by
  have hsub := tagV2_context_accept_event_subset hpick C shared bank0 bank1 pub pad tagV2D80
    hs hb0 hb1 hpub hpad tagV2D80_limitsValid TagV2Certificates.tagV2D80_deadZone_zero_hits
    bHonest esH tsH haccH hpriv sGlobal yHub yGate opsOf digOf decOf hspec hz hyHub hyGate Bad hbad
  have hcnt := star_allkeys_tags80v2_secp C hr hc (fun j => sGlobal (PQSB.bankEmbed bHonest j))
    hs_dist yHub yGate hdiff (Finset.univ.image esH) (Finset.univ.image tsH) hA
  exact ratio_pow_lt_of_card_le ((Finset.card_le_card hsub).trans hcnt) tagV2AllKeys_target_80

end Secp80V2

/-- RO-averaged binding-run event on `(z, yGate)` for fixed `yHub` (NO `hdiff` hypothesis). -/
def TagV2ROBindingRun {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (bHonest : Bool) (G Tg : Finset (Fin 114))
    (sGlobal : PQSB.BankEntry 73 41 → ZMod q)
    (yHub : Fin 256 → ZMod q)
    (p : (Fin 9 → ZMod q) × (Fin 8 → Fin 256 → ZMod q)) : Prop :=
  TagV2BindingRun C shared bank0 bank1 pub pad limits bHonest G Tg sGlobal yHub p.2 p.1

open scoped Classical in
theorem tagV2_ro_event_subset_of_binding {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (hpick : TagV2PickSound)
    (C : CurveData q E)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : TagV2LimitsValid limits)
    (hdz : ∀ (b : Bool) (i : Fin 8), tagV2GateDeadZoneHits limits b i = 0)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (sGlobal : PQSB.BankEntry 73 41 → ZMod q)
    (yHub : Fin 256 → ZMod q) :
    (Finset.univ.filter (TagV2ROBindingRun C shared bank0 bank1 pub pad limits bHonest
        (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal yHub)) ⊆
      Finset.univ.filter (StarAllKeysROEvent C limits
        (fun j => sGlobal (PQSB.bankEmbed bHonest j)) yHub
        (Finset.univ.image esH) (Finset.univ.image tsH)) := by
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  have h1 := tagV2_accept_event_subset_of_binding hpick C shared bank0 bank1 pub pad limits
    hs hb0 hb1 hpub hpad hlim hdz bHonest esH tsH haccH hpriv sGlobal yHub p.2
  have hmem := h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩)
  exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩

private theorem ratio_pow_lt_of_card_le_ro8 {n B k e : ℕ} (_hk : 0 < k)
    (hle : n ≤ B * (PQSB.secpQ ^ 255) ^ 8)
    (hrat : ((B : ℚ) / (PQSB.secpQ : ℚ) ^ 17) ^ k * 2 ^ e < 1) :
    ((n : ℚ) / ((PQSB.secpQ : ℚ) ^ 9 * ((PQSB.secpQ : ℚ) ^ 256) ^ 8)) ^ k * 2 ^ e < 1 := by
  have hq : (0 : ℚ) < PQSB.secpQ := Nat.cast_pos.mpr PQSB.secpQ_pos
  have hden : (PQSB.secpQ : ℚ) ^ 9 * ((PQSB.secpQ : ℚ) ^ 256) ^ 8 =
      (PQSB.secpQ : ℚ) ^ 17 * ((PQSB.secpQ : ℚ) ^ 255) ^ 8 := by ring
  have hleQ : (n : ℚ) ≤ (B : ℚ) * ((PQSB.secpQ : ℚ) ^ 255) ^ 8 := by exact_mod_cast hle
  have hdiv : (n : ℚ) / ((PQSB.secpQ : ℚ) ^ 9 * ((PQSB.secpQ : ℚ) ^ 256) ^ 8) ≤
      (B : ℚ) / (PQSB.secpQ : ℚ) ^ 17 := by
    rw [hden]
    have hpos : (0 : ℚ) < ((PQSB.secpQ : ℚ) ^ 255) ^ 8 := by positivity
    calc (n : ℚ) / ((PQSB.secpQ : ℚ) ^ 17 * ((PQSB.secpQ : ℚ) ^ 255) ^ 8)
        ≤ ((B : ℚ) * ((PQSB.secpQ : ℚ) ^ 255) ^ 8) /
            ((PQSB.secpQ : ℚ) ^ 17 * ((PQSB.secpQ : ℚ) ^ 255) ^ 8) :=
          div_le_div_of_nonneg_right hleQ (by positivity)
      _ = (B : ℚ) / (PQSB.secpQ : ℚ) ^ 17 := by
          rw [mul_div_mul_right _ _ hpos.ne']
  have hpow : ((n : ℚ) / ((PQSB.secpQ : ℚ) ^ 9 * ((PQSB.secpQ : ℚ) ^ 256) ^ 8)) ^ k ≤
      ((B : ℚ) / (PQSB.secpQ : ℚ) ^ 17) ^ k :=
    pow_le_pow_left₀ (by positivity) hdiv k
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow (by positivity)) hrat

section Secp80V2RO

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- **RO-averaged unconditional script-level density bound for `tags-80-v2`** (ALL 16 pubkeys,
ALL 256 sighash bytes, BOTH dual-bank branches, ZERO `hdiff` hypothesis):
averaging over `(z, yGate)` gives `α < 2^(-79.9988)` (`α^1000 * 2^79998 < 1` and
`α^10000 * 2^799988 < 1`), tightening `2^(-79.725)` on the exact unchanged shipped script. -/
theorem tagV2_forgery_80_ro_script (hpick : TagV2PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (Finset.univ.image esH) (Finset.univ.image tsH))
    (hA : PQSB.tagV2ArrangementCount 114 (Finset.univ.image esH) (Finset.univ.image tsH) ≤ 1)
    (sGlobal : PQSB.BankEntry 73 41 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 114, a ≠ b →
      sGlobal (PQSB.bankEmbed bHonest a) ≠ sGlobal (PQSB.bankEmbed bHonest b) ∧
      sGlobal (PQSB.bankEmbed bHonest a) ≠ -sGlobal (PQSB.bankEmbed bHonest b))
    (yHub : Fin 256 → ZMod PQSB.secpQ) :
    let α : ℚ := ((Finset.univ.filter (TagV2ROBindingRun C shared bank0 bank1 pub pad tagV2D80
        bHonest (Finset.univ.image esH) (Finset.univ.image tsH) sGlobal yHub)).card : ℚ) /
      ((PQSB.secpQ : ℚ) ^ 9 * ((PQSB.secpQ : ℚ) ^ 256) ^ 8)
    α ^ 1000 * 2 ^ 79998 < 1 ∧ α ^ 10000 * 2 ^ 799988 < 1 := by
  have hsub := tagV2_ro_event_subset_of_binding hpick C shared bank0 bank1 pub pad tagV2D80
    hs hb0 hb1 hpub hpad tagV2D80_limitsValid TagV2Certificates.tagV2D80_deadZone_zero_hits
    bHonest esH tsH haccH hpriv sGlobal yHub
  have hcnt := star_allkeys_tags80v2_ro_secp C hr hc (fun j => sGlobal (PQSB.bankEmbed bHonest j))
    hs_dist yHub (Finset.univ.image esH) (Finset.univ.image tsH) hA
  have hle := (Finset.card_le_card hsub).trans hcnt
  exact ⟨ratio_pow_lt_of_card_le_ro8 (by decide) hle tagV2AllKeysRO_ratio_lt.1,
         ratio_pow_lt_of_card_le_ro8 (by decide) hle tagV2AllKeysRO_ratio_lt.2⟩

end Secp80V2RO

/-! ## Section 4: Disclosure Multiplicity (`μ = 1`) and Explicit `BadHashOpeningV2` -/

/-- A single disclosed dual-bank spend: honest bank `branchIf`, 8 disclosed bank-local gate
entries `G`, and 4 disclosed bank-local tag entries `Tg`. -/
structure TagV2Disclosure where
  branchIf : Bool
  G        : Finset (Fin 114)
  Tg       : Finset (Fin 114)

/-- Checks enforced by the `tags-80-v2` signer (`src/tags_v2.rs`) before
releasing a single spend disclosure `d` for `(es, ts)`: `TagV2Accepts`, exact image disclosure,
`hasPrivate 73`, `branchIsCanonical 73`, and `μ ≤ 1` (`tagV2ArrangementCount ≤ 1`). -/
structure Tags80V2SignerReleased (es : Fin 8 → Fin 114) (ts : Fin 4 → Fin 114)
    (d : TagV2Disclosure) : Prop where
  pool_accepts : PQSB.TagV2Accepts 114 es ts
  G_eq         : d.G = Finset.univ.image es
  Tg_eq        : d.Tg = Finset.univ.image ts
  priv_check   : PQSB.hasPrivate 73 d.G d.Tg
  canon_check  : PQSB.branchIsCanonical 73 d.G d.branchIf
  cap_check    : PQSB.tagV2ArrangementCount 114 d.G d.Tg ≤ 1

/-- **Exact multiplicity `μ = 1` for a signer-released `tags-80-v2` disclosure.** -/
theorem published_tags80v2_count {es : Fin 8 → Fin 114} {ts : Fin 4 → Fin 114}
    {d : TagV2Disclosure} (h : Tags80V2SignerReleased es ts d) :
    d.G.card = 8 ∧ d.Tg.card = 4 ∧ PQSB.tagV2ArrangementCount 114 d.G d.Tg = 1 ∧
      PQSB.hasPrivate 73 d.G d.Tg := by
  have hG : d.G.card = 8 := by rw [h.G_eq]; exact PQSB.card_gates_of_tagV2Accepts h.pool_accepts
  have hTg : d.Tg.card = 4 := by rw [h.Tg_eq]; exact PQSB.card_tags_of_tagV2Accepts h.pool_accepts
  have hge : 1 ≤ PQSB.tagV2ArrangementCount 114 d.G d.Tg := by
    rw [h.G_eq, h.Tg_eq]; exact PQSB.one_le_tagV2ArrangementCount h.pool_accepts
  exact ⟨hG, hTg, le_antisymm h.cap_check hge, h.priv_check⟩

section BadEventV2

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- Concrete execution context linking all 155 dual-bank commitments (`73` shared + `41` bank 0
+ `41` bank 1) to canonical openings, tags, and scalars. -/
structure TagV2Execution (q : ℕ) [Fact q.Prime] (E : Type*) [AddCommGroup E]
    [Module (ZMod q) E] where
  ops          : CryptoOps
  curve        : CurveData q E
  dig          : SigVersion → ByteArray → Fin 256 → ZMod q
  decodePt     : ByteArray → Option E
  shared       : Fin 73 → ByteArray
  bank0        : Fin 41 → ByteArray
  bank1        : Fin 41 → ByteArray
  pub          : ByteArray
  pad          : ByteArray
  limits       : Fin 8 → ℕ
  sGlobal      : PQSB.BankEntry 73 41 → ZMod q
  openingBytes : PQSB.BankEntry 73 41 → ByteArray
  tagBytes     : PQSB.BankEntry 73 41 → ByteArray

/-- Global commitment lookup matching `tagV2BankComs shared bank0 bank1 b j`. -/
def TagV2Execution.comOf (tr : TagV2Execution q E) : PQSB.BankEntry 73 41 → ByteArray
  | .shared j => tr.shared j
  | .priv true j => tr.bank0 j
  | .priv false j => tr.bank1 j

theorem TagV2Execution.comOf_bankEmbed (tr : TagV2Execution q E) (b : Bool) (j : Fin 114) :
    tr.comOf (PQSB.bankEmbed (nShared := 73) (kPriv := 41) b j) =
      tagV2BankComs tr.shared tr.bank0 tr.bank1 b j := by
  unfold PQSB.bankEmbed tagV2BankComs
  cases b <;> split_ifs <;> simp_all [TagV2Execution.comOf]

/-- Real single-disclosure commitment provenance across all 155 dual-bank entries. -/
structure RealSingleDisclosureV2Execution (tr : TagV2Execution q E)
    (d : TagV2Disclosure) : Prop where
  coms_eq     : ∀ e : PQSB.BankEntry 73 41, tr.comOf e = tr.ops.hash160 (tr.openingBytes e)
  tags_eq     : ∀ e : PQSB.BankEntry 73 41, tr.tagBytes e = tr.ops.sha256 (tr.openingBytes e)
  opening_der : ∀ e : PQSB.BankEntry 73 41, ∃ r s,
    parseStrictDER (tr.openingBytes e) = some (r, s, 1) ∧
    (r : ZMod q) = tr.curve.r ∧ (s : ZMod q) = tr.sGlobal e

/-- **Explicit named bad-opening event for `tags-80-v2`:**
decomposes every violation of `TagV2OpeningBound` (including any cross-bank replay attempt on
Bank `!d.branchIf`) into:
1. HASH160 alternate opening (collision / second preimage),
2. Undisclosed opening shown outside `d.G.image (bankEmbed d.branchIf)`, or
3. RIPEMD-160 alternate or undisclosed tag outside `(d.G ∪ d.Tg).image (bankEmbed d.branchIf)`. -/
def BadHashOpeningV2 (tr : TagV2Execution q E) (d : TagV2Disclosure)
    (w : List ByteArray) (c : TagV2Cert) : Prop :=
  (∃ i : Fin 8,
    tagV2WitSigma w i ≠ tr.openingBytes (PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.es i)) ∧
    tr.ops.hash160 (tagV2WitSigma w i) =
      tr.ops.hash160 (tr.openingBytes (PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.es i)))) ∨
  (∃ i : Fin 8,
    PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.es i) ∉
      d.G.image (PQSB.bankEmbed (nShared := 73) (kPriv := 41) d.branchIf) ∧
    tagV2WitSigma w i = tr.openingBytes (PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.es i))) ∨
  (∃ k : Fin 4,
    PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.tags k) ∉
      (d.G ∪ d.Tg).image (PQSB.bankEmbed (nShared := 73) (kPriv := 41) d.branchIf) ∧
    ((tagV2WitTag w k ≠ tr.tagBytes (PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.tags k)) ∧
        tr.ops.ripemd160 (tagV2WitTag w k) =
          tr.ops.ripemd160 (tr.tagBytes (PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.tags k)))) ∨
      tagV2WitTag w k = tr.tagBytes (PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.tags k))))

/-- **Binding trichotomy for `tags-80-v2`:** in any `RealSingleDisclosureV2Execution`, every
extracted certificate `(w, c)` either satisfies `TagV2OpeningBound` or triggers
`BadHashOpeningV2`. -/
theorem extractedV2_opening_or_bad {tr : TagV2Execution q E} {d : TagV2Disclosure}
    {w : List ByteArray} {c : TagV2Cert}
    (ht : RealSingleDisclosureV2Execution tr d)
    (he : TagV2Extracted tr.ops tr.curve tr.dig tr.decodePt tr.shared tr.bank0 tr.bank1
      tr.pub tr.pad tr.limits w c) :
    TagV2OpeningBound tr.curve d.branchIf d.G d.Tg tr.sGlobal w c ∨
      BadHashOpeningV2 tr d w c := by
  by_cases hS : ∀ i : Fin 8,
      tagV2WitSigma w i = tr.openingBytes (PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.es i))
  · by_cases hG : ∀ i : Fin 8,
        PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.es i) ∈
          d.G.image (PQSB.bankEmbed (nShared := 73) (kPriv := 41) d.branchIf)
    · by_cases hT : ∀ k : Fin 4,
          PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.tags k) ∈
            (d.G ∪ d.Tg).image (PQSB.bankEmbed (nShared := 73) (kPriv := 41) d.branchIf)
      · refine Or.inl ⟨hG, hT, fun i => ?_⟩
        rw [hS i]
        exact ht.opening_der (PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.es i))
      · push Not at hT
        obtain ⟨k, hk⟩ := hT
        right; right; right
        refine ⟨k, hk, ?_⟩
        by_cases hteq : tagV2WitTag w k =
            tr.tagBytes (PQSB.bankEmbed (nShared := 73) (kPriv := 41) c.branchIf (c.tags k))
        · exact Or.inr hteq
        · left
          refine ⟨hteq, ?_⟩
          have hcom := he.tag_commit k
          rw [← tr.comOf_bankEmbed, ht.coms_eq, CryptoOps.hash160, ← ht.tags_eq] at hcom
          exact hcom
    · push Not at hG
      obtain ⟨i, hi⟩ := hG
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, hS i⟩))
  · push Not at hS
    obtain ⟨i, hi⟩ := hS
    refine Or.inr (Or.inl ⟨i, hi, ?_⟩)
    rw [he.sigma_commit i, ← tr.comOf_bankEmbed, ht.coms_eq]

end BadEventV2

/-! ## Section 5: Dual-Branch Assembly Completeness (`OP_IF` & `OP_ELSE`) -/

/-- Witness-order adapter theorem for `tags-80-v2`: the 49-item wire witness emitted by
`mkTagV2WireWitness` ends in `sc`, and reversing its 48-item payload (`wire.dropLast.reverse`)
yields the exact top-first stack `mkTagV2Witness`. -/
theorem mkTagV2WireWitness_adapter (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 8 → ByteArray) (sc : ByteArray) :
    (mkTagV2WireWitness ownerSig branchSel wNums tags Sigma B A T sc).getLast? = some sc ∧
    (mkTagV2WireWitness ownerSig branchSel wNums tags Sigma B A T sc).dropLast.reverse =
      mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T := by
  unfold mkTagV2WireWitness mkTagV2Witness
  exact ⟨List.getLast?_concat, by simp⟩

/-- Canonical `MINIMALIF`-compliant branch selector byte array (`#[0x01]` for Branch 0 / `OP_IF`,
`#[]` for Branch 1 / `OP_ELSE`). -/
def tagV2BranchSel (branchIf : Bool) : ByteArray :=
  if branchIf then ByteArray.mk #[0x01] else ByteArray.empty

theorem tagV2BranchSel_minimalIf (branchIf : Bool) :
    isMinimalIf (tagV2BranchSel branchIf) = true := by
  cases branchIf <;> decide

theorem tagV2BranchSel_castToBool (branchIf : Bool) :
    castToBool (tagV2BranchSel branchIf) = branchIf := by
  cases branchIf <;> decide

theorem tagV2BranchSel_size_le_one (branchIf : Bool) :
    (tagV2BranchSel branchIf).size ≤ 1 := by
  cases branchIf <;> decide

theorem tagV2WitOwnerSig_mk (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray) (Sigma B A T : Fin 8 → ByteArray) :
    tagV2WitOwnerSig (mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T) = ownerSig := rfl

theorem tagV2WitBranch_mk (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray) (Sigma B A T : Fin 8 → ByteArray) :
    tagV2WitBranch (mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T) = branchSel := rfl

theorem tagV2WitIdx_mk (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray) (Sigma B A T : Fin 8 → ByteArray) (i : Fin 8) :
    tagV2WitIdx (mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T) i =
      encodeNum (wNums i : ℤ) := by
  fin_cases i <;> rfl

theorem tagV2WitTag_mk (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray) (Sigma B A T : Fin 8 → ByteArray) (k : Fin 4) :
    tagV2WitTag (mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T) k = tags k := by
  fin_cases k <;> rfl

theorem tagV2WitSigma_mk (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray) (Sigma B A T : Fin 8 → ByteArray) (i : Fin 8) :
    tagV2WitSigma (mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T) i = Sigma i := by
  fin_cases i <;> rfl

theorem tagV2WitB_mk (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray) (Sigma B A T : Fin 8 → ByteArray) (i : Fin 8) :
    tagV2WitB (mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T) i = B i := by
  fin_cases i <;> rfl

theorem tagV2WitA_mk (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray) (Sigma B A T : Fin 8 → ByteArray) (i : Fin 8) :
    tagV2WitA (mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T) i = A i := by
  fin_cases i <;> rfl

theorem tagV2WitT_mk (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray) (Sigma B A T : Fin 8 → ByteArray) (i : Fin 8) :
    tagV2WitT (mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T) i = T i := by
  fin_cases i <;> rfl

theorem tagV2WitM12_mk (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray) (Sigma B A T : Fin 8 → ByteArray) :
    tagV2WitM12 (mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T) = encodeNum 12 := rfl

theorem tagV2WitDummy_mk (ownerSig branchSel : ByteArray)
    (wNums : Fin 8 → ℕ) (tags : Fin 4 → ByteArray) (Sigma B A T : Fin 8 → ByteArray) :
    tagV2WitDummy (mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T) = ByteArray.empty := rfl

private theorem mem_mkTagV2Witness_iff {ownerSig branchSel : ByteArray}
    {wNums : Fin 8 → ℕ} {tags : Fin 4 → ByteArray} {Sigma B A T : Fin 8 → ByteArray}
    {b : ByteArray} :
    b ∈ mkTagV2Witness ownerSig branchSel wNums tags Sigma B A T ↔
      b = ownerSig ∨ b = branchSel ∨ b = ByteArray.empty ∨ b = encodeNum 12 ∨
      (∃ i : Fin 8, b = encodeNum (wNums i : ℤ) ∨ b = Sigma i ∨ b = B i ∨ b = A i ∨ b = T i) ∨
      (∃ k : Fin 4, b = tags k) := by
  unfold mkTagV2Witness mkTagV2WirePayload
  rw [List.mem_reverse]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨7, Or.inr (Or.inl rfl)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨7, Or.inr (Or.inr (Or.inl rfl))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨6, Or.inr (Or.inl rfl)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨6, Or.inr (Or.inr (Or.inl rfl))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨5, Or.inr (Or.inl rfl)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨5, Or.inr (Or.inr (Or.inl rfl))⟩))))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨4, Or.inr (Or.inl rfl)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, Or.inr (Or.inl rfl)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, Or.inr (Or.inl rfl)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, Or.inr (Or.inl rfl)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, Or.inr (Or.inl rfl)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨4, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨5, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨6, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨4, Or.inr (Or.inr (Or.inl rfl))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, Or.inr (Or.inr (Or.inl rfl))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, Or.inr (Or.inr (Or.inl rfl))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, Or.inr (Or.inr (Or.inl rfl))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, Or.inr (Or.inr (Or.inl rfl))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨4, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨3, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨2, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨5, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨6, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨7, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨7, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨7, Or.inl rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨6, Or.inl rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨5, Or.inl rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨4, Or.inl rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, Or.inl rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, Or.inl rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, Or.inl rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, Or.inl rfl⟩))))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · rintro (rfl | rfl | rfl | rfl | ⟨i, hbi⟩ | ⟨k, rfl⟩)
    · simp
    · simp
    · simp
    · simp
    · rcases hbi with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> simp
    · fin_cases k <;> simp

/-- **Generic dual-branch assembly completeness for `tagV2Script`** (works identically for BOTH
Branch 0 / `OP_IF` and Branch 1 / `OP_ELSE` over any valid window profile `limits`). -/
theorem tagV2_complete_generic (hpickRun : TagV2PickRun)
    (ops : CryptoOps) (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray) (limits : Fin 8 → ℕ)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hpadTrue : castToBool pad = true)
    (hlim : TagV2LimitsValid limits)
    (hscript : (tagV2Script shared bank0 bank1 pub pad limits).size ≤ MAX_SCRIPT)
    (branchIf : Bool)
    (es : Fin 8 → Fin 114) (ts : Fin 4 → Fin 114) (wNums : Fin 8 → ℕ) (rest : List (Fin 114))
    (hrun : PQSB.tagV2PoolRun (List.finRange 114) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 4 → ByteArray) (Sigma B A T : Fin 8 → ByteArray)
    (hS : ∀ i, ops.hash160 (Sigma i) = tagV2BankComs shared bank0 bank1 branchIf (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = tagV2BankComs shared bank0 bank1 branchIf (ts k))
    (hpush : ownerSig.size ≤ MAX_PUSH ∧
      (∀ i, (Sigma i).size ≤ MAX_PUSH ∧ (B i).size ≤ MAX_PUSH ∧
        (A i).size ≤ MAX_PUSH ∧ (T i).size ≤ MAX_PUSH) ∧
      (∀ k, (tags k).size ≤ MAX_PUSH))
    (hown : checkSig ops .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad limits 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 8,
      TagV2GateChecks ops (tagV2Script shared bank0 bank1 pub pad limits) shared bank0 bank1
        pub limits (mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T)
        i (.b i))
    (hhub : TagV2HubChecks ops (tagV2Script shared bank0 bank1 pub pad limits) shared bank0 bank1
      pub limits (mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T)) :
    evalSegwitV0 ops (tagV2Script shared bank0 bank1 pub pad limits)
      (mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T) = true := by
  set sc := tagV2Script shared bank0 bank1 pub pad limits
  set bsel := tagV2BranchSel branchIf
  set w := mkTagV2Witness ownerSig bsel wNums tags Sigma B A T
  set coms := tagV2BankComs shared bank0 bank1 branchIf
  have hwlen : w.length = 48 := mkTagV2Witness_length _ _ _ _ _ _ _ _
  have hnums_lt : ∀ i : Fin 8, wNums i < 128 := PQSB.tagV2_114_numbers_lt hrun
  have hnums_dec : ∀ i : Fin 8, decodeNum (tagV2WitIdx w i) = some (Int.ofNat (wNums i)) := by
    intro i
    rw [tagV2WitIdx_mk]
    exact decodeNum_encodeNum_nat (by have := hnums_lt i; omega)
  have hS' : ∀ i : Fin 8, ops.hash160 (tagV2WitSigma w i) = coms (es i) := by
    intro i; rw [tagV2WitSigma_mk]; exact hS i
  have hT' : ∀ k : Fin 4, ops.ripemd160 (tagV2WitTag w k) = coms (ts k) := by
    intro k; rw [tagV2WitTag_mk]; exact hT k
  have hrest_len : rest.length = 102 := PQSB.rest_length_of_tagV2Accepts hrun
  have hw_cons : w = ownerSig :: bsel :: w.drop 2 := by
    unfold w mkTagV2Witness mkTagV2WirePayload; rfl
  -- Phase 1: Owner signature check
  have hown' : checkSig ops .witnessV0 (singleSigScriptCode .witnessV0 sc 0 ownerSig)
      ownerSig pub = some true := by
    rw [show (0 : ℕ) = tagV2SepOffset shared bank0 bank1 pub limits 0 from rfl,
      tagV2_singleSigScriptCode shared bank0 bank1 pub pad limits 0]
    exact hown
  have hA : Runs ops .witnessV0 sc (starOwnerPrefix pub) (mkSt w 0 0 0)
      (mkSt (bsel :: w.drop 2) 1 (0 + (starOwnerPrefix pub).size) 0) := by
    conv_lhs => rw [hw_cons]
    exact (runs_starOwnerPrefix_iff hpub).mpr
      ⟨ownerSig, bsel :: w.drop 2, rfl, hown', by decide, by simp [hwlen, MAX_STACK], rfl⟩
  -- Phase 2: Dual-bank pool push
  have hB : Runs ops .witnessV0 sc (tagV2DualBankPool shared bank0 bank1)
      (mkSt (bsel :: w.drop 2) 1 (0 + (starOwnerPrefix pub).size) 0)
      (mkSt ((List.finRange 114).map coms ++ w.drop 2) 4
        ((starOwnerPrefix pub).size + (tagV2DualBankPool shared bank0 bank1).size) 0) := by
    have hr := (runs_tagV2DualBankPool_iff (ops := ops) (ver := .witnessV0) (script := sc)
      (n := 1) (pc := 0 + (starOwnerPrefix pub).size) (pb := 0) hs hb0 hb1).mpr
      ⟨bsel, w.drop 2, rfl, by decide, by simp [hwlen, MAX_STACK], rfl⟩
    simpa [bsel, tagV2BranchSel_castToBool, coms] using hr
  -- Phase 3: 113-byte Opt2212f pick phase
  have hC := hpickRun ops .witnessV0 sc coms w es ts wNums rest 4
    ((starOwnerPrefix pub).size + (tagV2DualBankPool shared bank0 bank1).size) 0
    hwlen hrun hnums_dec hS' hT' (by decide)
  -- Phase 4: 8 star-topology gates + interleaved OP_2DROPs
  obtain ⟨pcD, hD⟩ := tagV2_gates_run (ops := ops) (script := sc) (shared := shared)
    (bank0 := bank0) (bank1 := bank1) (pub := pub) hlim
    (w := w) (P0 := rest.map coms) (by rw [List.length_map, hrest_len]) (n := 69)
    hgates (by decide)
  -- Phase 5: Star Hub `D_8` + trailing truthy pad
  have hE := tagV2_hub_run (ops := ops) (script := sc) (shared := shared) (bank0 := bank0)
    (bank1 := bank1) (pub := pub) (pad := pad) (limits := limits) hpad (w := w) (n := 184)
    (pc := pcD) hhub (by decide)
  have htot : Runs ops .witnessV0 sc sc (mkSt w 0 0 0)
      (mkSt [pad] 201 (pcD + (starHub 1 12 3 pad).size)
        (tagV2SepOffset shared bank0 bank1 pub limits (Fin.last 8))) :=
    (tagV2_run_phases hs hb0 hb1 hpub hpad hlim).mpr ⟨_, _, _, _, hA, hB, hC, hD, hE⟩
  rw [evalSegwitV0_true_iff]
  refine ⟨hscript, by rw [hwlen]; decide, ?_, _, _, htot, rfl, rfl, hpadTrue⟩
  intro b hb
  rcases mem_mkTagV2Witness_iff.mp hb with (rfl | rfl | rfl | rfl | ⟨i, hbi⟩ | ⟨k, rfl⟩)
  · exact hpush.1
  · exact le_trans (tagV2BranchSel_size_le_one branchIf) (by decide)
  · decide
  · exact le_trans (encodeNum_tag113_size_le_one (w := 12) (by decide)) (by decide)
  · rcases hbi with rfl | rfl | rfl | rfl | rfl
    · exact le_trans (encodeNum_tag113_size_le_one (hnums_lt i)) (by decide)
    · exact (hpush.2.1 i).1
    · exact (hpush.2.1 i).2.1
    · exact (hpush.2.1 i).2.2.1
    · exact (hpush.2.1 i).2.2.2
  · exact hpush.2.2 k

/-- **Dual-branch assembly completeness for `tags-80-v2` (`tagV2D80`, Branch 0 `OP_IF` AND
Branch 1 `OP_ELSE`):** derives `(Sigma i).size ≤ 60 ≤ 80` from low-S secp256k1 openings,
verifies `MINIMALIF` (`isMinimalIf (tagV2BranchSel branchIf) = true`), 48 payload items `≤ 80` B,
3,592-byte script (`≤ 3,600` B), and clean `evalSegwitV0` acceptance to `[pad]`. -/
theorem tagV2_complete (hpickRun : TagV2PickRun)
    (ops : CryptoOps) (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size = 33)
    (hpad : pad.size = 16) (hpadTrue : castToBool pad = true)
    (branchIf : Bool)
    (es : Fin 8 → Fin 114) (ts : Fin 4 → Fin 114) (wNums : Fin 8 → ℕ) (rest : List (Fin 114))
    (hrun : PQSB.tagV2PoolRun (List.finRange 114) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 8 → ByteArray) (sS : Fin 8 → ℕ)
    (hS : ∀ i, ops.hash160 (Sigma i) = tagV2BankComs shared bank0 bank1 branchIf (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = tagV2BankComs shared bank0 bank1 branchIf (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tagV2D80 i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D80 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 8,
      TagV2GateChecks ops (tagV2Script shared bank0 bank1 pub pad tagV2D80) shared bank0 bank1
        pub tagV2D80 (mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T)
        i (.b i))
    (hhub : TagV2HubChecks ops (tagV2Script shared bank0 bank1 pub pad tagV2D80) shared bank0 bank1
      pub tagV2D80 (mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T)) :
    let w := mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T
    evalSegwitV0 ops (tagV2Script shared bank0 bank1 pub pad tagV2D80) w = true ∧
    isMinimalIf (tagV2BranchSel branchIf) = true ∧
    w.length = 48 ∧ w.length ≤ 100 ∧ (∀ b ∈ w, b.size ≤ 80) ∧
    (tagV2Script shared bank0 bank1 pub pad tagV2D80).size = 3592 := by
  have hS_sz : ∀ i, (Sigma i).size ≤ 60 := fun i =>
    opening_size_le_60_of_lowS (hS_open i).1 (hS_open i).2.1 (hS_open i).2.2
  have hT_le : ∀ i, (T i).size ≤ 59 := fun i => by
    rw [(hstd.2.1 i).2.2]; fin_cases i <;> decide
  have hsc_sz := (TagV2Certificates.tagV2Script_d80_size shared bank0 bank1 pub pad hs hb0 hb1
    hpub hpad).1
  have hnums_lt : ∀ i : Fin 8, wNums i < 128 := PQSB.tagV2_114_numbers_lt hrun
  have hacc := tagV2_complete_generic hpickRun ops shared bank0 bank1 pub pad tagV2D80
    hs hb0 hb1 (by rw [hpub]; decide) (by rw [hpad]; decide) hpadTrue tagV2D80_limitsValid
    (by rw [hsc_sz]; decide) branchIf es ts wNums rest hrun ownerSig tags Sigma B A T hS hT
    ⟨le_trans hstd.1 (by decide),
      fun i => ⟨le_trans (hS_sz i) (by decide), by rw [(hstd.2.1 i).1]; decide,
        by rw [(hstd.2.1 i).2.1]; decide, le_trans (hT_le i) (by decide)⟩,
      fun k => by rw [hstd.2.2 k]; decide⟩
    hown hgates hhub
  refine ⟨hacc, tagV2BranchSel_minimalIf branchIf, mkTagV2Witness_length _ _ _ _ _ _ _ _,
    by rw [mkTagV2Witness_length]; decide, ?_, hsc_sz⟩
  intro b hb
  rcases mem_mkTagV2Witness_iff.mp hb with (rfl | rfl | rfl | rfl | ⟨i, hbi⟩ | ⟨k, rfl⟩)
  · exact le_trans hstd.1 (by decide)
  · exact le_trans (tagV2BranchSel_size_le_one branchIf) (by decide)
  · decide
  · exact le_trans (encodeNum_tag113_size_le_one (w := 12) (by decide)) (by decide)
  · rcases hbi with rfl | rfl | rfl | rfl | rfl
    · exact le_trans (encodeNum_tag113_size_le_one (hnums_lt i)) (by decide)
    · exact le_trans (hS_sz i) (by decide)
    · rw [(hstd.2.1 i).1]; decide
    · rw [(hstd.2.1 i).2.1]; decide
    · exact le_trans (hT_le i) (by decide)
  · rw [hstd.2.2 k]; decide

/-- **Wire-witness form of `tagV2_complete` (BOTH Branch 0 `OP_IF` and Branch 1 `OP_ELSE`):**
the bottom-first 49-item wire witness ends in `tagV2Script ... tagV2D80`, satisfies `MINIMALIF`,
and `evalSegwitV0` accepts its reversed 48-item payload cleanly to `[pad]` (`castToBool pad = true`). -/
theorem tagV2_complete_wire (hpickRun : TagV2PickRun)
    (ops : CryptoOps) (shared : Fin 73 → ByteArray) (bank0 bank1 : Fin 41 → ByteArray)
    (pub pad : ByteArray)
    (hs : ∀ j, (shared j).size = 20) (hb0 : ∀ j, (bank0 j).size = 20)
    (hb1 : ∀ j, (bank1 j).size = 20) (hpub : pub.size = 33)
    (hpad : pad.size = 16) (hpadTrue : castToBool pad = true)
    (branchIf : Bool)
    (es : Fin 8 → Fin 114) (ts : Fin 4 → Fin 114) (wNums : Fin 8 → ℕ) (rest : List (Fin 114))
    (hrun : PQSB.tagV2PoolRun (List.finRange 114) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 4 → ByteArray)
    (Sigma B A T : Fin 8 → ByteArray) (sS : Fin 8 → ℕ)
    (hS : ∀ i, ops.hash160 (Sigma i) = tagV2BankComs shared bank0 bank1 branchIf (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = tagV2BankComs shared bank0 bank1 branchIf (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tagV2D80 i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagV2CodeAfterSep shared bank0 bank1 pub pad tagV2D80 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 8,
      TagV2GateChecks ops (tagV2Script shared bank0 bank1 pub pad tagV2D80) shared bank0 bank1
        pub tagV2D80 (mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T)
        i (.b i))
    (hhub : TagV2HubChecks ops (tagV2Script shared bank0 bank1 pub pad tagV2D80) shared bank0 bank1
      pub tagV2D80 (mkTagV2Witness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T)) :
    let sc := tagV2Script shared bank0 bank1 pub pad tagV2D80
    let wire := mkTagV2WireWitness ownerSig (tagV2BranchSel branchIf) wNums tags Sigma B A T sc
    wire.length = 49 ∧
    wire.getLast? = some sc ∧
    evalSegwitV0 ops sc wire.dropLast.reverse = true ∧
    isMinimalIf (tagV2BranchSel branchIf) = true ∧
    wire.dropLast.reverse.length = 48 ∧ wire.dropLast.reverse.length ≤ 100 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧ sc.size = 3592 := by
  have hadapt := mkTagV2WireWitness_adapter ownerSig (tagV2BranchSel branchIf) wNums tags
    Sigma B A T (tagV2Script shared bank0 bank1 pub pad tagV2D80)
  have hcomp := tagV2_complete hpickRun ops shared bank0 bank1 pub pad hs hb0 hb1 hpub hpad
    hpadTrue branchIf es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd
    hown hgates hhub
  dsimp only
  rw [hadapt.2]
  exact ⟨mkTagV2WireWitness_length _ _ _ _ _ _ _ _ _, hadapt.1, hcomp⟩

end PQSB.Script
