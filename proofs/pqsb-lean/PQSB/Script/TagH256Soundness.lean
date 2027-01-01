/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

End-to-end SegWit v0 soundness extraction, 9-spoke star-topology & Cross-Key Lemma 1
counting-bound bridge, explicit `BadHashOpeningH256`, and wire-witness assembly completeness
for Lygos's RIPEMD-160-free `OP_HASH256` + `OP_SHA256` single-bank 9-gate locks
(`tags-79-h256-turbo` and `tags-87-h256`, `PQSB.Script.tagH256Script`).

Reuses the shared star-gate geometry, Hub inversion/execution, 9-spoke peeling engine,
and disclosure multiplicity theorems directly from `PQSB.Script.Tag87Soundness`.

## Main Results

1. **Layer 1 (`TagH256Extracted`, `tagH256_accept_extract_of_pick`):** From any accepting
   SegWit v0 execution of `tagH256Script coms pub pad limits` on an arbitrary witness `w`
   (32-byte pool commitments, `OP_HASH256` opening checks, `OP_SHA256` tag checks, zero
   RIPEMD-160, zero hash-collision or preimage assumptions), extracts `c : Tag87Cert` with
   `w.length = 53`, owner ECDSA check at `D_0`, `Tag87Accepts 84`, `OP_15 CMSV + 3× CSV`
   Hub checks at `D_9`, and all 9 `OP_SIZE OP_PICK` star-gate checks at `D_0..D_8` with
   DER dead-zone `[64..=73]` excluded.
2. **Layer 2 (Secp256k1 density bounds, `μ ≤ 1`, all 18 pubkeys & all 256 sighash bytes):**
   * **`tags-79-h256-turbo` (`tag79TurboD = [58, 59×5, 58, 59×2]`):**
     - Matched-key: `α^1000 * 2^78994 < 1` (`α < 2^(-78.994)`),
     - Unconditional all-18-key: `α^1000 * 2^78854 < 1` (`α < 2^(-78.854)`).
   * **`tags-87-h256` (`tag87H256D = [58, 59×5, 58, 59, 58]`):**
     - Matched-key: `α^1000 * 2^86850 < 1` (`α < 2^(-86.850)`),
     - Unconditional all-18-key: `α^1000 * 2^86843 < 1` (`α < 2^(-86.843)`).
3. **Explicit `BadHashOpeningH256` & `extractedH256_opening_or_bad`:** decomposes any
   violation of `Tag87OpeningBound` into HASH256 alternate opening, undisclosed opening, or
   SHA256 alternate/undisclosed tag.
4. **Assembly completeness (`3,111 B ≤ 3,600 B` script, `54` wire items = `53` payload `≤ 80` B
   + `witnessScript`, `201 ≤ 201` consensus ops, zero RIPEMD-160)** for both
   `tags-79-h256-turbo` and `tags-87-h256`.
-/
module

public import PQSB.Script.TagH256PickSpec
public import PQSB.Script.Tag87Soundness

@[expose] public section

set_option exponentiation.threshold 600
set_option linter.concreteInstances false

namespace PQSB.Script

open Finset

/-! ## Section 1: 32-Byte Pool Gate Inversion and Dead-Zone Classification -/

section GateChecksH256

variable {ops : CryptoOps} {script : ByteArray}

theorem tagH256_singleSigScriptCode (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (limits : Fin 9 → ℕ) (k : Fin 10) (sig : ByteArray) :
    singleSigScriptCode .witnessV0 (tagH256Script coms pub pad limits)
      (tagH256SepOffset coms pub limits k) sig =
      tagH256CodeAfterSep coms pub pad limits k :=
  tagH256Script_extract_sep coms pub pad limits k

private theorem dropPoolH256_inv_gen (k : ℕ) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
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

private theorem tag87GatesFrom_zero_eq_h256 (limits : Fin 9 → ℕ) :
    tag87GatesFrom limits 0 = concatBytes ((List.finRange 9).map (tag87GateSegment limits)) := by
  unfold tag87GatesFrom tag87GatesRange
  congr 2

private theorem tag87GatesRange_zero_size_h256 (limits : Fin 9 → ℕ) :
    (tag87GatesRange limits 0 0).size = 0 := by
  unfold tag87GatesRange
  have h : (List.finRange 9).filter (fun i => decide (0 ≤ i.val) && decide (i.val < 0)) = [] := by
    decide
  rw [h]; rfl

private theorem tag87GatesRange_succ_size_h256 (limits : Fin 9 → ℕ) {k : ℕ} (hk : k < 9) :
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

private theorem tagH256SepOffset_succ (coms : Fin 84 → ByteArray) (pub : ByteArray)
    (limits : Fin 9 → ℕ) {k : ℕ} (hk : k < 9) :
    tagH256SepOffset coms pub limits ⟨k + 1, by omega⟩ =
      (starOwnerPrefix pub).size + (segwitPushComs coms).size +
        tagH256PickPhase.size + (tag87GatesRange limits 0 k).size +
        (tag87GateSegment limits ⟨k, hk⟩).size := by
  simp only [tagH256SepOffset, show k + 1 ≠ 0 by omega, ↓reduceIte,
    tag87GatesRange_succ_size_h256 limits hk, Nat.add_assoc]

private theorem tagH256Pos_lt_38 (i : Fin 9) :
    tag87PosSigma i < 38 ∧ tag87PosT i < 38 ∧ tag87PosA i < 38 ∧ tag87PosB i < 38 := by
  fin_cases i <;> decide

private theorem tagH256_stack_lookup_afterPick {P : Stack} (w : List ByteArray) {pos : ℕ}
    (hpos : pos < 38) :
    (P ++ tag87WitAfterPick w)[P.length + 37 - pos]? =
      (tag87BelowAfterPick[pos]?).map (tag87WitOfLab w) := by
  have hidx : P.length + 37 - pos = P.length + (37 - pos) := by omega
  rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hlt : 37 - pos < 38 := by omega
  rw [tag87WitAfterPick_getElem? w hlt, show 37 - (37 - pos) = pos by omega]

private theorem tagH256_lookup_sigma {P : Stack} {limits : Fin 9 → ℕ} {i : Fin 9}
    (hP : P.length = tag87GatePool limits i) (w : List ByteArray) :
    (P ++ tag87WitAfterPick w)[tag87GateDepthSigma limits i]? = some (tag87WitSigma w i) := by
  unfold tag87GateDepthSigma
  rw [← hP, tagH256_stack_lookup_afterPick w (tagH256Pos_lt_38 i).1,
    (tag87BelowAfterPick_positions i).1]
  rfl

private theorem tagH256_lookup_T {P : Stack} {limits : Fin 9 → ℕ} {i : Fin 9}
    (hP : P.length = tag87GatePool limits i) (w : List ByteArray) (x : ByteArray) :
    (if tag87GateSigmaFirst limits i then (x :: (P ++ tag87WitAfterPick w))[tag87GateDepthT limits i]?
     else (P ++ tag87WitAfterPick w)[tag87GateDepthT limits i]?) = some (tag87WitT w i) := by
  unfold tag87GateDepthT
  have hpos := (tagH256Pos_lt_38 i).2.1
  cases hsf : tag87GateSigmaFirst limits i
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [← hP, tagH256_stack_lookup_afterPick w hpos, (tag87BelowAfterPick_positions i).2.1]
    rfl
  · simp only [↓reduceIte]
    have heq : 1 + tag87GatePool limits i + 37 - tag87PosT i =
        (P.length + 37 - tag87PosT i) + 1 := by omega
    rw [heq, List.getElem?_cons_succ, tagH256_stack_lookup_afterPick w hpos,
      (tag87BelowAfterPick_positions i).2.1]
    rfl

private theorem tagH256_lookup_A {P : Stack} {limits : Fin 9 → ℕ} {i : Fin 9}
    (hP : P.length = tag87GatePool limits i) (w : List ByteArray) (x : ByteArray) :
    (x :: (P ++ tag87WitAfterPick w))[tag87GateDepthA limits i]? = some (tag87WitA w i) := by
  unfold tag87GateDepthA
  have hpos := (tagH256Pos_lt_38 i).2.2.1
  have heq : 1 + tag87GatePool limits i + 37 - tag87PosA i =
      (P.length + 37 - tag87PosA i) + 1 := by omega
  rw [heq, List.getElem?_cons_succ, tagH256_stack_lookup_afterPick w hpos,
    (tag87BelowAfterPick_positions i).2.2.1]
  rfl

/-- Raw per-gate extraction for 32-byte pool commitments (before Hub inversion): for each gate
`i : Fin 9`, records the surviving 32-byte pool prefix `P_i`, the `OP_SIZE OP_PICK` lookup `pk`
against `T_i` at `D_i`, and the `Sigma_i` check against `A_i` at `D_i`. -/
def TagH256RawGateCheck (ops : CryptoOps) (script : ByteArray)
    (coms : Fin 84 → ByteArray) (pub : ByteArray) (limits : Fin 9 → ℕ)
    (w : List ByteArray) (i : Fin 9) : Prop :=
  let sci := script.extract (tagH256SepOffset coms pub limits i.castSucc) script.size
  ∃ (P : Stack) (pk : ByteArray),
    P.length = tag87GatePool limits i ∧
    (∀ x ∈ P, x.size = 32) ∧
    (tag87WitT w i ::
      (if tag87GateSigmaFirst limits i then tag87WitSigma w i :: (P ++ tag87WitAfterPick w)
       else P ++ tag87WitAfterPick w))[(tag87WitT w i).size]? = some pk ∧
    checkSig ops .witnessV0 sci (tag87WitT w i) pk = some true ∧
    checkSig ops .witnessV0 sci (tag87WitSigma w i) (tag87WitA w i) = some true

/-- **Raw backward gate inversion for `tagH256Script` (32-byte pool commitments).** -/
theorem tagH256_gates_inv_raw {coms : Fin 84 → ByteArray} {pub : ByteArray}
    {limits : Fin 9 → ℕ} (hlim : Tag87LimitsValid limits)
    {w : List ByteArray} {P0 : Stack} (hP0len : P0.length = 70)
    (hP0sz : ∀ x ∈ P0, x.size = 32) {n : ℕ} {st' : ExecState}
    (hrun : Runs ops .witnessV0 script (tag87GatesFrom limits 0)
      (mkSt (P0 ++ tag87WitAfterPick w) n
        ((starOwnerPrefix pub).size + (segwitPushComs coms).size +
          tagH256PickPhase.size) 0) st') :
    (∃ n' pc', st' = mkSt (tag87WitAfterPick w) n' pc'
      (tagH256SepOffset coms pub limits (Fin.last 9))) ∧
    ∀ i : Fin 9, TagH256RawGateCheck ops script coms pub limits w i := by
  rw [tag87GatesFrom_zero_eq_h256] at hrun
  have hpar : ∀ s ∈ (List.finRange 9).map (tag87GateSegment limits), Parses s := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    exact parses_tag87GateSegment hlim i
  let pcBase := (starOwnerPrefix pub).size + (segwitPushComs coms).size + tagH256PickPhase.size
  let Inv : ℕ → ExecState → Prop := fun k st =>
    ∃ (hk : k ≤ 9) (n' : ℕ) (Pk : Stack),
      (if h : k = 0 then Pk.length = 70
       else if h9 : k < 9 then Pk.length = tag87GatePool limits ⟨k - 1, by omega⟩
       else Pk = []) ∧
      (∀ x ∈ Pk, x.size = 32) ∧
      st = mkSt (Pk ++ tag87WitAfterPick w) n' (pcBase + (tag87GatesRange limits 0 k).size)
        (tagH256SepOffset coms pub limits ⟨k, by omega⟩) ∧
      ∀ j : Fin 9, j.val < k → TagH256RawGateCheck ops script coms pub limits w j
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
    have hP'_sz : ∀ x ∈ P', x.size = 32 := fun x hx => hPksz x (List.mem_of_mem_drop hx)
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
      obtain ⟨-, rfl⟩ := dropPoolH256_inv_gen (tag87GateDrops limits ik) hdrop
      rw [hdrop_eq] at hgate
      obtain ⟨Sigma, T, A, pk, hS, hT, hA, hpk, -, hokT, hokS, -, -, rfl⟩ :=
        (runs_starGate_iff hli.2.2.2.1 hli.2.2.2.2.1 hli.2.2.2.2.2).mp hgate
      rw [runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))] at hsep
      simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
        Option.some.injEq, exists_eq_right, step_codesep_iff] at hsep
      obtain ⟨-, -, rfl⟩ := hsep
      rw [tagH256_lookup_sigma hP'_len w] at hS; cases hS
      rw [tagH256_lookup_T hP'_len w] at hT; cases hT
      rw [tagH256_lookup_A hP'_len w] at hA; cases hA
      have hpc_next : pcBase + (tag87GatesRange limits 0 k).size +
          (segwitDropPool (2 * tag87GateDrops limits ik)).size +
          (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
            (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size + 1 =
          pcBase + (tag87GatesRange limits 0 (k + 1)).size := by
        rw [tag87GatesRange_succ_size_h256 limits hk9]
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
        rw [hpc_next, tagH256SepOffset_succ coms pub limits hk9,
          tag87GatesRange_succ_size_h256 limits hk9]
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
      obtain ⟨-, rfl⟩ := dropPoolH256_inv_gen (tag87GateDrops limits ik) hdrop
      rw [hdrop_eq] at hgate
      obtain ⟨Sigma, T, A, pk, hS, hT, hA, hpk, -, hokT, hokS, -, -, rfl⟩ :=
        (runs_starGate_iff hli.2.2.2.1 hli.2.2.2.2.1 hli.2.2.2.2.2).mp hgate
      have h2half : 2 * (tag87GatePool limits ik / 2) = tag87GatePool limits ik := by
        have := hli.2.1; omega
      rw [← h2half] at htail
      obtain ⟨-, rfl⟩ := dropPoolH256_inv_gen (tag87GatePool limits ik / 2) htail
      rw [h2half, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append] at hsep
      rw [runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))] at hsep
      simp only [List.map_cons, List.map_nil, evalOps_cons, evalOps_nil, Option.bind_eq_some_iff,
        Option.some.injEq, exists_eq_right, step_codesep_iff] at hsep
      obtain ⟨-, -, rfl⟩ := hsep
      rw [tagH256_lookup_sigma hP'_len w] at hS; cases hS
      rw [tagH256_lookup_T hP'_len w] at hT; cases hT
      rw [tagH256_lookup_A hP'_len w] at hA; cases hA
      have hpc_next : pcBase + (tag87GatesRange limits 0 8).size +
          (segwitDropPool (2 * tag87GateDrops limits ik)).size +
          (starGate (tag87GateSigmaFirst limits ik) (tag87GateDepthSigma limits ik)
            (tag87GateDepthT limits ik) (tag87GateDepthA limits ik)).size +
          (segwitDropPool (2 * (tag87GatePool limits ik / 2))).size + 1 =
          pcBase + (tag87GatesRange limits 0 9).size := by
        rw [h2half, tag87GatesRange_succ_size_h256 limits hk9]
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
        rw [hpc_next, tagH256SepOffset_succ coms pub limits hk9,
          tag87GatesRange_succ_size_h256 limits hk9]
        omega
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact hch j hj
        · obtain rfl : j = ik := Fin.ext hj
          exact ⟨P', pk, hP'_len, hP'_sz, hpk, hokT, hokS⟩
  have key := runs_concat_inv (ops := ops) (ver := .witnessV0) (script := script) hpar Inv hstep
    (mkSt (P0 ++ tag87WitAfterPick w) n pcBase 0) st'
    ⟨Nat.zero_le _, n, P0, by simp [hP0len], hP0sz,
      mkSt_eq rfl rfl (by rw [tag87GatesRange_zero_size_h256]; omega) (by simp [tagH256SepOffset]),
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hrun
  simp only [List.length_map, List.length_finRange] at key
  obtain ⟨_, n', P9, hP9, -, hst, hch⟩ := key
  simp only [show (9 : ℕ) ≠ 0 by omega, show ¬ (9 < 9) by omega, ↓reduceDIte] at hP9
  subst hP9
  exact ⟨⟨n', _, hst.trans (mkSt_eq rfl rfl rfl rfl)⟩, fun i => hch i i.isLt⟩

private theorem tagH256BelowAfterPick_classify (b : ℕ) (hb : b < 38) :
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

private theorem tagH256StLenAtSizePick_eq {limits : Fin 9 → ℕ} (hlim : Tag87LimitsValid limits)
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

/-- **Dead-zone `[64..=73]` exclusion & unique pubkey-slot classification at gate `i` for 32-byte
pool commitments:** 32-byte commitments fail `isValidPubkey` (`32 ≠ 33 ∧ 32 ≠ 65`), so
`OP_SIZE OP_PICK` must land strictly in `tag87BelowAfterPick` on a pubkey slot `slot : Tag87PkSlot`
at depth `9 ≤ |T_i| ≤ 63`. -/
theorem tagH256_gate_classify {coms : Fin 84 → ByteArray} {pub : ByteArray}
    {limits : Fin 9 → ℕ} (hlim : Tag87LimitsValid limits)
    {i : Fin 9} (hdz : tag87GateDeadZoneHits limits i = 0)
    {w : List ByteArray}
    (hraw : TagH256RawGateCheck ops script coms pub limits w i)
    (hhub : Tag87HubChecks ops script coms pub limits w) :
    ∃ slot : Tag87PkSlot, Tag87GateChecks ops script coms pub limits w i slot := by
  obtain ⟨P, pk, hPlen, hPsz, hpk, hokT, hokS⟩ := hraw
  rw [tagH256SepOffset_eq_tag87SepOffset] at hokT hokS
  obtain ⟨⟨rsvT, hderT⟩, hvalidPk⟩ := checkSig_true_parse hokT
  have hge9 : 9 ≤ (tag87WitT w i).size := parseStrictDER_size_ge hderT
  have hle73 : (tag87WitT w i).size ≤ 73 := parseStrictDER_size_le hderT
  set S_sp := tag87WitT w i ::
    (if tag87GateSigmaFirst limits i then tag87WitSigma w i :: (P ++ tag87WitAfterPick w)
     else P ++ tag87WitAfterPick w)
  have hstEq := tagH256StLenAtSizePick_eq hlim i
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
    have h32 : pk.size = 32 := hPsz pk hmemP
    have hfalse := isValidPubkey_eq_false_of_size_ne (by omega : pk.size ≠ 33) (by omega : pk.size ≠ 65)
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
  have hcls := tagH256BelowAfterPick_classify bottomIdx hbLt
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

end GateChecksH256

/-! ## Section 2: `tags-79-h256-turbo` All-18-Key & Matched-Key Secp256k1 Bounds -/

section AllKeysSecp79Turbo

/-- Peeling permutation placing `tags-79-h256-turbo` gates in sorted order `[58, 58, 59×7]`:
`π = ![0, 6, 1, 2, 3, 4, 5, 7, 8]`. -/
def tag79TurboSortedPerm : Fin 9 ≃ Fin 9 where
  toFun := ![0, 6, 1, 2, 3, 4, 5, 7, 8]
  invFun := ![0, 2, 3, 4, 5, 6, 1, 7, 8]
  left_inv := by decide
  right_inv := by decide

theorem tag79TurboD_comp_sortedPerm (k : Fin 9) :
    tag79TurboD (tag79TurboSortedPerm k) = PQSB.tags79TurboDSorted k := by
  fin_cases k <;> rfl

/-- Smith-optimal peeling permutation `π = ![8, 5, 4, 7, 3, 6, 2, 0, 1]` for the unconditional
all-18-key bound on `tags-79-h256-turbo`. -/
def tag79TurboAllKeysPerm : Fin 9 ≃ Fin 9 where
  toFun := ![8, 5, 4, 7, 3, 6, 2, 0, 1]
  invFun := ![7, 8, 6, 4, 2, 1, 5, 3, 0]
  left_inv := by decide
  right_inv := by decide

/-- Per-gate uniform-per-`z_9` upper bound `U_i` for `tags-79-h256-turbo` (`tag79TurboD`). -/
def tag79TurboAllKeysU (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth tag79TurboD i (.a i)
  4 * PQSB.Lmax (tag79TurboD i - 28) +
  4 * PQSB.Lmax (tag79TurboD i - 40) +
  (3 + 4 * PQSB.Lmax (diA - 40) +
    255 * 2 * (16 * (PQSB.secpP - PQSB.secpQ) + 3 * PQSB.Lmax ((diA - 7) / 2))) +
  ∑ j : Fin 9,
    if j ≠ i ∧ tag87SlotDepth tag79TurboD i (.b j) ≤ 63 then
      8 + 4 * PQSB.Lmax (tag87SlotDepth tag79TurboD i (.b j) - 40)
    else 0

/-- Per-gate non-uniform pair upper bound `E_i` for `tags-79-h256-turbo` (`tag79TurboD`). -/
def tag79TurboAllKeysE (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth tag79TurboD i (.a i)
  genOtherSecp (tag79TurboD i) +
  (16 * PQSB.KDc PQSB.secpQ diA + 48 * PQSB.JDc PQSB.secpQ (PQSB.secpP - PQSB.secpQ) diA) +
  ∑ j : Fin 9,
    if j ≠ i ∧ tag87SlotDepth tag79TurboD i (.b j) ≤ 63 then
      genOtherSecp (tag87SlotDepth tag79TurboD i (.b j))
    else 0

/-- Total 3-variable cross-key `A_j` (`j ≠ i`) numerator across all 72 pairs `(i, j)` for
`tags-79-h256-turbo`. -/
def tag79TurboAllKeysT : ℕ :=
  ∑ i : Fin 9, ∑ j : Fin 9,
    if j ≠ i then
      let d := tag87SlotDepth tag79TurboD i (.a j)
      (16 * PQSB.Lmax (d - 28) + 16 * PQSB.Lmax (d - 40) + genOtherSecp d) * PQSB.secpQ ^ 8
    else 0

/-- Total unconditional all-18-key secp256k1 numerator for `tags-79-h256-turbo` (`μ = 1`),
peeling in Smith-optimal order `![8, 5, 4, 7, 3, 6, 2, 0, 1]`. -/
def tag79TurboAllKeysNum : ℕ :=
  PQSB.secpQ * (∏ i : Fin 9, tag79TurboAllKeysU i) +
  (∑ k : Fin 9,
    (∏ m : Fin 9, if m < k then tag79TurboAllKeysU (tag79TurboAllKeysPerm m) else 1) *
    tag79TurboAllKeysE (tag79TurboAllKeysPerm k) * PQSB.secpQ ^ (8 - k.val)) +
  tag79TurboAllKeysT

set_option maxRecDepth 200000 in
/-- **Kernel-checked unconditional all-18-key density bracket for `tags-79-h256-turbo` (`μ = 1`):**
`2^(-78.855) < α < 2^(-78.854)` (exact `≈ 2^(-78.854311)` — main term `2^(-79.000)` +
exceptional peeling term `2^(-82.234)` + 3-variable cross-key term `2^(-98.085)`, covering ALL
18 pubkeys `{A_0..8, B_0..8}` at every gate and ALL 256 sighash bytes). -/
theorem tag79TurboAllKeys_target_78 :
    tag79TurboAllKeysNum ^ 1000 * 2 ^ 78854 < (PQSB.secpQ ^ 10) ^ 1000 ∧
    (PQSB.secpQ ^ 10) ^ 1000 < tag79TurboAllKeysNum ^ 1000 * 2 ^ 78855 := by decide +kernel

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- **Matched-key star-topology secp256k1 density bound for `tags-79-h256-turbo`:**
`card ≤ PQSB.arrNum 1 PQSB.tags79TurboDSorted`, hence `α^1000 * 2^78994 < 1`
(`α < 2^(-78.994)`). -/
theorem star9_matched_tags79Turbo_secp
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (s : Fin 84 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (G Tg : Finset (Fin 84)) (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1) :
    (univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
      ∃ f : Fin 9 → Fin 84, ∃ g : Fin 5 → Fin 84,
        PQSB.IsTag87Arrangement 84 G Tg f g ∧
        ∀ i : Fin 9, RelaxedAccepts C (tag79TurboD i) (s (f i)) yHub (yGate i)
          (z (Fin.last 9)) (z i.castSucc)).card
      ≤ PQSB.arrNum 1 PQSB.tags79TurboDSorted := by
  have hfr := C.fiber_r PQSB.secpQ_ne_two (by rw [hc, hr]; exact PQSB.secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, PQSB.neg_r_val C hr]; exact PQSB.secpR_ge.2
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have hD59 : ∀ i : Fin 9, tag79TurboD i ≤ 59 := by intro i; fin_cases i <;> decide
  have hL : ∀ i, 2 * Lmax (tag79TurboD i - 7 - derLen C.r.val) < PQSB.secpQ := by
    intro i; rw [hr, PQSB.derLen_secpR, he]; exact PQSB.two_Lmax_lt_secpQ (hD59 i)
  have h1 := star9_matched_gen C PQSB.secpQ_ne_two hfr hneg tag79TurboD hL tag79TurboSortedPerm
    s yHub yGate G Tg
  refine h1.trans ?_
  have h2 : PQSB.tag87ArrangementCount 84 G Tg *
      (PQSB.secpQ * (∏ i : Fin 9, 4 * Lmax (tag79TurboD i - 7 - derLen C.r.val)) +
        ∑ k : Fin 9,
          (∏ m : Fin 9, if m < k then 4 * Lmax (tag79TurboD (tag79TurboSortedPerm m) - 7 - derLen C.r.val) else 1) *
          excCount C (tag79TurboD (tag79TurboSortedPerm k)) * PQSB.secpQ ^ (8 - k.val))
      ≤ 1 * PQSB.arrNum 1 PQSB.tags79TurboDSorted := by
    apply Nat.mul_le_mul hA
    simp only [hr, PQSB.derLen_secpR, he, PQSB.excCount_secp C hr hc, tag79TurboD_comp_sortedPerm]
    have hprod_eq : (∏ i : Fin 9, 4 * Lmax (tag79TurboD i - 28)) =
        ∏ k : Fin 9, 4 * Lmax (PQSB.tags79TurboDSorted k - 28) :=
      (Fintype.prod_equiv tag79TurboSortedPerm
        (fun k => 4 * Lmax (PQSB.tags79TurboDSorted k - 28))
        (fun i => 4 * Lmax (tag79TurboD i - 28))
        (fun k => by rw [tag79TurboD_comp_sortedPerm])).symm
    rw [hprod_eq]
    unfold PQSB.arrNum PQSB.arrMain PQSB.arrExc
    apply Nat.add_le_add
    · rw [one_mul, mul_comm]
    · apply Finset.sum_le_sum
      intro k _
      have hdesc : 1 ≤ Nat.descFactorial 9 (k.val + 1) := by fin_cases k <;> decide
      have h1' : (∏ m : Fin 9, if m < k then 4 * Lmax (PQSB.tags79TurboDSorted m - 28) else 1) *
            PQSB.excNum (PQSB.tags79TurboDSorted k) * PQSB.secpQ ^ (8 - k.val)
          = 1 * (∏ m : Fin 9, if m < k then 4 * Lmax (PQSB.tags79TurboDSorted m - 28) else 1) *
            PQSB.excNum (PQSB.tags79TurboDSorted k) * PQSB.secpQ ^ (8 - k.val) := by ring
      rw [h1']
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdesc))
  simpa using h2

open scoped Classical in
/-- **Unconditional all-18-key secp256k1 density bound for `tags-79-h256-turbo`:**
`card ≤ tag79TurboAllKeysNum`, hence `α^1000 * 2^78854 < 1` (`α < 2^(-78.854)`). -/
theorem star9_allkeys_tags79Turbo_secp
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (s : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → s a ≠ s b ∧ s a ≠ -s b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (G Tg : Finset (Fin 84)) (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1) :
    (univ.filter (Star87AllKeysEvent C tag79TurboD s yHub yGate G Tg)).card
      ≤ tag79TurboAllKeysNum := by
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
  have hD59 : ∀ i : Fin 9, tag79TurboD i ≤ 59 := by intro i; fin_cases i <;> decide
  have hL : ∀ i : Fin 9, 2 * PQSB.Lmax (tag79TurboD i - 7 - derLen C.r.val) < PQSB.secpQ := by
    intro i; rw [he28]; exact PQSB.two_Lmax_lt_secpQ (hD59 i)
  have h1 := star9_allkeys_gen C PQSB.secpQ_ne_two hfr hneg tag79TurboD hL tag79TurboAllKeysPerm
    s hs_dist yHub yGate hdiff G Tg
  have hU_eq : ∀ i, star9AllKeysUGen C tag79TurboD i = tag79TurboAllKeysU i := fun i => by
    simp only [star9AllKeysUGen, tag79TurboAllKeysU, he28, he40, hc]
  have hE_eq : ∀ i, star9AllKeysEGen C tag79TurboD i = tag79TurboAllKeysE i := fun i => by
    simp only [star9AllKeysEGen, tag79TurboAllKeysE, genOtherSecp, hKD, hJD]
  have hT_eq : star9AllKeysTGen C tag79TurboD = tag79TurboAllKeysT := by
    simp only [star9AllKeysTGen, tag79TurboAllKeysT, genOtherSecp, he28, he40, hKD, hJD]
  simp only [hU_eq, hE_eq, hT_eq] at h1
  calc _ ≤ PQSB.tag87ArrangementCount 84 G Tg * tag79TurboAllKeysNum := h1
    _ ≤ 1 * tag79TurboAllKeysNum := Nat.mul_le_mul_right _ hA
    _ = tag79TurboAllKeysNum := one_mul _

/-- RO-averaged per-gate uniform upper bound `u_ro(i)` for `tags-79-h256-turbo`. -/
def tag79TurboAllKeysURO (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth tag79TurboD i (.a i)
  let uBase :=
    4 * PQSB.Lmax (tag79TurboD i - 28) +
    4 * PQSB.Lmax (tag79TurboD i - 40) +
    (3 + 4 * PQSB.Lmax (diA - 40) +
      255 * 2 * (16 * (PQSB.secpP - PQSB.secpQ) + 3 * PQSB.Lmax ((diA - 7) / 2))) +
    255 +
    ∑ j : Fin 9,
      if j ≠ i ∧ tag87SlotDepth tag79TurboD i (.b j) ≤ 63 then
        8 + 4 * PQSB.Lmax (tag87SlotDepth tag79TurboD i (.b j) - 40)
      else 0
  let eVne1 :=
    exc1Secp (tag79TurboD i) +
    ∑ j : Fin 9,
      if j ≠ i ∧ tag87SlotDepth tag79TurboD i (.b j) ≤ 63 then
        exc1Secp (tag87SlotDepth tag79TurboD i (.b j))
      else 0
  uBase * PQSB.secpQ + 255 * eVne1

/-- RO-averaged per-gate `v = 1, x ∉ {±r}` pair upper bound `e_ro(i)` for `tags-79-h256-turbo`. -/
def tag79TurboAllKeysERO (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth tag79TurboD i (.a i)
  exc1Secp (tag79TurboD i) + exc1Secp diA +
  ∑ j : Fin 9,
    if j ≠ i ∧ tag87SlotDepth tag79TurboD i (.b j) ≤ 63 then
      exc1Secp (tag87SlotDepth tag79TurboD i (.b j))
    else 0

/-- RO-averaged 3-variable cross-key `A_j` (`j ≠ i`) numerator for `tags-79-h256-turbo` peeled on
gate `g0 = 8`. -/
def tag79TurboAllKeysTRO : ℕ :=
  ∑ i : Fin 9, ∑ j : Fin 9,
    if j ≠ i then
      let d := tag87SlotDepth tag79TurboD i (.a j)
      let base := 16 * PQSB.Lmax (d - 28) + 16 * PQSB.Lmax (d - 40) + genOtherSecp d
      if i = tag79TurboAllKeysPerm 0 ∨ j = tag79TurboAllKeysPerm 0 then base * PQSB.secpQ ^ 17
      else base * tag79TurboAllKeysURO (tag79TurboAllKeysPerm 0) * PQSB.secpQ ^ 15
    else 0

/-- Total RO-averaged unconditional all-18-key numerator for `tags-79-h256-turbo` (divided by
`secpQ^19` after cancelling `(secpQ^255)^9`). -/
def tag79TurboAllKeysRONum : ℕ :=
  PQSB.secpQ * (∏ i : Fin 9, tag79TurboAllKeysURO i) +
  (∑ k : Fin 9,
    (∏ m : Fin 9, if m < k then tag79TurboAllKeysURO (tag79TurboAllKeysPerm m) else 1) *
    tag79TurboAllKeysERO (tag79TurboAllKeysPerm k) * PQSB.secpQ ^ (17 - 2 * k.val)) +
  tag79TurboAllKeysTRO

set_option maxRecDepth 200000 in
omit [Fact PQSB.secpQ.Prime] in
/-- Kernel-checked scaled bound for `tags-79-h256-turbo` RO-averaged all-18-key numerator:
`tag79TurboAllKeysRONum / secpQ^19 < 2148375030 / 2^110 ≈ 2^(-78.999401)`. -/
theorem tag79TurboAllKeysRO_scaled :
    tag79TurboAllKeysRONum * 2 ^ 110 < 2148375030 * PQSB.secpQ ^ 19 := by decide +kernel

set_option maxRecDepth 200000 in
omit [Fact PQSB.secpQ.Prime] in
/-- Kernel-checked bit-security certificates for `tags-79-h256-turbo` RO-averaged bound:
`< 2^(-78.999)` (`α^1000 * 2^78999 < 1`) and `< 2^(-78.9994)` (`α^10000 * 2^789994 < 1`). -/
theorem tag79TurboAllKeysRO_target_78 :
    2148375030 ^ 1000 * 2 ^ 78999 < (2 ^ 110) ^ 1000 ∧
    2148375030 ^ 10000 * 2 ^ 789994 < (2 ^ 110) ^ 10000 := by decide +kernel

omit [Fact PQSB.secpQ.Prime] in
theorem tag79TurboAllKeysRO_ratio_lt :
    ((tag79TurboAllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ 1000 * 2 ^ 78999 < 1 ∧
    ((tag79TurboAllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ 10000 * 2 ^ 789994 < 1 := by
  have hD : 0 < PQSB.secpQ ^ 19 := pow_pos PQSB.secpQ_pos 19
  have hcast : ((PQSB.secpQ ^ 19 : ℕ) : ℚ) = (PQSB.secpQ : ℚ) ^ 19 := by push_cast; rfl
  rw [← hcast]
  exact ⟨ratio_pow_lt_one_of_scaled hD (by decide) tag79TurboAllKeysRO_scaled tag79TurboAllKeysRO_target_78.1,
         ratio_pow_lt_one_of_scaled hD (by decide) tag79TurboAllKeysRO_scaled tag79TurboAllKeysRO_target_78.2⟩

open scoped Classical in
/-- **RO-averaged unconditional all-18-key secp256k1 density bound for `tags-79-h256-turbo`**
(NO `hdiff` hypothesis): tightens `2^(-78.854)` to `< 2^(-78.9994)` on the exact unchanged
shipped script. -/
theorem star9_allkeys_tags79Turbo_ro_secp
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (s : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → s a ≠ s b ∧ s a ≠ -s b)
    (yHub : Fin 256 → ZMod PQSB.secpQ)
    (G Tg : Finset (Fin 84)) (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1) :
    (univ.filter (Star87AllKeysROEvent C tag79TurboD s yHub G Tg)).card
      ≤ tag79TurboAllKeysRONum * (PQSB.secpQ ^ 255) ^ 9 := by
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
  have hD59 : ∀ i : Fin 9, tag79TurboD i ≤ 59 := by intro i; fin_cases i <;> decide
  have hL : ∀ i : Fin 9, 2 * PQSB.Lmax (tag79TurboD i - 7 - derLen C.r.val) < PQSB.secpQ := by
    intro i; rw [he28]; exact PQSB.two_Lmax_lt_secpQ (hD59 i)
  have h1 := star9_allkeys_ro_gen C PQSB.secpQ_ne_two hfr hneg tag79TurboD hL tag79TurboAllKeysPerm
    s hs_dist yHub G Tg
  have hU_eq : ∀ i, star9AllKeysUROGen C tag79TurboD i = tag79TurboAllKeysURO i := fun i => by
    simp only [star9AllKeysUROGen, tag79TurboAllKeysURO, exc1Secp, he28, he40, hc, hKD, hJD]
  have hE_eq : ∀ i, star9AllKeysEROGen C tag79TurboD i = tag79TurboAllKeysERO i := fun i => by
    simp only [star9AllKeysEROGen, tag79TurboAllKeysERO, exc1Secp, hc, hKD, hJD]
  have hT_eq : star9AllKeysTROGen C tag79TurboD (tag79TurboAllKeysPerm 0) = tag79TurboAllKeysTRO := by
    simp only [star9AllKeysTROGen, tag79TurboAllKeysTRO, genOtherSecp, he28, he40, hc, hKD, hJD, hU_eq]
  simp only [hU_eq, hE_eq, hT_eq] at h1
  calc _ ≤ PQSB.tag87ArrangementCount 84 G Tg * (tag79TurboAllKeysRONum * (PQSB.secpQ ^ 255) ^ 9) := h1
    _ ≤ 1 * (tag79TurboAllKeysRONum * (PQSB.secpQ ^ 255) ^ 9) := Nat.mul_le_mul_right _ hA
    _ = tag79TurboAllKeysRONum * (PQSB.secpQ ^ 255) ^ 9 := one_mul _

end AllKeysSecp79Turbo

/-! ## Section 2b: `tags-87-h256` All-18-Key & Matched-Key Secp256k1 Bounds -/

section AllKeysSecp87H256

/-- Peeling permutation placing `tags-87-h256` gates in sorted order `[58, 58, 58, 59×6]`:
`π = ![0, 6, 8, 1, 2, 3, 4, 5, 7]`. -/
def tag87H256SortedPerm : Fin 9 ≃ Fin 9 where
  toFun := ![0, 6, 8, 1, 2, 3, 4, 5, 7]
  invFun := ![0, 3, 4, 5, 6, 7, 1, 8, 2]
  left_inv := by decide
  right_inv := by decide

theorem tag87H256D_comp_sortedPerm (k : Fin 9) :
    tag87H256D (tag87H256SortedPerm k) = PQSB.tags87H256DSorted k := by
  fin_cases k <;> rfl

/-- Smith-optimal peeling permutation `π = ![8, 5, 4, 7, 3, 6, 2, 0, 1]` for the unconditional
all-18-key bound on `tags-87-h256` (`tag87H256D = [58, 59×5, 58, 59, 58]`). Placing `d_8 = 58` at
gate 8 (zero pubkeys below `B_8`) lifts `E_8 / q^2` to `2^(-90.197)` and the entire vault from
`82.183 b` to `86.8436 b` (`+4.66 b` free). -/
def tag87H256AllKeysPerm : Fin 9 ≃ Fin 9 where
  toFun := ![8, 5, 4, 7, 3, 6, 2, 0, 1]
  invFun := ![7, 8, 6, 4, 2, 1, 5, 3, 0]
  left_inv := by decide
  right_inv := by decide

/-- Per-gate uniform-per-`z_9` upper bound `U_i` for `tags-87-h256` (`tag87H256D`). -/
def tag87H256AllKeysU (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth tag87H256D i (.a i)
  4 * PQSB.Lmax (tag87H256D i - 28) +
  4 * PQSB.Lmax (tag87H256D i - 40) +
  (3 + 4 * PQSB.Lmax (diA - 40) +
    255 * 2 * (16 * (PQSB.secpP - PQSB.secpQ) + 3 * PQSB.Lmax ((diA - 7) / 2))) +
  ∑ j : Fin 9,
    if j ≠ i ∧ tag87SlotDepth tag87H256D i (.b j) ≤ 63 then
      8 + 4 * PQSB.Lmax (tag87SlotDepth tag87H256D i (.b j) - 40)
    else 0

/-- Per-gate non-uniform pair upper bound `E_i` for `tags-87-h256` (`tag87H256D`). -/
def tag87H256AllKeysE (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth tag87H256D i (.a i)
  genOtherSecp (tag87H256D i) +
  (16 * PQSB.KDc PQSB.secpQ diA + 48 * PQSB.JDc PQSB.secpQ (PQSB.secpP - PQSB.secpQ) diA) +
  ∑ j : Fin 9,
    if j ≠ i ∧ tag87SlotDepth tag87H256D i (.b j) ≤ 63 then
      genOtherSecp (tag87SlotDepth tag87H256D i (.b j))
    else 0

/-- Total 3-variable cross-key `A_j` (`j ≠ i`) numerator across all 72 pairs `(i, j)` for
`tags-87-h256` (`tag87H256D`). -/
def tag87H256AllKeysT : ℕ :=
  ∑ i : Fin 9, ∑ j : Fin 9,
    if j ≠ i then
      let d := tag87SlotDepth tag87H256D i (.a j)
      (16 * PQSB.Lmax (d - 28) + 16 * PQSB.Lmax (d - 40) + genOtherSecp d) * PQSB.secpQ ^ 8
    else 0

/-- Total unconditional all-18-key secp256k1 numerator for `tags-87-h256` (`μ = 1`),
peeling in Smith-optimal order `![8, 5, 4, 7, 3, 6, 2, 0, 1]`. -/
def tag87H256AllKeysNum : ℕ :=
  PQSB.secpQ * (∏ i : Fin 9, tag87H256AllKeysU i) +
  (∑ k : Fin 9,
    (∏ m : Fin 9, if m < k then tag87H256AllKeysU (tag87H256AllKeysPerm m) else 1) *
    tag87H256AllKeysE (tag87H256AllKeysPerm k) * PQSB.secpQ ^ (8 - k.val)) +
  tag87H256AllKeysT

set_option maxRecDepth 200000 in
/-- **Kernel-checked unconditional all-18-key density bracket for `tags-87-h256` (`μ = 1`):**
`2^(-86.844) < α < 2^(-86.843)` (exact `≈ 2^(-86.843604)` — main term `2^(-87.000)` +
exceptional peeling term `2^(-90.132)` + 3-variable cross-key term `2^(-98.085)`, covering ALL
18 pubkeys `{A_0..8, B_0..8}` at every gate and ALL 256 sighash bytes). -/
theorem tag87H256AllKeys_target_86 :
    tag87H256AllKeysNum ^ 1000 * 2 ^ 86843 < (PQSB.secpQ ^ 10) ^ 1000 ∧
    (PQSB.secpQ ^ 10) ^ 1000 < tag87H256AllKeysNum ^ 1000 * 2 ^ 86844 := by decide +kernel

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- **Matched-key star-topology secp256k1 density bound for `tags-87-h256`:**
`card ≤ PQSB.tags87H256MatchedNum`, hence `α^1000 * 2^86850 < 1` (`α < 2^(-86.850)`). -/
theorem star9_matched_tags87H256_secp
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (s : Fin 84 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (G Tg : Finset (Fin 84)) (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1) :
    (univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
      ∃ f : Fin 9 → Fin 84, ∃ g : Fin 5 → Fin 84,
        PQSB.IsTag87Arrangement 84 G Tg f g ∧
        ∀ i : Fin 9, RelaxedAccepts C (tag87H256D i) (s (f i)) yHub (yGate i)
          (z (Fin.last 9)) (z i.castSucc)).card
      ≤ PQSB.tags87H256MatchedNum := by
  have hfr := C.fiber_r PQSB.secpQ_ne_two (by rw [hc, hr]; exact PQSB.secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, PQSB.neg_r_val C hr]; exact PQSB.secpR_ge.2
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have hD59 : ∀ i : Fin 9, tag87H256D i ≤ 59 := by intro i; fin_cases i <;> decide
  have hL : ∀ i, 2 * Lmax (tag87H256D i - 7 - derLen C.r.val) < PQSB.secpQ := by
    intro i; rw [hr, PQSB.derLen_secpR, he]; exact PQSB.two_Lmax_lt_secpQ (hD59 i)
  have h1 := star9_matched_gen C PQSB.secpQ_ne_two hfr hneg tag87H256D hL tag87H256SortedPerm
    s yHub yGate G Tg
  refine h1.trans ?_
  have hprod_eq : (∏ i : Fin 9, 4 * Lmax (tag87H256D i - 28)) =
      ∏ k : Fin 9, 4 * Lmax (PQSB.tags87H256DSorted k - 28) :=
    (Fintype.prod_equiv tag87H256SortedPerm
      (fun k => 4 * Lmax (PQSB.tags87H256DSorted k - 28))
      (fun i => 4 * Lmax (tag87H256D i - 28))
      (fun k => by rw [tag87H256D_comp_sortedPerm])).symm
  have h2 : PQSB.tag87ArrangementCount 84 G Tg *
      (PQSB.secpQ * (∏ i : Fin 9, 4 * Lmax (tag87H256D i - 7 - derLen C.r.val)) +
        ∑ k : Fin 9,
          (∏ m : Fin 9, if m < k then 4 * Lmax (tag87H256D (tag87H256SortedPerm m) - 7 - derLen C.r.val) else 1) *
          excCount C (tag87H256D (tag87H256SortedPerm k)) * PQSB.secpQ ^ (8 - k.val))
      ≤ 1 * PQSB.tags87H256MatchedNum := by
    apply Nat.mul_le_mul hA
    simp only [hr, PQSB.derLen_secpR, he, PQSB.excCount_secp C hr hc, tag87H256D_comp_sortedPerm,
      hprod_eq]
    exact le_rfl
  simpa using h2

open scoped Classical in
/-- **Unconditional all-18-key secp256k1 density bound for `tags-87-h256`:**
`card ≤ tag87H256AllKeysNum`, hence `α^1000 * 2^86843 < 1` (`α < 2^(-86.843)`). -/
theorem star9_allkeys_tags87H256_secp
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (s : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → s a ≠ s b ∧ s a ≠ -s b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (G Tg : Finset (Fin 84)) (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1) :
    (univ.filter (Star87AllKeysEvent C tag87H256D s yHub yGate G Tg)).card
      ≤ tag87H256AllKeysNum := by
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
  have hD59 : ∀ i : Fin 9, tag87H256D i ≤ 59 := by intro i; fin_cases i <;> decide
  have hL : ∀ i : Fin 9, 2 * PQSB.Lmax (tag87H256D i - 7 - derLen C.r.val) < PQSB.secpQ := by
    intro i; rw [he28]; exact PQSB.two_Lmax_lt_secpQ (hD59 i)
  have h1 := star9_allkeys_gen C PQSB.secpQ_ne_two hfr hneg tag87H256D hL tag87H256AllKeysPerm
    s hs_dist yHub yGate hdiff G Tg
  have hU_eq : ∀ i, star9AllKeysUGen C tag87H256D i = tag87H256AllKeysU i := fun i => by
    simp only [star9AllKeysUGen, tag87H256AllKeysU, he28, he40, hc]
  have hE_eq : ∀ i, star9AllKeysEGen C tag87H256D i = tag87H256AllKeysE i := fun i => by
    simp only [star9AllKeysEGen, tag87H256AllKeysE, genOtherSecp, hKD, hJD]
  have hT_eq : star9AllKeysTGen C tag87H256D = tag87H256AllKeysT := by
    simp only [star9AllKeysTGen, tag87H256AllKeysT, genOtherSecp, he28, he40, hKD, hJD]
  simp only [hU_eq, hE_eq, hT_eq] at h1
  calc _ ≤ PQSB.tag87ArrangementCount 84 G Tg * tag87H256AllKeysNum := h1
    _ ≤ 1 * tag87H256AllKeysNum := Nat.mul_le_mul_right _ hA
    _ = tag87H256AllKeysNum := one_mul _

/-- RO-averaged per-gate uniform upper bound `u_ro(i)` for `tags-87-h256`. -/
def tag87H256AllKeysURO (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth tag87H256D i (.a i)
  let uBase :=
    4 * PQSB.Lmax (tag87H256D i - 28) +
    4 * PQSB.Lmax (tag87H256D i - 40) +
    (3 + 4 * PQSB.Lmax (diA - 40) +
      255 * 2 * (16 * (PQSB.secpP - PQSB.secpQ) + 3 * PQSB.Lmax ((diA - 7) / 2))) +
    255 +
    ∑ j : Fin 9,
      if j ≠ i ∧ tag87SlotDepth tag87H256D i (.b j) ≤ 63 then
        8 + 4 * PQSB.Lmax (tag87SlotDepth tag87H256D i (.b j) - 40)
      else 0
  let eVne1 :=
    exc1Secp (tag87H256D i) +
    ∑ j : Fin 9,
      if j ≠ i ∧ tag87SlotDepth tag87H256D i (.b j) ≤ 63 then
        exc1Secp (tag87SlotDepth tag87H256D i (.b j))
      else 0
  uBase * PQSB.secpQ + 255 * eVne1

/-- RO-averaged per-gate `v = 1, x ∉ {±r}` pair upper bound `e_ro(i)` for `tags-87-h256`. -/
def tag87H256AllKeysERO (i : Fin 9) : ℕ :=
  let diA := tag87SlotDepth tag87H256D i (.a i)
  exc1Secp (tag87H256D i) + exc1Secp diA +
  ∑ j : Fin 9,
    if j ≠ i ∧ tag87SlotDepth tag87H256D i (.b j) ≤ 63 then
      exc1Secp (tag87SlotDepth tag87H256D i (.b j))
    else 0

/-- RO-averaged 3-variable cross-key `A_j` (`j ≠ i`) numerator for `tags-87-h256` peeled on
gate `g0 = 8`. -/
def tag87H256AllKeysTRO : ℕ :=
  ∑ i : Fin 9, ∑ j : Fin 9,
    if j ≠ i then
      let d := tag87SlotDepth tag87H256D i (.a j)
      let base := 16 * PQSB.Lmax (d - 28) + 16 * PQSB.Lmax (d - 40) + genOtherSecp d
      if i = tag87H256AllKeysPerm 0 ∨ j = tag87H256AllKeysPerm 0 then base * PQSB.secpQ ^ 17
      else base * tag87H256AllKeysURO (tag87H256AllKeysPerm 0) * PQSB.secpQ ^ 15
    else 0

/-- Total RO-averaged unconditional all-18-key numerator for `tags-87-h256` (divided by `secpQ^19`
after cancelling `(secpQ^255)^9`). -/
def tag87H256AllKeysRONum : ℕ :=
  PQSB.secpQ * (∏ i : Fin 9, tag87H256AllKeysURO i) +
  (∑ k : Fin 9,
    (∏ m : Fin 9, if m < k then tag87H256AllKeysURO (tag87H256AllKeysPerm m) else 1) *
    tag87H256AllKeysERO (tag87H256AllKeysPerm k) * PQSB.secpQ ^ (17 - 2 * k.val)) +
  tag87H256AllKeysTRO

set_option maxRecDepth 200000 in
omit [Fact PQSB.secpQ.Prime] in
/-- Kernel-checked scaled bound for `tags-87-h256` RO-averaged all-18-key numerator:
`tag87H256AllKeysRONum / secpQ^19 < 8392345 / 2^110 ≈ 2^(-86.999357)`. -/
theorem tag87H256AllKeysRO_scaled :
    tag87H256AllKeysRONum * 2 ^ 110 < 8392345 * PQSB.secpQ ^ 19 := by decide +kernel

set_option maxRecDepth 200000 in
omit [Fact PQSB.secpQ.Prime] in
/-- Kernel-checked bit-security certificates for `tags-87-h256` RO-averaged bound:
`< 2^(-86.999)` (`α^1000 * 2^86999 < 1`) and `< 2^(-86.9993)` (`α^10000 * 2^869993 < 1`). -/
theorem tag87H256AllKeysRO_target_86 :
    8392345 ^ 1000 * 2 ^ 86999 < (2 ^ 110) ^ 1000 ∧
    8392345 ^ 10000 * 2 ^ 869993 < (2 ^ 110) ^ 10000 := by decide +kernel

omit [Fact PQSB.secpQ.Prime] in
theorem tag87H256AllKeysRO_ratio_lt :
    ((tag87H256AllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ 1000 * 2 ^ 86999 < 1 ∧
    ((tag87H256AllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ 10000 * 2 ^ 869993 < 1 := by
  have hD : 0 < PQSB.secpQ ^ 19 := pow_pos PQSB.secpQ_pos 19
  have hcast : ((PQSB.secpQ ^ 19 : ℕ) : ℚ) = (PQSB.secpQ : ℚ) ^ 19 := by push_cast; rfl
  rw [← hcast]
  exact ⟨ratio_pow_lt_one_of_scaled hD (by decide) tag87H256AllKeysRO_scaled tag87H256AllKeysRO_target_86.1,
         ratio_pow_lt_one_of_scaled hD (by decide) tag87H256AllKeysRO_scaled tag87H256AllKeysRO_target_86.2⟩

open scoped Classical in
/-- **RO-averaged unconditional all-18-key secp256k1 density bound for `tags-87-h256`**
(NO `hdiff` hypothesis): tightens `2^(-86.843)` to `< 2^(-86.9993)` on the exact unchanged
shipped script. -/
theorem star9_allkeys_tags87H256_ro_secp
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (s : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → s a ≠ s b ∧ s a ≠ -s b)
    (yHub : Fin 256 → ZMod PQSB.secpQ)
    (G Tg : Finset (Fin 84)) (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1) :
    (univ.filter (Star87AllKeysROEvent C tag87H256D s yHub G Tg)).card
      ≤ tag87H256AllKeysRONum * (PQSB.secpQ ^ 255) ^ 9 := by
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
  have hD59 : ∀ i : Fin 9, tag87H256D i ≤ 59 := by intro i; fin_cases i <;> decide
  have hL : ∀ i : Fin 9, 2 * PQSB.Lmax (tag87H256D i - 7 - derLen C.r.val) < PQSB.secpQ := by
    intro i; rw [he28]; exact PQSB.two_Lmax_lt_secpQ (hD59 i)
  have h1 := star9_allkeys_ro_gen C PQSB.secpQ_ne_two hfr hneg tag87H256D hL tag87H256AllKeysPerm
    s hs_dist yHub G Tg
  have hU_eq : ∀ i, star9AllKeysUROGen C tag87H256D i = tag87H256AllKeysURO i := fun i => by
    simp only [star9AllKeysUROGen, tag87H256AllKeysURO, exc1Secp, he28, he40, hc, hKD, hJD]
  have hE_eq : ∀ i, star9AllKeysEROGen C tag87H256D i = tag87H256AllKeysERO i := fun i => by
    simp only [star9AllKeysEROGen, tag87H256AllKeysERO, exc1Secp, hc, hKD, hJD]
  have hT_eq : star9AllKeysTROGen C tag87H256D (tag87H256AllKeysPerm 0) = tag87H256AllKeysTRO := by
    simp only [star9AllKeysTROGen, tag87H256AllKeysTRO, genOtherSecp, he28, he40, hc, hKD, hJD, hU_eq]
  simp only [hU_eq, hE_eq, hT_eq] at h1
  calc _ ≤ PQSB.tag87ArrangementCount 84 G Tg * (tag87H256AllKeysRONum * (PQSB.secpQ ^ 255) ^ 9) := h1
    _ ≤ 1 * (tag87H256AllKeysRONum * (PQSB.secpQ ^ 255) ^ 9) := Nat.mul_le_mul_right _ hA
    _ = tag87H256AllKeysRONum * (PQSB.secpQ ^ 255) ^ 9 := one_mul _

end AllKeysSecp87H256

/-! ## Section 3: Layer 1 — Arbitrary Witness Extraction (Zero Hash Assumptions) -/

/-- **What an accepted spend of `tagH256Script` proves about its witness `w`** without any hash
collision or preimage assumption (`OP_HASH256` opening checks, `OP_SHA256` tag checks). -/
structure TagH256Extracted {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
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
  sigma_commit       : ∀ i : Fin 9, ops.hash256 (tag87WitSigma w i) = coms (c.es i)
  tag_commit         : ∀ k : Fin 5, ops.sha256 (tag87WitTag w k) = coms (c.tags k)
  m15_ok             : decodeNum (tag87WitM15 w) = some 15
  dummy_empty        : (tag87WitDummy w).size = 0
  pad_true           : castToBool pad = true
  owner_ecv          : ∃ (P : E) (rO sO : ℕ) (vO : Fin 256),
    decodePt pub = some P ∧
    parseStrictDER (tag87WitOwnerSig w) = some (rO, sO, vO) ∧
    0 < rO ∧ rO < q ∧ 0 < sO ∧ sO < q ∧
    ECV C.G C.xc P
      (dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits 0) vO)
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
          (dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits i.castSucc) (vS i))
          (rS i : ZMod q) (sS i : ZMod q) ∧
        ECV C.G C.xc (B i)
          (dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits (Fin.last 9)) (vS i))
          (rS i : ZMod q) (sS i : ZMod q) ∧
        ECV C.G C.xc (A i)
          (dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits (Fin.last 9)) (vT i))
          (xT i : ZMod q) (tT i : ZMod q) ∧
        ECV C.G C.xc (match c.pkSlot i with | .a j => A j | .b j => B j)
          (dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits i.castSucc) (vT i))
          (xT i : ZMod q) (tT i : ZMod q)

section Layer1_H256

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- **Layer 1 extraction for `tagH256Script`.** -/
theorem tagH256_accept_extract_of_pick
    (hpick : TagH256PickSound)
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (hspec : CryptoSpec ops C dig decodePt)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (w : List ByteArray)
    (hacc : evalSegwitV0 ops (tagH256Script coms pub pad limits) w = true) :
    ∃ c : Tag87Cert, TagH256Extracted ops C dig decodePt coms pub pad limits w c := by
  set sc := tagH256Script coms pub pad limits
  obtain ⟨hwlen, hown, es, tags, nums, rest, st4, st5, top, hpool, hrestLen, hnums, hSigCom,
    hTagCom, hgates, hhubRun, hstk5, htop5⟩ :=
    hpick ops coms pub pad limits w hspec.sha256_size hc hpub hpad hlim hacc
  have hP0sz : ∀ x ∈ rest.map coms, x.size = 32 := by
    intro x hx; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact hc j
  obtain ⟨⟨n4, pc4, rfl⟩, hrawGates⟩ :=
    tagH256_gates_inv_raw hlim (by rw [List.length_map, hrestLen]) hP0sz hgates
  rw [tagH256SepOffset_eq_tag87SepOffset] at hhubRun
  obtain ⟨hhub, -, hpadTrue, -⟩ := tag87_hub_inv hpad hhubRun hstk5 htop5
  have hslot_ex : ∀ i : Fin 9,
      ∃ slot : Tag87PkSlot, Tag87GateChecks ops sc coms pub limits w i slot :=
    fun i => tagH256_gate_classify hlim (hdz i) (hrawGates i) hhub
  choose pkSlot hgateChecks using hslot_ex
  have hcode : ∀ (k : Fin 10) (sig : ByteArray),
      singleSigScriptCode .witnessV0 sc (tagH256SepOffset coms pub limits k) sig =
        tagH256CodeAfterSep coms pub pad limits k :=
    fun k _ => tagH256Script_extract_sep coms pub pad limits k
  have hcode' : ∀ (k : Fin 10),
      sc.extract (tag87SepOffset coms pub limits k) sc.size =
        tagH256CodeAfterSep coms pub pad limits k :=
    fun k => by
      rw [← tagH256SepOffset_eq_tag87SepOffset]
      exact tagH256Script_extract_sep coms pub pad limits k
  rw [show (0 : ℕ) = tagH256SepOffset coms pub limits 0 from rfl, hcode 0] at hown
  obtain ⟨rO, sO, vO, hpO, -, hrO0, hrOq, hsO0, hsOq, PO, hPO, eOwn⟩ :=
    checkSig_eq_some_true hspec hown
  have hhubDec : ∀ i : Fin 9,
      ∃ (Ai Bi : E) (rSi sSi : ℕ) (vSi : Fin 256) (xTi tTi : ℕ) (vTi : Fin 256),
        decodePt (tag87WitA w i) = some Ai ∧ decodePt (tag87WitB w i) = some Bi ∧
        parseStrictDER (tag87WitSigma w i) = some (rSi, sSi, vSi) ∧
        parseStrictDER (tag87WitT w i) = some (xTi, tTi, vTi) ∧
        0 < rSi ∧ rSi < q ∧ 0 < sSi ∧ sSi < q ∧
        0 < xTi ∧ xTi < q ∧ 0 < tTi ∧ tTi < q ∧
        ECV C.G C.xc Ai (dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits (Fin.last 9)) vTi)
          (xTi : ZMod q) (tTi : ZMod q) ∧
        ECV C.G C.xc Bi (dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits (Fin.last 9)) vSi)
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

end Layer1_H256

/-! ## Section 4: Layer 2 — Star & All-18-Key Density Bounds -/

section Layer2_H256

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

theorem tagH256_extracted_counted_allkeys
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (z : Fin 10 → ZMod q)
    (hz : ∀ k : Fin 10, dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits k) 1 = z k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits (Fin.last 9)) v = yHub v)
    (hyGate : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits i.castSucc) v = yGate i v)
    (w : List ByteArray) (c : Tag87Cert)
    (he : TagH256Extracted ops C dig decodePt coms pub pad limits w c)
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
      dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits (Fin.last 9)) v =
        PQSB.dig yHub v (z (Fin.last 9)) := by
    intro v
    by_cases hv : v = 1
    · subst hv; rw [hz, PQSB.dig, ite_eq_left rfl]
    · rw [hyHub v hv, PQSB.dig, ite_eq_right hv]
  have hdigGate : ∀ (i : Fin 9) (v : Fin 256),
      dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits i.castSucc) v =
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

theorem tagH256_extracted_counted_matched
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (z : Fin 10 → ZMod q)
    (hz : ∀ k : Fin 10, dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits k) 1 = z k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits (Fin.last 9)) v = yHub v)
    (hyGate : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits i.castSucc) v = yGate i v)
    (w : List ByteArray) (c : Tag87Cert)
    (he : TagH256Extracted ops C dig decodePt coms pub pad limits w c)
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

/-- Universal binding-run event for `tagH256Script`. -/
def TagH256BindingRun (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (G Tg : Finset (Fin 84)) (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (z : Fin 10 → ZMod q) : Prop :=
  ∃ (ops : CryptoOps) (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E) (w : List ByteArray),
    CryptoSpec ops C dig decodePt ∧
    (∀ k : Fin 10, dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits k) 1 = z k) ∧
    (∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits (Fin.last 9)) v = yHub v) ∧
    (∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits i.castSucc) v = yGate i v) ∧
    evalSegwitV0 ops (tagH256Script coms pub pad limits) w = true ∧
    ∀ c : Tag87Cert, TagH256Extracted ops C dig decodePt coms pub pad limits w c →
      Tag87OpeningBound C G Tg sPool w c

/-- Matched-key binding-run event for `tagH256Script`. -/
def TagH256MatchedBindingRun (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (G Tg : Finset (Fin 84)) (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q)
    (z : Fin 10 → ZMod q) : Prop :=
  ∃ (ops : CryptoOps) (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E) (w : List ByteArray),
    CryptoSpec ops C dig decodePt ∧
    (∀ k : Fin 10, dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits k) 1 = z k) ∧
    (∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits (Fin.last 9)) v = yHub v) ∧
    (∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tagH256CodeAfterSep coms pub pad limits i.castSucc) v = yGate i v) ∧
    evalSegwitV0 ops (tagH256Script coms pub pad limits) w = true ∧
    ∀ c : Tag87Cert, TagH256Extracted ops C dig decodePt coms pub pad limits w c →
      Tag87OpeningBound C G Tg sPool w c ∧ (∀ i : Fin 9, c.pkSlot i = .b i)

open scoped Classical in
theorem tagH256_accept_event_subset_of_binding (hpick : TagH256PickSound)
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        TagH256BindingRun C coms pub pad limits G Tg sPool yHub yGate z) ⊆
      Finset.univ.filter (Star87AllKeysEvent C limits sPool yHub yGate G Tg) := by
  intro z hz
  rw [Finset.mem_filter] at hz ⊢
  obtain ⟨-, ops, dig, decodePt, w, hspec, hzd, hyH, hyG, hacc, hall⟩ := hz
  obtain ⟨c, hext⟩ := tagH256_accept_extract_of_pick hpick ops C dig decodePt hspec coms pub pad limits
    hc hpub hpad hlim hdz w hacc
  exact ⟨Finset.mem_univ _,
    tagH256_extracted_counted_allkeys ops C dig decodePt coms pub pad limits G Tg hGcard
      sPool yHub yGate z hzd hyH hyG w c hext (hall c hext)⟩

open scoped Classical in
theorem tagH256_matched_event_subset_of_binding (hpick : TagH256PickSound)
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) (yGate : Fin 9 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        TagH256MatchedBindingRun C coms pub pad limits G Tg sPool yHub yGate z) ⊆
      Finset.univ.filter fun z : Fin 10 → ZMod q =>
        ∃ f : Fin 9 → Fin 84, ∃ g : Fin 5 → Fin 84,
          PQSB.IsTag87Arrangement 84 G Tg f g ∧
          ∀ i : Fin 9, PQSB.RelaxedAccepts C (limits i) (sPool (f i)) yHub (yGate i)
            (z (Fin.last 9)) (z i.castSucc) := by
  intro z hz
  rw [Finset.mem_filter] at hz ⊢
  obtain ⟨-, ops, dig, decodePt, w, hspec, hzd, hyH, hyG, hacc, hall⟩ := hz
  obtain ⟨c, hext⟩ := tagH256_accept_extract_of_pick hpick ops C dig decodePt hspec coms pub pad limits
    hc hpub hpad hlim hdz w hacc
  obtain ⟨hbind, hmatch⟩ := hall c hext
  exact ⟨Finset.mem_univ _, c.es, c.tags,
    tagH256_extracted_counted_matched ops C dig decodePt coms pub pad limits G Tg hGcard
      sPool yHub yGate z hzd hyH hyG w c hext hbind hmatch⟩

open scoped Classical in
theorem tagH256_context_accept_event_subset (hpick : TagH256PickSound)
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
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
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad limits k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad limits (Fin.last 9)) v = yHub v)
    (hyGate : ∀ z (i : Fin 9) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad limits i.castSucc) v = yGate i v)
    (Bad : (Fin 10 → ZMod q) → Prop)
    (hbad : ∀ z w c,
      TagH256Extracted (opsOf z) C (digOf z) (decOf z) coms pub pad limits w c →
      Tag87OpeningBound C G Tg sPool w c ∨ Bad z) :
    (Finset.univ.filter fun z : Fin 10 → ZMod q =>
        (∃ w, evalSegwitV0 (opsOf z) (tagH256Script coms pub pad limits) w = true) ∧
          ¬ Bad z) ⊆
      Finset.univ.filter (Star87AllKeysEvent C limits sPool yHub yGate G Tg) := by
  intro z hmem
  rw [Finset.mem_filter] at hmem ⊢
  obtain ⟨-, ⟨w, hacc⟩, hnbad⟩ := hmem
  obtain ⟨c, hext⟩ := tagH256_accept_extract_of_pick hpick (opsOf z) C (digOf z) (decOf z) (hspec z)
    coms pub pad limits hc hpub hpad hlim hdz w hacc
  have hbind := (hbad z w c hext).resolve_right hnbad
  exact ⟨Finset.mem_univ _,
    tagH256_extracted_counted_allkeys (opsOf z) C (digOf z) (decOf z) coms pub pad limits
      G Tg hGcard sPool yHub yGate z (hz z) (hyHub z) (hyGate z) w c hext hbind⟩

end Layer2_H256

private theorem ratio_pow_lt_of_card_le10_h256 {n B k e : ℕ}
    (hle : n ≤ B) (hnum : B ^ k * 2 ^ e < (PQSB.secpQ ^ 10) ^ k) :
    ((n : ℚ) / (PQSB.secpQ : ℚ) ^ 10) ^ k * 2 ^ e < 1 := by
  have hb : 0 < PQSB.secpQ ^ 10 := pow_pos PQSB.secpQ_pos _
  have e' : ((PQSB.secpQ ^ 10 : ℕ) : ℚ) = (PQSB.secpQ : ℚ) ^ 10 := by push_cast; rfl
  rw [← e']
  exact PQSB.ratio_pow_lt_one hb (lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle k)) hnum)

section SecpH256

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

/-! ### `tags-79-h256-turbo` secp256k1 density bounds (`78.994` b matched, `78.854` b all-18-key) -/

open scoped Classical in
theorem tags79H256Turbo_forgery_matched_of_pick (hpick : TagH256PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        TagH256MatchedBindingRun C coms pub pad tag79TurboD G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 78994 < 1 := by
  have hsub := tagH256_matched_event_subset_of_binding hpick C coms pub pad tag79TurboD
    hcoms hpub hpad tag79TurboD_limitsValid tag79TurboD_deadZone_zero_hits
    G Tg hGcard sPool yHub yGate
  have hcnt := star9_matched_tags79Turbo_secp C hr hc sPool yHub yGate G Tg hA
  exact ratio_pow_lt_of_card_le10_h256 ((Finset.card_le_card hsub).trans hcnt)
    PQSB.tags79Turbo_target_79.1

open scoped Classical in
theorem tags79H256Turbo_forgery_of_pick (hpick : TagH256PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        TagH256BindingRun C coms pub pad tag79TurboD G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 78854 < 1 := by
  have hsub := tagH256_accept_event_subset_of_binding hpick C coms pub pad tag79TurboD
    hcoms hpub hpad tag79TurboD_limitsValid tag79TurboD_deadZone_zero_hits
    G Tg hGcard sPool yHub yGate
  have hcnt := star9_allkeys_tags79Turbo_secp C hr hc sPool hs_dist yHub yGate hdiff G Tg hA
  exact ratio_pow_lt_of_card_le10_h256 ((Finset.card_le_card hsub).trans hcnt)
    tag79TurboAllKeys_target_78.1

open scoped Classical in
theorem tags79H256Turbo_forgery_of_context_of_pick (hpick : TagH256PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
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
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad tag79TurboD k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad tag79TurboD (Fin.last 9)) v = yHub v)
    (hyGate : ∀ z (i : Fin 9) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad tag79TurboD i.castSucc) v = yGate i v)
    (Bad : (Fin 10 → ZMod PQSB.secpQ) → Prop)
    (hbad : ∀ z w c,
      TagH256Extracted (opsOf z) C (digOf z) (decOf z) coms pub pad tag79TurboD w c →
      Tag87OpeningBound C G Tg sPool w c ∨ Bad z) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        (∃ w, evalSegwitV0 (opsOf z) (tagH256Script coms pub pad tag79TurboD) w = true) ∧
          ¬ Bad z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 78854 < 1 := by
  have hsub := tagH256_context_accept_event_subset hpick C coms pub pad tag79TurboD
    hcoms hpub hpad tag79TurboD_limitsValid tag79TurboD_deadZone_zero_hits
    G Tg hGcard sPool yHub yGate opsOf digOf decOf hspec hz hyHub hyGate Bad hbad
  have hcnt := star9_allkeys_tags79Turbo_secp C hr hc sPool hs_dist yHub yGate hdiff G Tg hA
  exact ratio_pow_lt_of_card_le10_h256 ((Finset.card_le_card hsub).trans hcnt)
    tag79TurboAllKeys_target_78.1

/-! ### `tags-87-h256` secp256k1 density bounds (`86.850` b matched, `86.843` b all-18-key) -/

open scoped Classical in
theorem tags87H256_forgery_87_matched_of_pick (hpick : TagH256PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        TagH256MatchedBindingRun C coms pub pad tag87H256D G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86850 < 1 := by
  have hsub := tagH256_matched_event_subset_of_binding hpick C coms pub pad tag87H256D
    hcoms hpub hpad tag87H256D_limitsValid tag87H256D_deadZone_zero_hits
    G Tg hGcard sPool yHub yGate
  have hcnt := star9_matched_tags87H256_secp C hr hc sPool yHub yGate G Tg hA
  exact ratio_pow_lt_of_card_le10_h256 ((Finset.card_le_card hsub).trans hcnt)
    PQSB.tags87H256_target_87.1

open scoped Classical in
theorem tags87H256_forgery_87_of_pick (hpick : TagH256PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        TagH256BindingRun C coms pub pad tag87H256D G Tg sPool yHub yGate z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86843 < 1 := by
  have hsub := tagH256_accept_event_subset_of_binding hpick C coms pub pad tag87H256D
    hcoms hpub hpad tag87H256D_limitsValid tag87H256D_deadZone_zero_hits
    G Tg hGcard sPool yHub yGate
  have hcnt := star9_allkeys_tags87H256_secp C hr hc sPool hs_dist yHub yGate hdiff G Tg hA
  exact ratio_pow_lt_of_card_le10_h256 ((Finset.card_le_card hsub).trans hcnt)
    tag87H256AllKeys_target_86.1

open scoped Classical in
theorem tags87H256_forgery_87_of_context_of_pick (hpick : TagH256PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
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
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad tag87H256D k) 1 = z k)
    (hyHub : ∀ z (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad tag87H256D (Fin.last 9)) v = yHub v)
    (hyGate : ∀ z (i : Fin 9) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tagH256CodeAfterSep coms pub pad tag87H256D i.castSucc) v = yGate i v)
    (Bad : (Fin 10 → ZMod PQSB.secpQ) → Prop)
    (hbad : ∀ z w c,
      TagH256Extracted (opsOf z) C (digOf z) (decOf z) coms pub pad tag87H256D w c →
      Tag87OpeningBound C G Tg sPool w c ∨ Bad z) :
    (((Finset.univ.filter fun z : Fin 10 → ZMod PQSB.secpQ =>
        (∃ w, evalSegwitV0 (opsOf z) (tagH256Script coms pub pad tag87H256D) w = true) ∧
          ¬ Bad z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86843 < 1 := by
  have hsub := tagH256_context_accept_event_subset hpick C coms pub pad tag87H256D
    hcoms hpub hpad tag87H256D_limitsValid tag87H256D_deadZone_zero_hits
    G Tg hGcard sPool yHub yGate opsOf digOf decOf hspec hz hyHub hyGate Bad hbad
  have hcnt := star9_allkeys_tags87H256_secp C hr hc sPool hs_dist yHub yGate hdiff G Tg hA
  exact ratio_pow_lt_of_card_le10_h256 ((Finset.card_le_card hsub).trans hcnt)
    tag87H256AllKeys_target_86.1

/-! ### RO-averaged unconditional script-level density bounds (`< 2^(-78.999)` & `< 2^(-86.999)`) -/

end SecpH256

/-- RO-averaged binding-run event on `(z, yGate)` for `tagH256Script` (NO `hdiff` hypothesis). -/
def TagH256ROBindingRun {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (G Tg : Finset (Fin 84)) (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q)
    (p : (Fin 10 → ZMod q) × (Fin 9 → Fin 256 → ZMod q)) : Prop :=
  TagH256BindingRun C coms pub pad limits G Tg sPool yHub p.2 p.1

open scoped Classical in
theorem tagH256_ro_event_subset_of_binding {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (hpick : TagH256PickSound)
    (C : CurveData q E)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hlim : Tag87LimitsValid limits)
    (hdz : ∀ i : Fin 9, tag87GateDeadZoneHits limits i = 0)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod q)
    (yHub : Fin 256 → ZMod q) :
    (Finset.univ.filter (TagH256ROBindingRun C coms pub pad limits G Tg sPool yHub)) ⊆
      Finset.univ.filter (Star87AllKeysROEvent C limits sPool yHub G Tg) := by
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  have h1 := tagH256_accept_event_subset_of_binding hpick C coms pub pad limits
    hc hpub hpad hlim hdz G Tg hGcard sPool yHub p.2
  have hmem := h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩)
  exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩

section SecpH256RO

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- **RO-averaged unconditional script-level density bound for `tags-79-h256-turbo`**
(ALL 18 pubkeys, ALL 256 sighash bytes, ZERO `hdiff` hypothesis): `α < 2^(-78.9994)`
(`α^1000 * 2^78999 < 1` and `α^10000 * 2^789994 < 1`). -/
theorem tags79H256Turbo_forgery_ro_of_pick (hpick : TagH256PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) :
    let α : ℚ := ((Finset.univ.filter (TagH256ROBindingRun C coms pub pad tag79TurboD
        G Tg sPool yHub)).card : ℚ) /
      ((PQSB.secpQ : ℚ) ^ 10 * ((PQSB.secpQ : ℚ) ^ 256) ^ 9)
    α ^ 1000 * 2 ^ 78999 < 1 ∧ α ^ 10000 * 2 ^ 789994 < 1 := by
  have hsub := tagH256_ro_event_subset_of_binding hpick C coms pub pad tag79TurboD
    hcoms hpub hpad tag79TurboD_limitsValid tag79TurboD_deadZone_zero_hits
    G Tg hGcard sPool yHub
  have hcnt := star9_allkeys_tags79Turbo_ro_secp C hr hc sPool hs_dist yHub G Tg hA
  have hle := (Finset.card_le_card hsub).trans hcnt
  exact ⟨ratio_pow_lt_of_card_le_ro9 (by decide) hle tag79TurboAllKeysRO_ratio_lt.1,
         ratio_pow_lt_of_card_le_ro9 (by decide) hle tag79TurboAllKeysRO_ratio_lt.2⟩

open scoped Classical in
/-- **RO-averaged unconditional script-level density bound for `tags-87-h256`**
(ALL 18 pubkeys, ALL 256 sighash bytes, ZERO `hdiff` hypothesis): `α < 2^(-86.9993)`
(`α^1000 * 2^86999 < 1` and `α^10000 * 2^869993 < 1`). -/
theorem tags87H256_forgery_87_ro_of_pick (hpick : TagH256PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hcoms : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH) (hpad : pad.size ≤ MAX_PUSH)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (hA : PQSB.tag87ArrangementCount 84 G Tg ≤ 1)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (hs_dist : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b)
    (yHub : Fin 256 → ZMod PQSB.secpQ) :
    let α : ℚ := ((Finset.univ.filter (TagH256ROBindingRun C coms pub pad tag87H256D
        G Tg sPool yHub)).card : ℚ) /
      ((PQSB.secpQ : ℚ) ^ 10 * ((PQSB.secpQ : ℚ) ^ 256) ^ 9)
    α ^ 1000 * 2 ^ 86999 < 1 ∧ α ^ 10000 * 2 ^ 869993 < 1 := by
  have hsub := tagH256_ro_event_subset_of_binding hpick C coms pub pad tag87H256D
    hcoms hpub hpad tag87H256D_limitsValid tag87H256D_deadZone_zero_hits
    G Tg hGcard sPool yHub
  have hcnt := star9_allkeys_tags87H256_ro_secp C hr hc sPool hs_dist yHub G Tg hA
  have hle := (Finset.card_le_card hsub).trans hcnt
  exact ⟨ratio_pow_lt_of_card_le_ro9 (by decide) hle tag87H256AllKeysRO_ratio_lt.1,
         ratio_pow_lt_of_card_le_ro9 (by decide) hle tag87H256AllKeysRO_ratio_lt.2⟩

end SecpH256RO

/-! ## Section 5: Explicit `BadHashOpeningH256` (`OP_HASH256` / `OP_SHA256`) -/

section BadEventH256

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- Real single-disclosure commitment provenance for `OP_HASH256` + `OP_SHA256` across all 84
pool entries (`coms e = SHA256(SHA256(openingBytes e))`, `tagBytes e = SHA256(openingBytes e)`). -/
structure RealSingleDisclosureH256Execution (tr : Tag87Execution q E)
    (d : Tag87Disclosure) : Prop where
  coms_eq     : ∀ e : Fin 84, tr.coms e = tr.ops.hash256 (tr.openingBytes e)
  tags_eq     : ∀ e : Fin 84, tr.tagBytes e = tr.ops.sha256 (tr.openingBytes e)
  opening_der : ∀ e : Fin 84, ∃ r s,
    parseStrictDER (tr.openingBytes e) = some (r, s, 1) ∧
    (r : ZMod q) = tr.curve.r ∧ (s : ZMod q) = tr.sPool e

/-- **Explicit named bad-opening event for `tagH256Script`:**
decomposes every violation of `Tag87OpeningBound` into:
1. `HASH256` alternate opening (collision / second preimage),
2. Undisclosed opening shown outside `d.G`, or
3. `SHA256` alternate or undisclosed tag outside `d.G ∪ d.Tg`. -/
def BadHashOpeningH256 (tr : Tag87Execution q E) (d : Tag87Disclosure)
    (w : List ByteArray) (c : Tag87Cert) : Prop :=
  (∃ i : Fin 9,
    tag87WitSigma w i ≠ tr.openingBytes (c.es i) ∧
    tr.ops.hash256 (tag87WitSigma w i) = tr.ops.hash256 (tr.openingBytes (c.es i))) ∨
  (∃ i : Fin 9,
    c.es i ∉ d.G ∧ tag87WitSigma w i = tr.openingBytes (c.es i)) ∨
  (∃ k : Fin 5,
    c.tags k ∉ d.G ∪ d.Tg ∧
    ((tag87WitTag w k ≠ tr.tagBytes (c.tags k) ∧
        tr.ops.sha256 (tag87WitTag w k) = tr.ops.sha256 (tr.tagBytes (c.tags k))) ∨
      tag87WitTag w k = tr.tagBytes (c.tags k)))

/-- **Binding trichotomy for `tagH256Script`:** in any `RealSingleDisclosureH256Execution`, every
extracted certificate `(w, c)` either satisfies `Tag87OpeningBound` or triggers
`BadHashOpeningH256`. -/
theorem extractedH256_opening_or_bad {tr : Tag87Execution q E} {d : Tag87Disclosure}
    {w : List ByteArray} {c : Tag87Cert}
    (ht : RealSingleDisclosureH256Execution tr d)
    (he : TagH256Extracted tr.ops tr.curve tr.dig tr.decodePt tr.coms tr.pub tr.pad tr.limits w c) :
    Tag87OpeningBound tr.curve d.G d.Tg tr.sPool w c ∨ BadHashOpeningH256 tr d w c := by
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
          rw [ht.coms_eq, CryptoOps.hash256, ← ht.tags_eq] at hcom
          exact hcom
    · push Not at hG
      obtain ⟨i, hi⟩ := hG
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, hS i⟩))
  · push Not at hS
    obtain ⟨i, hi⟩ := hS
    refine Or.inr (Or.inl ⟨i, hi, ?_⟩)
    rw [he.sigma_commit i, ht.coms_eq]

end BadEventH256

/-! ## Section 6: Assembly Completeness (`54`-item wire witness, `3,111 B` script) -/

private theorem mem_mkTag87Witness_iff_h256 {ownerSig : ByteArray}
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

/-- **Generic assembly completeness for `tagH256Script`** over any valid window profile `limits`. -/
theorem tagH256_complete_generic_of_pickRun (hpickRun : TagH256PickRun)
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray) (limits : Fin 9 → ℕ)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size ≤ MAX_PUSH)
    (hpad : pad.size ≤ MAX_PUSH) (hpadTrue : castToBool pad = true)
    (hlim : Tag87LimitsValid limits)
    (hscript : (tagH256Script coms pub pad limits).size ≤ MAX_SCRIPT)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray) (Sigma B A T : Fin 9 → ByteArray)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hpush : ownerSig.size ≤ MAX_PUSH ∧
      (∀ i, (Sigma i).size ≤ MAX_PUSH ∧ (B i).size ≤ MAX_PUSH ∧
        (A i).size ≤ MAX_PUSH ∧ (T i).size ≤ MAX_PUSH) ∧
      (∀ k, (tags k).size ≤ MAX_PUSH))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep coms pub pad limits 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tagH256Script coms pub pad limits) coms pub limits
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tagH256Script coms pub pad limits) coms pub limits
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    evalSegwitV0 ops (tagH256Script coms pub pad limits)
      (mkTag87Witness ownerSig wNums tags Sigma B A T) = true := by
  set sc := tagH256Script coms pub pad limits
  set w := mkTag87Witness ownerSig wNums tags Sigma B A T
  have hwlen : w.length = 53 := mkTag87Witness_length _ _ _ _ _ _ _
  have hnums_lt : ∀ i : Fin 9, wNums i < 128 := fun i => (PQSB.tag87_84_numbers_le hrun i).2
  have hnums_dec : ∀ i : Fin 9, decodeNum (tag87WitIdx w i) = some (Int.ofNat (wNums i)) := by
    intro i
    rw [tag87WitIdx_mk]
    exact decodeNum_encodeNum_nat (by have := hnums_lt i; omega)
  have hS' : ∀ i : Fin 9, ops.hash256 (tag87WitSigma w i) = coms (es i) := by
    intro i; rw [tag87WitSigma_mk]; exact hS i
  have hT' : ∀ k : Fin 5, ops.sha256 (tag87WitTag w k) = coms (ts k) := by
    intro k; rw [tag87WitTag_mk]; exact hT k
  have hrest_len : rest.length = 70 := PQSB.rest_length_of_tag87Accepts hrun
  have hw_cons : w = ownerSig :: w.drop 1 := by
    unfold w mkTag87Witness mkTag87WirePayload; rfl
  -- Phase 1: Owner signature check (1 op)
  have hown' : checkSig ops .witnessV0 (singleSigScriptCode .witnessV0 sc 0 ownerSig)
      ownerSig pub = some true := by
    rw [show (0 : ℕ) = tagH256SepOffset coms pub limits 0 from rfl,
      tagH256_singleSigScriptCode coms pub pad limits 0]
    exact hown
  have hA : Runs ops .witnessV0 sc (starOwnerPrefix pub) (mkSt w 0 0 0)
      (mkSt (w.drop 1) 1 (0 + (starOwnerPrefix pub).size) 0) := by
    conv_lhs => rw [hw_cons]
    exact (runs_starOwnerPrefix_iff hpub).mpr
      ⟨ownerSig, w.drop 1, rfl, hown', by decide, by simp [hwlen, MAX_STACK], rfl⟩
  -- Phase 2: 84 32-byte commitment pushes (0 ops)
  have hB : Runs ops .witnessV0 sc (segwitPushComs coms)
      (mkSt (w.drop 1) 1 (0 + (starOwnerPrefix pub).size) 0)
      (mkSt ((List.finRange 84).map coms ++ w.drop 1) 1
        ((starOwnerPrefix pub).size + (segwitPushComs coms).size) 0) := by
    have hr := (runs_tagH256PushComs_iff (ops := ops) (ver := .witnessV0) (script := sc)
      (S := w.drop 1) (n := 1) (pc := 0 + (starOwnerPrefix pub).size) (pb := 0) hc).mpr
      ⟨by decide, by simp [hwlen, MAX_STACK], rfl⟩
    simpa using hr
  -- Phase 3: 120-byte OP_HASH256 + OP_SHA256 pick phase (74 ops)
  have hC := hpickRun ops .witnessV0 sc coms w es ts wNums rest 1
    ((starOwnerPrefix pub).size + (segwitPushComs coms).size) 0
    hwlen hrun hnums_dec hS' hT' (by decide)
  -- Phase 4: 9 star-topology gates + interleaved OP_2DROPs (107 ops)
  have hpick_sz : tagH256PickPhase.size = tag87PickPhase.size := by
    rw [tagH256PickPhase_size, Tag87Certificates.tag87PickPhase_size]
  obtain ⟨pcD, hD⟩ := tag87_gates_run (ops := ops) (script := sc) (coms := coms) (pub := pub) hlim
    (w := w) (P0 := rest.map coms) (by rw [List.length_map, hrest_len]) (n := 75)
    hgates (by decide)
  rw [← hpick_sz] at hD
  -- Phase 5: Star Hub `D_9` (`OP_15 CMSV + 3× CSV`) + trailing truthy pad (19 ops)
  have hE := tag87_hub_run (ops := ops) (script := sc) (coms := coms) (pub := pub) (pad := pad)
    (limits := limits) hpad (w := w) (n := 182) (pc := pcD) hhub (by decide)
  have htot : Runs ops .witnessV0 sc sc (mkSt w 0 0 0)
      (mkSt [pad] 201 (pcD + (starHub 0 15 3 pad).size)
        (tag87SepOffset coms pub limits (Fin.last 9))) :=
    (tagH256_run_phases hc hpub hpad hlim).mpr ⟨_, _, _, _, hA, hB, hC, hD, hE⟩
  rw [evalSegwitV0_true_iff]
  refine ⟨hscript, by rw [hwlen]; decide, ?_, _, _, htot, rfl, rfl, hpadTrue⟩
  intro b hb
  rcases mem_mkTag87Witness_iff_h256.mp hb with (rfl | rfl | rfl | ⟨i, hbi⟩ | ⟨k, rfl⟩)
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

/-- Assembly completeness for `tags-79-h256-turbo` (`3,111 B` script, `53` payload items `≤ 80` B). -/
theorem tags79H256Turbo_complete_of_pickRun (hpickRun : TagH256PickRun)
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag79TurboD i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep coms pub pad tag79TurboD 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tagH256Script coms pub pad tag79TurboD) coms pub tag79TurboD
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tagH256Script coms pub pad tag79TurboD) coms pub tag79TurboD
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    let w := mkTag87Witness ownerSig wNums tags Sigma B A T
    evalSegwitV0 ops (tagH256Script coms pub pad tag79TurboD) w = true ∧
    w.length = 53 ∧ w.length ≤ 100 ∧ (∀ b ∈ w, b.size ≤ 80) ∧
    (tagH256Script coms pub pad tag79TurboD).size = 3111 := by
  have hS_sz : ∀ i, (Sigma i).size ≤ 60 := fun i =>
    opening_size_le_60_of_lowS (hS_open i).1 (hS_open i).2.1 (hS_open i).2.2
  have hT_le : ∀ i, (T i).size ≤ 59 := fun i => by
    rw [(hstd.2.1 i).2.2]; fin_cases i <;> decide
  have hsc_sz := (tagH256Script_d79_cert coms pub pad hc hpub hpad).1
  have hnums_lt : ∀ i : Fin 9, wNums i < 128 := fun i => (PQSB.tag87_84_numbers_le hrun i).2
  have hacc := tagH256_complete_generic_of_pickRun hpickRun ops coms pub pad tag79TurboD
    hc (by rw [hpub]; decide) (by rw [hpad]; decide) hpadTrue tag79TurboD_limitsValid
    (by rw [hsc_sz]; decide) es ts wNums rest hrun ownerSig tags Sigma B A T hS hT
    ⟨le_trans hstd.1 (by decide),
      fun i => ⟨le_trans (hS_sz i) (by decide), by rw [(hstd.2.1 i).1]; decide,
        by rw [(hstd.2.1 i).2.1]; decide, le_trans (hT_le i) (by decide)⟩,
      fun k => by rw [hstd.2.2 k]; decide⟩
    hown hgates hhub
  refine ⟨hacc, mkTag87Witness_length _ _ _ _ _ _ _,
    by rw [mkTag87Witness_length]; decide, ?_, hsc_sz⟩
  intro b hb
  rcases mem_mkTag87Witness_iff_h256.mp hb with (rfl | rfl | rfl | ⟨i, hbi⟩ | ⟨k, rfl⟩)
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

/-- Wire-witness completeness for `tags-79-h256-turbo` (`54` items = `53` payload `≤ 80` B +
`3,111 B` `witnessScript`). -/
theorem tags79H256Turbo_complete_wire_of_pickRun (hpickRun : TagH256PickRun)
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag79TurboD i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep coms pub pad tag79TurboD 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tagH256Script coms pub pad tag79TurboD) coms pub tag79TurboD
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tagH256Script coms pub pad tag79TurboD) coms pub tag79TurboD
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    let sc := tagH256Script coms pub pad tag79TurboD
    let wire := mkTag87WireWitness ownerSig wNums tags Sigma B A T sc
    wire.length = 54 ∧
    wire.getLast? = some sc ∧
    evalSegwitV0 ops sc wire.dropLast.reverse = true ∧
    wire.dropLast.reverse.length = 53 ∧ wire.dropLast.reverse.length ≤ 100 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧ sc.size = 3111 := by
  have hadapt := mkTag87WireWitness_adapter ownerSig wNums tags Sigma B A T
    (tagH256Script coms pub pad tag79TurboD)
  have hcomp := tags79H256Turbo_complete_of_pickRun hpickRun ops coms pub pad hc hpub hpad hpadTrue
    es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub
  dsimp only
  rw [hadapt.2]
  exact ⟨mkTag87WireWitness_length _ _ _ _ _ _ _ _, hadapt.1, hcomp⟩

/-- Assembly completeness for `tags-87-h256` (`3,111 B` script, `53` payload items `≤ 80` B). -/
theorem tags87H256_complete_of_pickRun (hpickRun : TagH256PickRun)
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag87H256D i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep coms pub pad tag87H256D 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tagH256Script coms pub pad tag87H256D) coms pub tag87H256D
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tagH256Script coms pub pad tag87H256D) coms pub tag87H256D
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    let w := mkTag87Witness ownerSig wNums tags Sigma B A T
    evalSegwitV0 ops (tagH256Script coms pub pad tag87H256D) w = true ∧
    w.length = 53 ∧ w.length ≤ 100 ∧ (∀ b ∈ w, b.size ≤ 80) ∧
    (tagH256Script coms pub pad tag87H256D).size = 3111 := by
  have hS_sz : ∀ i, (Sigma i).size ≤ 60 := fun i =>
    opening_size_le_60_of_lowS (hS_open i).1 (hS_open i).2.1 (hS_open i).2.2
  have hT_le : ∀ i, (T i).size ≤ 59 := fun i => by
    rw [(hstd.2.1 i).2.2]; fin_cases i <;> decide
  have hsc_sz := (tagH256Script_d87_cert coms pub pad hc hpub hpad).1
  have hnums_lt : ∀ i : Fin 9, wNums i < 128 := fun i => (PQSB.tag87_84_numbers_le hrun i).2
  have hacc := tagH256_complete_generic_of_pickRun hpickRun ops coms pub pad tag87H256D
    hc (by rw [hpub]; decide) (by rw [hpad]; decide) hpadTrue tag87H256D_limitsValid
    (by rw [hsc_sz]; decide) es ts wNums rest hrun ownerSig tags Sigma B A T hS hT
    ⟨le_trans hstd.1 (by decide),
      fun i => ⟨le_trans (hS_sz i) (by decide), by rw [(hstd.2.1 i).1]; decide,
        by rw [(hstd.2.1 i).2.1]; decide, le_trans (hT_le i) (by decide)⟩,
      fun k => by rw [hstd.2.2 k]; decide⟩
    hown hgates hhub
  refine ⟨hacc, mkTag87Witness_length _ _ _ _ _ _ _,
    by rw [mkTag87Witness_length]; decide, ?_, hsc_sz⟩
  intro b hb
  rcases mem_mkTag87Witness_iff_h256.mp hb with (rfl | rfl | rfl | ⟨i, hbi⟩ | ⟨k, rfl⟩)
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

/-- Wire-witness completeness for `tags-87-h256` (`54` items = `53` payload `≤ 80` B +
`3,111 B` `witnessScript`). -/
theorem tags87H256_complete_wire_of_pickRun (hpickRun : TagH256PickRun)
    (ops : CryptoOps) (coms : Fin 84 → ByteArray) (pub pad : ByteArray)
    (hc : ∀ j, (coms j).size = 32) (hpub : pub.size = 33)
    (hpad : pad.size = 17) (hpadTrue : castToBool pad = true)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) (wNums : Fin 9 → ℕ) (rest : List (Fin 84))
    (hrun : PQSB.tag87PoolRun (List.finRange 84) es ts = some (wNums, rest))
    (ownerSig : ByteArray) (tags : Fin 5 → ByteArray)
    (Sigma B A T : Fin 9 → ByteArray) (sS : Fin 9 → ℕ)
    (hS : ∀ i, ops.hash256 (Sigma i) = coms (es i))
    (hT : ∀ k, ops.sha256 (tags k) = coms (ts k))
    (hS_open : ∀ i, parseStrictDER (Sigma i) = some (PQSB.secpR, sS i, 1) ∧
      0 < sS i ∧ sS i ≤ PQSB.secpQ / 2)
    (hstd : ownerSig.size ≤ 73 ∧
      (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag87H256D i) ∧
      (∀ k, (tags k).size = 32))
    (hown : checkSig ops .witnessV0 (tagH256CodeAfterSep coms pub pad tag87H256D 0)
      ownerSig pub = some true)
    (hgates : ∀ i : Fin 9,
      Tag87GateChecks ops (tagH256Script coms pub pad tag87H256D) coms pub tag87H256D
        (mkTag87Witness ownerSig wNums tags Sigma B A T) i (.b i))
    (hhub : Tag87HubChecks ops (tagH256Script coms pub pad tag87H256D) coms pub tag87H256D
      (mkTag87Witness ownerSig wNums tags Sigma B A T)) :
    let sc := tagH256Script coms pub pad tag87H256D
    let wire := mkTag87WireWitness ownerSig wNums tags Sigma B A T sc
    wire.length = 54 ∧
    wire.getLast? = some sc ∧
    evalSegwitV0 ops sc wire.dropLast.reverse = true ∧
    wire.dropLast.reverse.length = 53 ∧ wire.dropLast.reverse.length ≤ 100 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧ sc.size = 3111 := by
  have hadapt := mkTag87WireWitness_adapter ownerSig wNums tags Sigma B A T
    (tagH256Script coms pub pad tag87H256D)
  have hcomp := tags87H256_complete_of_pickRun hpickRun ops coms pub pad hc hpub hpad hpadTrue
    es ts wNums rest hrun ownerSig tags Sigma B A T sS hS hT hS_open hstd hown hgates hhub
  dsimp only
  rw [hadapt.2]
  exact ⟨mkTag87WireWitness_length _ _ _ _ _ _ _ _, hadapt.1, hcomp⟩

end PQSB.Script
