/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Soundness extraction, bridge to the 2^80 counting bound, disclosure multiplicity, assembly
completeness, and non-vacuity for Lygos's `tags-80` lock (Espresso's 113-commitment
multi-position pin lock, `AllBlCllllf` / `422`, `PQSB.Script.tag113Script`).

## Main Results

1. **Layer 1 (`Tag113Cert`, `Tag113Extracted`, `tag113_accept_extract`):** From any accepting
   SegWit v0 execution of `tag113Script coms pub limits` on an arbitrary witness `w` (assuming
   `CryptoSpec` and `Tag113PickSound`), extracts a certificate `c` with `w.length = 44`,
   `TagAccepts 113 c.es c.tags`, witness-number decoding (`picks_from_witness`), commitment hash
   equalities, strict-DER bounds, all four ECDSA verification conditions per gate sharing the
   same decoded `(A, B)` and parsed `(H, T)` tuples, and the final ordinary signature check.
   No hash collision or preimage assumption enters Layer 1.
2. **Layer 2 (`tag113D80_eq_pptD80`, `tag113_extracted_counted`, `Tag113BoundRun`,
   `Tag113BindingRun`, `tag113_context_accept_event_subset`, `tag113_forgery_80_script`):**
   Separate deterministic bridge from `Tag113Extracted` + `Tag113OpeningBound` + digest-table
   equalities (with all 256 sighash-type bytes allowed for `T`, and forward-hashed disclosed
   openings eliminated via `PQSB.isTagArrangement_iff_union`) into `IsTagArrangement` and
   `RelaxedAccepts`, event inclusion both for `Tag113BindingRun` and for arbitrary accepting
   witnesses in a fixed context outside bad openings, and specialization to `tag113D80` via
   `PQSB.tag113_forgery_80` (`α^1000 * 2^79999 < 1`, i.e., `α < 2^(-79.999)`).
3. **Disclosure Multiplicity and Explicit Bad Event (`published_tags80_count`,
   `BadHashOpening`, `extracted_opening_or_bad`):** Derives exact `μ = 1`
   (`G.card = 8 ∧ Tg.card = 3 ∧ tagArrangementCount 113 G Tg = 1`) for any signer-released
   solution passing the cutoff check (not a global script property), and decomposes any
   violation of `Tag113OpeningBound` into the explicit named event `BadHashOpening`
   (HASH160 collision/second-preimage, undisclosed opening guess, RIPEMD-160
   collision/second-preimage, or undisclosed tag guess).
4. **Assembly Completeness (`mkTag113WireWitness_adapter`, `opening_size_le_60_of_lowS`,
   `tag113_complete_generic`, `tag113_complete`):** Assembly lemma showing that given a valid
   `tagPoolRun`, matching commitments, low-S openings (deriving `(H i).size ≤ 60` from
   `derLen secpR = 21` and `s ≤ secpQ / 2 < 2^255`), successful gate checks, and the ordinary
   signature check (plus `Tag113PickRun`), `evalSegwitV0` accepts the reversed wire-witness
   payload, with `w.length = 44 ≤ 100`, every item `≤ 80` bytes, and script size `2686`.
   This proves the numerical P2WSH witness budgets, not full Bitcoin Core v26 relay policy.
5. **Non-Vacuity & Fixture Evidence (`toy_tags_small_nonempty`, `toy_tags_small_nonvacuous`,
   `toy_tags_d80_nonvacuous`, `vectors_json_spend0_fixture`, `d80_spend_fixture`):**
   * `toy_tags_small_nonempty` / `toy_tags_small_nonvacuous`: concrete accepted spend on
     `defaultToyOps` (`q = 257`, `D = [9×8]`, `tagVec18`, `μ = 1`) inhabiting `evalSegwitV0`,
     `Tag113Extracted`, `Tag113OpeningBound`, `Tag113BoundRun`, and `Tag113BindingRun`.
   * `toy_tags_d80_nonvacuous`: concrete accepted spend at the exact production length vector
     `tag113D80 = [56, 59×7]` and secp256k1 order `secpQ` on `toyOps secpQ` (2,686-byte script,
     44 items `≤ 80` B, `μ = 1`), showing production-length satisfiability of the script and
     bridge interfaces (default `q = 257` cannot reach 56/59-byte strict DER signatures).
   * `vectors_json_spend0_fixture`: kernel-checked combinatorial fixture from the real recorded
     honest spend 0 in `lygos-qsb/tests/vectors/tags113/vectors.json` (`tags-test` case 2,
     `μ = 1`; `vectors.json` records no ground `tags-80` spend). Cited as fixture evidence only,
     not as a forgery bound.
   * `d80_spend_fixture`: kernel-checked combinatorial fixture from the recorded honest
     production-length `tags-80` spend (`D = [56, 59×7]`, Signet vault #7,
     `scripts/tags80_d80_spend.json`), checking its gate/tag indices, witness depths,
     production `tag113D80` signature lengths, and exact arrangement count `μ = 1`. Fixture
     evidence only, not a forgery bound.

## Assumptions

The theorems in this file leave the following explicit assumptions outside this module:
* **Pick-phase soundness and forward run (`Tag113PickSound`, `Tag113PickRun`):** imported as
  hypotheses from `PQSB.Script.Tag113PickSpec` and proved separately in workstream (b)
  (`PQSB.Script.Tag113Pick`).
* **Probability bound on `BadHashOpening` (`BadHashOpeningProbObligation`):** proving that
  `Pr[BadHashOpening] ≤ εbinding` under SHA-256 / RIPEMD-160 collision and preimage resistance
  and hidden-secret entropy is out of scope here; see `PQSB.Script.Tag113Obligations`.
* **Classical challenge game, Core v26 refinement, per-funded-script certification, and Rust
  assembler / relay standardness:** out of scope here and stated as explicit checkable `Prop`
  obligations (`Tags80ClassicalForgeObligation`, `CoreTags80RefinesObligation`,
  `BitcoinOpsSpecObligation`, `FundedTags80CertifiedObligation`,
  `AssembleTags80CorrectObligation`, `Tags80StandardTxObligation`) in
  `PQSB.Script.Tag113Obligations`.
* **Primality of `secpQ`:** carried as `[Fact PQSB.secpQ.Prime]`, matching `PQSB.Params` and
  `PQSB.MultiPins113`.
-/
module

public import PQSB.Script.Tag113PickSpec
public import PQSB.MultiPins113

@[expose] public section

-- Primality of the secp256k1 group order is a hypothesis of the model, as in `Params.lean` and
-- `MultiPins113.lean`.
set_option linter.concreteInstances false

namespace PQSB.Script

/-! ## Section 1: ECDSA gate checks for `tag113Script` -/

section Tag113Gates

variable {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}

theorem tag113SepOffset_succ' (coms : Fin 113 → ByteArray) (limits : Fin 8 → ℕ) {k : ℕ}
    (hk : k < 8) :
    tag113SepOffset coms limits ⟨k + 1, by omega⟩ =
      (tag113Prefix coms).size + (segwitGatesRange limits 0 k).size +
        (segwitGateBeforeSep (limits ⟨k, hk⟩)).size + 1 := by
  simp [tag113SepOffset]

/-- The four signature checks of the ECDSA block of position `j : Fin 8` in `tag113Script`:
`(H_j, A_j)` and `(T_j, B_j)` on the script code before gate `j`'s separator, `(H_j, B_j)` and
`(T_j, A_j)` on the code after its separator, and the exact size `|T_j| = limits j`. -/
def Tag113GateChecks (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (coms : Fin 113 → ByteArray) (limits : Fin 8 → ℕ) (w : List ByteArray) (j : Fin 8) : Prop :=
  checkSig ops ver (singleSigScriptCode ver script (tag113SepOffset coms limits j.castSucc)
    (tagWitH w j)) (tagWitH w j) (tagWitA w j) = some true ∧
  (tagWitT w j).size = limits j ∧
  checkSig ops ver (singleSigScriptCode ver script (tag113SepOffset coms limits j.castSucc)
    (tagWitT w j)) (tagWitT w j) (tagWitB w j) = some true ∧
  checkSig ops ver (singleSigScriptCode ver script (tag113SepOffset coms limits j.succ)
    (tagWitH w j)) (tagWitH w j) (tagWitB w j) = some true ∧
  checkSig ops ver (singleSigScriptCode ver script (tag113SepOffset coms limits j.succ)
    (tagWitT w j)) (tagWitT w j) (tagWitA w j) = some true

/-- **Backward gate inversion for `tag113Script`.** Started at `(tag113Prefix coms).size` on
`witGroups 0 w 0 8 ++ R0`, any accepting run of `segwitGatesFrom limits 0` consumes the 8 four-item
groups, establishes `Tag113GateChecks` for every `j : Fin 8`, and leaves `pbegincodehash` at the
8th separator. -/
theorem tag113_gates_inv {coms : Fin 113 → ByteArray} {limits : Fin 8 → ℕ}
    (hlim : ∀ i, limits i ≤ MAX_PUSH) {w : List ByteArray} {R0 : Stack} {n : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (segwitGatesFrom limits 0)
      (mkSt (witGroups 0 w 0 8 ++ R0) n (tag113Prefix coms).size 0) st') :
    (∃ n' pc', st' = mkSt R0 n' pc' (tag113SepOffset coms limits (Fin.last 8))) ∧
      ∀ j : Fin 8, Tag113GateChecks ops ver script coms limits w j := by
  rw [segwitGatesFrom_zero] at hrun
  have hpar : ∀ s ∈ (List.finRange 8).map (fun i => segwitGate (limits i)), Parses s := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    exact parses_gate (lt_of_le_of_lt (hlim i) (by decide))
  have key := runs_concat_inv (ops := ops) (ver := ver) (script := script) hpar
    (fun k st => ∃ (hk : k ≤ 8) (n' : ℕ), st = mkSt (witGroups 0 w k (8 - k) ++ R0) n'
        ((tag113Prefix coms).size + (segwitGatesRange limits 0 k).size)
        (tag113SepOffset coms limits ⟨k, by omega⟩) ∧
      ∀ j : Fin 8, j.val < k → Tag113GateChecks ops ver script coms limits w j)
    (by
      intro k hk st1 st2 ⟨hkh, n1, hst1, hch⟩ hr
      subst hst1
      have hk' : k < 8 := by simpa using hk
      rw [List.getElem_map, getElem_finRange' hk'] at hr
      have hsub : 8 - k = (8 - (k + 1)) + 1 := by omega
      rw [hsub, witGroups_cons] at hr
      obtain ⟨B, H, A, T, R, hS, c1, hsz, c2, c3, c4, rfl⟩ :=
        gate_inv (lt_of_le_of_lt (hlim _) (by decide)) hr
      simp only [witGroup4, witGroupStart, Nat.min_zero, Nat.add_zero, List.cons_append,
        List.nil_append, List.cons.injEq] at hS
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hS
      refine ⟨hk', n1 + 11, mkSt_eq rfl rfl ?_ ?_, ?_⟩
      · rw [segwitGatesRange_succ_size limits hk']; omega
      · exact (tag113SepOffset_succ' coms limits hk').symm
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact hch j hj
        · obtain rfl : j = ⟨k, hk'⟩ := Fin.ext hj
          rw [← tag113SepOffset_succ' coms limits hk'] at c3 c4
          exact ⟨c1, hsz, c2, c3, c4⟩)
    (mkSt (witGroups 0 w 0 8 ++ R0) n (tag113Prefix coms).size 0) st'
    ⟨Nat.zero_le _, n, mkSt_eq (by simp) rfl (by rw [segwitGatesRange_zero_size]; omega)
      (by simp [tag113SepOffset]), fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hrun
  simp only [List.length_map, List.length_finRange] at key
  obtain ⟨_, n', hst, hch⟩ := key
  refine ⟨⟨n', _, hst.trans (mkSt_eq (by simp [witGroups_zero]) rfl rfl rfl)⟩,
    fun j => hch j j.isLt⟩

/-- **Forward gate execution for `tag113Script`.** Converse of `tag113_gates_inv`. -/
theorem tag113_gates_run {coms : Fin 113 → ByteArray} {limits : Fin 8 → ℕ}
    (hlim : ∀ i, limits i ≤ MAX_PUSH) {w : List ByteArray} {R0 : Stack} {n : ℕ}
    (hch : ∀ j : Fin 8, Tag113GateChecks ops ver script coms limits w j)
    (hn : n + 88 ≤ MAX_OPS) (hlen : R0.length + 35 ≤ MAX_STACK) :
    ∃ pc', Runs ops ver script (segwitGatesFrom limits 0)
      (mkSt (witGroups 0 w 0 8 ++ R0) n (tag113Prefix coms).size 0)
      (mkSt R0 (n + 88) pc' (tag113SepOffset coms limits (Fin.last 8))) := by
  rw [segwitGatesFrom_zero]
  have hpar : ∀ s ∈ (List.finRange 8).map (fun i => segwitGate (limits i)), Parses s := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    exact parses_gate (lt_of_le_of_lt (hlim i) (by decide))
  have key := runs_concat_run (ops := ops) (ver := ver) (script := script) hpar
    (fun k st => ∃ (hk : k ≤ 8), st = mkSt (witGroups 0 w k (8 - k) ++ R0) (n + 11 * k)
        ((tag113Prefix coms).size + (segwitGatesRange limits 0 k).size)
        (tag113SepOffset coms limits ⟨k, by omega⟩))
    (by
      intro k hk st ⟨hkh, hst⟩
      subst hst
      have hk' : k < 8 := by simpa using hk
      rw [List.getElem_map, getElem_finRange' hk']
      have hsub : 8 - k = (8 - (k + 1)) + 1 := by omega
      rw [hsub, witGroups_cons]
      simp only [witGroup4, witGroupStart, Nat.min_zero, Nat.add_zero, List.cons_append,
        List.nil_append]
      obtain ⟨c1, hsz, c2, c3, c4⟩ := hch ⟨k, hk'⟩
      have hoff := tag113SepOffset_succ' coms limits hk'
      have c3' : checkSig ops ver (singleSigScriptCode ver script
          ((tag113Prefix coms).size + (segwitGatesRange limits 0 k).size +
            (segwitGateBeforeSep (limits ⟨k, hk'⟩)).size + 1)
          (tagWitH w ⟨k, hk'⟩)) (tagWitH w ⟨k, hk'⟩) (tagWitB w ⟨k, hk'⟩) = some true := by
        rw [← hoff]; exact c3
      have c4' : checkSig ops ver (singleSigScriptCode ver script
          ((tag113Prefix coms).size + (segwitGatesRange limits 0 k).size +
            (segwitGateBeforeSep (limits ⟨k, hk'⟩)).size + 1)
          (tagWitT w ⟨k, hk'⟩)) (tagWitT w ⟨k, hk'⟩) (tagWitA w ⟨k, hk'⟩) = some true := by
        rw [← hoff]; exact c4
      have hGl := witGroups_length 0 w (k + 1) (8 - (k + 1))
      refine ⟨_, gate_run (lt_of_le_of_lt (hlim _) (by decide)) c1 hsz c2 c3' c4' (by omega)
        (by rw [List.length_append, hGl]; omega), hk', ?_⟩
      exact mkSt_eq rfl (by omega) (by rw [segwitGatesRange_succ_size limits hk']; omega)
        hoff.symm)
    (mkSt (witGroups 0 w 0 8 ++ R0) n (tag113Prefix coms).size 0)
    ⟨Nat.zero_le _, mkSt_eq (by simp) (by omega) (by rw [segwitGatesRange_zero_size]; omega)
      (by simp [tag113SepOffset])⟩
  obtain ⟨st', hrun, hI⟩ := key
  simp only [List.length_map, List.length_finRange] at hI
  obtain ⟨_, hst⟩ := hI
  have e : st' = mkSt R0 (n + 88)
      ((tag113Prefix coms).size + (segwitGatesRange limits 0 8).size)
      (tag113SepOffset coms limits (Fin.last 8)) :=
    hst.trans (mkSt_eq (by simp [witGroups_zero]) rfl rfl rfl)
  exact ⟨_, e ▸ hrun⟩

/-- Reading the four signature checks of gate `i : Fin 8` into four ECDSA verification relations
sharing the **exact same** decoded keys `A, B` and parsed strict-DER signatures `H, T`. -/
theorem tag113_gate_ecv_of_checks
    {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    {ops : CryptoOps} {C : CurveData q E}
    {dig : SigVersion → ByteArray → Fin 256 → ZMod q} {decodePt : ByteArray → Option E}
    (hspec : CryptoSpec ops C dig decodePt)
    {coms : Fin 113 → ByteArray} {pub : ByteArray} {limits : Fin 8 → ℕ}
    {w : List ByteArray} (i : Fin 8)
    (hch : Tag113GateChecks ops .witnessV0 (tag113Script coms pub limits) coms limits w i) :
    ∃ (A B : E) (rH sH : ℕ) (vH : Fin 256) (xT tT : ℕ) (vT : Fin 256),
      decodePt (tagWitA w i) = some A ∧ decodePt (tagWitB w i) = some B ∧
      parseStrictDER (tagWitH w i) = some (rH, sH, vH) ∧
      parseStrictDER (tagWitT w i) = some (xT, tT, vT) ∧
      0 < rH ∧ rH < q ∧ 0 < sH ∧ sH < q ∧
      0 < xT ∧ xT < q ∧ 0 < tT ∧ tT < q ∧
      derLen xT + derLen tT + 7 ≤ limits i ∧
      ECV C.G C.xc A (dig .witnessV0 (tag113CodeAfterSep coms pub limits i.castSucc) vH)
        (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc B (dig .witnessV0 (tag113CodeAfterSep coms pub limits i.succ) vH)
        (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc B (dig .witnessV0 (tag113CodeAfterSep coms pub limits i.castSucc) vT)
        (xT : ZMod q) (tT : ZMod q) ∧
      ECV C.G C.xc A (dig .witnessV0 (tag113CodeAfterSep coms pub limits i.succ) vT)
        (xT : ZMod q) (tT : ZMod q) ∧
      (tagWitT w i).size = limits i := by
  obtain ⟨c1, hsz, c2, c3, c4⟩ := hch
  have hcode : ∀ (k : Fin 9) (sig : ByteArray),
      singleSigScriptCode .witnessV0 (tag113Script coms pub limits)
        (tag113SepOffset coms limits k) sig = tag113CodeAfterSep coms pub limits k :=
    fun k _ => tag113Script_extract_sep coms pub limits k
  rw [hcode] at c1 c2 c3 c4
  obtain ⟨rH, sH, vH, hpH, -, hr0, hrq, hs0, hsq, A, hA, e1⟩ := checkSig_eq_some_true hspec c1
  obtain ⟨xT, tT, vT, hpT, -, hx0, hxq, ht0, htq, B, hB, e2⟩ := checkSig_eq_some_true hspec c2
  obtain ⟨r', s', v', hp', -, -, -, -, -, B', hB', e3⟩ := checkSig_eq_some_true hspec c3
  obtain ⟨x', t', v'', hp'', -, -, -, -, -, A', hA', e4⟩ := checkSig_eq_some_true hspec c4
  rw [hpH] at hp'
  obtain ⟨rfl, rfl, rfl⟩ : rH = r' ∧ sH = s' ∧ vH = v' := by simpa using hp'
  rw [hpT] at hp''
  obtain ⟨rfl, rfl, rfl⟩ : xT = x' ∧ tT = t' ∧ vT = v'' := by simpa using hp''
  rw [hB] at hB'
  obtain rfl := Option.some.inj hB'
  rw [hA] at hA'
  obtain rfl := Option.some.inj hA'
  have hlen := parseStrictDER_size hpT hx0 ht0
  exact ⟨A, B, rH, sH, vH, xT, tT, vT, hA, hB, hpH, hpT, hr0, hrq, hs0, hsq, hx0, hxq, ht0, htq,
    by omega, e1, e3, e2, e4, hsz⟩

end Tag113Gates

/-! ## Section 2: Layer 1 — Arbitrary witness extraction (no hash assumptions) -/

/-- The selection certificate of an accepted `tags-80` spend: the 8 opened commitment indices by
position and the 3 tag commitment indices by pin group. -/
structure Tag113Cert where
  es   : Fin 8 → Fin 113
  tags : Fin 3 → Fin 113

/-- **What an accepted spend of `tag113Script` proves about its witness `w`** without any hash
collision or preimage assumption.

All four ECDSA relations in `gate_ecv` share the exact same decoded `(A, B)` points and parsed
`(rH, sH, vH)` / `(xT, tT, vT)` tuples (mirroring `SegwitExtracted.gate_ecv`). -/
structure Tag113Extracted {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (limits : Fin 8 → ℕ) (w : List ByteArray) (c : Tag113Cert) : Prop where
  w_len              : w.length = 44
  accepts            : PQSB.TagAccepts 113 c.es c.tags
  picks_from_witness : ∃ nums rest,
    PQSB.tagPoolRun (List.finRange 113) c.es c.tags = some (nums, rest) ∧
    ∀ i : Fin 8, decodeNum (tagWitNum w i) = some (Int.ofNat (nums i))
  h_commit           : ∀ i : Fin 8, ops.hash160 (tagWitH w i) = coms (c.es i)
  tag_commit         : ∀ k : Fin 3, ops.ripemd160 (tagWitTag w k) = coms (c.tags k)
  H_sig              : ∀ i : Fin 8, ∃ r s v,
    parseStrictDER (tagWitH w i) = some (r, s, v) ∧ 0 < r ∧ r < q ∧ 0 < s ∧ s < q
  T_sig              : ∀ i : Fin 8, ∃ x t v,
    parseStrictDER (tagWitT w i) = some (x, t, v) ∧
    0 < x ∧ x < q ∧ 0 < t ∧ t < q ∧
    (tagWitT w i).size = limits i ∧
    derLen x + derLen t + 7 ≤ limits i
  gate_ecv           : ∀ i : Fin 8,
    ∃ (A B : E) (rH sH : ℕ) (vH : Fin 256) (xT tT : ℕ) (vT : Fin 256),
      decodePt (tagWitA w i) = some A ∧ decodePt (tagWitB w i) = some B ∧
      parseStrictDER (tagWitH w i) = some (rH, sH, vH) ∧
      parseStrictDER (tagWitT w i) = some (xT, tT, vT) ∧
      0 < rH ∧ rH < q ∧ 0 < sH ∧ sH < q ∧
      0 < xT ∧ xT < q ∧ 0 < tT ∧ tT < q ∧
      derLen xT + derLen tT + 7 ≤ limits i ∧
      ECV C.G C.xc A (dig .witnessV0 (tag113CodeAfterSep coms pub limits i.castSucc) vH)
        (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc B (dig .witnessV0 (tag113CodeAfterSep coms pub limits i.succ) vH)
        (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc B (dig .witnessV0 (tag113CodeAfterSep coms pub limits i.castSucc) vT)
        (xT : ZMod q) (tT : ZMod q) ∧
      ECV C.G C.xc A (dig .witnessV0 (tag113CodeAfterSep coms pub limits i.succ) vT)
        (xT : ZMod q) (tT : ZMod q)
  ord_ecv            : ∃ (P : E) (rO sO : ℕ) (vO : Fin 256),
      decodePt pub = some P ∧
      parseStrictDER (tagWitOrdSig w) = some (rO, sO, vO) ∧
      0 < rO ∧ rO < q ∧ 0 < sO ∧ sO < q ∧
      ECV C.G C.xc P (dig .witnessV0 (tag113CodeAfterSep coms pub limits (Fin.last 8)) vO)
        (rO : ZMod q) (sO : ZMod q)

section Layer1

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- Assemble `Tag113Extracted` from the pool-run facts, commitment hash equalities, gate checks,
and final ordinary signature check. -/
theorem Tag113Extracted.of_checks {ops : CryptoOps} {C : CurveData q E}
    {dig : SigVersion → ByteArray → Fin 256 → ZMod q} {decodePt : ByteArray → Option E}
    (hspec : CryptoSpec ops C dig decodePt)
    {coms : Fin 113 → ByteArray} {pub : ByteArray} {limits : Fin 8 → ℕ}
    {w : List ByteArray} {c : Tag113Cert} {nums : Fin 8 → ℕ} {rest : List (Fin 113)}
    (hwlen : w.length = 44)
    (hpool : PQSB.tagPoolRun (List.finRange 113) c.es c.tags = some (nums, rest))
    (hnums : ∀ i : Fin 8, decodeNum (tagWitNum w i) = some (Int.ofNat (nums i)))
    (hH : ∀ i : Fin 8, ops.hash160 (tagWitH w i) = coms (c.es i))
    (hT : ∀ k : Fin 3, ops.ripemd160 (tagWitTag w k) = coms (c.tags k))
    (hch : ∀ j : Fin 8,
      Tag113GateChecks ops .witnessV0 (tag113Script coms pub limits) coms limits w j)
    (hord : checkSig ops .witnessV0
      (singleSigScriptCode .witnessV0 (tag113Script coms pub limits)
        (tag113SepOffset coms limits (Fin.last 8)) (tagWitOrdSig w)) (tagWitOrdSig w) pub =
      some true) :
    Tag113Extracted ops C dig decodePt coms pub limits w c := by
  have hgate := fun i : Fin 8 => tag113_gate_ecv_of_checks hspec i (hch i)
  have hcode : ∀ (k : Fin 9) (sig : ByteArray),
      singleSigScriptCode .witnessV0 (tag113Script coms pub limits)
        (tag113SepOffset coms limits k) sig = tag113CodeAfterSep coms pub limits k :=
    fun k _ => tag113Script_extract_sep coms pub limits k
  rw [hcode] at hord
  refine ⟨hwlen, PQSB.tagAccepts_iff.mpr ⟨nums, rest, hpool⟩, ⟨nums, rest, hpool, hnums⟩,
    hH, hT, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨A, B, rH, sH, vH, xT, tT, vT, -, -, hpH, -, hr0, hrq, hs0, hsq, -⟩ := hgate i
    exact ⟨rH, sH, vH, hpH, hr0, hrq, hs0, hsq⟩
  · intro i
    obtain ⟨A, B, rH, sH, vH, xT, tT, vT, -, -, -, hpT, -, -, -, -, hx0, hxq, ht0, htq, hlen,
      -, -, -, -, hsz'⟩ := hgate i
    exact ⟨xT, tT, vT, hpT, hx0, hxq, ht0, htq, hsz', hlen⟩
  · intro i
    obtain ⟨A, B, rH, sH, vH, xT, tT, vT, hA, hB, hpH, hpT, hr0, hrq, hs0, hsq, hx0, hxq, ht0,
      htq, hlen, e1, e2, e3, e4, -⟩ := hgate i
    exact ⟨A, B, rH, sH, vH, xT, tT, vT, hA, hB, hpH, hpT, hr0, hrq, hs0, hsq, hx0, hxq, ht0,
      htq, hlen, e1, e2, e3, e4⟩
  · obtain ⟨rO, sO, vO, hpO, -, hr0, hrq, hs0, hsq, P, hP, e⟩ := checkSig_eq_some_true hspec hord
    exact ⟨P, rO, sO, vO, hP, hpO, hr0, hrq, hs0, hsq, e⟩

/-- Any witness `w` uniquely determines its extracted `Tag113Cert` via the decoded witness
numbers and `PQSB.tagPoolRunDepth_of_tagPoolRun`. -/
theorem tag113_cert_unique_of_picks {w : List ByteArray} {c1 c2 : Tag113Cert}
    {n1 n2 : Fin 8 → ℕ} {r1 r2 : List (Fin 113)}
    (hp1 : PQSB.tagPoolRun (List.finRange 113) c1.es c1.tags = some (n1, r1))
    (hd1 : ∀ i : Fin 8, decodeNum (tagWitNum w i) = some (Int.ofNat (n1 i)))
    (hp2 : PQSB.tagPoolRun (List.finRange 113) c2.es c2.tags = some (n2, r2))
    (hd2 : ∀ i : Fin 8, decodeNum (tagWitNum w i) = some (Int.ofNat (n2 i))) :
    c1 = c2 := by
  have hn : n1 = n2 := by
    funext i
    have h := (hd1 i).symm.trans (hd2 i)
    exact Int.ofNat.inj (Option.some.inj h)
  subst hn
  have h1 := PQSB.tagPoolRunDepth_of_tagPoolRun hp1
  have h2 := PQSB.tagPoolRunDepth_of_tagPoolRun hp2
  have heq := Option.some.inj (h1.symm.trans h2)
  cases c1; cases c2
  obtain ⟨rfl, htags⟩ := Prod.mk.inj heq
  obtain ⟨rfl, -⟩ := Prod.mk.inj htags
  rfl

/-- **Layer 1 extraction for `tags-80`.** Given `Tag113PickSound` (proved in workstream (b)) and
`CryptoSpec` (hash sizes and ECDSA verification soundness only; no collision or preimage
assumptions), any witness accepted by `evalSegwitV0` on `tag113Script coms pub limits` yields a
certificate `c : Tag113Cert` satisfying `Tag113Extracted`. -/
theorem tag113_accept_extract
    (hpick : Tag113PickSound)
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (hspec : CryptoSpec ops C dig decodePt)
    (coms : Fin 113 → ByteArray) (pub : ByteArray) (limits : Fin 8 → ℕ)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH)
    (w : List ByteArray)
    (hacc : evalSegwitV0 ops (tag113Script coms pub limits) w = true) :
    ∃ c : Tag113Cert, Tag113Extracted ops C dig decodePt coms pub limits w c := by
  obtain ⟨hwlen, es, tags, nums, rest, st4, st5, top, hpool, hnums, hH, hT, hgates, hord, hstk,
    htop⟩ := hpick ops coms pub limits w hspec.ripemd160_size hcoms hpub hlim hacc
  obtain ⟨⟨n4, pc4, rfl⟩, hch⟩ := tag113_gates_inv hlim hgates
  obtain ⟨sig, R, ok, hR, hok, rfl⟩ := ordTail_inv hpub hord
  obtain ⟨rfl, rfl⟩ := List.cons.inj hR
  obtain ⟨htop', -⟩ := List.cons.inj hstk
  rw [← htop', castToBool_boolBytes] at htop
  subst htop
  exact ⟨⟨es, tags⟩, Tag113Extracted.of_checks hspec hwlen hpool hnums hH hT hch hok⟩

end Layer1

/-! ## Section 3: Layer 2 — Bridge to `MultiPins113.tag113_forgery_80` (Finding 2) -/

/-- Exact definitional agreement between `PQSB.Script.tag113D80` and `PQSB.pptD80`. -/
theorem tag113D80_eq_pptD80 : tag113D80 = PQSB.pptD80 := by
  funext i
  fin_cases i <;> decide

section Layer2

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- **Opening-binding hypothesis for one `tags-80` execution.**

Every opened entry belongs to the disclosed gate set `G`; every tag entry belongs to `G ∪ Tg`
(explicitly permitting forward-hashing disclosed gate openings via SHA-256 into tag inputs,
eliminated combinatorially via `PQSB.isTagArrangement_iff_union`); and each gate opening `H_i`
parses as the authentic canonical DER signature `(C.r, sTable (c.es i), 0x01)`. -/
def Tag113OpeningBound (C : CurveData q E) (G Tg : Finset (Fin 113))
    (sTable : Fin 113 → ZMod q) (w : List ByteArray) (c : Tag113Cert) : Prop :=
  (∀ i : Fin 8, c.es i ∈ G) ∧
  (∀ k : Fin 3, c.tags k ∈ G ∪ Tg) ∧
  (∀ i : Fin 8, ∃ r s, parseStrictDER (tagWitH w i) = some (r, s, 1) ∧
    (r : ZMod q) = C.r ∧ (s : ZMod q) = sTable (c.es i))

/-- Consistency of non-`0x01` digest tables `y0, y1` on the 7 shared interior post-separator
script codes (`tag113CodeAfterSep ... (i + 1)` appears both after gate `i` and before gate
`i + 1`). Automatically enforced whenever `y0, y1` arise from a single digest oracle `dig`. -/
def Tag113TablesConsistent (y0 y1 : Fin 8 → Fin 256 → ZMod q) : Prop :=
  ∀ (i : Fin 7) (v : Fin 256), v ≠ 1 → y0 i.castSucc v = y1 i.succ v

/-- **Deterministic bridge theorem (Finding 2).** From an extracted certificate `he`, opening
binding `hb`, `G.card = 8`, and the three digest-table equalities (allowing all 256 sighash-type
bytes for `T`), the selection `(c.es, c.tags)` is a valid `IsTagArrangement 113 G Tg` (with
forward-hashed gate openings eliminated by `PQSB.isTagArrangement_iff_union`) and satisfies
`PQSB.RelaxedAccepts` at every position `i : Fin 8` in `(z i.succ, z i.castSucc)` order. -/
theorem tag113_extracted_counted
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (coms : Fin 113 → ByteArray) (pub : ByteArray) (limits : Fin 8 → ℕ)
    (G Tg : Finset (Fin 113)) (hG : G.card = 8)
    (sTable : Fin 113 → ZMod q)
    (y0 y1 : Fin 8 → Fin 256 → ZMod q)
    (z : Fin 9 → ZMod q)
    (hz : ∀ k : Fin 9, dig .witnessV0 (tag113CodeAfterSep coms pub limits k) 1 = z k)
    (hy1 : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tag113CodeAfterSep coms pub limits i.castSucc) v = y1 i v)
    (hy0 : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tag113CodeAfterSep coms pub limits i.succ) v = y0 i v)
    (w : List ByteArray) (c : Tag113Cert)
    (he : Tag113Extracted ops C dig decodePt coms pub limits w c)
    (hb : Tag113OpeningBound C G Tg sTable w c) :
    PQSB.IsTagArrangement 113 G Tg c.es c.tags ∧
    ∀ i : Fin 8,
      PQSB.RelaxedAccepts C (limits i) (sTable (c.es i)) (y0 i) (y1 i)
        (z i.succ) (z i.castSucc) := by
  obtain ⟨hmemG, hmemU, hopen⟩ := hb
  have hinj : Function.Injective c.es := PQSB.injective_of_tagAccepts he.accepts
  have htinj : Function.Injective c.tags := PQSB.injective_tags_of_tagAccepts he.accepts
  have himg : Finset.univ.image c.es = G := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e hme
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hme
      exact hmemG i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hG]
  refine ⟨(PQSB.isTagArrangement_iff_union c.es c.tags).mpr ⟨hinj, himg, htinj, hmemU, he.accepts⟩,
    ?_⟩
  intro i
  obtain ⟨A, B, rH, sH, vH, xT, tT, vT, -, -, hpH, -, -, -, -, -, hx0, hxq, ht0, htq, hlen,
    e1, e2, e3, e4⟩ := he.gate_ecv i
  obtain ⟨r, s, hp', hr, hs⟩ := hopen i
  rw [hpH] at hp'
  obtain ⟨rfl, rfl, rfl⟩ : rH = r ∧ sH = s ∧ vH = 1 := by simpa using hp'
  rw [hz, hr, hs] at e1 e2
  refine ⟨A, B, xT, tT, vT, hx0, hxq, ht0, htq, hlen, e1, e2, ?_, ?_⟩
  · by_cases hv : vT = 1
    · rw [PQSB.dig, ite_eq_left hv, ← hz, ← hv]
      exact e3
    · rw [PQSB.dig, ite_eq_right hv, ← hy1 i vT hv]
      exact e3
  · by_cases hv : vT = 1
    · rw [PQSB.dig, ite_eq_left hv, ← hz, ← hv]
      exact e4
    · rw [PQSB.dig, ite_eq_right hv, ← hy0 i vT hv]
      exact e4

/-- **Existential bound-run event (`Tag113BoundRun`), mirroring `SegwitBoundRun`.**

The canonical `SIGHASH_ALL` digest vector `z : Fin 9 → ZMod q` is hit by some `CryptoSpec`
instance whose digests agree with `z` on byte `0x01` and with `y1, y0` on all 255 non-`0x01`
bytes, accepting `tag113Script` on a witness `w` carrying a bound extracted certificate `c`. -/
def Tag113BoundRun (C : CurveData q E) (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (limits : Fin 8 → ℕ) (G Tg : Finset (Fin 113)) (sTable : Fin 113 → ZMod q)
    (y0 y1 : Fin 8 → Fin 256 → ZMod q) (z : Fin 9 → ZMod q) : Prop :=
  ∃ (ops : CryptoOps) (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E) (w : List ByteArray) (c : Tag113Cert),
    CryptoSpec ops C dig decodePt ∧
    (∀ k : Fin 9, dig .witnessV0 (tag113CodeAfterSep coms pub limits k) 1 = z k) ∧
    (∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tag113CodeAfterSep coms pub limits i.castSucc) v = y1 i v) ∧
    (∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tag113CodeAfterSep coms pub limits i.succ) v = y0 i v) ∧
    evalSegwitV0 ops (tag113Script coms pub limits) w = true ∧
    Tag113Extracted ops C dig decodePt coms pub limits w c ∧
    Tag113OpeningBound C G Tg sTable w c

/-- **Universal binding-run event (`Tag113BindingRun`), mirroring `SegwitBindingRun`.**

Every extracted certificate of the accepted witness satisfies `Tag113OpeningBound`. -/
def Tag113BindingRun (C : CurveData q E) (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (limits : Fin 8 → ℕ) (G Tg : Finset (Fin 113)) (sTable : Fin 113 → ZMod q)
    (y0 y1 : Fin 8 → Fin 256 → ZMod q) (z : Fin 9 → ZMod q) : Prop :=
  ∃ (ops : CryptoOps) (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E) (w : List ByteArray),
    CryptoSpec ops C dig decodePt ∧
    (∀ k : Fin 9, dig .witnessV0 (tag113CodeAfterSep coms pub limits k) 1 = z k) ∧
    (∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tag113CodeAfterSep coms pub limits i.castSucc) v = y1 i v) ∧
    (∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tag113CodeAfterSep coms pub limits i.succ) v = y0 i v) ∧
    evalSegwitV0 ops (tag113Script coms pub limits) w = true ∧
    ∀ c : Tag113Cert, Tag113Extracted ops C dig decodePt coms pub limits w c →
      Tag113OpeningBound C G Tg sTable w c

/-- Any inhabited `Tag113BoundRun` enforces interior-suffix consistency between `y0` and `y1`. -/
theorem Tag113BoundRun.tables_consistent {C : CurveData q E} {coms : Fin 113 → ByteArray}
    {pub : ByteArray} {limits : Fin 8 → ℕ} {G Tg : Finset (Fin 113)}
    {sTable : Fin 113 → ZMod q} {y0 y1 : Fin 8 → Fin 256 → ZMod q} {z : Fin 9 → ZMod q}
    (hrun : Tag113BoundRun C coms pub limits G Tg sTable y0 y1 z) :
    Tag113TablesConsistent y0 y1 := by
  obtain ⟨_, dig, _, _, _, _, _, hy1, hy0, _, _, _⟩ := hrun
  intro i v hv
  have hidx : (i.castSucc : Fin 8).succ = (i.succ : Fin 8).castSucc := by
    ext; simp
  rw [← hy0 i.castSucc v hv, hidx, hy1 i.succ v hv]

/-- Any inhabited `Tag113BindingRun` enforces interior-suffix consistency between `y0` and `y1`. -/
theorem Tag113BindingRun.tables_consistent {C : CurveData q E} {coms : Fin 113 → ByteArray}
    {pub : ByteArray} {limits : Fin 8 → ℕ} {G Tg : Finset (Fin 113)}
    {sTable : Fin 113 → ZMod q} {y0 y1 : Fin 8 → Fin 256 → ZMod q} {z : Fin 9 → ZMod q}
    (hrun : Tag113BindingRun C coms pub limits G Tg sTable y0 y1 z) :
    Tag113TablesConsistent y0 y1 := by
  obtain ⟨_, dig, _, _, _, _, hy1, hy0, _, _⟩ := hrun
  intro i v hv
  have hidx : (i.castSucc : Fin 8).succ = (i.succ : Fin 8).castSucc := by
    ext; simp
  rw [← hy0 i.castSucc v hv, hidx, hy1 i.succ v hv]

/-- `Tag113BindingRun` implies `Tag113BoundRun` via `tag113_accept_extract`. -/
theorem Tag113BindingRun.boundRun (hpick : Tag113PickSound)
    {C : CurveData q E} {coms : Fin 113 → ByteArray} {pub : ByteArray} {limits : Fin 8 → ℕ}
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH) {G Tg : Finset (Fin 113)} {sTable : Fin 113 → ZMod q}
    {y0 y1 : Fin 8 → Fin 256 → ZMod q} {z : Fin 9 → ZMod q}
    (hrun : Tag113BindingRun C coms pub limits G Tg sTable y0 y1 z) :
    Tag113BoundRun C coms pub limits G Tg sTable y0 y1 z := by
  obtain ⟨ops, dig, decodePt, w, hspec, hz, hy1, hy0, hacc, hall⟩ := hrun
  obtain ⟨c, hext⟩ :=
    tag113_accept_extract hpick ops C dig decodePt hspec coms pub limits hcoms hpub hlim w hacc
  exact ⟨ops, dig, decodePt, w, c, hspec, hz, hy1, hy0, hacc, hext, hall c hext⟩

open scoped Classical in
/-- Event inclusion for `Tag113BoundRun` into the counted event of `PQSB.relaxed_alpha_tagged`. -/
theorem tag113_accept_event_subset (C : CurveData q E) (coms : Fin 113 → ByteArray)
    (pub : ByteArray) (limits : Fin 8 → ℕ) (G Tg : Finset (Fin 113)) (hG : G.card = 8)
    (sTable : Fin 113 → ZMod q) (y0 y1 : Fin 8 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 9 → ZMod q =>
        Tag113BoundRun C coms pub limits G Tg sTable y0 y1 z) ⊆
      Finset.univ.filter fun z : Fin 9 → ZMod q =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, PQSB.IsTagArrangement 113 G Tg f g ∧
          ∀ i, PQSB.RelaxedAccepts C (limits i) (sTable (f i)) (y0 i) (y1 i) (z i.succ)
            (z i.castSucc) := by
  intro z hz
  rw [Finset.mem_filter] at hz ⊢
  obtain ⟨-, ops, dig, decodePt, w, c, -, hzd, hy1d, hy0d, -, hext, hbind⟩ := hz
  exact ⟨Finset.mem_univ _, c.es, c.tags,
    tag113_extracted_counted ops C dig decodePt coms pub limits G Tg hG sTable y0 y1 z
      hzd hy1d hy0d w c hext hbind⟩

open scoped Classical in
/-- Event inclusion for `Tag113BindingRun` into the counted event of `PQSB.relaxed_alpha_tagged`. -/
theorem tag113_accept_event_subset_of_binding (hpick : Tag113PickSound)
    (C : CurveData q E) (coms : Fin 113 → ByteArray) (pub : ByteArray) (limits : Fin 8 → ℕ)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH) (G Tg : Finset (Fin 113)) (hG : G.card = 8)
    (sTable : Fin 113 → ZMod q) (y0 y1 : Fin 8 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 9 → ZMod q =>
        Tag113BindingRun C coms pub limits G Tg sTable y0 y1 z) ⊆
      Finset.univ.filter fun z : Fin 9 → ZMod q =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, PQSB.IsTagArrangement 113 G Tg f g ∧
          ∀ i, PQSB.RelaxedAccepts C (limits i) (sTable (f i)) (y0 i) (y1 i) (z i.succ)
            (z i.castSucc) := by
  refine Finset.Subset.trans ?_
    (tag113_accept_event_subset C coms pub limits G Tg hG sTable y0 y1)
  intro z hz
  rw [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, hz.2.boundRun hpick hcoms hpub hlim⟩

open scoped Classical in
/-- **Event inclusion for every accepting witness in a fixed context family outside bad openings
(Finding 2).**

Rather than filtering only already-bound witnesses, fix a concrete context family
`(opsOf z, digOf z, decOf z)` indexed by the canonical `SIGHASH_ALL` digest vector `z`. For
every `z`, if there exists **any** witness `w` accepted by `evalSegwitV0` on `tag113Script`,
then either:
* `z` lies in the counted `IsTagArrangement ∧ RelaxedAccepts` event, or
* `w` produces an extracted certificate `c` violating `Tag113OpeningBound` (which
  `extracted_opening_or_bad` below maps into `BadHashOpening`).

Consequently, the set of `z` admitting an accepting witness without a bad opening is a subset
of the counted event. -/
theorem tag113_context_accept_event_subset (hpick : Tag113PickSound)
    (C : CurveData q E) (coms : Fin 113 → ByteArray) (pub : ByteArray) (limits : Fin 8 → ℕ)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH) (G Tg : Finset (Fin 113)) (hG : G.card = 8)
    (sTable : Fin 113 → ZMod q) (y0 y1 : Fin 8 → Fin 256 → ZMod q)
    (opsOf : (Fin 9 → ZMod q) → CryptoOps)
    (digOf : (Fin 9 → ZMod q) → SigVersion → ByteArray → Fin 256 → ZMod q)
    (decOf : (Fin 9 → ZMod q) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 9), digOf z .witnessV0 (tag113CodeAfterSep coms pub limits k) 1 = z k)
    (hy1 : ∀ z (i : Fin 8) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tag113CodeAfterSep coms pub limits i.castSucc) v = y1 i v)
    (hy0 : ∀ z (i : Fin 8) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tag113CodeAfterSep coms pub limits i.succ) v = y0 i v)
    (Bad : (Fin 9 → ZMod q) → Prop)
    (hbad : ∀ z w c,
      Tag113Extracted (opsOf z) C (digOf z) (decOf z) coms pub limits w c →
      Tag113OpeningBound C G Tg sTable w c ∨ Bad z) :
    (Finset.univ.filter fun z : Fin 9 → ZMod q =>
        (∃ w, evalSegwitV0 (opsOf z) (tag113Script coms pub limits) w = true) ∧ ¬ Bad z) ⊆
      Finset.univ.filter fun z : Fin 9 → ZMod q =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, PQSB.IsTagArrangement 113 G Tg f g ∧
          ∀ i, PQSB.RelaxedAccepts C (limits i) (sTable (f i)) (y0 i) (y1 i) (z i.succ)
            (z i.castSucc) := by
  intro z hmem
  rw [Finset.mem_filter] at hmem ⊢
  obtain ⟨-, ⟨w, hacc⟩, hnbad⟩ := hmem
  obtain ⟨c, hext⟩ := tag113_accept_extract hpick (opsOf z) C (digOf z) (decOf z) (hspec z)
    coms pub limits hcoms hpub hlim w hacc
  have hbind : Tag113OpeningBound C G Tg sTable w c :=
    (hbad z w c hext).resolve_right hnbad
  exact ⟨Finset.mem_univ _, c.es, c.tags,
    tag113_extracted_counted (opsOf z) C (digOf z) (decOf z) coms pub limits G Tg hG sTable
      y0 y1 z (hz z) (hy1 z) (hy0 z) w c hext hbind⟩

open scoped Classical in
/-- General probability form bridging `Tag113BoundRun` to `PQSB.relaxed_alpha_tagged_prob`. -/
theorem tag113_accept_prob (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (limits : Fin 8 → ℕ) (hL : ∀ i, 2 * Lmax (limits i - 7 - derLen C.r.val) < q)
    (G Tg : Finset (Fin 113)) (hG : G.card = 8)
    (sTable : Fin 113 → ZMod q) (y0 y1 : Fin 8 → Fin 256 → ZMod q) :
    ((Finset.univ.filter fun z : Fin 9 → ZMod q =>
        Tag113BoundRun C coms pub limits G Tg sTable y0 y1 z).card : ℚ) / (q : ℚ) ^ 9
      ≤ PQSB.tagArrangementCount 113 G Tg * ∏ i, pD C (limits i)
        + ∑ i : Fin 8, (Nat.descFactorial 8 ((i : ℕ) + 1) : ℚ)
            * (∏ j : Fin 8, if j < i then pD C (limits j) else 1) * DeltaD C (limits i) :=
  le_trans
    (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card
        (tag113_accept_event_subset C coms pub limits G Tg hG sTable y0 y1)))
      (by positivity))
    (PQSB.relaxed_alpha_tagged_prob C hq hfr hneg limits hL sTable y0 y1 G Tg)

open scoped Classical in
/-- General probability form bridging `Tag113BindingRun` to `PQSB.relaxed_alpha_tagged_prob`. -/
theorem tag113_accept_prob_of_binding (hpick : Tag113PickSound)
    (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (limits : Fin 8 → ℕ) (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH) (hL : ∀ i, 2 * Lmax (limits i - 7 - derLen C.r.val) < q)
    (G Tg : Finset (Fin 113)) (hG : G.card = 8)
    (sTable : Fin 113 → ZMod q) (y0 y1 : Fin 8 → Fin 256 → ZMod q) :
    ((Finset.univ.filter fun z : Fin 9 → ZMod q =>
        Tag113BindingRun C coms pub limits G Tg sTable y0 y1 z).card : ℚ) / (q : ℚ) ^ 9
      ≤ PQSB.tagArrangementCount 113 G Tg * ∏ i, pD C (limits i)
        + ∑ i : Fin 8, (Nat.descFactorial 8 ((i : ℕ) + 1) : ℚ)
            * (∏ j : Fin 8, if j < i then pD C (limits j) else 1) * DeltaD C (limits i) :=
  le_trans
    (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card
        (tag113_accept_event_subset_of_binding hpick C coms pub limits hcoms hpub hlim
          G Tg hG sTable y0 y1)))
      (by positivity))
    (PQSB.relaxed_alpha_tagged_prob C hq hfr hneg limits hL sTable y0 y1 G Tg)

end Layer2

theorem tag113_singleSigScriptCode (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (limits : Fin 8 → ℕ) (k : Fin 9) (sig : ByteArray) :
    singleSigScriptCode .witnessV0 (tag113Script coms pub limits)
      (tag113SepOffset coms limits k) sig = tag113CodeAfterSep coms pub limits k :=
  tag113Script_extract_sep coms pub limits k

theorem tag113D80_le_maxPush (i : Fin 8) : tag113D80 i ≤ MAX_PUSH := by
  fin_cases i <;> decide

section Secp80

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- **Script-level 80-bit density bound for `tags-80`.**

For any `μ ≤ 1` disclosure `(G, Tg)` with `G.card = 8`, the fraction `α` of canonical
`SIGHASH_ALL` digest vectors `z : Fin 9 → ZMod secpQ` in `Tag113BindingRun` satisfies
`α^1000 * 2^79999 < 1` (i.e., `α < 2^(-79.999)`). -/
theorem tag113_forgery_80_script (hpick : Tag113PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (sTable : Fin 113 → ZMod PQSB.secpQ) (y0 y1 : Fin 8 → Fin 256 → ZMod PQSB.secpQ)
    (G Tg : Finset (Fin 113)) (hG : G.card = 8) (hA : PQSB.tagArrangementCount 113 G Tg ≤ 1) :
    (((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
        Tag113BindingRun C coms pub tag113D80 G Tg sTable y0 y1 z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 < 1 := by
  have hsub := tag113_accept_event_subset_of_binding hpick C coms pub tag113D80 hcoms hpub
    tag113D80_le_maxPush G Tg hG sTable y0 y1
  have hbound := PQSB.tag113_forgery_80 C hr hc sTable y0 y1 G Tg hA
  rw [← tag113D80_eq_pptD80] at hbound
  have hqnonneg : (0 : ℚ) ≤ (PQSB.secpQ : ℚ) ^ 9 := pow_nonneg (Nat.cast_nonneg _) 9
  have hcard :
      ((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
          Tag113BindingRun C coms pub tag113D80 G Tg sTable y0 y1 z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 9 ≤
      ((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
          ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, PQSB.IsTagArrangement 113 G Tg f g ∧
            ∀ i, PQSB.RelaxedAccepts C (tag113D80 i) (sTable (f i)) (y0 i) (y1 i)
              (z i.succ) (z i.castSucc)).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 9 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hqnonneg
  have h2nonneg : (0 : ℚ) ≤ (2 : ℚ) ^ 79999 := pow_nonneg (by norm_num) 79999
  have hpow :
      (((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
          Tag113BindingRun C coms pub tag113D80 G Tg sTable y0 y1 z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 ≤
      (((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
          ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, PQSB.IsTagArrangement 113 G Tg f g ∧
            ∀ i, PQSB.RelaxedAccepts C (tag113D80 i) (sTable (f i)) (y0 i) (y1 i)
              (z i.succ) (z i.castSucc)).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hqnonneg) hcard 1000) h2nonneg
  exact lt_of_le_of_lt hpow hbound

open scoped Classical in
/-- Same 80-bit density bound for the real-context event of **every** accepting witness outside
`Bad` (`tag113_context_accept_event_subset`). -/
theorem tag113_forgery_80_of_context (hpick : Tag113PickSound)
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (sTable : Fin 113 → ZMod PQSB.secpQ) (y0 y1 : Fin 8 → Fin 256 → ZMod PQSB.secpQ)
    (G Tg : Finset (Fin 113)) (hG : G.card = 8) (hA : PQSB.tagArrangementCount 113 G Tg ≤ 1)
    (opsOf : (Fin 9 → ZMod PQSB.secpQ) → CryptoOps)
    (digOf : (Fin 9 → ZMod PQSB.secpQ) → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decOf : (Fin 9 → ZMod PQSB.secpQ) → ByteArray → Option E)
    (hspec : ∀ z, CryptoSpec (opsOf z) C (digOf z) (decOf z))
    (hz : ∀ z (k : Fin 9), digOf z .witnessV0 (tag113CodeAfterSep coms pub tag113D80 k) 1 = z k)
    (hy1 : ∀ z (i : Fin 8) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tag113CodeAfterSep coms pub tag113D80 i.castSucc) v = y1 i v)
    (hy0 : ∀ z (i : Fin 8) (v : Fin 256), v ≠ 1 →
      digOf z .witnessV0 (tag113CodeAfterSep coms pub tag113D80 i.succ) v = y0 i v)
    (Bad : (Fin 9 → ZMod PQSB.secpQ) → Prop)
    (hbad : ∀ z w c,
      Tag113Extracted (opsOf z) C (digOf z) (decOf z) coms pub tag113D80 w c →
      Tag113OpeningBound C G Tg sTable w c ∨ Bad z) :
    (((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
        (∃ w, evalSegwitV0 (opsOf z) (tag113Script coms pub tag113D80) w = true) ∧ ¬ Bad z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 < 1 := by
  have hsub := tag113_context_accept_event_subset hpick C coms pub tag113D80 hcoms hpub
    tag113D80_le_maxPush G Tg hG sTable y0 y1 opsOf digOf decOf hspec hz hy1 hy0 Bad hbad
  have hbound := PQSB.tag113_forgery_80 C hr hc sTable y0 y1 G Tg hA
  rw [← tag113D80_eq_pptD80] at hbound
  have hqnonneg : (0 : ℚ) ≤ (PQSB.secpQ : ℚ) ^ 9 := pow_nonneg (Nat.cast_nonneg _) 9
  have hcard :
      ((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
          (∃ w, evalSegwitV0 (opsOf z) (tag113Script coms pub tag113D80) w = true) ∧
            ¬ Bad z).card : ℚ) / (PQSB.secpQ : ℚ) ^ 9 ≤
      ((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
          ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, PQSB.IsTagArrangement 113 G Tg f g ∧
            ∀ i, PQSB.RelaxedAccepts C (tag113D80 i) (sTable (f i)) (y0 i) (y1 i)
              (z i.succ) (z i.castSucc)).card : ℚ) / (PQSB.secpQ : ℚ) ^ 9 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hqnonneg
  have hpow := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hqnonneg) hcard 1000)
    (pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) 79999)
  exact lt_of_le_of_lt hpow hbound

end Secp80

/-! ## Section 4: Disclosure multiplicity and explicit `BadHashOpening` (Finding 3) -/

/-- A single disclosed set of gate entries `G` and tag entries `Tg`. -/
structure Tag113Disclosure where
  G  : Finset (Fin 113)
  Tg : Finset (Fin 113)

/-- Predicate modeling the checks enforced by the `tags-80` signer (`lygos-qsb/src/pins.rs`,
`check_solution`) before releasing a single spend disclosure `d` for selected openings `es` and
tags `ts`: the pool rule accepts `(es, ts)`, `d` discloses exactly the images of `es` and `ts`,
and the arrangement count of `(d.G, d.Tg)` meets the level-80 cutoff `≤ 1`. -/
structure Tags80SignerReleased (es : Fin 8 → Fin 113) (ts : Fin 3 → Fin 113)
    (d : Tag113Disclosure) : Prop where
  pool_accepts : PQSB.TagAccepts 113 es ts
  G_eq         : d.G = Finset.univ.image es
  Tg_eq        : d.Tg = Finset.univ.image ts
  cap_check    : PQSB.tagArrangementCount 113 d.G d.Tg ≤ 1

/-- **Exact multiplicity `μ = 1` for a signer-released disclosure (Finding 3).**

Derived per released solution `d` (not a global property of the script): `TagAccepts` supplies
injectivity (`G.card = 8`, `Tg.card = 3`) and the lower bound `1 ≤ tagArrangementCount`, while
the signer's cutoff check supplies `≤ 1`, yielding exact `tagArrangementCount 113 d.G d.Tg = 1`.
-/
theorem published_tags80_count {es : Fin 8 → Fin 113} {ts : Fin 3 → Fin 113}
    {d : Tag113Disclosure} (h : Tags80SignerReleased es ts d) :
    d.G.card = 8 ∧ d.Tg.card = 3 ∧ PQSB.tagArrangementCount 113 d.G d.Tg = 1 := by
  have hG : d.G.card = 8 := by
    rw [h.G_eq]; exact PQSB.card_gates_of_tagAccepts h.pool_accepts
  have hTg : d.Tg.card = 3 := by
    rw [h.Tg_eq]; exact PQSB.card_tags_of_tagAccepts h.pool_accepts
  have hge : 1 ≤ PQSB.tagArrangementCount 113 d.G d.Tg := by
    rw [h.G_eq, h.Tg_eq]; exact PQSB.one_le_tagArrangementCount h.pool_accepts
  exact ⟨hG, hTg, le_antisymm h.cap_check hge⟩

section BadEvent

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- Concrete execution context linking commitments to the vault's canonical openings and tags. -/
structure Tag113Execution (q : ℕ) [Fact q.Prime] (E : Type*) [AddCommGroup E]
    [Module (ZMod q) E] where
  ops          : CryptoOps
  curve        : CurveData q E
  dig          : SigVersion → ByteArray → Fin 256 → ZMod q
  decodePt     : ByteArray → Option E
  coms         : Fin 113 → ByteArray
  pub          : ByteArray
  limits       : Fin 8 → ℕ
  sTable       : Fin 113 → ZMod q
  openingBytes : Fin 113 → ByteArray
  tagBytes     : Fin 113 → ByteArray

/-- Real single-disclosure commitment provenance for a vault execution `tr` and disclosure `d`:
each `coms j` is `HASH160(openingBytes j)`, each `tagBytes j` is `SHA256(openingBytes j)`, and
each `openingBytes j` is the canonical DER opening `(curve.r, sTable j, 0x01)`. -/
structure RealSingleDisclosureExecution (tr : Tag113Execution q E)
    (d : Tag113Disclosure) : Prop where
  coms_eq    : ∀ j : Fin 113, tr.coms j = tr.ops.hash160 (tr.openingBytes j)
  tags_eq    : ∀ j : Fin 113, tr.tagBytes j = tr.ops.sha256 (tr.openingBytes j)
  opening_der : ∀ j : Fin 113, ∃ r s,
    parseStrictDER (tr.openingBytes j) = some (r, s, 1) ∧
    (r : ZMod q) = tr.curve.r ∧ (s : ZMod q) = tr.sTable j

/-- **Explicit named bad-opening event (Finding 3).**

Decomposes every way an extracted spend `(w, c)` can violate `Tag113OpeningBound` relative to
the single released disclosure `d = (d.G, d.Tg)` into independently identifiable cryptographic
bad events:
1. **HASH160 alternate opening:** a witness opening `tagWitH w i ≠ openingBytes (c.es i)`
   collides under `HASH160` with `openingBytes (c.es i)` (collision / second preimage).
2. **Undisclosed opening shown:** the witness presents the canonical `openingBytes (c.es i)`
   for an entry `c.es i ∉ d.G` never disclosed by the signer (hidden-secret guess / leak).
3. **RIPEMD-160 alternate or undisclosed tag:** for a pin entry `c.tags k ∉ d.G ∪ d.Tg`, the
   witness presents either an alternate `RIPEMD-160` preimage colliding with `tagBytes (c.tags k)`
   or the exact undisclosed `tagBytes (c.tags k)` itself.

Bounding `Pr[BadHashOpening] ≤ εbinding` is outside this file (see `BadHashOpeningProbObligation`
in `PQSB.Script.Tag113Obligations`). -/
def BadHashOpening (tr : Tag113Execution q E) (d : Tag113Disclosure)
    (w : List ByteArray) (c : Tag113Cert) : Prop :=
  (∃ i : Fin 8, tagWitH w i ≠ tr.openingBytes (c.es i) ∧
    tr.ops.hash160 (tagWitH w i) = tr.ops.hash160 (tr.openingBytes (c.es i))) ∨
  (∃ i : Fin 8, c.es i ∉ d.G ∧ tagWitH w i = tr.openingBytes (c.es i)) ∨
  (∃ k : Fin 3, c.tags k ∉ d.G ∪ d.Tg ∧
    ((tagWitTag w k ≠ tr.tagBytes (c.tags k) ∧
        tr.ops.ripemd160 (tagWitTag w k) = tr.ops.ripemd160 (tr.tagBytes (c.tags k))) ∨
      tagWitTag w k = tr.tagBytes (c.tags k)))

/-- **Binding trichotomy (Finding 3):** in any `RealSingleDisclosureExecution`, every extracted
certificate `(w, c)` either satisfies `Tag113OpeningBound` or triggers `BadHashOpening`. -/
theorem extracted_opening_or_bad {tr : Tag113Execution q E} {d : Tag113Disclosure}
    {w : List ByteArray} {c : Tag113Cert}
    (ht : RealSingleDisclosureExecution tr d)
    (he : Tag113Extracted tr.ops tr.curve tr.dig tr.decodePt tr.coms tr.pub tr.limits w c) :
    Tag113OpeningBound tr.curve d.G d.Tg tr.sTable w c ∨ BadHashOpening tr d w c := by
  by_cases hH : ∀ i : Fin 8, tagWitH w i = tr.openingBytes (c.es i)
  · by_cases hG : ∀ i : Fin 8, c.es i ∈ d.G
    · by_cases hT : ∀ k : Fin 3, c.tags k ∈ d.G ∪ d.Tg
      · refine Or.inl ⟨hG, hT, fun i => ?_⟩
        rw [hH i]
        exact ht.opening_der (c.es i)
      · push Not at hT
        obtain ⟨k, hk⟩ := hT
        right; right; right
        refine ⟨k, hk, ?_⟩
        by_cases hteq : tagWitTag w k = tr.tagBytes (c.tags k)
        · exact Or.inr hteq
        · left
          refine ⟨hteq, ?_⟩
          have hcom := he.tag_commit k
          rw [ht.coms_eq, CryptoOps.hash160, ← ht.tags_eq] at hcom
          exact hcom
    · push Not at hG
      obtain ⟨i, hi⟩ := hG
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, hH i⟩))
  · push Not at hH
    obtain ⟨i, hi⟩ := hH
    refine Or.inr (Or.inl ⟨i, hi, ?_⟩)
    rw [he.h_commit i, ht.coms_eq]

end BadEvent

/-! ## Section 5: Witness assembly, derived opening lengths, and completeness (Finding 8) -/

/-- Bottom-first 45-item wire witness matching `lygos-qsb/src/pins.rs:witness` verbatim:
`[sigOrd, tag_0, tag_1, tag_2]`, then for `i = 7, 6, …, 0` the group `[T_i, A_i, H_i, B_i, w_i]`,
followed by the witness script `script`. -/
def mkTag113WireWitness (wNums : Fin 8 → ℕ) (B H A T : Fin 8 → ByteArray)
    (tags : Fin 3 → ByteArray) (sigOrd script : ByteArray) : List ByteArray :=
  [sigOrd, tags 0, tags 1, tags 2] ++
  ((List.finRange 8).reverse.flatMap fun i =>
    [T i, A i, H i, B i, encodeNum (wNums i : ℤ)]) ++
  [script]

/-- Top-first 44-item witness stack passed to `evalSegwitV0`:
for `i = 0, …, 7` the group `[w_i, B_i, H_i, A_i, T_i]`, followed by
`[tag_2, tag_1, tag_0, sigOrd]`. -/
def mkTag113Witness (wNums : Fin 8 → ℕ) (B H A T : Fin 8 → ByteArray)
    (tags : Fin 3 → ByteArray) (sigOrd : ByteArray) : List ByteArray :=
  ((List.finRange 8).flatMap fun i =>
    [encodeNum (wNums i : ℤ), B i, H i, A i, T i]) ++
  [tags 2, tags 1, tags 0, sigOrd]

/-- **Witness-order adapter theorem (Finding 8).** The wire witness emitted by the builder ends
in `script`, and reversing only its 44-item payload (`wire.dropLast.reverse`) yields the exact
top-first stack `mkTag113Witness`. -/
theorem mkTag113WireWitness_adapter (wNums : Fin 8 → ℕ) (B H A T : Fin 8 → ByteArray)
    (tags : Fin 3 → ByteArray) (sigOrd script : ByteArray) :
    (mkTag113WireWitness wNums B H A T tags sigOrd script).getLast? = some script ∧
    (mkTag113WireWitness wNums B H A T tags sigOrd script).dropLast.reverse =
      mkTag113Witness wNums B H A T tags sigOrd := by
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  constructor
  · unfold mkTag113WireWitness
    simp [hfr]
  · unfold mkTag113WireWitness mkTag113Witness
    simp [hfr]

theorem mkTag113Witness_length (wNums : Fin 8 → ℕ) (B H A T : Fin 8 → ByteArray)
    (tags : Fin 3 → ByteArray) (sigOrd : ByteArray) :
    (mkTag113Witness wNums B H A T tags sigOrd).length = 44 := by
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp [mkTag113Witness, hfr]

theorem tagWitNum_mkTag113Witness (wNums : Fin 8 → ℕ) (B H A T : Fin 8 → ByteArray)
    (tags : Fin 3 → ByteArray) (sigOrd : ByteArray) (i : Fin 8) :
    tagWitNum (mkTag113Witness wNums B H A T tags sigOrd) i = encodeNum (wNums i : ℤ) := by
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  fin_cases i <;> simp [tagWitNum, mkTag113Witness, hfr]

theorem tagWitB_mkTag113Witness (wNums : Fin 8 → ℕ) (B H A T : Fin 8 → ByteArray)
    (tags : Fin 3 → ByteArray) (sigOrd : ByteArray) (i : Fin 8) :
    tagWitB (mkTag113Witness wNums B H A T tags sigOrd) i = B i := by
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  fin_cases i <;> simp [tagWitB, mkTag113Witness, hfr]

theorem tagWitH_mkTag113Witness (wNums : Fin 8 → ℕ) (B H A T : Fin 8 → ByteArray)
    (tags : Fin 3 → ByteArray) (sigOrd : ByteArray) (i : Fin 8) :
    tagWitH (mkTag113Witness wNums B H A T tags sigOrd) i = H i := by
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  fin_cases i <;> simp [tagWitH, mkTag113Witness, hfr]

theorem tagWitA_mkTag113Witness (wNums : Fin 8 → ℕ) (B H A T : Fin 8 → ByteArray)
    (tags : Fin 3 → ByteArray) (sigOrd : ByteArray) (i : Fin 8) :
    tagWitA (mkTag113Witness wNums B H A T tags sigOrd) i = A i := by
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  fin_cases i <;> simp [tagWitA, mkTag113Witness, hfr]

theorem tagWitT_mkTag113Witness (wNums : Fin 8 → ℕ) (B H A T : Fin 8 → ByteArray)
    (tags : Fin 3 → ByteArray) (sigOrd : ByteArray) (i : Fin 8) :
    tagWitT (mkTag113Witness wNums B H A T tags sigOrd) i = T i := by
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  fin_cases i <;> simp [tagWitT, mkTag113Witness, hfr]

/-- Verifies tag index `42 - k.val` on `mkTag113Witness` (`tag_0` at 42, `tag_1` at 41, `tag_2`
at 40). -/
theorem tagWitTag_mkTag113Witness (wNums : Fin 8 → ℕ) (B H A T : Fin 8 → ByteArray)
    (tags : Fin 3 → ByteArray) (sigOrd : ByteArray) (k : Fin 3) :
    tagWitTag (mkTag113Witness wNums B H A T tags sigOrd) k = tags k := by
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  fin_cases k <;> simp [tagWitTag, mkTag113Witness, hfr]

theorem tagWitOrdSig_mkTag113Witness (wNums : Fin 8 → ℕ) (B H A T : Fin 8 → ByteArray)
    (tags : Fin 3 → ByteArray) (sigOrd : ByteArray) :
    tagWitOrdSig (mkTag113Witness wNums B H A T tags sigOrd) = sigOrd := by
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp [tagWitOrdSig, mkTag113Witness, hfr]

theorem mem_mkTag113Witness_iff {wNums : Fin 8 → ℕ} {B H A T : Fin 8 → ByteArray}
    {tags : Fin 3 → ByteArray} {sigOrd b : ByteArray} :
    b ∈ mkTag113Witness wNums B H A T tags sigOrd ↔
      (∃ i : Fin 8, b = encodeNum (wNums i : ℤ) ∨ b = B i ∨ b = H i ∨ b = A i ∨ b = T i) ∨
      (∃ k : Fin 3, b = tags k) ∨ b = sigOrd := by
  unfold mkTag113Witness
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro (⟨i, h⟩ | (rfl | rfl | rfl | rfl))
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr (Or.inl ⟨2, rfl⟩)
    · exact Or.inr (Or.inl ⟨1, rfl⟩)
    · exact Or.inr (Or.inl ⟨0, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨i, h⟩ | ⟨k, rfl⟩ | rfl)
    · exact Or.inl ⟨i, h⟩
    · fin_cases k <;> simp
    · simp

/-- **Low-S scalar DER length bound (Finding 8).** Every low-S secp256k1 scalar
`0 < s ≤ secpQ / 2` satisfies `s < 2^255`, so its DER integer payload is at most 32 bytes. -/
theorem derLen_le_32_of_lowS {s : ℕ} (hs : s ≤ PQSB.secpQ / 2) : PQSB.derLen s ≤ 32 := by
  have hlt : s < 2 ^ 255 := by
    have hq : PQSB.secpQ / 2 < 2 ^ 255 := by unfold PQSB.secpQ; norm_num
    omega
  have hsize : Nat.size s ≤ 255 := Nat.size_le.mpr hlt
  unfold PQSB.derLen
  omega

/-- **Derived opening size bound `H.size ≤ 60` (Finding 8).** Any strict-DER opening with fixed
`r = secpR` (`derLen secpR = 21`) and low-S scalar `0 < s ≤ secpQ / 2` (`derLen s ≤ 32`) has
byte length at most `21 + 32 + 7 = 60` (matching `lygos-qsb/src/pins.rs:OPENING_MAX`). -/
theorem opening_size_le_60_of_lowS {H : ByteArray} {s : ℕ} {v : Fin 256}
    (hder : parseStrictDER H = some (PQSB.secpR, s, v))
    (hs0 : 0 < s) (hs : s ≤ PQSB.secpQ / 2) : H.size ≤ 60 := by
  have hr0 : 0 < PQSB.secpR := by unfold PQSB.secpR; norm_num
  have hsz := parseStrictDER_size hder hr0 hs0
  have hrlen : PQSB.derLen PQSB.secpR = 21 := PQSB.derLen_secpR
  have hslen := derLen_le_32_of_lowS hs
  omega

/-- Every nonnegative witness depth `w < 128` encodes as a `CScriptNum` of at most 1 byte. -/
theorem encodeNum_tag113_size_le_one {w : ℕ} (hw : w < 128) :
    (encodeNum (w : ℤ)).size ≤ 1 := by
  rcases w with _ | n
  · decide
  · have hbytes : natToLEBytes (n + 1) = [UInt8.ofNat (n + 1)] := by
      have hdiv : (n + 1) / 256 = 0 := by omega
      have hmod : (n + 1) % 256 = n + 1 := by omega
      rw [natToLEBytes.eq_def]
      simp only [hdiv, hmod]
      rw [natToLEBytes.eq_def]
    have hbit : ((UInt8.ofNat (n + 1)) &&& 0x80 != 0) = false := by
      have hz : (UInt8.ofNat (n + 1) &&& 0x80) = 0 :=
        (uint8_and_0x80_eq_zero_iff (UInt8.ofNat (n + 1))).mpr (by simp; omega)
      rw [hz]; rfl
    have hne : (((n + 1 : ℕ) : ℤ) == 0) = false := by
      rw [beq_eq_false_iff_ne]; omega
    have hnn : ¬ (((n + 1 : ℕ) : ℤ) < 0) := by omega
    unfold encodeNum
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast, hbytes, List.reverse_cons,
      List.reverse_nil, List.nil_append, hbit, hnn]
    change (Array.mk [UInt8.ofNat (n + 1)]).size ≤ 1
    simp

section ForwardPoolDrop

variable {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}

theorem evalOps_replicate_2drop_run (k : ℕ) {P R : Stack} {n pc pb : ℕ}
    (hP : P.length = 2 * k) (hn : n + k ≤ MAX_OPS) (hlen : (P ++ R).length ≤ MAX_STACK) :
    evalOps ops ver script ((List.replicate k OP_2DROP).map opItem) (mkSt (P ++ R) n pc pb) =
      some (mkSt R (n + k) (pc + k) pb) := by
  induction k generalizing P n pc with
  | zero =>
    have hnil : P = [] := List.eq_nil_of_length_eq_zero hP
    subst hnil
    simp [evalOps]
  | succ k ih =>
    rcases P with _ | ⟨x0, _ | ⟨x1, P'⟩⟩
    · simp at hP
    · simp at hP; omega
    · simp only [List.length_cons] at hP
      have hP' : P'.length = 2 * k := by omega
      simp only [List.replicate_succ, List.map_cons, evalOps_cons, Option.bind_eq_some_iff]
      refine ⟨mkSt (P' ++ R) (n + 1) (pc + 1) pb, ?_, ?_⟩
      · exact step_2drop_iff.mpr ⟨x0, x1, P' ++ R, rfl, by omega,
          by simp only [List.length_append, List.length_cons] at hlen ⊢; omega, rfl⟩
      · have hrec := ih hP' (n := n + 1) (pc := pc + 1) (by omega)
          (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
        rw [hrec]
        congr 1
        exact mkSt_eq rfl (by omega) (by omega) rfl

theorem dropPool_102_run {P R : Stack} {n pc pb : ℕ}
    (hP : P.length = 102) (hn : n + 51 ≤ MAX_OPS) (hlen : (P ++ R).length ≤ MAX_STACK) :
    Runs ops ver script (segwitDropPool 102) (mkSt (P ++ R) n pc pb)
      (mkSt R (n + 51) (pc + (segwitDropPool 102).size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + 51, ?_⟩
  rw [runs_iff_of_parse (parse_dropPool 102)]
  simpa using evalOps_replicate_2drop_run (ops := ops) (ver := ver) (script := script) 51
    hP hn hlen

end ForwardPoolDrop

/-- **Generic assembly completeness for `tag113Script`** over any length vector `limits` with
`∀ i, limits i ≤ MAX_PUSH` (parameterized by `Tag113PickRun`). -/
theorem tag113_complete_generic (hpickRun : Tag113PickRun)
    (ops : CryptoOps) (coms : Fin 113 → ByteArray) (pub : ByteArray) (limits : Fin 8 → ℕ)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH)
    (hscript : (tag113Script coms pub limits).size ≤ MAX_SCRIPT)
    (es : Fin 8 → Fin 113) (ts : Fin 3 → Fin 113) (wNums : Fin 8 → ℕ) (rest : List (Fin 113))
    (hrun : PQSB.tagPoolRun (List.finRange 113) es ts = some (wNums, rest))
    (B H A T : Fin 8 → ByteArray) (tags : Fin 3 → ByteArray) (sigOrd : ByteArray)
    (hH : ∀ i, ops.hash160 (H i) = coms (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = coms (ts k))
    (hpush : (∀ i, (B i).size ≤ MAX_PUSH ∧ (H i).size ≤ MAX_PUSH ∧
        (A i).size ≤ MAX_PUSH ∧ (T i).size ≤ MAX_PUSH) ∧
      (∀ k, (tags k).size ≤ MAX_PUSH) ∧ sigOrd.size ≤ MAX_PUSH)
    (hgates : ∀ i : Fin 8,
      Tag113GateChecks ops .witnessV0 (tag113Script coms pub limits) coms limits
        (mkTag113Witness wNums B H A T tags sigOrd) i)
    (hord : checkSig ops .witnessV0 (tag113CodeAfterSep coms pub limits (Fin.last 8))
      sigOrd pub = some true) :
    evalSegwitV0 ops (tag113Script coms pub limits)
      (mkTag113Witness wNums B H A T tags sigOrd) = true := by
  set w := mkTag113Witness wNums B H A T tags sigOrd
  set sc := tag113Script coms pub limits
  have hwlen : w.length = 44 := mkTag113Witness_length wNums B H A T tags sigOrd
  have hnums_lt : ∀ i : Fin 8, wNums i < 128 := PQSB.tag113_numbers_lt hrun
  have hnums_dec : ∀ i : Fin 8, decodeNum (tagWitNum w i) = some (Int.ofNat (wNums i)) := by
    intro i
    rw [tagWitNum_mkTag113Witness]
    exact decodeNum_encodeNum_nat (by have := hnums_lt i; omega)
  have hH' : ∀ i : Fin 8, ops.hash160 (tagWitH w i) = coms (es i) := by
    intro i; rw [tagWitH_mkTag113Witness]; exact hH i
  have hT' : ∀ k : Fin 3, ops.ripemd160 (tagWitTag w k) = coms (ts k) := by
    intro k; rw [tagWitTag_mkTag113Witness]; exact hT k
  have hrest_len : rest.length = 102 := PQSB.rest_length_of_tagAccepts hrun
  have hA : Runs ops .witnessV0 sc (segwitPushComs coms) (mkSt w 0 0 0)
      (mkSt ((List.finRange 113).map coms ++ w) 0 (0 + (segwitPushComs coms).size) 0) := by
    have h := runs_pushes (ops := ops) (ver := .witnessV0) (script := sc)
      (bs := (List.finRange 113).reverse.map coms) (S := w) (n := 0) (pc := 0) (pb := 0)
      (fun b hb => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
        rw [hcoms j]; decide)
      (Nat.zero_le _) (by simp [hwlen, MAX_STACK])
    rw [← segwitPushComs_eq, ← List.map_reverse, List.reverse_reverse] at h
    exact h
  have hB := hpickRun ops .witnessV0 sc coms w es ts wNums rest 0
    (0 + (segwitPushComs coms).size) 0 hwlen hrun hnums_dec hH' hT' (by decide)
  have hC : Runs ops .witnessV0 sc (segwitDropPool 102)
      (mkSt (rest.map coms ++ (witGroups 0 w 0 8 ++ [tagWitOrdSig w])) 61
        (0 + (segwitPushComs coms).size + tag113PickPhase.size) 0)
      (mkSt (witGroups 0 w 0 8 ++ [tagWitOrdSig w]) 112
        (0 + (segwitPushComs coms).size + tag113PickPhase.size + (segwitDropPool 102).size) 0) := by
    refine dropPool_102_run (by rw [List.length_map, hrest_len]) (by decide) ?_
    rw [List.length_append, List.length_append, List.length_map, hrest_len,
      witGroups_length 0 w 0 8]
    simp only [List.length_singleton, MAX_STACK]
    omega
  have hpc_pref :
      0 + (segwitPushComs coms).size + tag113PickPhase.size + (segwitDropPool 102).size =
      (tag113Prefix coms).size := by
    simp only [tag113Prefix, ByteArray.size_append]; omega
  rw [hpc_pref] at hC
  obtain ⟨pcD, hD⟩ := tag113_gates_run (ops := ops) (ver := .witnessV0) (script := sc)
    (coms := coms) (limits := limits) hlim (w := w) (R0 := [tagWitOrdSig w]) (n := 112)
    hgates (by decide) (by simp only [List.length_singleton, MAX_STACK]; omega)
  have hord' : checkSig ops .witnessV0
      (singleSigScriptCode .witnessV0 sc (tag113SepOffset coms limits (Fin.last 8))
        (tagWitOrdSig w)) (tagWitOrdSig w) pub = some true := by
    rw [tag113_singleSigScriptCode coms pub limits (Fin.last 8), tagWitOrdSig_mkTag113Witness]
    exact hord
  have hE := ordTail_run (ops := ops) (ver := .witnessV0) (script := sc) hpub
    (sig := tagWitOrdSig w) (R := []) (n := 200) (pc := pcD)
    (pb := tag113SepOffset coms limits (Fin.last 8)) (ok := true) hord' (by decide) (by decide)
  have htot : Runs ops .witnessV0 sc sc (mkSt w 0 0 0)
      (mkSt [boolBytes true] 201 (pcD + (segwitOrdTail pub).size)
        (tag113SepOffset coms limits (Fin.last 8))) :=
    (tag113_run_phases hcoms hpub hlim).mpr ⟨_, _, _, _, hA, hB, hC, hD, hE⟩
  rw [evalSegwitV0_true_iff]
  refine ⟨hscript, by rw [hwlen]; decide, ?_, _, _, htot, rfl, rfl, castToBool_boolBytes true⟩
  intro b hb
  rcases mem_mkTag113Witness_iff.mp hb with (⟨i, hbi⟩ | ⟨k, rfl⟩ | rfl)
  · rcases hbi with rfl | rfl | rfl | rfl | rfl
    · exact le_trans (encodeNum_tag113_size_le_one (hnums_lt i)) (by decide)
    · exact (hpush.1 i).1
    · exact (hpush.1 i).2.1
    · exact (hpush.1 i).2.2.1
    · exact (hpush.1 i).2.2.2
  · exact hpush.2.1 k
  · exact hpush.2.2

/-- **Assembly completeness for `tags-80` (`tag113D80`, Finding 8).**

Conditional on `Tag113PickRun`, a valid `tagPoolRun`, matching commitment hashes, low-S openings
`(secpR, sH i, 1)` with `0 < sH i ≤ secpQ / 2` (from which `(H i).size ≤ 60 ≤ 80` is **derived**
via `opening_size_le_60_of_lowS`), exact `T` lengths `tag113D80`, 33-byte keys, 32-byte tags,
`sigOrd.size ≤ 73`, the 8 gate checks, and the ordinary signature check:
* `evalSegwitV0` accepts the top-first witness `w` (= `wire.dropLast.reverse` via
  `mkTag113WireWitness_adapter`);
* the numerical P2WSH witness budgets hold: `w.length = 44 ≤ 100`, every item `b ∈ w` has
  `b.size ≤ 80`, and `(tag113Script coms pub tag113D80).size = 2686` (`≤ 3600`).

Note: this is an assembly lemma proving consensus acceptance and the numerical P2WSH item
count/size budgets; full Bitcoin Core v26 relay standardness (e.g. compressed key prefix check,
low-S on `T` and `sigOrd`, minimal pushes, transaction-level policy) is recorded as an explicit
open obligation in `PQSB.Script.Tag113Obligations`. -/
theorem tag113_complete (hpickRun : Tag113PickRun)
    (ops : CryptoOps) (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size = 33)
    (es : Fin 8 → Fin 113) (ts : Fin 3 → Fin 113) (wNums : Fin 8 → ℕ) (rest : List (Fin 113))
    (hrun : PQSB.tagPoolRun (List.finRange 113) es ts = some (wNums, rest))
    (B H A T : Fin 8 → ByteArray) (sH : Fin 8 → ℕ) (tags : Fin 3 → ByteArray) (sigOrd : ByteArray)
    (hH : ∀ i, ops.hash160 (H i) = coms (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = coms (ts k))
    (hH_open : ∀ i, parseStrictDER (H i) = some (PQSB.secpR, sH i, 1) ∧
      0 < sH i ∧ sH i ≤ PQSB.secpQ / 2)
    (hstd : (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag113D80 i) ∧
      (∀ k, (tags k).size = 32) ∧ sigOrd.size ≤ 73)
    (hgates : ∀ i : Fin 8,
      Tag113GateChecks ops .witnessV0 (tag113Script coms pub tag113D80) coms tag113D80
        (mkTag113Witness wNums B H A T tags sigOrd) i)
    (hord : checkSig ops .witnessV0 (tag113CodeAfterSep coms pub tag113D80 (Fin.last 8))
      sigOrd pub = some true) :
    let w := mkTag113Witness wNums B H A T tags sigOrd
    evalSegwitV0 ops (tag113Script coms pub tag113D80) w = true ∧
    w.length = 44 ∧ w.length ≤ 100 ∧ (∀ b ∈ w, b.size ≤ 80) ∧
    (tag113Script coms pub tag113D80).size = 2686 := by
  have hH_sz : ∀ i, (H i).size ≤ 60 := fun i =>
    opening_size_le_60_of_lowS (hH_open i).1 (hH_open i).2.1 (hH_open i).2.2
  have hT_le : ∀ i, (T i).size ≤ 59 := fun i => by
    rw [(hstd.1 i).2.2]
    fin_cases i <;> decide
  have hsc_sz : (tag113Script coms pub tag113D80).size = 2686 :=
    tag113Script_size coms pub hcoms hpub
  have hnums_lt : ∀ i : Fin 8, wNums i < 128 := PQSB.tag113_numbers_lt hrun
  have hacc : evalSegwitV0 ops (tag113Script coms pub tag113D80)
      (mkTag113Witness wNums B H A T tags sigOrd) = true :=
    tag113_complete_generic hpickRun ops coms pub tag113D80 hcoms
      (by rw [hpub]; decide) tag113D80_le_maxPush (by rw [hsc_sz]; decide)
      es ts wNums rest hrun B H A T tags sigOrd hH hT
      ⟨fun i => ⟨by rw [(hstd.1 i).1]; decide, le_trans (hH_sz i) (by decide),
          by rw [(hstd.1 i).2.1]; decide, le_trans (hT_le i) (by decide)⟩,
        fun k => by rw [hstd.2.1 k]; decide, le_trans hstd.2.2 (by decide)⟩
      hgates hord
  refine ⟨hacc, mkTag113Witness_length _ _ _ _ _ _ _,
    by rw [mkTag113Witness_length]; decide, ?_, hsc_sz⟩
  intro b hb
  rcases mem_mkTag113Witness_iff.mp hb with (⟨i, hbi⟩ | ⟨k, rfl⟩ | rfl)
  · rcases hbi with rfl | rfl | rfl | rfl | rfl
    · exact le_trans (encodeNum_tag113_size_le_one (hnums_lt i)) (by decide)
    · rw [(hstd.1 i).1]; decide
    · exact le_trans (hH_sz i) (by decide)
    · rw [(hstd.1 i).2.1]; decide
    · exact le_trans (hT_le i) (by decide)
  · rw [hstd.2.1 k]; decide
  · exact le_trans hstd.2.2 (by decide)

/-- Wire-witness form of `tag113_complete`: the bottom-first 45-item wire witness emitted by
`mkTag113WireWitness` ends in `tag113Script coms pub tag113D80`, and `evalSegwitV0` accepts
its reversed 44-item payload `wire.dropLast.reverse`. -/
theorem tag113_complete_wire (hpickRun : Tag113PickRun)
    (ops : CryptoOps) (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size = 33)
    (es : Fin 8 → Fin 113) (ts : Fin 3 → Fin 113) (wNums : Fin 8 → ℕ) (rest : List (Fin 113))
    (hrun : PQSB.tagPoolRun (List.finRange 113) es ts = some (wNums, rest))
    (B H A T : Fin 8 → ByteArray) (sH : Fin 8 → ℕ) (tags : Fin 3 → ByteArray) (sigOrd : ByteArray)
    (hH : ∀ i, ops.hash160 (H i) = coms (es i))
    (hT : ∀ k, ops.ripemd160 (tags k) = coms (ts k))
    (hH_open : ∀ i, parseStrictDER (H i) = some (PQSB.secpR, sH i, 1) ∧
      0 < sH i ∧ sH i ≤ PQSB.secpQ / 2)
    (hstd : (∀ i, (B i).size = 33 ∧ (A i).size = 33 ∧ (T i).size = tag113D80 i) ∧
      (∀ k, (tags k).size = 32) ∧ sigOrd.size ≤ 73)
    (hgates : ∀ i : Fin 8,
      Tag113GateChecks ops .witnessV0 (tag113Script coms pub tag113D80) coms tag113D80
        (mkTag113Witness wNums B H A T tags sigOrd) i)
    (hord : checkSig ops .witnessV0 (tag113CodeAfterSep coms pub tag113D80 (Fin.last 8))
      sigOrd pub = some true) :
    let sc := tag113Script coms pub tag113D80
    let wire := mkTag113WireWitness wNums B H A T tags sigOrd sc
    wire.getLast? = some sc ∧
    evalSegwitV0 ops sc wire.dropLast.reverse = true ∧
    wire.dropLast.reverse.length = 44 ∧ wire.dropLast.reverse.length ≤ 100 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧ sc.size = 2686 := by
  have hadapt := mkTag113WireWitness_adapter wNums B H A T tags sigOrd
    (tag113Script coms pub tag113D80)
  have hcomp := tag113_complete hpickRun ops coms pub hcoms hpub es ts wNums rest hrun
    B H A T sH tags sigOrd hH hT hH_open hstd hgates hord
  dsimp only
  rw [hadapt.2]
  exact ⟨hadapt.1, hcomp⟩

/-! ## Section 6: Non-vacuity and checked fixture (Finding 4) -/

/-! ### 6a. Concrete small-length non-vacuity on `defaultToyOps` (`q = 257`, `D = [9×8]`, `μ = 1`)

Note that `defaultToyOps` (`q = 257`) enforces `0 < r, s < 257`, so every
accepted strict-DER signature has size `≤ 11` and cannot satisfy the production 56/59-byte gate
limits. We instantiate `tag113Script` on `defaultToyOps` at `D = fun _ => 9` using `PQSB.tagVec18`
/ `PQSB.tagVec18Tags` (`μ = 1`, already proved in `MultiPins113.lean`), demonstrating that
`evalSegwitV0`, `Tag113Extracted`, `Tag113OpeningBound`, `Tags80SignerReleased`,
`tag113_extracted_counted`, `Tag113BoundRun`, and `Tag113BindingRun` are simultaneously
non-vacuous. -/

section ToySmallNonVacuity

def toyTagLimits : Fin 8 → ℕ := fun _ => 9

theorem toyTagLimits_le (i : Fin 8) : toyTagLimits i ≤ MAX_PUSH := by
  show 9 ≤ MAX_PUSH; decide

def toyTagC111 : ByteArray := ByteArray.mk (List.replicate 20 (0x03 : UInt8)).toArray
def toyTagC112 : ByteArray := ByteArray.mk (List.replicate 20 (0x04 : UInt8)).toArray
def toyTagCDummy : ByteArray := ByteArray.mk (List.replicate 20 (0x05 : UInt8)).toArray

/-- Gate scalars `sH` (distinct, in `2..10`) for the 8 positions on `toyCurve 257`. -/
def toyTagSH : Fin 8 → ℕ := ![2, 3, 4, 5, 6, 7, 9, 10]

/-- Recovered keys `A_i` and `B_i` (as `ZMod 257` points) for the 8 gates on `toyCurve 257`. -/
def toyTagAPt : Fin 8 → ZMod defaultToyPrime := ![124, 169, 171, 173, 175, 177, 181, 4]
def toyTagBPt : Fin 8 → ZMod defaultToyPrime := ![167, 169, 171, 173, 175, 177, 2, 28]

/-- Short-signature scalar `t_T` (`0 < t_T < 128`, with `x_T = 64`, so size is 9 bytes) and
verification point `U_T ∈ {8, 249}` (`U_T^2 = 64 mod 257`). -/
def toyTagTT : Fin 8 → ℕ := ![17, 86, 102, 118, 123, 107, 35, 96]
def toyTagUT : Fin 8 → ZMod defaultToyPrime := ![249, 8, 8, 8, 249, 249, 8, 8]

def toyTagH (i : Fin 8) : ByteArray := encodeStrictDER 193 (toyTagSH i) 1
def toyTagT (i : Fin 8) : ByteArray := encodeStrictDER 64 (toyTagTT i) 1
def toyTagA (i : Fin 8) : ByteArray := toyEncodePt defaultToyPrime (toyTagAPt i)
def toyTagB (i : Fin 8) : ByteArray := toyEncodePt defaultToyPrime (toyTagBPt i)
def toyTagBytes (k : Fin 3) : ByteArray := ByteArray.mk #[UInt8.ofNat (0x10 + k.val)]
def toyTagPub : ByteArray := toyEncodePt defaultToyPrime 130
def toyTagOrdSig : ByteArray := encodeStrictDER 4 2 1

/-- Witness numbers of `PQSB.tagVec18` / `PQSB.tagVec18Tags`: `[24, 43, 27, 45, 6, 102, 42, 49]`. -/
def toyTagWNums : Fin 8 → ℕ := ![24, 43, 27, 45, 6, 102, 42, 49]

/-- 113 commitments: `tagVec18 i` commits to `toyTagH i`, `tagVec18Tags k` commits to
`toyTagBytes k`, entries 112 and 111 hold fixed constants fixing `code[0]`'s 29-byte prefix. -/
def toyTagComs : Fin 113 → ByteArray := fun j =>
  match j.val with
  | 23  => defaultToyOps.hash160 (toyTagH 0)
  | 44  => defaultToyOps.hash160 (toyTagH 1)
  | 27  => defaultToyOps.hash160 (toyTagH 2)
  | 47  => defaultToyOps.hash160 (toyTagH 3)
  | 4   => defaultToyOps.hash160 (toyTagH 4)
  | 109 => defaultToyOps.hash160 (toyTagH 5)
  | 49  => defaultToyOps.hash160 (toyTagH 6)
  | 57  => defaultToyOps.hash160 (toyTagH 7)
  | 20  => defaultToyOps.ripemd160 (toyTagBytes 0)
  | 75  => defaultToyOps.ripemd160 (toyTagBytes 1)
  | 38  => defaultToyOps.ripemd160 (toyTagBytes 2)
  | 111 => toyTagC111
  | 112 => toyTagC112
  | _   => toyTagCDummy

def toyTagSTable : Fin 113 → ZMod defaultToyPrime := fun j =>
  match j.val with
  | 23  => 2
  | 44  => 3
  | 27  => 4
  | 47  => 5
  | 4   => 6
  | 109 => 7
  | 49  => 9
  | 57  => 10
  | _   => 0

def toyTagWit : List ByteArray :=
  mkTag113Witness toyTagWNums toyTagB toyTagH toyTagA toyTagT toyTagBytes toyTagOrdSig

def toyTagCert : Tag113Cert := ⟨PQSB.tagVec18, PQSB.tagVec18Tags⟩

def toyTagDisc : Tag113Disclosure :=
  ⟨Finset.univ.image PQSB.tagVec18, Finset.univ.image PQSB.tagVec18Tags⟩

theorem toyTagComs_size (j : Fin 113) : (toyTagComs j).size = 20 := by
  unfold toyTagComs
  split
  · exact toyRipemd160_size _
  · exact toyRipemd160_size _
  · exact toyRipemd160_size _
  · exact toyRipemd160_size _
  · exact toyRipemd160_size _
  · exact toyRipemd160_size _
  · exact toyRipemd160_size _
  · exact toyRipemd160_size _
  · exact toyRipemd160_size _
  · exact toyRipemd160_size _
  · exact toyRipemd160_size _
  · rfl
  · rfl
  · rfl

theorem toyTagPub_size : toyTagPub.size = 33 := toyEncodePt_size _ _

theorem toyTagH_commit (i : Fin 8) :
    defaultToyOps.hash160 (toyTagH i) = toyTagComs (PQSB.tagVec18 i) := by
  fin_cases i <;> rfl

theorem toyTagT_commit (k : Fin 3) :
    defaultToyOps.ripemd160 (toyTagBytes k) = toyTagComs (PQSB.tagVec18Tags k) := by
  fin_cases k <;> rfl

theorem toyTagPoolRun :
    ∃ rest, PQSB.tagPoolRun (List.finRange 113) PQSB.tagVec18 PQSB.tagVec18Tags =
      some (toyTagWNums, rest) := by
  obtain ⟨w, rest, hrun⟩ := PQSB.tagAccepts_iff.mp PQSB.tagVec18_accepts
  have hmap := PQSB.tagVec18_run
  rw [hrun] at hmap
  simp only [Option.map_some, Option.some.injEq] at hmap
  have hw : w = toyTagWNums := by
    have hof : List.ofFn toyTagWNums = [24, 43, 27, 45, 6, 102, 42, 49] := by
      simp [List.ofFn_succ, toyTagWNums]
    exact List.ofFn_injective (hmap.trans hof.symm)
  subst hw
  exact ⟨rest, hrun⟩

/-- Exact byte prefix of `tag113CodeAfterSep toyTagComs toyTagPub toyTagLimits 0` (first 29 bytes). -/
theorem toyTagCode0_prefix :
    ∃ tl, (tag113Script toyTagComs toyTagPub toyTagLimits).data.toList =
      [0x14, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04,
       0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x14, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03] ++
      tl := by
  have hrev : ∃ r, (List.finRange 113).reverse = 112 :: 111 :: r :=
    ⟨((List.finRange 113).reverse).drop 2, by decide +kernel⟩
  obtain ⟨r, hr⟩ := hrev
  have h112 : (encodePush (toyTagComs 112)).data.toList = 0x14 :: List.replicate 20 0x04 :=
    encodePush_data (b := toyTagC112) (by decide) (by decide)
  have h111 : (encodePush (toyTagComs 111)).data.toList = 0x14 :: List.replicate 20 0x03 :=
    encodePush_data (b := toyTagC111) (by decide) (by decide)
  have key : ∀ rest : List UInt8, ∃ tl,
      (0x14 :: List.replicate 20 (0x04 : UInt8)) ++ ((0x14 :: List.replicate 20 0x03) ++ rest) =
      [0x14, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04,
       0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x14, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03] ++
      tl :=
    fun rest => ⟨List.replicate 13 0x03 ++ rest, rfl⟩
  simp only [tag113Script, tag113Prefix, segwitPushComs, hr, List.map_cons, concatBytes_cons,
    byteArray_append_data_toList, h112, h111, List.append_assoc]
  exact key _

private theorem toyTagGate_data :
    (segwitGate 9).data.toList =
      [0x78, 0x53, 0x79, 0xad, 0x53, 0x79, 0x82, 0x59, 0x88, 0x78, 0xad, 0xab, 0xad, 0xad] := by
  decide

private theorem toyTagOrdTail_data :
    (segwitOrdTail toyTagPub).data.toList =
      0x21 :: 0x02 :: (List.replicate 31 0x00 ++ [0x82, 0xac]) := by
  exact toyOrdTail_data

private theorem toyTagGatesFrom_succ_two (k : ℕ) (hk : k ≤ 6) :
    ∃ tl, (segwitGatesFrom toyTagLimits k).data.toList =
      [0x78, 0x53, 0x79, 0xad, 0x53, 0x79, 0x82, 0x59, 0x88, 0x78, 0xad, 0xab, 0xad, 0xad,
       0x78, 0x53, 0x79, 0xad, 0x53, 0x79, 0x82, 0x59, 0x88, 0x78, 0xad, 0xab, 0xad, 0xad] ++
      tl := by
  have hf : ∃ a b r,
      (List.finRange 8).filter (fun i => decide (k ≤ i.val) && decide (i.val < 8)) =
        a :: b :: r := by
    interval_cases k
    · exact ⟨0, 1, [2, 3, 4, 5, 6, 7], by decide⟩
    · exact ⟨1, 2, [3, 4, 5, 6, 7], by decide⟩
    · exact ⟨2, 3, [4, 5, 6, 7], by decide⟩
    · exact ⟨3, 4, [5, 6, 7], by decide⟩
    · exact ⟨4, 5, [6, 7], by decide⟩
    · exact ⟨5, 6, [7], by decide⟩
    · exact ⟨6, 7, [], by decide⟩
  obtain ⟨a, b, r, hfilt⟩ := hf
  refine ⟨(concatBytes (r.map fun i => segwitGate (toyTagLimits i))).data.toList, ?_⟩
  simp only [segwitGatesFrom, segwitGatesRange, hfilt, List.map_cons, concatBytes_cons,
    byteArray_append_data_toList, toyTagLimits, toyTagGate_data]
  rfl

/-- Exact 29-byte prefixes for `tag113CodeAfterSep ... k` (`k = 1..6`, `k = 7`, `k = 8`). -/
theorem toyTagCode_mid_prefix {k : Fin 9} (hk1 : 1 ≤ k.val) (hk6 : k.val ≤ 6) :
    ∃ tl, (tag113CodeAfterSep toyTagComs toyTagPub toyTagLimits k).data.toList =
      [0xad, 0xad, 0x78, 0x53, 0x79, 0xad, 0x53, 0x79, 0x82, 0x59, 0x88, 0x78, 0xad, 0xab, 0xad,
       0xad, 0x78, 0x53, 0x79, 0xad, 0x53, 0x79, 0x82, 0x59, 0x88, 0x78, 0xad, 0xab, 0xad] ++
      tl := by
  have hk0 : k.val ≠ 0 := by omega
  obtain ⟨tl0, htl⟩ := toyTagGatesFrom_succ_two k.val hk6
  refine ⟨[0xad] ++ tl0 ++ (segwitOrdTail toyTagPub).data.toList, ?_⟩
  rw [tag113CodeAfterSep, ite_eq_right hk0]
  simp only [byteArray_append_data_toList, htl, List.append_assoc]
  rfl

theorem toyTagCode7_prefix :
    ∃ tl, (tag113CodeAfterSep toyTagComs toyTagPub toyTagLimits 7).data.toList =
      [0xad, 0xad, 0x78, 0x53, 0x79, 0xad, 0x53, 0x79, 0x82, 0x59, 0x88, 0x78, 0xad, 0xab, 0xad,
       0xad, 0x21, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ++
      tl := by
  have hf : (List.finRange 8).filter (fun i => decide (7 ≤ i.val) && decide (i.val < 8)) = [7] := by
    decide
  refine ⟨List.replicate 20 0x00 ++ [0x82, 0xac], ?_⟩
  show (segwitGateAfterSep ++ segwitGatesFrom toyTagLimits 7 ++ segwitOrdTail toyTagPub).data.toList = _
  simp only [segwitGatesFrom, segwitGatesRange, hf, List.map_cons, List.map_nil, concatBytes_cons,
    concatBytes_nil, toyTagLimits, byteArray_append_data_toList, toyTagGate_data,
    toyTagOrdTail_data]
  rfl

theorem toyTagCode8_prefix :
    ∃ tl, (tag113CodeAfterSep toyTagComs toyTagPub toyTagLimits 8).data.toList =
      [0xad, 0xad, 0x21, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ++
      tl := by
  have hf : (List.finRange 8).filter (fun i => decide (8 ≤ i.val) && decide (i.val < 8)) = [] := by
    decide
  refine ⟨List.replicate 6 0x00 ++ [0x82, 0xac], ?_⟩
  show (segwitGateAfterSep ++ segwitGatesFrom toyTagLimits 8 ++ segwitOrdTail toyTagPub).data.toList = _
  simp only [segwitGatesFrom, segwitGatesRange, hf, List.map_nil, concatBytes_nil,
    byteArray_append_data_toList, toyTagOrdTail_data]
  rfl

/-- Canonical `SIGHASH_ALL` digest vector of the small toy spend on `defaultToyOps`. -/
def toyTagZ : Fin 9 → ZMod defaultToyPrime := ![227, 152, 152, 152, 152, 152, 152, 4, 255]

def toyTagY1 (i : Fin 8) (v : Fin 256) : ZMod defaultToyPrime :=
  defaultToyDig defaultToyPrime .witnessV0
    (tag113CodeAfterSep toyTagComs toyTagPub toyTagLimits i.castSucc) v

def toyTagY0 (i : Fin 8) (v : Fin 256) : ZMod defaultToyPrime :=
  defaultToyDig defaultToyPrime .witnessV0
    (tag113CodeAfterSep toyTagComs toyTagPub toyTagLimits i.succ) v

theorem toyTag_hz (k : Fin 9) :
    defaultToyDig defaultToyPrime .witnessV0
      (tag113CodeAfterSep toyTagComs toyTagPub toyTagLimits k) 1 = toyTagZ k := by
  fin_cases k
  · obtain ⟨tl, h⟩ := toyTagCode0_prefix
    change defaultToyDig defaultToyPrime .witnessV0
      (tag113CodeAfterSep toyTagComs toyTagPub toyTagLimits 0) 1 = toyTagZ 0
    rw [tag113CodeAfterSep_zero, defaultToyDig_of_prefix defaultToyPrime (by rfl) h 1]
    decide
  · obtain ⟨tl, h⟩ := toyTagCode_mid_prefix (k := 1) (by decide) (by decide)
    exact (defaultToyDig_of_prefix defaultToyPrime (by rfl) h 1).trans (by decide)
  · obtain ⟨tl, h⟩ := toyTagCode_mid_prefix (k := 2) (by decide) (by decide)
    exact (defaultToyDig_of_prefix defaultToyPrime (by rfl) h 1).trans (by decide)
  · obtain ⟨tl, h⟩ := toyTagCode_mid_prefix (k := 3) (by decide) (by decide)
    exact (defaultToyDig_of_prefix defaultToyPrime (by rfl) h 1).trans (by decide)
  · obtain ⟨tl, h⟩ := toyTagCode_mid_prefix (k := 4) (by decide) (by decide)
    exact (defaultToyDig_of_prefix defaultToyPrime (by rfl) h 1).trans (by decide)
  · obtain ⟨tl, h⟩ := toyTagCode_mid_prefix (k := 5) (by decide) (by decide)
    exact (defaultToyDig_of_prefix defaultToyPrime (by rfl) h 1).trans (by decide)
  · obtain ⟨tl, h⟩ := toyTagCode_mid_prefix (k := 6) (by decide) (by decide)
    exact (defaultToyDig_of_prefix defaultToyPrime (by rfl) h 1).trans (by decide)
  · obtain ⟨tl, h⟩ := toyTagCode7_prefix
    exact (defaultToyDig_of_prefix defaultToyPrime (by rfl) h 1).trans (by decide)
  · obtain ⟨tl, h⟩ := toyTagCode8_prefix
    exact (defaultToyDig_of_prefix defaultToyPrime (by rfl) h 1).trans (by decide)

private theorem toyTag_gate_check (k : Fin 9) (r s : ℕ) (Q U : ZMod defaultToyPrime)
    (h : 0 < r ∧ r < defaultToyPrime ∧ 0 < s ∧ s < defaultToyPrime ∧ Q ≠ 0 ∧
      (r : ZMod defaultToyPrime) ≠ 0 ∧ (s : ZMod defaultToyPrime) ≠ 0 ∧ U ≠ 0 ∧
      U * U = (r : ZMod defaultToyPrime) ∧
      toyTagZ k + (r : ZMod defaultToyPrime) * Q = s * U) :
    checkSig defaultToyOps .witnessV0
      (singleSigScriptCode .witnessV0 (tag113Script toyTagComs toyTagPub toyTagLimits)
        (tag113SepOffset toyTagComs toyTagLimits k) (encodeStrictDER r s 1))
      (encodeStrictDER r s 1) (toyEncodePt defaultToyPrime Q) = some true := by
  rw [tag113_singleSigScriptCode toyTagComs toyTagPub toyTagLimits k]
  exact toy_check (toyTag_hz k) r s Q U h

theorem toyTagGates (i : Fin 8) :
    Tag113GateChecks defaultToyOps .witnessV0 (tag113Script toyTagComs toyTagPub toyTagLimits)
      toyTagComs toyTagLimits toyTagWit i := by
  unfold Tag113GateChecks toyTagWit
  rw [tagWitH_mkTag113Witness, tagWitA_mkTag113Witness, tagWitT_mkTag113Witness,
    tagWitB_mkTag113Witness]
  fin_cases i
  · exact ⟨toyTag_gate_check 0 193 2 124 129 (by decide),
      encodeStrictDER_size_small (by decide) (by decide) (by decide) (by decide) 1,
      toyTag_gate_check 0 64 17 167 249 (by decide),
      toyTag_gate_check 1 193 2 167 129 (by decide),
      toyTag_gate_check 1 64 17 124 249 (by decide)⟩
  · exact ⟨toyTag_gate_check 1 193 3 169 129 (by decide),
      encodeStrictDER_size_small (by decide) (by decide) (by decide) (by decide) 1,
      toyTag_gate_check 1 64 86 169 8 (by decide),
      toyTag_gate_check 2 193 3 169 129 (by decide),
      toyTag_gate_check 2 64 86 169 8 (by decide)⟩
  · exact ⟨toyTag_gate_check 2 193 4 171 129 (by decide),
      encodeStrictDER_size_small (by decide) (by decide) (by decide) (by decide) 1,
      toyTag_gate_check 2 64 102 171 8 (by decide),
      toyTag_gate_check 3 193 4 171 129 (by decide),
      toyTag_gate_check 3 64 102 171 8 (by decide)⟩
  · exact ⟨toyTag_gate_check 3 193 5 173 129 (by decide),
      encodeStrictDER_size_small (by decide) (by decide) (by decide) (by decide) 1,
      toyTag_gate_check 3 64 118 173 8 (by decide),
      toyTag_gate_check 4 193 5 173 129 (by decide),
      toyTag_gate_check 4 64 118 173 8 (by decide)⟩
  · exact ⟨toyTag_gate_check 4 193 6 175 129 (by decide),
      encodeStrictDER_size_small (by decide) (by decide) (by decide) (by decide) 1,
      toyTag_gate_check 4 64 123 175 249 (by decide),
      toyTag_gate_check 5 193 6 175 129 (by decide),
      toyTag_gate_check 5 64 123 175 249 (by decide)⟩
  · exact ⟨toyTag_gate_check 5 193 7 177 129 (by decide),
      encodeStrictDER_size_small (by decide) (by decide) (by decide) (by decide) 1,
      toyTag_gate_check 5 64 107 177 249 (by decide),
      toyTag_gate_check 6 193 7 177 129 (by decide),
      toyTag_gate_check 6 64 107 177 249 (by decide)⟩
  · exact ⟨toyTag_gate_check 6 193 9 181 129 (by decide),
      encodeStrictDER_size_small (by decide) (by decide) (by decide) (by decide) 1,
      toyTag_gate_check 6 64 35 2 8 (by decide),
      toyTag_gate_check 7 193 9 2 129 (by decide),
      toyTag_gate_check 7 64 35 181 8 (by decide)⟩
  · exact ⟨toyTag_gate_check 7 193 10 4 129 (by decide),
      encodeStrictDER_size_small (by decide) (by decide) (by decide) (by decide) 1,
      toyTag_gate_check 7 64 96 28 8 (by decide),
      toyTag_gate_check 8 193 10 28 129 (by decide),
      toyTag_gate_check 8 64 96 4 8 (by decide)⟩

theorem toyTagOrdCheck :
    checkSig defaultToyOps .witnessV0
      (tag113CodeAfterSep toyTagComs toyTagPub toyTagLimits (Fin.last 8))
      toyTagOrdSig toyTagPub = some true :=
  toy_check (toyTag_hz (Fin.last 8)) 4 2 130 2 (by decide)

theorem toyTagScript_size : (tag113Script toyTagComs toyTagPub toyTagLimits).size ≤ MAX_SCRIPT := by
  have hg : (segwitGatesFrom toyTagLimits 0).size = 112 := by decide +kernel
  unfold tag113Script tag113Prefix
  simp only [ByteArray.size_append, segwitPushComs_size toyTagComs toyTagComs_size,
    tag113PickPhase_size, tag113DropPool_size, hg, tag113OrdTail_size toyTagPub_size]
  decide

/-- **The interpreter accepts the small toy `tags-113` spend on `defaultToyOps`.** -/
theorem toy_tags_small_accept (hpickRun : Tag113PickRun) :
    evalSegwitV0 defaultToyOps (tag113Script toyTagComs toyTagPub toyTagLimits) toyTagWit = true := by
  obtain ⟨rest, hpool⟩ := toyTagPoolRun
  exact tag113_complete_generic hpickRun defaultToyOps toyTagComs toyTagPub toyTagLimits
    toyTagComs_size (by rw [toyTagPub_size]; decide) toyTagLimits_le toyTagScript_size
    PQSB.tagVec18 PQSB.tagVec18Tags toyTagWNums rest hpool
    toyTagB toyTagH toyTagA toyTagT toyTagBytes toyTagOrdSig
    toyTagH_commit toyTagT_commit
    ⟨fun i => ⟨by rw [toyTagB, toyEncodePt_size]; decide,
        by fin_cases i <;> exact encodeStrictDER_size_le (by decide) (by decide) (by decide) (by decide) 1,
        by rw [toyTagA, toyEncodePt_size]; decide,
        by fin_cases i <;> exact encodeStrictDER_size_le (by decide) (by decide) (by decide) (by decide) 1⟩,
      fun k => by fin_cases k <;> decide,
      encodeStrictDER_size_le (by decide) (by decide) (by decide) (by decide) 1⟩
    toyTagGates toyTagOrdCheck

/-- **Non-vacuity on `defaultToyOps` (Finding 4).** Satisfiable toy lengths (`D = [9×8]`) exist
for which `evalSegwitV0 defaultToyOps (tag113Script coms pub D) w = true`. -/
theorem toy_tags_small_nonempty (hpickRun : Tag113PickRun) :
    ∃ coms pub D w, evalSegwitV0 defaultToyOps (tag113Script coms pub D) w = true :=
  ⟨toyTagComs, toyTagPub, toyTagLimits, toyTagWit, toy_tags_small_accept hpickRun⟩

theorem toyTag_extracted :
    Tag113Extracted defaultToyOps (toyCurve defaultToyPrime) (defaultToyDig defaultToyPrime)
      (toyDecodePt defaultToyPrime) toyTagComs toyTagPub toyTagLimits toyTagWit toyTagCert := by
  obtain ⟨rest, hpool⟩ := toyTagPoolRun
  refine Tag113Extracted.of_checks defaultToyCryptoSpec (mkTag113Witness_length _ _ _ _ _ _ _)
    hpool (fun i => by
      rw [toyTagWit, tagWitNum_mkTag113Witness]
      exact decodeNum_encodeNum_nat (by fin_cases i <;> decide))
    (fun i => by rw [toyTagWit, tagWitH_mkTag113Witness]; exact toyTagH_commit i)
    (fun k => by rw [toyTagWit, tagWitTag_mkTag113Witness]; exact toyTagT_commit k)
    toyTagGates ?_
  rw [tag113_singleSigScriptCode toyTagComs toyTagPub toyTagLimits (Fin.last 8), toyTagWit,
    tagWitOrdSig_mkTag113Witness]
  exact toyTagOrdCheck

theorem toyTag_bound :
    Tag113OpeningBound (toyCurve defaultToyPrime) toyTagDisc.G toyTagDisc.Tg toyTagSTable
      toyTagWit toyTagCert := by
  have hder : ∀ s : ℕ, (0 < s ∧ s < defaultToyPrime) →
      parseStrictDER (encodeStrictDER 193 s 1) = some (193, s, 1) := fun s h =>
    parseStrictDER_encodeStrictDER (by decide) (by norm_num) h.1
      (lt_of_lt_of_le h.2 defaultToyPrime_le) 1
  refine ⟨fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i),
    fun k => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
    fun i => ?_⟩
  rw [toyTagWit, tagWitH_mkTag113Witness]
  fin_cases i
  · exact ⟨193, 2, hder 2 (by decide), toy_r, rfl⟩
  · exact ⟨193, 3, hder 3 (by decide), toy_r, rfl⟩
  · exact ⟨193, 4, hder 4 (by decide), toy_r, rfl⟩
  · exact ⟨193, 5, hder 5 (by decide), toy_r, rfl⟩
  · exact ⟨193, 6, hder 6 (by decide), toy_r, rfl⟩
  · exact ⟨193, 7, hder 7 (by decide), toy_r, rfl⟩
  · exact ⟨193, 9, hder 9 (by decide), toy_r, rfl⟩
  · exact ⟨193, 10, hder 10 (by decide), toy_r, rfl⟩

theorem toyTag_released :
    Tags80SignerReleased PQSB.tagVec18 PQSB.tagVec18Tags toyTagDisc :=
  ⟨PQSB.tagVec18_accepts, rfl, rfl, le_of_eq PQSB.tagVec18_count⟩

/-- **Full end-to-end non-vacuity on `defaultToyOps` (`q = 257`, `D = [9×8]`, `μ = 1`).**
Simultaneously inhabits `CryptoSpec`, `evalSegwitV0 = true`, `Tags80SignerReleased` (`μ = 1`),
`Tag113Extracted`, `Tag113OpeningBound`, `IsTagArrangement ∧ ∀ i, RelaxedAccepts`,
`Tag113BoundRun`, and `Tag113BindingRun`. -/
theorem toy_tags_small_nonvacuous (hpickRun : Tag113PickRun) :
    (CryptoSpec defaultToyOps (toyCurve defaultToyPrime) (defaultToyDig defaultToyPrime)
        (toyDecodePt defaultToyPrime) ∧
      evalSegwitV0 defaultToyOps (tag113Script toyTagComs toyTagPub toyTagLimits) toyTagWit = true) ∧
    (toyTagDisc.G.card = 8 ∧ toyTagDisc.Tg.card = 3 ∧
      PQSB.tagArrangementCount 113 toyTagDisc.G toyTagDisc.Tg = 1) ∧
    (PQSB.IsTagArrangement 113 toyTagDisc.G toyTagDisc.Tg toyTagCert.es toyTagCert.tags ∧
      ∀ i : Fin 8, PQSB.RelaxedAccepts (toyCurve defaultToyPrime) (toyTagLimits i)
        (toyTagSTable (toyTagCert.es i)) (toyTagY0 i) (toyTagY1 i)
        (toyTagZ i.succ) (toyTagZ i.castSucc)) ∧
    Tag113BoundRun (toyCurve defaultToyPrime) toyTagComs toyTagPub toyTagLimits
      toyTagDisc.G toyTagDisc.Tg toyTagSTable toyTagY0 toyTagY1 toyTagZ ∧
    Tag113BindingRun (toyCurve defaultToyPrime) toyTagComs toyTagPub toyTagLimits
      toyTagDisc.G toyTagDisc.Tg toyTagSTable toyTagY0 toyTagY1 toyTagZ := by
  have hcnt := published_tags80_count toyTag_released
  have hacc := toy_tags_small_accept hpickRun
  have hrel := tag113_extracted_counted defaultToyOps (toyCurve defaultToyPrime)
    (defaultToyDig defaultToyPrime) (toyDecodePt defaultToyPrime) toyTagComs toyTagPub toyTagLimits
    toyTagDisc.G toyTagDisc.Tg hcnt.1 toyTagSTable toyTagY0 toyTagY1 toyTagZ toyTag_hz
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) toyTagWit toyTagCert toyTag_extracted toyTag_bound
  have hall : ∀ c : Tag113Cert,
      Tag113Extracted defaultToyOps (toyCurve defaultToyPrime) (defaultToyDig defaultToyPrime)
        (toyDecodePt defaultToyPrime) toyTagComs toyTagPub toyTagLimits toyTagWit c →
      Tag113OpeningBound (toyCurve defaultToyPrime) toyTagDisc.G toyTagDisc.Tg toyTagSTable
        toyTagWit c := by
    intro c hc
    obtain ⟨n1, r1, hp1, hd1⟩ := hc.picks_from_witness
    obtain ⟨n2, r2, hp2, hd2⟩ := toyTag_extracted.picks_from_witness
    have hceq : c = toyTagCert := tag113_cert_unique_of_picks hp1 hd1 hp2 hd2
    subst hceq
    exact toyTag_bound
  exact ⟨⟨defaultToyCryptoSpec, hacc⟩, hcnt, hrel,
    ⟨defaultToyOps, defaultToyDig defaultToyPrime, toyDecodePt defaultToyPrime, toyTagWit,
      toyTagCert, defaultToyCryptoSpec, toyTag_hz, fun _ _ _ => rfl, fun _ _ _ => rfl, hacc,
      toyTag_extracted, toyTag_bound⟩,
    ⟨defaultToyOps, defaultToyDig defaultToyPrime, toyDecodePt defaultToyPrime, toyTagWit,
      defaultToyCryptoSpec, toyTag_hz, fun _ _ _ => rfl, fun _ _ _ => rfl, hacc, hall⟩⟩

end ToySmallNonVacuity

/-! ### 6b. Production-length non-vacuity at `tag113D80 = [56, 59×7]` on `toyOps secpQ`

To demonstrate that `tag113Script coms pub tag113D80` (2,686 bytes, exact production gate
lengths `56` and `59`), `Tag113Extracted`, `Tag113OpeningBound`, and `Tag113BoundRun` are
satisfiable at the actual secp256k1 order `secpQ` and `tag113D80` (which `defaultToyOps` on
`q = 257` cannot reach), we instantiate `toyOps PQSB.secpQ` with a consistent digest oracle
`prodToyDig := fun _ _ _ => 0` and exact 56/59-byte strict-DER short signatures. -/

section ToyProdLengths

theorem secpQ_le_two_pow_256 : PQSB.secpQ ≤ 2 ^ 256 := by
  unfold PQSB.secpQ; norm_num

/-- Exact integer `(3 * secpQ + 1) / 4 = 4⁻¹ mod secpQ = (toyCurve secpQ).r.val`. -/
def prodToyR : ℕ := (3 * PQSB.secpQ + 1) / 4

def prodToySH (i : Fin 8) : ℕ :=
  if i.val = 0 then 2 else 2 ^ 25 + 2 * i.val

def prodToyAPt (i : Fin 8) : ℕ := 2 * prodToySH i

def prodToyUT : ℕ := 2 ^ 125
def prodToyXT : ℕ := 2 ^ 250
def prodToyTT (i : Fin 8) : ℕ := prodToyAPt i * prodToyUT

private theorem prodToyR_bounds : 0 < prodToyR ∧ prodToyR < PQSB.secpQ := by
  unfold prodToyR PQSB.secpQ; constructor <;> norm_num

private theorem prodToySH_bounds (i : Fin 8) : 0 < prodToySH i ∧ prodToySH i < PQSB.secpQ := by
  fin_cases i <;> (unfold prodToySH PQSB.secpQ; constructor <;> norm_num)

private theorem prodToyXT_bounds : 0 < prodToyXT ∧ prodToyXT < PQSB.secpQ := by
  unfold prodToyXT PQSB.secpQ; constructor <;> norm_num

private theorem prodToyTT_bounds (i : Fin 8) : 0 < prodToyTT i ∧ prodToyTT i < PQSB.secpQ := by
  fin_cases i <;> (unfold prodToyTT prodToyAPt prodToySH prodToyUT PQSB.secpQ; constructor <;> norm_num)

/-- Polymorphic commitment-table builder for `tagVec18` / `tagVec18Tags` (keeps size proofs
independent of 256-bit signature internals). -/
def mkVec18Coms (hCom : Fin 8 → ByteArray) (tCom : Fin 3 → ByteArray) (dCom : ByteArray) :
    Fin 113 → ByteArray := fun j =>
  match j.val with
  | 23  => hCom 0
  | 44  => hCom 1
  | 27  => hCom 2
  | 47  => hCom 3
  | 4   => hCom 4
  | 109 => hCom 5
  | 49  => hCom 6
  | 57  => hCom 7
  | 20  => tCom 0
  | 75  => tCom 1
  | 38  => tCom 2
  | _   => dCom

theorem mkVec18Coms_size {hCom : Fin 8 → ByteArray} {tCom : Fin 3 → ByteArray} {dCom : ByteArray}
    (hh : ∀ i, (hCom i).size = 20) (ht : ∀ k, (tCom k).size = 20) (hd : dCom.size = 20)
    (j : Fin 113) : (mkVec18Coms hCom tCom dCom j).size = 20 := by
  unfold mkVec18Coms
  split
  · exact hh 0
  · exact hh 1
  · exact hh 2
  · exact hh 3
  · exact hh 4
  · exact hh 5
  · exact hh 6
  · exact hh 7
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact hd

variable [Fact PQSB.secpQ.Prime]

/-- Consistent digest oracle on `ZMod secpQ` used for production-length non-vacuity. -/
def prodToyDig : SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ := fun _ _ _ => 0

def prodToyOps : CryptoOps := toyOps PQSB.secpQ prodToyDig

theorem prodToyCryptoSpec :
    CryptoSpec prodToyOps (toyCurve PQSB.secpQ) prodToyDig (toyDecodePt PQSB.secpQ) :=
  toyCryptoSpec PQSB.secpQ secpQ_le_two_pow_256 prodToyDig

theorem toyCurve_r_eq_inv_two_sq :
    (toyCurve PQSB.secpQ).r = (2 : ZMod PQSB.secpQ)⁻¹ * (2 : ZMod PQSB.secpQ)⁻¹ := by
  unfold CurveData.r CurveData.R toyCurve
  simp [smul_eq_mul]

theorem prodToyR_eq_r : (prodToyR : ZMod PQSB.secpQ) = (toyCurve PQSB.secpQ).r := by
  have hmul : 4 * prodToyR = 3 * PQSB.secpQ + 1 := by
    unfold prodToyR PQSB.secpQ; norm_num
  have h4inv : (4 : ZMod PQSB.secpQ) * (prodToyR : ZMod PQSB.secpQ) = 1 := by
    have : ((4 * prodToyR : ℕ) : ZMod PQSB.secpQ) = ((3 * PQSB.secpQ + 1 : ℕ) : ZMod PQSB.secpQ) :=
      congrArg Nat.cast hmul
    push_cast at this
    simpa [ZMod.natCast_self] using this
  have h2ne : (2 : ZMod PQSB.secpQ) ≠ 0 := by
    intro h0
    have h2dvd : PQSB.secpQ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 PQSB.secpQ).mp h0
    have hqgt : 2 < PQSB.secpQ := by unfold PQSB.secpQ; norm_num
    exact absurd (Nat.le_of_dvd (by decide) h2dvd) (by omega)
  have h4 : ((2 : ZMod PQSB.secpQ)⁻¹ * (2 : ZMod PQSB.secpQ)⁻¹) * 4 = 1 := by
    have h22 : (4 : ZMod PQSB.secpQ) = 2 * 2 := by norm_num
    rw [h22]
    field_simp [h2ne]
  rw [toyCurve_r_eq_inv_two_sq]
  have h4ne : (4 : ZMod PQSB.secpQ) ≠ 0 := by
    intro h0
    have : (4 : ZMod PQSB.secpQ) * (prodToyR : ZMod PQSB.secpQ) = 0 := by rw [h0, zero_mul]
    rw [h4inv] at this
    exact one_ne_zero this
  apply mul_left_cancel₀ h4ne
  rw [h4inv, mul_comm, h4]

def prodToyH (i : Fin 8) : ByteArray := encodeStrictDER prodToyR (prodToySH i) 1
def prodToyT (i : Fin 8) : ByteArray := encodeStrictDER prodToyXT (prodToyTT i) 1
def prodToyA (i : Fin 8) : ByteArray := toyEncodePt PQSB.secpQ (prodToyAPt i : ZMod PQSB.secpQ)
def prodToyB (i : Fin 8) : ByteArray := prodToyA i
def prodToyPub : ByteArray := toyEncodePt PQSB.secpQ 1
def prodToyOrdSig : ByteArray := encodeStrictDER 4 2 1

def prodToyComs : Fin 113 → ByteArray :=
  mkVec18Coms (fun i => prodToyOps.hash160 (prodToyH i))
    (fun k => prodToyOps.ripemd160 (toyTagBytes k)) toyTagCDummy

def prodToySTable : Fin 113 → ZMod PQSB.secpQ := fun j =>
  match j.val with
  | 23  => (prodToySH 0 : ZMod PQSB.secpQ)
  | 44  => (prodToySH 1 : ZMod PQSB.secpQ)
  | 27  => (prodToySH 2 : ZMod PQSB.secpQ)
  | 47  => (prodToySH 3 : ZMod PQSB.secpQ)
  | 4   => (prodToySH 4 : ZMod PQSB.secpQ)
  | 109 => (prodToySH 5 : ZMod PQSB.secpQ)
  | 49  => (prodToySH 6 : ZMod PQSB.secpQ)
  | 57  => (prodToySH 7 : ZMod PQSB.secpQ)
  | _   => 0

def prodToyWit : List ByteArray :=
  mkTag113Witness toyTagWNums prodToyB prodToyH prodToyA prodToyT toyTagBytes prodToyOrdSig

theorem prodToyComs_size (j : Fin 113) : (prodToyComs j).size = 20 :=
  mkVec18Coms_size (fun _ => toyRipemd160_size _) (fun _ => toyRipemd160_size _) rfl j

private theorem nat_cast_ne_zero_of_bounds {n : ℕ} (h0 : 0 < n) (hlt : n < PQSB.secpQ) :
    (n : ZMod PQSB.secpQ) ≠ 0 := by
  intro hz
  have hdvd : PQSB.secpQ ∣ n := (ZMod.natCast_eq_zero_iff n PQSB.secpQ).mp hz
  exact absurd (Nat.le_of_dvd h0 hdvd) (by omega)

omit [Fact PQSB.secpQ.Prime] in
theorem prodToyT_size (i : Fin 8) : (prodToyT i).size = tag113D80 i := by
  have hx := prodToyXT_bounds
  have ht := prodToyTT_bounds i
  have hder := parseStrictDER_encodeStrictDER hx.1 (lt_of_lt_of_le hx.2 secpQ_le_two_pow_256)
    ht.1 (lt_of_lt_of_le ht.2 secpQ_le_two_pow_256) 1
  have hsz := parseStrictDER_size hder hx.1 ht.1
  have hdx : PQSB.derLen prodToyXT = 32 := by
    have h1 : Nat.size prodToyXT ≤ 251 := Nat.size_le.mpr (by unfold prodToyXT; norm_num)
    have h2 : 250 < Nat.size prodToyXT := Nat.lt_size.mpr (by unfold prodToyXT; norm_num)
    unfold PQSB.derLen; omega
  have hdt : PQSB.derLen (prodToyTT i) = if i.val = 0 then 17 else 20 := by
    by_cases hi0 : i.val = 0
    · have hval : prodToyTT i = 2 ^ 127 := by
        unfold prodToyTT prodToyAPt prodToySH prodToyUT; simp [hi0]
      have h1 : Nat.size (prodToyTT i) ≤ 128 := Nat.size_le.mpr (by rw [hval]; norm_num)
      have h2 : 127 < Nat.size (prodToyTT i) := Nat.lt_size.mpr (by rw [hval])
      unfold PQSB.derLen; simp [hi0]; omega
    · have hlo : 2 ^ 151 ≤ prodToyTT i := by
        unfold prodToyTT prodToyAPt prodToySH prodToyUT
        simp only [hi0, ↓reduceIte]
        have : 2 ^ 151 = 2 * 2 ^ 25 * 2 ^ 125 := by norm_num
        rw [this]
        gcongr; omega
      have hhi : prodToyTT i < 2 ^ 152 := by
        unfold prodToyTT prodToyAPt prodToySH prodToyUT
        simp only [hi0, ↓reduceIte]
        have hi8 : i.val < 8 := i.isLt
        have : 2 * (2 ^ 25 + 2 * i.val) < 2 ^ 27 := by omega
        calc 2 * (2 ^ 25 + 2 * i.val) * 2 ^ 125 < 2 ^ 27 * 2 ^ 125 := by gcongr
          _ = 2 ^ 152 := by norm_num
      have h1 : Nat.size (prodToyTT i) ≤ 152 := Nat.size_le.mpr hhi
      have h2 : 151 < Nat.size (prodToyTT i) := Nat.lt_size.mpr hlo
      unfold PQSB.derLen; simp [hi0]; omega
  unfold prodToyT
  rw [hsz, hdx, hdt]
  fin_cases i <;> rfl

omit [Fact PQSB.secpQ.Prime] in
theorem prodToyH_size_le (i : Fin 8) : (prodToyH i).size ≤ 80 := by
  have hr := prodToyR_bounds
  have hs := prodToySH_bounds i
  have hder := parseStrictDER_encodeStrictDER hr.1 (lt_of_lt_of_le hr.2 secpQ_le_two_pow_256)
    hs.1 (lt_of_lt_of_le hs.2 secpQ_le_two_pow_256) 1
  exact le_trans (parseStrictDER_size_le hder) (by decide)

private theorem prodToy_checkSig {sc : ByteArray} {r s : ℕ} {Q U : ZMod PQSB.secpQ}
    (hr0 : 0 < r) (hrq : r < PQSB.secpQ) (hs0 : 0 < s) (hsq : s < PQSB.secpQ)
    (hQ : Q ≠ 0) (hU : U ≠ 0) (hUx : U * U = (r : ZMod PQSB.secpQ))
    (heq : (r : ZMod PQSB.secpQ) * Q = (s : ZMod PQSB.secpQ) * U) :
    checkSig prodToyOps .witnessV0 sc (encodeStrictDER r s 1) (toyEncodePt PQSB.secpQ Q) =
      some true := by
  have hq := secpQ_le_two_pow_256
  have : NeZero PQSB.secpQ := ⟨(Fact.out : PQSB.secpQ.Prime).ne_zero⟩
  have hder := parseStrictDER_encodeStrictDER hr0 (lt_of_lt_of_le hrq hq) hs0
    (lt_of_lt_of_le hsq hq) 1
  have hsz := parseStrictDER_size hder hr0 hs0
  have hsz0 : ((encodeStrictDER r s 1).size == 0) = false := by rw [hsz]; simp
  have hecv : ECV (toyCurve PQSB.secpQ).G (toyCurve PQSB.secpQ).xc Q (prodToyDig .witnessV0 sc 1)
      (r : ZMod PQSB.secpQ) (s : ZMod PQSB.secpQ) :=
    ECV.of_point hQ (nat_cast_ne_zero_of_bounds hr0 hrq) (nat_cast_ne_zero_of_bounds hs0 hsq)
      hU hUx (by simpa [toyCurve, prodToyDig, smul_eq_mul] using heq)
  have hver := (toyEcdsaVerify_eq_true_iff PQSB.secpQ hq prodToyDig (ver := .witnessV0)
    (sc := sc) hder (toyDecodePt_encodePt hq Q)).mpr ⟨hr0, hrq, hs0, hsq, hecv⟩
  unfold checkSig
  simp only [hsz0, Bool.false_eq_true, ↓reduceIte, hder, isValidPubkey_toyEncodePt]
  exact congrArg some hver

theorem prodToyGates (i : Fin 8) :
    Tag113GateChecks prodToyOps .witnessV0 (tag113Script prodToyComs prodToyPub tag113D80)
      prodToyComs tag113D80 prodToyWit i := by
  unfold Tag113GateChecks prodToyWit
  rw [tagWitH_mkTag113Witness, tagWitA_mkTag113Witness, tagWitT_mkTag113Witness,
    tagWitB_mkTag113Witness]
  have hr := prodToyR_bounds
  have hs := prodToySH_bounds i
  have hx := prodToyXT_bounds
  have ht := prodToyTT_bounds i
  have hA0 : 0 < prodToyAPt i := by unfold prodToyAPt; omega
  have hAq : prodToyAPt i < PQSB.secpQ := by
    fin_cases i <;> (unfold prodToyAPt prodToySH PQSB.secpQ; norm_num)
  have hQne : (prodToyAPt i : ZMod PQSB.secpQ) ≠ 0 := nat_cast_ne_zero_of_bounds hA0 hAq
  have h2ne : (2 : ZMod PQSB.secpQ) ≠ 0 :=
    nat_cast_ne_zero_of_bounds (by decide) (by unfold PQSB.secpQ; norm_num)
  have hUHne : (2 : ZMod PQSB.secpQ)⁻¹ ≠ 0 := inv_ne_zero h2ne
  have hUHx : (2 : ZMod PQSB.secpQ)⁻¹ * (2 : ZMod PQSB.secpQ)⁻¹ = (prodToyR : ZMod PQSB.secpQ) := by
    rw [prodToyR_eq_r, toyCurve_r_eq_inv_two_sq]
  have hH_eq : (prodToyR : ZMod PQSB.secpQ) * (prodToyAPt i : ZMod PQSB.secpQ) =
      (prodToySH i : ZMod PQSB.secpQ) * (2 : ZMod PQSB.secpQ)⁻¹ := by
    rw [← hUHx, show (prodToyAPt i : ZMod PQSB.secpQ) = 2 * (prodToySH i : ZMod PQSB.secpQ) by
      unfold prodToyAPt; push_cast; rfl]
    field_simp [h2ne]
  have hUTne : (prodToyUT : ZMod PQSB.secpQ) ≠ 0 :=
    nat_cast_ne_zero_of_bounds (by unfold prodToyUT; norm_num)
      (by unfold prodToyUT PQSB.secpQ; norm_num)
  have hUTx : (prodToyUT : ZMod PQSB.secpQ) * (prodToyUT : ZMod PQSB.secpQ) =
      (prodToyXT : ZMod PQSB.secpQ) := by
    have hnat : prodToyUT * prodToyUT = prodToyXT := by unfold prodToyUT prodToyXT; norm_num
    rw [← Nat.cast_mul, hnat]
  have hT_eq : (prodToyXT : ZMod PQSB.secpQ) * (prodToyAPt i : ZMod PQSB.secpQ) =
      (prodToyTT i : ZMod PQSB.secpQ) * (prodToyUT : ZMod PQSB.secpQ) := by
    rw [← hUTx]
    have : prodToyTT i = prodToyAPt i * prodToyUT := rfl
    rw [this]; push_cast; ring
  exact ⟨prodToy_checkSig hr.1 hr.2 hs.1 hs.2 hQne hUHne hUHx hH_eq,
    prodToyT_size i,
    prodToy_checkSig hx.1 hx.2 ht.1 ht.2 hQne hUTne hUTx hT_eq,
    prodToy_checkSig hr.1 hr.2 hs.1 hs.2 hQne hUHne hUHx hH_eq,
    prodToy_checkSig hx.1 hx.2 ht.1 ht.2 hQne hUTne hUTx hT_eq⟩

theorem prodToyOrdCheck :
    checkSig prodToyOps .witnessV0
      (tag113CodeAfterSep prodToyComs prodToyPub tag113D80 (Fin.last 8))
      prodToyOrdSig prodToyPub = some true :=
  prodToy_checkSig (Q := (1 : ZMod PQSB.secpQ)) (U := (2 : ZMod PQSB.secpQ))
    (by decide) (by unfold PQSB.secpQ; norm_num) (by decide)
    (by unfold PQSB.secpQ; norm_num)
    (nat_cast_ne_zero_of_bounds (n := 1) (by decide) (by unfold PQSB.secpQ; norm_num))
    (nat_cast_ne_zero_of_bounds (n := 2) (by decide) (by unfold PQSB.secpQ; norm_num))
    (by norm_num) (by norm_num)

/-- **Production-length non-vacuity at `tag113D80 = [56, 59×7]` and `secpQ` (Finding 4).**

Demonstrates that the exact 2,686-byte `tag113Script ... tag113D80` and its Layer 1 / Layer 2
bridge interfaces are simultaneously inhabited at production lengths `[56, 59×7]` and `μ = 1`
(on `toyOps secpQ` with consistent digest oracle `prodToyDig`). -/
theorem toy_tags_d80_nonvacuous (hpickRun : Tag113PickRun) :
    evalSegwitV0 prodToyOps (tag113Script prodToyComs prodToyPub tag113D80) prodToyWit = true ∧
    (tag113Script prodToyComs prodToyPub tag113D80).size = 2686 ∧
    prodToyWit.length = 44 ∧ (∀ b ∈ prodToyWit, b.size ≤ 80) ∧
    Tag113BoundRun (toyCurve PQSB.secpQ) prodToyComs prodToyPub tag113D80
      toyTagDisc.G toyTagDisc.Tg prodToySTable (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) ∧
    Tag113BindingRun (toyCurve PQSB.secpQ) prodToyComs prodToyPub tag113D80
      toyTagDisc.G toyTagDisc.Tg prodToySTable (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) ∧
    PQSB.tagArrangementCount 113 toyTagDisc.G toyTagDisc.Tg = 1 := by
  obtain ⟨rest, hpool⟩ := toyTagPoolRun
  have hsc_sz : (tag113Script prodToyComs prodToyPub tag113D80).size = 2686 :=
    tag113Script_size prodToyComs prodToyPub prodToyComs_size (toyEncodePt_size _ _)
  have hHcom : ∀ i : Fin 8, prodToyOps.hash160 (prodToyH i) = prodToyComs (PQSB.tagVec18 i) := by
    intro i; fin_cases i <;> rfl
  have hTcom : ∀ k : Fin 3, prodToyOps.ripemd160 (toyTagBytes k) = prodToyComs (PQSB.tagVec18Tags k) := by
    intro k; fin_cases k <;> rfl
  have hacc : evalSegwitV0 prodToyOps (tag113Script prodToyComs prodToyPub tag113D80) prodToyWit = true :=
    tag113_complete_generic hpickRun prodToyOps prodToyComs prodToyPub tag113D80
      prodToyComs_size (by rw [prodToyPub, toyEncodePt_size]; decide) tag113D80_le_maxPush
      (by rw [hsc_sz]; decide) PQSB.tagVec18 PQSB.tagVec18Tags toyTagWNums rest hpool
      prodToyB prodToyH prodToyA prodToyT toyTagBytes prodToyOrdSig hHcom hTcom
      ⟨fun i => ⟨by rw [prodToyB, prodToyA, toyEncodePt_size]; decide,
          le_trans (prodToyH_size_le i) (by decide),
          by rw [prodToyA, toyEncodePt_size]; decide,
          by rw [prodToyT_size i]; fin_cases i <;> decide⟩,
        fun k => by fin_cases k <;> decide,
        by
          have hder := parseStrictDER_encodeStrictDER (r := 4) (s := 2) (by decide) (by norm_num)
            (by decide) (by norm_num) 1
          exact le_trans (parseStrictDER_size_le hder) (by decide)⟩
      prodToyGates prodToyOrdCheck
  have hext : Tag113Extracted prodToyOps (toyCurve PQSB.secpQ) prodToyDig (toyDecodePt PQSB.secpQ)
      prodToyComs prodToyPub tag113D80 prodToyWit toyTagCert := by
    refine Tag113Extracted.of_checks prodToyCryptoSpec (mkTag113Witness_length _ _ _ _ _ _ _)
      hpool (fun i => by
        rw [prodToyWit, tagWitNum_mkTag113Witness]
        exact decodeNum_encodeNum_nat (by fin_cases i <;> decide))
      (fun i => by rw [prodToyWit, tagWitH_mkTag113Witness]; exact hHcom i)
      (fun k => by rw [prodToyWit, tagWitTag_mkTag113Witness]; exact hTcom k)
      prodToyGates ?_
    rw [tag113_singleSigScriptCode prodToyComs prodToyPub tag113D80 (Fin.last 8), prodToyWit,
      tagWitOrdSig_mkTag113Witness]
    exact prodToyOrdCheck
  have hbind : Tag113OpeningBound (toyCurve PQSB.secpQ) toyTagDisc.G toyTagDisc.Tg prodToySTable
      prodToyWit toyTagCert := by
    refine ⟨fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i),
      fun k => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
      fun i => ?_⟩
    rw [prodToyWit, tagWitH_mkTag113Witness]
    have hr := prodToyR_bounds
    have hs := prodToySH_bounds i
    have hder := parseStrictDER_encodeStrictDER hr.1 (lt_of_lt_of_le hr.2 secpQ_le_two_pow_256)
      hs.1 (lt_of_lt_of_le hs.2 secpQ_le_two_pow_256) 1
    refine ⟨prodToyR, prodToySH i, hder, prodToyR_eq_r, ?_⟩
    fin_cases i <;> rfl
  have h80 : ∀ b ∈ prodToyWit, b.size ≤ 80 := by
    intro b hb
    rcases mem_mkTag113Witness_iff.mp hb with (⟨i, hbi⟩ | ⟨k, rfl⟩ | rfl)
    · rcases hbi with rfl | rfl | rfl | rfl | rfl
      · exact le_trans (encodeNum_tag113_size_le_one (by fin_cases i <;> decide)) (by decide)
      · rw [prodToyB, prodToyA, toyEncodePt_size]; decide
      · exact prodToyH_size_le i
      · rw [prodToyA, toyEncodePt_size]; decide
      · rw [prodToyT_size i]; fin_cases i <;> decide
    · fin_cases k <;> decide
    · have hder := parseStrictDER_encodeStrictDER (r := 4) (s := 2) (by decide) (by norm_num)
        (by decide) (by norm_num) 1
      exact le_trans (parseStrictDER_size_le hder) (by decide)
  have hall : ∀ c : Tag113Cert,
      Tag113Extracted prodToyOps (toyCurve PQSB.secpQ) prodToyDig (toyDecodePt PQSB.secpQ)
        prodToyComs prodToyPub tag113D80 prodToyWit c →
      Tag113OpeningBound (toyCurve PQSB.secpQ) toyTagDisc.G toyTagDisc.Tg prodToySTable
        prodToyWit c := by
    intro c hc
    obtain ⟨n1, r1, hp1, hd1⟩ := hc.picks_from_witness
    obtain ⟨n2, r2, hp2, hd2⟩ := hext.picks_from_witness
    have hceq : c = toyTagCert := tag113_cert_unique_of_picks hp1 hd1 hp2 hd2
    subst hceq
    exact hbind
  exact ⟨hacc, hsc_sz, mkTag113Witness_length _ _ _ _ _ _ _, h80,
    ⟨prodToyOps, prodToyDig, toyDecodePt PQSB.secpQ, prodToyWit, toyTagCert, prodToyCryptoSpec,
      fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, hacc, hext, hbind⟩,
    ⟨prodToyOps, prodToyDig, toyDecodePt PQSB.secpQ, prodToyWit, prodToyCryptoSpec,
      fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, hacc, hall⟩,
    PQSB.tagVec18_count⟩

end ToyProdLengths

/-! ### 6c. Checked fixture from `lygos-qsb/tests/vectors/tags113/vectors.json` (Finding 4)

`vectors.json` records two honest 113-commitment `tags` spends (`spends[0]` and `spends[1]`,
at `tags-test` lengths `D = [59×8]`) and two `tags-80` vault derivations (no ground `tags-80`
spend is recorded in `vectors.json` because grinding `tags-80` requires `~2^27.46` trials).
We check `spends[0]`'s recorded solution `(es, ts, w)` in the kernel and derive exact `μ = 1`
via `published_tags80_count`. This is fixture evidence only, not a forgery bound. -/

section RecordedFixture

/-- Recorded gate indices of `spends[0]` in `lygos-qsb/tests/vectors/tags113/vectors.json`. -/
def vecSpend0Es : Fin 8 → Fin 113 := ![102, 108, 97, 23, 82, 80, 72, 47]

/-- Recorded tag indices of `spends[0]` in `lygos-qsb/tests/vectors/tags113/vectors.json`. -/
def vecSpend0Tags : Fin 3 → Fin 113 := ![61, 17, 52]

/-- Recorded witness numbers of `spends[0]` in `lygos-qsb/tests/vectors/tags113/vectors.json`. -/
def vecSpend0W : List ℕ := [103, 107, 97, 25, 80, 77, 68, 45]

def vecSpend0Disc : Tag113Disclosure :=
  ⟨Finset.univ.image vecSpend0Es, Finset.univ.image vecSpend0Tags⟩

theorem vecSpend0_run :
    (PQSB.tagPoolRun (List.finRange 113) vecSpend0Es vecSpend0Tags).map
        (fun r => List.ofFn r.1) = some vecSpend0W := by
  decide +kernel

theorem vecSpend0_accepts : PQSB.TagAccepts 113 vecSpend0Es vecSpend0Tags := by
  decide +kernel

theorem vecSpend0_count :
    PQSB.tagArrangementCount 113 vecSpend0Disc.G vecSpend0Disc.Tg = 1 := by
  have p1 : PQSB.IsTagArrangement 113 vecSpend0Disc.G vecSpend0Disc.Tg
      vecSpend0Es vecSpend0Tags :=
    PQSB.isTagArrangement_self vecSpend0_accepts
  refine PQSB.tagArrangementCount_eq_of_search
    [102, 108, 97, 23, 82, 80, 72, 47] [61, 17, 52]
    [(vecSpend0Es, vecSpend0Tags)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact p1

/-- Checked combinatorial fixture for `vectors.json` `spends[0]` (evidence only, not a forgery
bound): the recorded witness numbers match `tagPoolRun`, the signer release predicate holds, and
`published_tags80_count` gives `G.card = 8 ∧ Tg.card = 3 ∧ tagArrangementCount = 1`. -/
theorem vectors_json_spend0_fixture :
    (PQSB.tagPoolRun (List.finRange 113) vecSpend0Es vecSpend0Tags).map
        (fun r => List.ofFn r.1) = some vecSpend0W ∧
    Tags80SignerReleased vecSpend0Es vecSpend0Tags vecSpend0Disc ∧
    vecSpend0Disc.G.card = 8 ∧ vecSpend0Disc.Tg.card = 3 ∧
    PQSB.tagArrangementCount 113 vecSpend0Disc.G vecSpend0Disc.Tg = 1 := by
  have hrel : Tags80SignerReleased vecSpend0Es vecSpend0Tags vecSpend0Disc :=
    ⟨vecSpend0_accepts, rfl, rfl, le_of_eq vecSpend0_count⟩
  exact ⟨vecSpend0_run, hrel, published_tags80_count hrel⟩

/-! ### 6d. Checked fixture from the recorded honest `tags-80` D80 spend (Finding 4)

`scripts/tags80_d80_spend.json` records an honest production-length `tags-80` (`D = [56, 59×7]`)
spend on Signet vault #7 (whose 2,686-byte witness script matches certificate
`fresh_rust_tags80_signet_7` in `PQSB.Script.Tag113Certificates`, txid
`18878400807b3d6f23003e7a6e0530b82a1b494c8d4eed065fcdec37620c5072`), ground with
`lygos_qsb::search::pins`, assembled with `PinsLock::assemble`, and verified by
`libbitcoinconsensus`, `lygos_qsb::interp`, and `pqsb-script-check`.
Here we check its recorded gate/tag indices, witness depths, D80 `T_i` lengths, and exact
multiplicity `μ = 1` in the Lean kernel. Fixture evidence only, not a forgery bound. -/

/-- Recorded gate indices of the production-length `tags-80` spend in
`scripts/tags80_d80_spend.json`. -/
def d80SpendEs : Fin 8 → Fin 113 := ![69, 102, 38, 66, 5, 20, 71, 98]

/-- Recorded tag indices of the production-length `tags-80` spend in
`scripts/tags80_d80_spend.json`. -/
def d80SpendTags : Fin 3 → Fin 113 := ![29, 16, 57]

/-- Recorded witness numbers (pool depths) of the production-length `tags-80` spend in
`scripts/tags80_d80_spend.json`. -/
def d80SpendW : List ℕ := [70, 101, 38, 65, 7, 19, 63, 89]

/-- Recorded `T_i` signature lengths of the production-length `tags-80` spend in
`scripts/tags80_d80_spend.json`. -/
def d80SpendTLens : Fin 8 → ℕ := ![56, 59, 59, 59, 59, 59, 59, 59]

def d80SpendDisc : Tag113Disclosure :=
  ⟨Finset.univ.image d80SpendEs, Finset.univ.image d80SpendTags⟩

theorem d80Spend_run :
    (PQSB.tagPoolRun (List.finRange 113) d80SpendEs d80SpendTags).map
        (fun r => List.ofFn r.1) = some d80SpendW := by
  decide +kernel

theorem d80Spend_accepts : PQSB.TagAccepts 113 d80SpendEs d80SpendTags := by
  decide +kernel

theorem d80Spend_tLens_eq : ∀ i : Fin 8, d80SpendTLens i = tag113D80 i := by
  decide +kernel

theorem d80Spend_count :
    PQSB.tagArrangementCount 113 d80SpendDisc.G d80SpendDisc.Tg = 1 := by
  have p1 : PQSB.IsTagArrangement 113 d80SpendDisc.G d80SpendDisc.Tg
      d80SpendEs d80SpendTags :=
    PQSB.isTagArrangement_self d80Spend_accepts
  refine PQSB.tagArrangementCount_eq_of_search
    [69, 102, 38, 66, 5, 20, 71, 98] [29, 16, 57]
    [(d80SpendEs, d80SpendTags)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact p1

/-- Checked combinatorial fixture for the recorded honest production-length `tags-80` (`D80`)
spend in `scripts/tags80_d80_spend.json` (fixture evidence only, not a forgery bound): the
recorded witness depths match `tagPoolRun`, the recorded `T_i` lengths equal `tag113D80`, the
signer release predicate holds, and `published_tags80_count` gives
`G.card = 8 ∧ Tg.card = 3 ∧ tagArrangementCount = 1`. -/
theorem d80_spend_fixture :
    (PQSB.tagPoolRun (List.finRange 113) d80SpendEs d80SpendTags).map
        (fun r => List.ofFn r.1) = some d80SpendW ∧
    (∀ i : Fin 8, d80SpendTLens i = tag113D80 i) ∧
    Tags80SignerReleased d80SpendEs d80SpendTags d80SpendDisc ∧
    d80SpendDisc.G.card = 8 ∧ d80SpendDisc.Tg.card = 3 ∧
    PQSB.tagArrangementCount 113 d80SpendDisc.G d80SpendDisc.Tg = 1 := by
  have hrel : Tags80SignerReleased d80SpendEs d80SpendTags d80SpendDisc :=
    ⟨d80Spend_accepts, rfl, rfl, le_of_eq d80Spend_count⟩
  exact ⟨d80Spend_run, d80Spend_tLens_eq, hrel, published_tags80_count hrel⟩

end RecordedFixture

end PQSB.Script
