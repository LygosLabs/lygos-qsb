/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Unconditional top-level theorems for Lygos's `tags-80` lock (Espresso's 113-commitment
multi-position pin lock, `AllBlCllllf` / `422`, `PQSB.Script.tag113Script`), wiring together
workstream (b) (`PQSB.Script.Tag113Pick`: `tag113_pick_sound`, `tag113_pick_run`) and
workstream (c) (`PQSB.Script.Tag113Soundness`) with no remaining pick-phase hypotheses.

## End-to-End Chain Proved Here

* **Soundness & 80-bit density bound:**
  1. `tags80_accept_extract`: any witness `w` accepted by `evalSegwitV0` on
     `tag113Script coms pub limits` (under `CryptoSpec`, with no hash-collision or preimage
     assumptions) yields an extracted certificate `c : Tag113Cert` satisfying `Tag113Extracted`
     (`w.length = 44`, `TagAccepts 113 c.es c.tags`, witness-depth decoding, commitment hash
     equalities, all 8 four-check ECDSA gates, and the final ordinary signature check).
  2. `tags80_context_accept_event_subset` (and `tags80_accept_event_subset_of_binding`,
     `tags80_accept_prob_of_binding`): for any fixed context family `(opsOf z, digOf z, decOf z)`
     and any named event `Bad` covering violations of `Tag113OpeningBound` (instantiated by
     `BadHashOpening` via `extracted_opening_or_bad`), the set of canonical `SIGHASH_ALL` digest
     vectors `z : Fin 9 → ZMod q` admitting any accepting witness outside `Bad` is contained in
     the counted `IsTagArrangement ∧ ∀ i, RelaxedAccepts` event.
  3. `tags80_forgery_80_of_context` and `tags80_forgery_80_script`: at production lengths
     `tag113D80 = [56, 59×7]` and `secpQ` (with `[Fact PQSB.secpQ.Prime]`), for any `μ ≤ 1`
     disclosure `(G, Tg)` with `G.card = 8` (derived per signer-released solution by
     `published_tags80_count`), the accepting digest-vector fraction `α` outside `Bad` (or on
     `Tag113BindingRun`) satisfies `α^1000 * 2^79999 < 1`, i.e., `α < 2^(-79.999)` per
     digest-vector draw.
* **Assembly completeness & non-vacuity:**
  1. `tags80_complete_generic`, `tags80_complete`, `tags80_complete_wire`: from a valid
     `tagPoolRun`, matching commitments, low-S openings `(secpR, sH i, 1)` (`sH i ≤ secpQ / 2`,
     deriving `|H_i| ≤ 60`), exact `tag113D80` sizes, and passing gate/ordinary checks, the
     bottom-first 45-item wire witness ends in `tag113Script coms pub tag113D80`, its reversed
     44-item payload is accepted by `evalSegwitV0`, every payload item is `≤ 80` bytes, and the
     witness script is `2686` bytes.
  2. `tags80_toy_small_nonvacuous` and `tags80_toy_d80_nonvacuous`: concrete accepted spends
     inhabiting `evalSegwitV0`, `Tag113Extracted`, `Tag113OpeningBound`, `Tag113BoundRun`, and
     `Tag113BindingRun` with `μ = 1` at both small toy lengths (`q = 257`) and production
     lengths (`tag113D80`, `secpQ`), plus kernel-checked combinatorial fixtures
     `vectors_json_spend0_fixture` and `d80_spend_fixture` in `PQSB.Script.Tag113Soundness`
     (fixture evidence only, not forgery bounds).

## Remaining Open Obligations (`PQSB.Script.Tag113Obligations`)

* `Tags80ClassicalForgeObligation` (Finding 1): lifts the per-trial density bound `α < 2^(-79.999)`
  over a normalized finite `ProbSpace Ω` and concrete `AdaptiveAdversary` query trees (`Q` distinct
  touched candidate labels including partial queries, plus `+ 1` for final verification of
  `finalLabel`) to a classical changed-intent forgery bound on `WinsChangedIntent` (same protected
  prevout, changed committed economic intent, and `evalSegwitV0` acceptance at `tag113D80`), with
  `bip143ModBiasTerm ≤ exp.epsReduce` and non-negative error terms. No quantum query bound follows.
* `BadHashOpeningProbObligation` (Finding 3): defines `TranscriptBadOpening` directly on the
  adversary's sampled transcript (including `leakedOpenings`, `leakedTags`, and `outWitness`),
  bridges every good winning output to a bound witness (`Tag113OpeningBound`) in the counted
  `IsTagArrangement ∧ ∀ i, RelaxedAccepts` event (proved per transcript by
  `transcript_good_output_bound_and_counted`), and bounds the complementary bad transcript
  probability over `ProbSpace Ω` by `exp.epsBinding`.
* `CoreTags80RefinesObligation` (Finding 5a): consensus refinement on `WellFormedSpendContext`
  from an independent Bitcoin Core v26.0 native P2WSH verifier to `evalSegwitV0` modulo P2WSH
  `ScriptHashSubstitution` under `impl.sha256`.
* `BitcoinOpsSpecObligation` (Finding 5b): actual secp256k1 numerical equalities
  (`C.r.val = PQSB.secpR`, `C.c = PQSB.secpP - PQSB.secpQ`), BIP143 scalar reduction agreement, and
  `CryptoSpec` soundness quantified over `WellFormedSpendContext` whose `bitcoinOps` are derived
  from an independent `BitcoinCryptoImpl`.
* `FundedTags80CertifiedObligation` (Finding 7): per-funded-script certification (`CertifiedTags80`)
  tying each published production vault lock and P2WSH `scriptPubKey` to
  `tag113Script l.coms l.pub tag113D80`.
* `AssembleTags80CorrectObligation` (Finding 8a): non-vacuous end-to-end correctness, D80 liveness
  on valid solutions, and Core v26.0 P2WSH input standardness (`CoreP2WSHWitnessLimits`) of the
  Rust `lygos-qsb` spend witness assembler over certified locks and validated funding contexts.
* `Tags80StandardTxObligation` (Finding 8b): non-vacuous whole-transaction Bitcoin Core v26.0
  relay standardness (`CoreStandardTxLimits`: weight `≤ 400000`, sigops cost `≤ 16000`, P2WSH
  witness limits) for certified, funded, assembled `tags-80` spend transactions. Static standardness
  does not by itself guarantee mempool admission.
-/
module

public import PQSB.Script.Tag113Pick
public import PQSB.Script.Tag113Soundness
public import PQSB.Script.Tag113Obligations

@[expose] public section

-- Primality of the secp256k1 group order is a hypothesis of the model, as in `Params.lean`,
-- `MultiPins113.lean`, and `Tag113Soundness.lean`.
set_option linter.concreteInstances false

namespace PQSB.Script

/-! ## Soundness Extraction & Counting-Bound Bridge -/

section Soundness

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- Unconditional Layer 1 extraction for `tags-80`: any witness accepted by `evalSegwitV0` on
`tag113Script coms pub limits` under `CryptoSpec` yields a certificate `c : Tag113Cert` satisfying
`Tag113Extracted`. -/
theorem tags80_accept_extract
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (hspec : CryptoSpec ops C dig decodePt)
    (coms : Fin 113 → ByteArray) (pub : ByteArray) (limits : Fin 8 → ℕ)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH)
    (w : List ByteArray)
    (hacc : evalSegwitV0 ops (tag113Script coms pub limits) w = true) :
    ∃ c : Tag113Cert, Tag113Extracted ops C dig decodePt coms pub limits w c :=
  tag113_accept_extract tag113_pick_sound ops C dig decodePt hspec coms pub limits hcoms hpub hlim
    w hacc

open scoped Classical in
/-- Unconditional event inclusion for `Tag113BindingRun` into the counted event of
`PQSB.relaxed_alpha_tagged`. -/
theorem tags80_accept_event_subset_of_binding
    (C : CurveData q E) (coms : Fin 113 → ByteArray) (pub : ByteArray) (limits : Fin 8 → ℕ)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH) (G Tg : Finset (Fin 113)) (hG : G.card = 8)
    (sTable : Fin 113 → ZMod q) (y0 y1 : Fin 8 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin 9 → ZMod q =>
        Tag113BindingRun C coms pub limits G Tg sTable y0 y1 z) ⊆
      Finset.univ.filter fun z : Fin 9 → ZMod q =>
        ∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113, PQSB.IsTagArrangement 113 G Tg f g ∧
          ∀ i, PQSB.RelaxedAccepts C (limits i) (sTable (f i)) (y0 i) (y1 i) (z i.succ)
            (z i.castSucc) :=
  tag113_accept_event_subset_of_binding tag113_pick_sound C coms pub limits hcoms hpub hlim
    G Tg hG sTable y0 y1

open scoped Classical in
/-- Unconditional event inclusion for every accepting witness in a fixed context family outside a
named `Bad` event covering violations of `Tag113OpeningBound`. -/
theorem tags80_context_accept_event_subset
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
            (z i.castSucc) :=
  tag113_context_accept_event_subset tag113_pick_sound C coms pub limits hcoms hpub hlim
    G Tg hG sTable y0 y1 opsOf digOf decOf hspec hz hy1 hy0 Bad hbad

open scoped Classical in
/-- Unconditional general probability bound bridging `Tag113BindingRun` to
`PQSB.relaxed_alpha_tagged_prob`. -/
theorem tags80_accept_prob_of_binding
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
  tag113_accept_prob_of_binding tag113_pick_sound C hq hfr hneg coms pub limits hcoms hpub hlim
    hL G Tg hG sTable y0 y1

end Soundness

/-! ## Production `tags-80` Density Bounds (`α < 2^(-79.999)`) -/

section Secp80Main

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]

open scoped Classical in
/-- Unconditional script-level 80-bit density bound for `tags-80` on `Tag113BindingRun`:
for any `μ ≤ 1` disclosure `(G, Tg)` with `G.card = 8`, the fraction `α` of canonical
`SIGHASH_ALL` digest vectors `z : Fin 9 → ZMod secpQ` satisfies `α^1000 * 2^79999 < 1`
(i.e., `α < 2^(-79.999)`). -/
theorem tags80_forgery_80_script
    (C : CurveData PQSB.secpQ E) (hr : C.r.val = PQSB.secpR)
    (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (sTable : Fin 113 → ZMod PQSB.secpQ) (y0 y1 : Fin 8 → Fin 256 → ZMod PQSB.secpQ)
    (G Tg : Finset (Fin 113)) (hG : G.card = 8) (hA : PQSB.tagArrangementCount 113 G Tg ≤ 1) :
    (((Finset.univ.filter fun z : Fin 9 → ZMod PQSB.secpQ =>
        Tag113BindingRun C coms pub tag113D80 G Tg sTable y0 y1 z).card : ℚ)
        / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 < 1 :=
  tag113_forgery_80_script tag113_pick_sound C hr hc coms pub hcoms hpub sTable y0 y1 G Tg hG hA

open scoped Classical in
/-- Unconditional script-level 80-bit density bound for every accepting witness in a fixed context
family outside `Bad`: the fraction `α` of canonical `SIGHASH_ALL` digest vectors
`z : Fin 9 → ZMod secpQ` admitting any accepting witness with `¬ Bad z` satisfies
`α^1000 * 2^79999 < 1` (i.e., `α < 2^(-79.999)`). -/
theorem tags80_forgery_80_of_context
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
        / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 < 1 :=
  tag113_forgery_80_of_context tag113_pick_sound C hr hc coms pub hcoms hpub sTable y0 y1
    G Tg hG hA opsOf digOf decOf hspec hz hy1 hy0 Bad hbad

end Secp80Main

/-! ## Assembly Completeness & Non-Vacuity -/

/-- Unconditional generic assembly completeness for `tag113Script` over any length vector `limits`
with `∀ i, limits i ≤ MAX_PUSH`. -/
theorem tags80_complete_generic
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
      (mkTag113Witness wNums B H A T tags sigOrd) = true :=
  tag113_complete_generic tag113_pick_run ops coms pub limits hcoms hpub hlim hscript es ts
    wNums rest hrun B H A T tags sigOrd hH hT hpush hgates hord

/-- Unconditional assembly completeness for `tags-80` (`tag113D80`): `evalSegwitV0` accepts the
top-first 44-item witness payload `mkTag113Witness`, every payload item is `≤ 80` bytes, and the
script size is `2686` bytes. -/
theorem tags80_complete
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
    (tag113Script coms pub tag113D80).size = 2686 :=
  tag113_complete tag113_pick_run ops coms pub hcoms hpub es ts wNums rest hrun B H A T sH tags
    sigOrd hH hT hH_open hstd hgates hord

/-- Unconditional wire-witness completeness for `tags-80`: the bottom-first 45-item wire witness
emitted by `mkTag113WireWitness` ends in `tag113Script coms pub tag113D80`, `evalSegwitV0` accepts
its reversed 44-item payload `wire.dropLast.reverse`, every payload item is `≤ 80` bytes, and the
script size is `2686` bytes. -/
theorem tags80_complete_wire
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
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧ sc.size = 2686 :=
  tag113_complete_wire tag113_pick_run ops coms pub hcoms hpub es ts wNums rest hrun B H A T sH
    tags sigOrd hH hT hH_open hstd hgates hord

/-- Unconditional end-to-end non-vacuity on `defaultToyOps` (`q = 257`, `D = [9×8]`, `μ = 1`). -/
theorem tags80_toy_small_nonvacuous :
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
      toyTagDisc.G toyTagDisc.Tg toyTagSTable toyTagY0 toyTagY1 toyTagZ :=
  toy_tags_small_nonvacuous tag113_pick_run

/-- Unconditional production-length non-vacuity at `tag113D80 = [56, 59×7]` and `secpQ`
(`2686`-byte script, 44 items `≤ 80` bytes, `μ = 1`). -/
theorem tags80_toy_d80_nonvacuous [Fact PQSB.secpQ.Prime] :
    evalSegwitV0 prodToyOps (tag113Script prodToyComs prodToyPub tag113D80) prodToyWit = true ∧
    (tag113Script prodToyComs prodToyPub tag113D80).size = 2686 ∧
    prodToyWit.length = 44 ∧ (∀ b ∈ prodToyWit, b.size ≤ 80) ∧
    Tag113BoundRun (toyCurve PQSB.secpQ) prodToyComs prodToyPub tag113D80
      toyTagDisc.G toyTagDisc.Tg prodToySTable (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) ∧
    Tag113BindingRun (toyCurve PQSB.secpQ) prodToyComs prodToyPub tag113D80
      toyTagDisc.G toyTagDisc.Tg prodToySTable (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) ∧
    PQSB.tagArrangementCount 113 toyTagDisc.G toyTagDisc.Tg = 1 :=
  toy_tags_d80_nonvacuous tag113_pick_run

end PQSB.Script
