/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Explicit, checkable open proof obligations forming the remaining trust boundary for Lygos's
`tags-80` lock beyond the script-level soundness, counting bridge, and assembly completeness
proved in `PQSB.Script.Tag113Soundness` and `PQSB.Script.Tag113Pick`.

Every declaration in this file is a `structure`, `inductive`, `def`, or helper `theorem` proved
from `Tag113Soundness` and `Tag113Pick` (zero `axiom`s, zero `sorry`s). They formalize the
out-of-scope audit items (Findings 1, 3, 5, 7, 8) so that downstream work has
exact, non-vacuous, typechecked interfaces and the trust boundary is machine-readable:

1. **Finding 1 (`Tags80ClassicalForgeObligation`)**: classical `Q`-query changed-intent forgery
   bound over a normalized finite probability space `ProbSpace Ω` and concrete `AdaptiveAdversary`
   query trees whose distinct touched labels (including partial queries) are bounded by `Q`,
   with final verification handled by `finalLabel` (`+ 1`), concrete `WinsChangedIntent`
   (protected prevout, changed committed economic intent, and `evalSegwitV0` acceptance),
   single-disclosure discipline, and `bip143ModBiasTerm ≤ exp.epsReduce`. No quantum query bound
   follows.
2. **Finding 3 (`TranscriptBadOpening`, `transcript_good_output_bound_and_counted`,
   `BadHashOpeningProbObligation`)**: defines the bad hash/opening event directly on the
   adversary's sampled transcript (including leaked openings/tags and the adversary's output
   witness), proves that every good accepted output yields a bound witness (`Tag113OpeningBound`)
   landing in the counted `IsTagArrangement ∧ ∀ i, RelaxedAccepts` event, and bounds the
   complementary bad transcript probability over `ProbSpace Ω` by `exp.epsBinding` under a stated
   derivation and entropy model.
3. **Finding 5 (`BitcoinCryptoImpl`, `WellFormedSpendContext`, `CoreTags80RefinesObligation`,
   `BitcoinOpsSpecObligation`)**: consensus refinement from an independent Bitcoin Core v26.0
   P2WSH verifier (`VerifyWitnessProgram` / `EvalScript`) to `PQSB.Script.Core.evalSegwitV0`
   (modulo P2WSH `ScriptHashSubstitution`) and `CryptoSpec` soundness quantified only over
   well-formed spend contexts whose `bitcoinOps` are derived from `BitcoinCryptoImpl`, together
   with the actual secp256k1 equalities `C.r.val = PQSB.secpR` and `C.c = PQSB.secpP - PQSB.secpQ`.
4. **Finding 7 (`CertifiedTags80`, `FundedTags80CertifiedObligation`)**: per-funded-script
   certification tying each published production vault lock's witness script and P2WSH funding
   `scriptPubKey` to `tag113Script l.coms l.pub tag113D80`.
5. **Finding 8 (`AssembleTags80CorrectObligation`, `Tags80StandardTxObligation`)**:
   non-vacuous end-to-end correctness of the Rust `lygos-qsb` spend assembler (requiring liveness
   on valid D80 solutions and concrete P2WSH budget enforcement, ruling out `none`-returning
   assemblers and trivially `True` policy predicates) and whole-transaction Bitcoin Core v26.0
   relay standardness (requiring non-empty assembled spends and concrete weight/sigops/witness
   policy ceilings; no mempool-admission guarantee follows from static policy budgets alone).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PQSB.Script.Tag113Pick
public import PQSB.Script.Tag113Soundness

@[expose] public section

-- Primality of the secp256k1 group order is a hypothesis of the model, as in `Params.lean` and
-- `MultiPins113.lean`.
set_option linter.concreteInstances false

namespace PQSB.Script

/-! ### Finite probability space and adaptive query adversary -/

/-- A finite discrete probability space with explicit normalized probability mass `pmf`.
Requiring `∀ ω, 0 ≤ pmf ω` and `∑ ω, pmf ω = 1` rules out zero probability functions and empty
sample spaces. -/
structure ProbSpace (Ω : Type*) [Fintype Ω] where
  pmf     : Ω → ℝ
  nonneg  : ∀ ω, 0 ≤ pmf ω
  sum_one : ∑ ω : Ω, pmf ω = 1

open scoped Classical in
/-- Probability of an event `E : Ω → Prop` under a finite discrete probability space `P`. -/
noncomputable def ProbSpace.pr {Ω : Type*} [Fintype Ω] (P : ProbSpace Ω)
    (E : Ω → Prop) : ℝ :=
  ∑ ω ∈ Finset.univ.filter E, P.pmf ω

/-- An adaptive classical adversary making queries `q : Query` to an oracle returning `Answer` and
finally outputting a candidate `Out`. Mirrors `PQSB.Strategy` in `PQSB/Search.lean`: causality
(seeing only the initial public/leaked view and prior oracle answers) is enforced by type. -/
inductive AdaptiveAdversary (Query Answer Out : Type*) where
  | done (out : Out) : AdaptiveAdversary Query Answer Out
  | query (q : Query) (next : Answer → AdaptiveAdversary Query Answer Out) :
      AdaptiveAdversary Query Answer Out

/-- Execute an adaptive adversary against an oracle `oracle : Query → Answer`. -/
def AdaptiveAdversary.run {Query Answer Out : Type*} (oracle : Query → Answer) :
    AdaptiveAdversary Query Answer Out → Out
  | .done out => out
  | .query q next => run oracle (next (oracle q))

/-- The set of distinct candidate labels touched by an adaptive adversary on `oracle`, mapping
every query (including partial component queries) to its candidate spend label via `labelOf`. -/
def AdaptiveAdversary.touchedLabels {Query Answer Out Label : Type*} [DecidableEq Label]
    (labelOf : Query → Label) (oracle : Query → Answer) :
    AdaptiveAdversary Query Answer Out → Finset Label
  | .done _ => ∅
  | .query q next => insert (labelOf q) (touchedLabels labelOf oracle (next (oracle q)))

/-! ### Findings 1 & 3: Sampled transcripts, bad hash-opening bound, and classical challenge game -/

/-- Additive statistical-distance allowance for reducing nine independent uniform 256-bit
SHA256d outputs modulo `secpQ`: `9 * r * (q - r) / (2^256 * q)` where `r = 2^256 mod q`. -/
noncomputable def bip143ModBiasTerm : ℝ :=
  let r : ℕ := 2 ^ 256 % PQSB.secpQ
  9 * (r : ℝ) * ((PQSB.secpQ - r : ℕ) : ℝ) / ((2 ^ 256 : ℝ) * (PQSB.secpQ : ℝ))

/-- Sampled execution transcript of an adversary against a single-disclosure `tags-80` vault,
carrying the concrete vault execution, single disclosure, leaked opening/tag bytes, and the
adversary's actual output witness and digest tables. -/
structure Tags80Transcript (q : ℕ) [Fact q.Prime] (E : Type*) [AddCommGroup E]
    [Module (ZMod q) E] where
  exec           : Tag113Execution q E
  disclosure     : Tag113Disclosure
  /-- Concrete opening bytes leaked to the adversary (matching `disclosure.G`). -/
  leakedOpenings : Finset ByteArray
  /-- Concrete tag bytes leaked to the adversary (matching `disclosure.Tg`). -/
  leakedTags     : Finset ByteArray
  /-- The adversary's output 44-item SegWit payload witness for its candidate spend. -/
  outWitness     : List ByteArray
  /-- Canonical `SIGHASH_ALL` 9-digest vector for the adversary's output spend. -/
  outDigests     : Fin 9 → ZMod q
  /-- Non-`0x01` digest tables for the adversary's output spend. -/
  outY0          : Fin 8 → Fin 256 → ZMod q
  outY1          : Fin 8 → Fin 256 → ZMod q

/-- Structural consistency of a sampled single-disclosure transcript `τ`: `CryptoSpec` soundness,
commitment/tag/opening provenance (`RealSingleDisclosureExecution`), commitment/pubkey/limit size
bounds, single-disclosure release discipline (`G.card = 8`, `Tg.card = 3`, `μ ≤ 1`, leaked bytes
matching `disclosure`), and digest-table agreement on `outDigests`, `outY0`, `outY1`. -/
structure TranscriptConsistent {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (τ : Tags80Transcript q E) : Prop where
  hspec     : CryptoSpec τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
  hreal     : RealSingleDisclosureExecution τ.exec τ.disclosure
  hcoms     : ∀ j : Fin 113, (τ.exec.coms j).size = 20
  hpub      : τ.exec.pub.size ≤ MAX_PUSH
  hlim      : ∀ i : Fin 8, τ.exec.limits i ≤ MAX_PUSH
  hG        : τ.disclosure.G.card = 8
  hTg       : τ.disclosure.Tg.card = 3
  hcap      : PQSB.tagArrangementCount 113 τ.disclosure.G τ.disclosure.Tg ≤ 1
  hleakedG  : τ.leakedOpenings = τ.disclosure.G.image τ.exec.openingBytes
  hleakedTg : τ.leakedTags = τ.disclosure.Tg.image τ.exec.tagBytes
  hz        : ∀ k : Fin 9,
    τ.exec.dig .witnessV0 (tag113CodeAfterSep τ.exec.coms τ.exec.pub τ.exec.limits k) 1 =
      τ.outDigests k
  hy1       : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
    τ.exec.dig .witnessV0 (tag113CodeAfterSep τ.exec.coms τ.exec.pub τ.exec.limits i.castSucc) v =
      τ.outY1 i v
  hy0       : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
    τ.exec.dig .witnessV0 (tag113CodeAfterSep τ.exec.coms τ.exec.pub τ.exec.limits i.succ) v =
      τ.outY0 i v

/-- **Transcript-level bad hash/opening event (Finding 3).**

Defined on the adversary's actual sampled output witness `τ.outWitness` (not existentially over
all omniscient witnesses): `τ.outWitness` extracts a certificate `c` that triggers
`BadHashOpening τ.exec τ.disclosure τ.outWitness c` (HASH160 / RIPEMD-160 collision or second
preimage, or presentation of an undisclosed opening/tag outside `τ.leakedOpenings` /
`τ.leakedTags`). -/
def TranscriptBadOpening {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (τ : Tags80Transcript q E) : Prop :=
  ∃ c : Tag113Cert,
    Tag113Extracted τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
      τ.exec.coms τ.exec.pub τ.exec.limits τ.outWitness c ∧
    BadHashOpening τ.exec τ.disclosure τ.outWitness c

/-- **Deterministic good-output bridge on a sampled transcript (Finding 3).**

Whenever a consistent single-disclosure transcript `τ` has an accepted adversary output witness
`τ.outWitness` that does not trigger `TranscriptBadOpening τ`, the output yields a bound
extracted certificate (`Tag113OpeningBound`) whose canonical `SIGHASH_ALL` digest vector
`τ.outDigests` lies in the counted `IsTagArrangement ∧ ∀ i, RelaxedAccepts` event. -/
theorem transcript_good_output_bound_and_counted
    {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    {τ : Tags80Transcript q E}
    (hcon : TranscriptConsistent τ)
    (hacc : evalSegwitV0 τ.exec.ops
      (tag113Script τ.exec.coms τ.exec.pub τ.exec.limits) τ.outWitness = true)
    (hgood : ¬ TranscriptBadOpening τ) :
    (∃ c : Tag113Cert,
      Tag113Extracted τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
        τ.exec.coms τ.exec.pub τ.exec.limits τ.outWitness c ∧
      Tag113OpeningBound τ.exec.curve τ.disclosure.G τ.disclosure.Tg
        τ.exec.sTable τ.outWitness c) ∧
    (∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113,
      PQSB.IsTagArrangement 113 τ.disclosure.G τ.disclosure.Tg f g ∧
      ∀ i, PQSB.RelaxedAccepts τ.exec.curve (τ.exec.limits i) (τ.exec.sTable (f i))
        (τ.outY0 i) (τ.outY1 i) (τ.outDigests i.succ) (τ.outDigests i.castSucc)) := by
  obtain ⟨c, he⟩ := tag113_accept_extract tag113_pick_sound
    τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt hcon.hspec
    τ.exec.coms τ.exec.pub τ.exec.limits hcon.hcoms hcon.hpub hcon.hlim
    τ.outWitness hacc
  have hbind : Tag113OpeningBound τ.exec.curve τ.disclosure.G τ.disclosure.Tg
      τ.exec.sTable τ.outWitness c := by
    rcases extracted_opening_or_bad hcon.hreal he with hb | hbad
    · exact hb
    · exact absurd ⟨c, he, hbad⟩ hgood
  have hcnt := tag113_extracted_counted τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
    τ.exec.coms τ.exec.pub τ.exec.limits τ.disclosure.G τ.disclosure.Tg hcon.hG
    τ.exec.sTable τ.outY0 τ.outY1 τ.outDigests hcon.hz hcon.hy1 hcon.hy0
    τ.outWitness c he hbind
  exact ⟨⟨c, he, hbind⟩, c.es, c.tags, hcnt⟩

/-- Public initial view handed to an adversary in the single-disclosure `tags-80` game:
the vault's commitments and ordinary pubkey, the protected funding prevout, the committed
economic intent of the honest spend, and the exact leaked openings/tags of that single release. -/
structure AdversaryPublicView where
  coms             : Fin 113 → ByteArray
  pub              : ByteArray
  protectedPrevout : ByteArray
  honestIntent     : ByteArray
  leakedOpenings   : Finset ByteArray
  leakedTags       : Finset ByteArray

/-- Candidate spend output returned by an adversary at the end of its query trace. -/
structure CandidateSpend (Label : Type*) where
  outputPrevout : ByteArray
  outputIntent  : ByteArray
  outputWitness : List ByteArray
  finalLabel    : Label

/-- Per-sample state of a `tags-80` single-disclosure experiment at production lengths
`tag113D80` and secp256k1 order `secpQ`: fixed commitments, ordinary pubkey, canonical openings,
tags, and scalars, the single released disclosure (`G.card = 8`, `Tg.card = 3`, `μ ≤ 1`) with
exact leaked byte sets, label-indexed verification contexts satisfying `CryptoSpec` and
`RealSingleDisclosureExecution`, and the classical query oracle. -/
structure VaultSample (E Query Answer Label : Type*) [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E] where
  curve          : CurveData PQSB.secpQ E
  curve_r        : curve.r.val = PQSB.secpR
  curve_c        : curve.c = PQSB.secpP - PQSB.secpQ
  coms           : Fin 113 → ByteArray
  coms_size      : ∀ j : Fin 113, (coms j).size = 20
  pub            : ByteArray
  pub_size       : pub.size ≤ MAX_PUSH
  sTable         : Fin 113 → ZMod PQSB.secpQ
  openingBytes   : Fin 113 → ByteArray
  tagBytes       : Fin 113 → ByteArray
  disclosure     : Tag113Disclosure
  disc_G_card    : disclosure.G.card = 8
  disc_Tg_card   : disclosure.Tg.card = 3
  disc_cap       : PQSB.tagArrangementCount 113 disclosure.G disclosure.Tg ≤ 1
  leakedOpenings : Finset ByteArray
  leaked_G_eq    : leakedOpenings = disclosure.G.image openingBytes
  leakedTags     : Finset ByteArray
  leaked_Tg_eq   : leakedTags = disclosure.Tg.image tagBytes
  opsForLabel    : Label → CryptoOps
  digForLabel    : Label → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ
  decForLabel    : Label → ByteArray → Option E
  specForLabel   : ∀ lbl, CryptoSpec (opsForLabel lbl) curve (digForLabel lbl) (decForLabel lbl)
  realForLabel   : ∀ lbl, RealSingleDisclosureExecution
    { ops := opsForLabel lbl, curve := curve, dig := digForLabel lbl, decodePt := decForLabel lbl,
      coms := coms, pub := pub, limits := tag113D80, sTable := sTable,
      openingBytes := openingBytes, tagBytes := tagBytes } disclosure
  oracle         : Query → Answer

/-- Construct the sampled `Tags80Transcript` induced by a `VaultSample` and the adversary's
candidate spend output `out`. -/
def VaultSample.toTranscript {E Query Answer Label : Type*} [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (vs : VaultSample E Query Answer Label) (out : CandidateSpend Label) :
    Tags80Transcript PQSB.secpQ E where
  exec :=
    { ops := vs.opsForLabel out.finalLabel
      curve := vs.curve
      dig := vs.digForLabel out.finalLabel
      decodePt := vs.decForLabel out.finalLabel
      coms := vs.coms
      pub := vs.pub
      limits := tag113D80
      sTable := vs.sTable
      openingBytes := vs.openingBytes
      tagBytes := vs.tagBytes }
  disclosure := vs.disclosure
  leakedOpenings := vs.leakedOpenings
  leakedTags := vs.leakedTags
  outWitness := out.outputWitness
  outDigests := fun k =>
    vs.digForLabel out.finalLabel .witnessV0 (tag113CodeAfterSep vs.coms vs.pub tag113D80 k) 1
  outY0 := fun i v =>
    vs.digForLabel out.finalLabel .witnessV0 (tag113CodeAfterSep vs.coms vs.pub tag113D80 i.succ) v
  outY1 := fun i v =>
    vs.digForLabel out.finalLabel .witnessV0
      (tag113CodeAfterSep vs.coms vs.pub tag113D80 i.castSucc) v

theorem VaultSample.toTranscript_consistent {E Query Answer Label : Type*} [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (vs : VaultSample E Query Answer Label) (out : CandidateSpend Label) :
    TranscriptConsistent (vs.toTranscript out) where
  hspec := vs.specForLabel out.finalLabel
  hreal := vs.realForLabel out.finalLabel
  hcoms := vs.coms_size
  hpub := vs.pub_size
  hlim := tag113D80_le_maxPush
  hG := vs.disc_G_card
  hTg := vs.disc_Tg_card
  hcap := vs.disc_cap
  hleakedG := vs.leaked_G_eq
  hleakedTg := vs.leaked_Tg_eq
  hz := fun _ => rfl
  hy1 := fun _ _ _ => rfl
  hy0 := fun _ _ _ => rfl

/-- Full sampled forgery transcript of an adversary run, recording the protected prevout, honest
committed economic intent, adversary's output prevout and intent, distinct candidate labels
touched during queries (including partial queries), final output label, and the underlying
`Tags80Transcript`. -/
structure Tags80ForgeTranscript (E Label : Type*) [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E] where
  protectedPrevout : ByteArray
  honestIntent     : ByteArray
  outputPrevout    : ByteArray
  outputIntent     : ByteArray
  touchedLabels    : Finset Label
  finalLabel       : Label
  txTrace          : Tags80Transcript PQSB.secpQ E

/-- Concrete changed-intent forgery winning event on a sampled transcript `τ`: the adversary's
output spends the protected prevout, commits to a different economic intent than the single
honest disclosure, and its 44-item payload witness is accepted by `evalSegwitV0` on
`tag113Script ... tag113D80`. -/
def WinsChangedIntent {E Label : Type*} [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (τ : Tags80ForgeTranscript E Label) : Prop :=
  τ.outputPrevout = τ.protectedPrevout ∧
  τ.outputIntent ≠ τ.honestIntent ∧
  evalSegwitV0 τ.txTrace.exec.ops
    (tag113Script τ.txTrace.exec.coms τ.txTrace.exec.pub tag113D80)
    τ.txTrace.outWitness = true

/-- Probabilistic single-disclosure `tags-80` vault experiment over a normalized finite sample
space `ProbSpace Ω`.

The sample space `Ω` draws vault secrets, the single released disclosure, and the oracle
realization according to the stated derivation/entropy and BIP143 challenge model. `labelOf`
maps every oracle query (including partial component queries) to its candidate spend label so
that every touched candidate label is charged against the query budget `Q`. -/
structure Tags80VaultExperiment (E Ω Query Answer Label : Type*)
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label] where
  prob             : ProbSpace Ω
  protectedPrevout : ByteArray
  honestIntent     : ByteArray
  labelOf          : Query → Label
  sample           : Ω → VaultSample E Query Answer Label
  epsBinding       : ℝ
  epsFreshness     : ℝ
  epsHashModel     : ℝ
  epsReduce        : ℝ

/-- Public + single-disclosure view seen by the adversary at sample point `ω`. -/
def Tags80VaultExperiment.publicView {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (exp : Tags80VaultExperiment E Ω Query Answer Label) (ω : Ω) : AdversaryPublicView where
  coms := (exp.sample ω).coms
  pub := (exp.sample ω).pub
  protectedPrevout := exp.protectedPrevout
  honestIntent := exp.honestIntent
  leakedOpenings := (exp.sample ω).leakedOpenings
  leakedTags := (exp.sample ω).leakedTags

/-- Concrete `Q`-query classical adversary against `exp`: an adaptive query tree whose distinct
touched candidate labels (including partial queries) are bounded by `Q` on every sample `ω`.
Final verification of `out.finalLabel` contributes at most one additional label (`+ 1`). -/
structure Tags80QueryAdversary {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (exp : Tags80VaultExperiment E Ω Query Answer Label) (Q : ℕ) where
  strategy    : AdversaryPublicView →
    AdaptiveAdversary Query Answer (CandidateSpend Label)
  query_bound : ∀ ω : Ω,
    ((strategy (exp.publicView ω)).touchedLabels exp.labelOf (exp.sample ω).oracle).card ≤ Q

/-- The sampled `Tags80ForgeTranscript` produced when adversary `A` interacts with `exp` at `ω`. -/
def Tags80VaultExperiment.transcript {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (exp : Tags80VaultExperiment E Ω Query Answer Label) {Q : ℕ}
    (A : Tags80QueryAdversary exp Q) (ω : Ω) : Tags80ForgeTranscript E Label :=
  let vs := exp.sample ω
  let tree := A.strategy (exp.publicView ω)
  let out := tree.run vs.oracle
  { protectedPrevout := exp.protectedPrevout
    honestIntent := exp.honestIntent
    outputPrevout := out.outputPrevout
    outputIntent := out.outputIntent
    touchedLabels := tree.touchedLabels exp.labelOf vs.oracle
    finalLabel := out.finalLabel
    txTrace := vs.toTranscript out }

/-- **Open obligation (Finding 3): bad hash-opening probability bound on sampled transcripts.**

For any `Q`-query adversary `A` against the single-disclosure experiment `exp` (under its stated
derivation and entropy model):
1. Every good winning output (`WinsChangedIntent` outside `TranscriptBadOpening`) yields a bound
   extracted witness (`Tag113OpeningBound`) whose canonical `SIGHASH_ALL` digest vector lies in
   the counted `IsTagArrangement ∧ ∀ i, RelaxedAccepts` event (discharged deterministically per
   transcript by `transcript_good_output_bound_and_counted`).
2. The probability over `exp.prob` that `A`'s sampled transcript triggers `TranscriptBadOpening`
   (HASH160 / RIPEMD-160 collision, second preimage, or presentation of an undisclosed secret
   outside `leakedOpenings` / `leakedTags`) is at most `exp.epsBinding`. -/
def BadHashOpeningProbObligation {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (Q : ℕ) (exp : Tags80VaultExperiment E Ω Query Answer Label) : Prop :=
  0 ≤ exp.epsBinding ∧
  ∀ A : Tags80QueryAdversary exp Q,
    (∀ ω : Ω,
      let τ := exp.transcript A ω
      WinsChangedIntent τ →
      ¬ TranscriptBadOpening τ.txTrace →
      (∃ c : Tag113Cert,
        Tag113Extracted τ.txTrace.exec.ops τ.txTrace.exec.curve τ.txTrace.exec.dig
          τ.txTrace.exec.decodePt τ.txTrace.exec.coms τ.txTrace.exec.pub tag113D80
          τ.txTrace.outWitness c ∧
        Tag113OpeningBound τ.txTrace.exec.curve τ.txTrace.disclosure.G τ.txTrace.disclosure.Tg
          τ.txTrace.exec.sTable τ.txTrace.outWitness c) ∧
      (∃ f : Fin 8 → Fin 113, ∃ g : Fin 3 → Fin 113,
        PQSB.IsTagArrangement 113 τ.txTrace.disclosure.G τ.txTrace.disclosure.Tg f g ∧
        ∀ i, PQSB.RelaxedAccepts τ.txTrace.exec.curve (tag113D80 i)
          (τ.txTrace.exec.sTable (f i)) (τ.txTrace.outY0 i) (τ.txTrace.outY1 i)
          (τ.txTrace.outDigests i.succ) (τ.txTrace.outDigests i.castSucc))) ∧
    exp.prob.pr (fun ω => TranscriptBadOpening (exp.transcript A ω).txTrace) ≤ exp.epsBinding

/-- **Open obligation (Finding 1): classical changed-intent forgery bound.**

Lifts the per-trial density bound `α < 2^(-79999/1000)` of `tags80_forgery_80_script` (combined
with the adaptive search union bound of `PQSB.Strategy.search_bound_output` in `PQSB/Search.lean`
once the fresh-challenge reduction premises hold) to a classical query bound over all `Q`-query
adversaries `A : Tags80QueryAdversary exp Q` (plus `+ 1` for final verification of `finalLabel`):
* `exp.prob` is a genuine normalized `ProbSpace Ω` (no zero probability function or empty space).
* `Q` bounds the distinct candidate labels touched by `A` (including partial queries) on every
  sample `ω`.
* `WinsChangedIntent` concretely requires spending `exp.protectedPrevout` with
  `outputIntent ≠ exp.honestIntent` and `evalSegwitV0` acceptance at `tag113D80`.
* `exp.epsReduce` is explicitly constrained by `bip143ModBiasTerm ≤ exp.epsReduce` and the error
  terms are non-negative.

This yields a classical query bound of order `2^80` when the error terms are negligible; it does
not claim a deterministic minimum, an 80-bit quantum query bound, or a runtime bound per trial. -/
def Tags80ClassicalForgeObligation {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (Q : ℕ) (exp : Tags80VaultExperiment E Ω Query Answer Label) : Prop :=
  0 ≤ exp.epsBinding ∧
  0 ≤ exp.epsFreshness ∧
  0 ≤ exp.epsHashModel ∧
  bip143ModBiasTerm ≤ exp.epsReduce ∧
  ∀ A : Tags80QueryAdversary exp Q,
    exp.prob.pr (fun ω => WinsChangedIntent (exp.transcript A ω)) ≤
      exp.epsBinding + exp.epsFreshness + exp.epsHashModel +
      ((Q + 1 : ℕ) : ℝ) * (Real.rpow 2 (-(79999 : ℝ) / 1000) + exp.epsReduce)

/-! ### Finding 5: Bitcoin Core v26.0 consensus refinement & secp256k1/BIP143 `CryptoSpec` -/

/-- Minimal spend context for stating Bitcoin Core v26.0 native P2WSH refinement.

In any well-formed spend context (`WellFormedSpendContext`), `bitcoinOps` is NOT chosen
arbitrarily by the caller: it is derived from an independent `BitcoinCryptoImpl` bound to
`(prevoutScript, amountSats, inputIndex, txBytes)`. -/
structure SpendContext where
  prevoutScript : ByteArray
  amountSats : ℕ
  inputIndex : ℕ
  txBytes : ByteArray
  bitcoinOps : CryptoOps

/-- Independent implementation bundle for Bitcoin's cryptographic primitives used by
`evalSegwitV0`: SHA-1, SHA-256, RIPEMD-160, BIP143 `sigHash` parameterized by spend context,
and libsecp256k1 consensus ECDSA verification. -/
structure BitcoinCryptoImpl where
  sha1       : ByteArray → ByteArray
  sha256     : ByteArray → ByteArray
  ripemd160  : ByteArray → ByteArray
  bip143Hash : SpendContext → SigVersion → ByteArray → UInt8 → ByteArray
  secpVerify : ByteArray → ByteArray → ByteArray → Bool

/-- Derive the `CryptoOps` table of a spend context `ctx` from an independent
`BitcoinCryptoImpl`. -/
def BitcoinCryptoImpl.opsFor (impl : BitcoinCryptoImpl) (ctx : SpendContext) : CryptoOps where
  sha1        := impl.sha1
  sha256      := impl.sha256
  ripemd160   := impl.ripemd160
  sigHash     := impl.bip143Hash ctx
  ecdsaVerify := impl.secpVerify

/-- A `SpendContext` is well-formed relative to an independent `BitcoinCryptoImpl` and transaction
input validity predicate `ValidSpendInput` when `ctx` parses as a valid spending input and
`ctx.bitcoinOps` is derived from `impl` (rather than caller-chosen). -/
def WellFormedSpendContext (impl : BitcoinCryptoImpl) (ValidSpendInput : SpendContext → Prop)
    (ctx : SpendContext) : Prop :=
  ValidSpendInput ctx ∧ ctx.bitcoinOps = impl.opsFor ctx

/-- Public on-chain specification of a funded `tags-80` vault lock. -/
structure FundedLock where
  coms : Fin 113 → ByteArray
  pub : ByteArray
  script : ByteArray
  prevoutScript : ByteArray

/-- Native SegWit v0 P2WSH `scriptPubKey`: `OP_0 <32-byte SHA-256(witnessScript)>`. -/
def nativeP2WSH (scriptSha256 : ByteArray) : ByteArray :=
  ByteArray.mk #[0x00, 0x20] ++ scriptSha256

/-- Outer P2WSH script-hash substitution bad event: the wire witness ends with a script `s`
distinct from `lock.script` whose SHA-256 still matches `lock.prevoutScript`. -/
def ScriptHashSubstitution (sha256 : ByteArray → ByteArray) (wire : List ByteArray)
    (lock : FundedLock) : Prop :=
  ∃ s : ByteArray,
    wire.getLast? = some s ∧
    s ≠ lock.script ∧
    lock.prevoutScript = nativeP2WSH (sha256 s)

/-- **Open obligation (Finding 5a): Core v26.0 native P2WSH consensus refinement.**

Given an independent `BitcoinCryptoImpl`, transaction validity predicate `ValidSpendInput`,
independent formalization `Core26AcceptsNativeP2WSH` of Bitcoin Core v26.0
(`src/script/interpreter.cpp`, `VerifyWitnessProgram` / `EvalScript` under consensus flags),
and a predicate `FundsTags80` asserting that `ctx` spends the output locked by `lock`, any
Core-accepted wire witness on a well-formed spend context either exhibits a P2WSH SHA-256 script
substitution or ends with `lock.script` and is accepted by
`evalSegwitV0 ctx.bitcoinOps lock.script wire.dropLast.reverse`. -/
def CoreTags80RefinesObligation
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (Core26AcceptsNativeP2WSH : SpendContext → List ByteArray → Prop)
    (FundsTags80 : SpendContext → FundedLock → Prop) : Prop :=
  ∀ (ctx : SpendContext) (wire : List ByteArray) (lock : FundedLock),
    WellFormedSpendContext impl ValidSpendInput ctx →
    Core26AcceptsNativeP2WSH ctx wire →
    FundsTags80 ctx lock →
    ScriptHashSubstitution impl.sha256 wire lock ∨
      (wire.getLast? = some lock.script ∧
        evalSegwitV0 ctx.bitcoinOps lock.script wire.dropLast.reverse = true)

/-- **Open obligation (Finding 5b): real secp256k1 / BIP143 `CryptoSpec` soundness.**

For an independent `BitcoinCryptoImpl`, the actual secp256k1 curve data `C`, BIP143 scalar digest
function `bip143Scalar`, and consensus public-key point decoder `decodeSecpPoint`:
1. `C` satisfies the exact secp256k1 numerical equalities required by `tags80_forgery_80_script`:
   `C.r.val = PQSB.secpR` and `C.c = PQSB.secpP - PQSB.secpQ`.
2. For every well-formed `SpendContext` whose `bitcoinOps` is derived from `impl` (ruling out
   arbitrary caller-chosen `CryptoOps`), `bip143Scalar ctx` equals `impl.bip143Hash ctx` reduced
   modulo `secpQ`, and `ctx.bitcoinOps` satisfies `CryptoSpec` with respect to `C`,
   `bip143Scalar ctx`, and `decodeSecpPoint`. -/
def BitcoinOpsSpecObligation
    [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (C : CurveData PQSB.secpQ E)
    (bip143Scalar : SpendContext → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodeSecpPoint : ByteArray → Option E) : Prop :=
  C.r.val = PQSB.secpR ∧
  C.c = PQSB.secpP - PQSB.secpQ ∧
  ∀ ctx : SpendContext,
    WellFormedSpendContext impl ValidSpendInput ctx →
    (∀ ver sc v,
      bip143Scalar ctx ver sc v =
        ((bigEndianNat (impl.bip143Hash ctx ver sc v.toUInt8) : ℕ) : ZMod PQSB.secpQ)) ∧
    CryptoSpec ctx.bitcoinOps C (bip143Scalar ctx) decodeSecpPoint

/-! ### Finding 7: Per-funded-script certification -/

/-- Per-instance certification predicate tying a funded vault lock's on-chain witness script
and native P2WSH `scriptPubKey` to `tag113Script l.coms l.pub tag113D80`. -/
def CertifiedTags80 (sha256 : ByteArray → ByteArray) (l : FundedLock) : Prop :=
  (∀ j : Fin 113, (l.coms j).size = 20) ∧
  l.pub.size = 33 ∧
  l.script = tag113Script l.coms l.pub tag113D80 ∧
  l.prevoutScript = nativeP2WSH (sha256 l.script)

/-- **Open obligation (Finding 7): every published production lock is certified.**

Attaches the Lean script family theorem to each actually funded production vault (either via a
universal refinement of `lygos-qsb`'s encoder or via a pre-funding certification check). -/
def FundedTags80CertifiedObligation
    (sha256 : ByteArray → ByteArray)
    (PublishedProductionLock : FundedLock → Prop) : Prop :=
  ∀ l : FundedLock, PublishedProductionLock l → CertifiedTags80 sha256 l

/-! ### Finding 8: Rust spend assembler correctness and Bitcoin Core v26.0 relay policy -/

/-- Concrete Bitcoin Core v26.0 P2WSH input witness size/count ceilings (`MAX_STANDARD_P2WSH_STACK_ITEMS = 100`,
`MAX_STANDARD_P2WSH_STACK_ITEM_SIZE = 80`, `MAX_STANDARD_P2WSH_SCRIPT_SIZE = 3600`). -/
def CoreP2WSHWitnessLimits (wire : List ByteArray) : Prop :=
  wire.dropLast.length ≤ 100 ∧
  (∀ b ∈ wire.dropLast, b.size ≤ 80) ∧
  ∃ sc : ByteArray, wire.getLast? = some sc ∧ sc.size ≤ 3600

/-- Serialized `tags-80` spend transaction together with its consensus weight, sigop cost, and
wire witness stack on the PQSB input. -/
structure SpendTx where
  rawBytes     : ByteArray
  weight       : ℕ
  sigopsCost   : ℕ
  inputWitness : List ByteArray

/-- Concrete Bitcoin Core v26.0 whole-transaction relay ceilings (`MAX_STANDARD_TX_WEIGHT = 400000`,
`MAX_STANDARD_TX_SIGOPS_COST = 16000`) plus P2WSH witness limits on the PQSB input. -/
def CoreStandardTxLimits (tx : SpendTx) : Prop :=
  tx.weight ≤ 400000 ∧
  tx.sigopsCost ≤ 16000 ∧
  CoreP2WSHWitnessLimits tx.inputWitness

/-- **Open obligation (Finding 8a): Rust `lygos-qsb` spend assembler correctness.**

Bound to an independent `BitcoinCryptoImpl`, validated funding context `FundsTags80`, valid D80
solution predicate `ValidD80Solution`, released assembler model `RustAssembleTags80`, and Core
v26.0 P2WSH input standardness `StandardP2WSHInput`:
1. **Policy non-triviality:** `StandardP2WSHInput` implies `CoreP2WSHWitnessLimits` (ruling out
   a trivially `True` policy predicate).
2. **D80 liveness / non-vacuity:** every certified lock, well-formed funding context, and valid
   D80 solution assembles to `some wire`, and at least one such certified D80 assembly exists
   (ruling out an assembler that always returns `none`).
3. **Assembly soundness:** every witness returned by `RustAssembleTags80` on a certified lock
   and well-formed funding context ends in `lock.script`, has 44 payload items `≤ 80` bytes and
   2,686-byte script, is accepted by `evalSegwitV0`, and satisfies `StandardP2WSHInput`. -/
def AssembleTags80CorrectObligation
    {Sol : Type*}
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (FundsTags80 : SpendContext → FundedLock → Prop)
    (ValidD80Solution : FundedLock → SpendContext → Sol → Prop)
    (RustAssembleTags80 : FundedLock → SpendContext → Sol → Option (List ByteArray))
    (StandardP2WSHInput : SpendContext → List ByteArray → Prop) : Prop :=
  (∀ ctx wire, StandardP2WSHInput ctx wire → CoreP2WSHWitnessLimits wire) ∧
  (∃ lock ctx sol wire,
    CertifiedTags80 impl.sha256 lock ∧
    WellFormedSpendContext impl ValidSpendInput ctx ∧
    FundsTags80 ctx lock ∧
    ValidD80Solution lock ctx sol ∧
    RustAssembleTags80 lock ctx sol = some wire) ∧
  (∀ lock ctx sol,
    CertifiedTags80 impl.sha256 lock →
    WellFormedSpendContext impl ValidSpendInput ctx →
    FundsTags80 ctx lock →
    ValidD80Solution lock ctx sol →
    ∃ wire, RustAssembleTags80 lock ctx sol = some wire) ∧
  (∀ (lock : FundedLock) (ctx : SpendContext) (sol : Sol) (wire : List ByteArray),
    CertifiedTags80 impl.sha256 lock →
    WellFormedSpendContext impl ValidSpendInput ctx →
    FundsTags80 ctx lock →
    RustAssembleTags80 lock ctx sol = some wire →
    wire.getLast? = some lock.script ∧
    wire.dropLast.reverse.length = 44 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧
    lock.script.size = 2686 ∧
    evalSegwitV0 ctx.bitcoinOps lock.script wire.dropLast.reverse = true ∧
    StandardP2WSHInput ctx wire)

/-- **Open obligation (Finding 8b): whole-transaction Bitcoin Core v26.0 relay standardness.**

Scoped to validated funding contexts and explicit non-PQSB input/output, weight, sigops, and fee
conditions (`OtherStandardTxAndInputConditions`):
1. **Policy non-triviality:** `StandardTxWithInputs` implies `CoreStandardTxLimits` (weight
   `≤ 400000`, sigops cost `≤ 16000`, and P2WSH witness limits), ruling out trivially `True`
   policy predicates.
2. **Non-emptiness:** at least one certified, funded, assembled D80 spend transaction satisfies
   `AssembledSpend` and `OtherStandardTxAndInputConditions` (ruling out an empty relation).
3. **Whole-transaction standardness:** every certified, funded, assembled spend satisfying
   `OtherStandardTxAndInputConditions` satisfies `StandardTxWithInputs`, ends in `lock.script`,
   and is accepted by `evalSegwitV0`.

Static standardness does not by itself guarantee mempool admission (which also depends on fee
rate, ancestor/descendant limits, and node-local mempool policy). -/
def Tags80StandardTxObligation
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (FundsTags80 : SpendContext → FundedLock → Prop)
    (AssembledSpend : FundedLock → SpendContext → SpendTx → Prop)
    (OtherStandardTxAndInputConditions : SpendContext → SpendTx → Prop)
    (StandardTxWithInputs : SpendContext → SpendTx → Prop) : Prop :=
  (∀ ctx tx, StandardTxWithInputs ctx tx → CoreStandardTxLimits tx) ∧
  (∃ lock ctx tx,
    CertifiedTags80 impl.sha256 lock ∧
    WellFormedSpendContext impl ValidSpendInput ctx ∧
    FundsTags80 ctx lock ∧
    AssembledSpend lock ctx tx ∧
    OtherStandardTxAndInputConditions ctx tx) ∧
  (∀ (lock : FundedLock) (ctx : SpendContext) (tx : SpendTx),
    CertifiedTags80 impl.sha256 lock →
    WellFormedSpendContext impl ValidSpendInput ctx →
    FundsTags80 ctx lock →
    AssembledSpend lock ctx tx →
    OtherStandardTxAndInputConditions ctx tx →
    StandardTxWithInputs ctx tx ∧
    tx.inputWitness.getLast? = some lock.script ∧
    evalSegwitV0 ctx.bitcoinOps lock.script tx.inputWitness.dropLast.reverse = true)

end PQSB.Script
