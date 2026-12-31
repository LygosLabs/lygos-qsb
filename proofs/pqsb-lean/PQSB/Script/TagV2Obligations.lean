/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Explicit, checkable open proof obligations forming the remaining trust boundary for Lygos's
Standard Lock v2 (`tags-80-v2`, `opt-v2-57-58-d5d6`, `PQSB.Script.tagV2Script`) beyond the
script-level soundness, dual-bank non-replay, star/all-16-key counting bridge, and dual-branch
assembly completeness proved in `PQSB.Script.TagV2Soundness` and `PQSB.Script.TagV2Pick`.

Every declaration in this file is a `structure`, `def`, or helper `theorem` proved from
`TagV2Soundness`, `TagV2Pick`, and `Tag113Obligations` (zero `axiom`s, zero `sorry`s), mirroring
`PQSB.Script.Tag113Obligations`:

1. **`Tags80V2ClassicalForgeObligation`**: classical `Q`-query changed-intent forgery bound over
   a normalized finite `ProbSpace Ω` and concrete `AdaptiveAdversary` query trees (`Q` distinct
   touched candidate labels including partial queries, plus `+ 1` for final verification of
   `finalLabel`), concrete `WinsChangedIntentV2` (protected prevout, changed committed economic
   intent, and `evalSegwitV0` acceptance at `tagV2D80`), single-disclosure discipline
   (`hasPrivate 73`, `branchIsCanonical 73`, `μ ≤ 1`), and `bip143ModBiasTerm ≤ exp.epsReduce`.
   Uses the unconditional all-16-key density bound `2^(-79725/1000)` proved by
   `tags80v2_forgery_80_script`. No quantum query bound follows.
2. **`TranscriptV2BadOpening`, `transcriptV2_good_output_bound_and_counted`,
   `BadHashOpeningV2ProbObligation`**: defines the bad hash/opening event directly on the
   adversary's sampled transcript (including leaked openings/tags and `outWitness`), proves
   deterministically that every good accepted output yields a bound witness (`TagV2OpeningBound`,
   forced onto the honest bank by `tagV2_branch_eq_honest`) landing in `StarAllKeysEvent`, and
   bounds the complementary bad transcript probability over `ProbSpace Ω` by `exp.epsBinding`.
3. **`CoreTags80V2RefinesObligation`, `BitcoinOpsSpecV2Obligation`**: consensus refinement from
   an independent Bitcoin Core v26.0 native P2WSH verifier to `evalSegwitV0` modulo
   `ScriptHashSubstitutionV2` under `impl.sha256`, plus secp256k1/BIP143 `CryptoSpec` soundness
   on `WellFormedSpendContext`.
4. **`CertifiedTags80V2`, `FundedTags80V2CertifiedObligation`**: per-funded-script certification
   tying each published production dual-bank vault lock (`73` shared + `41` bank 0 + `41` bank 1,
   33-byte pubkey, 16-byte truthy pad) and native P2WSH `scriptPubKey` to
   `tagV2Script l.shared l.bank0 l.bank1 l.pub l.pad tagV2D80`.
5. **`AssembleTags80V2CorrectObligation`, `Tags80V2StandardTxObligation`**: non-vacuous
   end-to-end correctness, D80 liveness on valid dual-bank solutions, `MINIMALIF` on both
   branches, concrete P2WSH witness limits (`48 ≤ 100` payload items `≤ 80` B, `3,592 ≤ 3,600` B
   script), and whole-transaction Bitcoin Core v26.0 relay standardness (`CoreStandardTxLimits`).
-/
module

public import PQSB.Script.Tag113Obligations
public import PQSB.Script.TagV2Pick
public import PQSB.Script.TagV2Soundness

@[expose] public section

set_option linter.concreteInstances false

namespace PQSB.Script

/-! ### Sampled transcripts, bad hash-opening bound, and classical challenge game -/

/-- Sampled execution transcript of an adversary against a single-disclosure `tags-80-v2` vault. -/
structure Tags80V2Transcript (q : ℕ) [Fact q.Prime] (E : Type*) [AddCommGroup E]
    [Module (ZMod q) E] where
  exec           : TagV2Execution q E
  honestEs       : Fin 8 → Fin 114
  honestTs       : Fin 4 → Fin 114
  disclosure     : TagV2Disclosure
  leakedOpenings : Finset ByteArray
  leakedTags     : Finset ByteArray
  outWitness     : List ByteArray
  outDigests     : Fin 9 → ZMod q
  outYHub        : Fin 256 → ZMod q
  outYGate       : Fin 8 → Fin 256 → ZMod q

/-- Structural consistency of a sampled single-disclosure `tags-80-v2` transcript `τ`. -/
structure TranscriptV2Consistent {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (τ : Tags80V2Transcript q E) : Prop where
  hspec     : CryptoSpec τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
  hreal     : RealSingleDisclosureV2Execution τ.exec τ.disclosure
  hs        : ∀ j : Fin 73, (τ.exec.shared j).size = 20
  hb0       : ∀ j : Fin 41, (τ.exec.bank0 j).size = 20
  hb1       : ∀ j : Fin 41, (τ.exec.bank1 j).size = 20
  hpub      : τ.exec.pub.size ≤ MAX_PUSH
  hpad      : τ.exec.pad.size ≤ MAX_PUSH
  hlim      : TagV2LimitsValid τ.exec.limits
  hdz       : ∀ (b : Bool) (i : Fin 8), tagV2GateDeadZoneHits τ.exec.limits b i = 0
  hrel      : Tags80V2SignerReleased τ.honestEs τ.honestTs τ.disclosure
  hleakedG  : τ.leakedOpenings =
    (τ.disclosure.G.image (PQSB.bankEmbed (nShared := 73) (kPriv := 41) τ.disclosure.branchIf)).image
      τ.exec.openingBytes
  hleakedTg : τ.leakedTags =
    (τ.disclosure.Tg.image (PQSB.bankEmbed (nShared := 73) (kPriv := 41) τ.disclosure.branchIf)).image
      τ.exec.tagBytes
  hz        : ∀ k : Fin 9,
    τ.exec.dig .witnessV0
      (tagV2CodeAfterSep τ.exec.shared τ.exec.bank0 τ.exec.bank1 τ.exec.pub τ.exec.pad
        τ.exec.limits k) 1 = τ.outDigests k
  hyHub     : ∀ v : Fin 256, v ≠ 1 →
    τ.exec.dig .witnessV0
      (tagV2CodeAfterSep τ.exec.shared τ.exec.bank0 τ.exec.bank1 τ.exec.pub τ.exec.pad
        τ.exec.limits (Fin.last 8)) v = τ.outYHub v
  hyGate    : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
    τ.exec.dig .witnessV0
      (tagV2CodeAfterSep τ.exec.shared τ.exec.bank0 τ.exec.bank1 τ.exec.pub τ.exec.pad
        τ.exec.limits i.castSucc) v = τ.outYGate i v

/-- **Transcript-level bad hash/opening event for `tags-80-v2`** (covers HASH160 / RIPEMD-160
collisions, undisclosed openings/tags, and any cross-bank replay attempt on Bank `!branchIf`). -/
def TranscriptV2BadOpening {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (τ : Tags80V2Transcript q E) : Prop :=
  ∃ c : TagV2Cert,
    TagV2Extracted τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
      τ.exec.shared τ.exec.bank0 τ.exec.bank1 τ.exec.pub τ.exec.pad τ.exec.limits
      τ.outWitness c ∧
    BadHashOpeningV2 τ.exec τ.disclosure τ.outWitness c

/-- **Deterministic good-output bridge on a sampled `tags-80-v2` transcript:**
whenever a consistent single-disclosure transcript `τ` has an accepted adversary output witness
`τ.outWitness` outside `TranscriptV2BadOpening τ`, the output yields a bound extracted
certificate (`TagV2OpeningBound`, forced onto `τ.disclosure.branchIf`) whose canonical
`SIGHASH_ALL` digest vector `τ.outDigests` lies in `StarAllKeysEvent`. -/
theorem transcriptV2_good_output_bound_and_counted
    {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    {τ : Tags80V2Transcript q E}
    (hcon : TranscriptV2Consistent τ)
    (hacc : evalSegwitV0 τ.exec.ops
      (tagV2Script τ.exec.shared τ.exec.bank0 τ.exec.bank1 τ.exec.pub τ.exec.pad τ.exec.limits)
      τ.outWitness = true)
    (hgood : ¬ TranscriptV2BadOpening τ) :
    (∃ c : TagV2Cert,
      TagV2Extracted τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
        τ.exec.shared τ.exec.bank0 τ.exec.bank1 τ.exec.pub τ.exec.pad τ.exec.limits
        τ.outWitness c ∧
      TagV2OpeningBound τ.exec.curve τ.disclosure.branchIf τ.disclosure.G τ.disclosure.Tg
        τ.exec.sGlobal τ.outWitness c) ∧
    StarAllKeysEvent τ.exec.curve τ.exec.limits
      (fun j => τ.exec.sGlobal (PQSB.bankEmbed (nShared := 73) (kPriv := 41) τ.disclosure.branchIf j))
      τ.outYHub τ.outYGate τ.disclosure.G τ.disclosure.Tg τ.outDigests := by
  obtain ⟨c, he⟩ := tagV2_accept_extract tagV2_pick_sound
    τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt hcon.hspec
    τ.exec.shared τ.exec.bank0 τ.exec.bank1 τ.exec.pub τ.exec.pad τ.exec.limits
    hcon.hs hcon.hb0 hcon.hb1 hcon.hpub hcon.hpad hcon.hlim hcon.hdz τ.outWitness hacc
  have hbind : TagV2OpeningBound τ.exec.curve τ.disclosure.branchIf τ.disclosure.G τ.disclosure.Tg
      τ.exec.sGlobal τ.outWitness c := by
    rcases extractedV2_opening_or_bad hcon.hreal he with hb | hbad
    · exact hb
    · exact absurd ⟨c, he, hbad⟩ hgood
  have hGeq := hcon.hrel.G_eq
  have hTgeq := hcon.hrel.Tg_eq
  have hpriv := hcon.hrel.priv_check
  rw [hGeq, hTgeq] at hbind hpriv
  have hcnt := tagV2_extracted_counted_allkeys τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
    τ.exec.shared τ.exec.bank0 τ.exec.bank1 τ.exec.pub τ.exec.pad τ.exec.limits
    τ.disclosure.branchIf τ.honestEs τ.honestTs hcon.hrel.pool_accepts hpriv
    τ.exec.sGlobal τ.outYHub τ.outYGate τ.outDigests hcon.hz hcon.hyHub hcon.hyGate
    τ.outWitness c he hbind
  rw [← hGeq, ← hTgeq] at hbind hcnt
  exact ⟨⟨c, he, hbind⟩, hcnt⟩

/-- Public initial view handed to an adversary in the single-disclosure `tags-80-v2` game. -/
structure AdversaryPublicViewV2 where
  shared           : Fin 73 → ByteArray
  bank0            : Fin 41 → ByteArray
  bank1            : Fin 41 → ByteArray
  pub              : ByteArray
  pad              : ByteArray
  protectedPrevout : ByteArray
  honestIntent     : ByteArray
  honestBranchIf   : Bool
  leakedOpenings   : Finset ByteArray
  leakedTags       : Finset ByteArray

/-- Per-sample state of a `tags-80-v2` single-disclosure experiment at production lengths
`tagV2D80` and secp256k1 order `secpQ`. -/
structure VaultSampleV2 (E Query Answer Label : Type*) [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E] where
  curve          : CurveData PQSB.secpQ E
  curve_r        : curve.r.val = PQSB.secpR
  curve_c        : curve.c = PQSB.secpP - PQSB.secpQ
  shared         : Fin 73 → ByteArray
  shared_size    : ∀ j : Fin 73, (shared j).size = 20
  bank0          : Fin 41 → ByteArray
  bank0_size     : ∀ j : Fin 41, (bank0 j).size = 20
  bank1          : Fin 41 → ByteArray
  bank1_size     : ∀ j : Fin 41, (bank1 j).size = 20
  pub            : ByteArray
  pub_size       : pub.size ≤ MAX_PUSH
  pad            : ByteArray
  pad_size       : pad.size ≤ MAX_PUSH
  sGlobal        : PQSB.BankEntry 73 41 → ZMod PQSB.secpQ
  sGlobal_dist   : ∀ a b : PQSB.BankEntry 73 41, a ≠ b →
    sGlobal a ≠ sGlobal b ∧ sGlobal a ≠ -sGlobal b
  openingBytes   : PQSB.BankEntry 73 41 → ByteArray
  tagBytes       : PQSB.BankEntry 73 41 → ByteArray
  honestEs       : Fin 8 → Fin 114
  honestTs       : Fin 4 → Fin 114
  disclosure     : TagV2Disclosure
  disc_released  : Tags80V2SignerReleased honestEs honestTs disclosure
  leakedOpenings : Finset ByteArray
  leaked_G_eq    : leakedOpenings =
    (disclosure.G.image (PQSB.bankEmbed (nShared := 73) (kPriv := 41) disclosure.branchIf)).image
      openingBytes
  leakedTags     : Finset ByteArray
  leaked_Tg_eq   : leakedTags =
    (disclosure.Tg.image (PQSB.bankEmbed (nShared := 73) (kPriv := 41) disclosure.branchIf)).image
      tagBytes
  opsForLabel    : Label → CryptoOps
  digForLabel    : Label → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ
  decForLabel    : Label → ByteArray → Option E
  specForLabel   : ∀ lbl, CryptoSpec (opsForLabel lbl) curve (digForLabel lbl) (decForLabel lbl)
  realForLabel   : ∀ lbl, RealSingleDisclosureV2Execution
    { ops := opsForLabel lbl, curve := curve, dig := digForLabel lbl, decodePt := decForLabel lbl,
      shared := shared, bank0 := bank0, bank1 := bank1, pub := pub, pad := pad,
      limits := tagV2D80, sGlobal := sGlobal, openingBytes := openingBytes, tagBytes := tagBytes }
    disclosure
  oracle         : Query → Answer

/-- Construct the sampled `Tags80V2Transcript` induced by a `VaultSampleV2` and `out`. -/
def VaultSampleV2.toTranscript {E Query Answer Label : Type*} [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (vs : VaultSampleV2 E Query Answer Label) (out : CandidateSpend Label) :
    Tags80V2Transcript PQSB.secpQ E where
  exec :=
    { ops := vs.opsForLabel out.finalLabel
      curve := vs.curve
      dig := vs.digForLabel out.finalLabel
      decodePt := vs.decForLabel out.finalLabel
      shared := vs.shared
      bank0 := vs.bank0
      bank1 := vs.bank1
      pub := vs.pub
      pad := vs.pad
      limits := tagV2D80
      sGlobal := vs.sGlobal
      openingBytes := vs.openingBytes
      tagBytes := vs.tagBytes }
  honestEs := vs.honestEs
  honestTs := vs.honestTs
  disclosure := vs.disclosure
  leakedOpenings := vs.leakedOpenings
  leakedTags := vs.leakedTags
  outWitness := out.outputWitness
  outDigests := fun k =>
    vs.digForLabel out.finalLabel .witnessV0
      (tagV2CodeAfterSep vs.shared vs.bank0 vs.bank1 vs.pub vs.pad tagV2D80 k) 1
  outYHub := fun v =>
    vs.digForLabel out.finalLabel .witnessV0
      (tagV2CodeAfterSep vs.shared vs.bank0 vs.bank1 vs.pub vs.pad tagV2D80 (Fin.last 8)) v
  outYGate := fun i v =>
    vs.digForLabel out.finalLabel .witnessV0
      (tagV2CodeAfterSep vs.shared vs.bank0 vs.bank1 vs.pub vs.pad tagV2D80 i.castSucc) v

theorem VaultSampleV2.toTranscript_consistent {E Query Answer Label : Type*} [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (vs : VaultSampleV2 E Query Answer Label) (out : CandidateSpend Label) :
    TranscriptV2Consistent (vs.toTranscript out) where
  hspec := vs.specForLabel out.finalLabel
  hreal := vs.realForLabel out.finalLabel
  hs := vs.shared_size
  hb0 := vs.bank0_size
  hb1 := vs.bank1_size
  hpub := vs.pub_size
  hpad := vs.pad_size
  hlim := tagV2D80_limitsValid
  hdz := TagV2Certificates.tagV2D80_deadZone_zero_hits
  hrel := vs.disc_released
  hleakedG := vs.leaked_G_eq
  hleakedTg := vs.leaked_Tg_eq
  hz := fun _ => rfl
  hyHub := fun _ _ => rfl
  hyGate := fun _ _ _ => rfl

/-- Full sampled forgery transcript of an adversary run against `tags-80-v2`. -/
structure Tags80V2ForgeTranscript (E Label : Type*) [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E] where
  protectedPrevout : ByteArray
  honestIntent     : ByteArray
  outputPrevout    : ByteArray
  outputIntent     : ByteArray
  touchedLabels    : Finset Label
  finalLabel       : Label
  txTrace          : Tags80V2Transcript PQSB.secpQ E

/-- Concrete changed-intent forgery winning event on a sampled `tags-80-v2` transcript `τ`. -/
def WinsChangedIntentV2 {E Label : Type*} [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (τ : Tags80V2ForgeTranscript E Label) : Prop :=
  τ.outputPrevout = τ.protectedPrevout ∧
  τ.outputIntent ≠ τ.honestIntent ∧
  evalSegwitV0 τ.txTrace.exec.ops
    (tagV2Script τ.txTrace.exec.shared τ.txTrace.exec.bank0 τ.txTrace.exec.bank1
      τ.txTrace.exec.pub τ.txTrace.exec.pad tagV2D80)
    τ.txTrace.outWitness = true

/-- Probabilistic single-disclosure `tags-80-v2` vault experiment over a normalized `ProbSpace Ω`. -/
structure Tags80V2VaultExperiment (E Ω Query Answer Label : Type*)
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label] where
  prob             : ProbSpace Ω
  protectedPrevout : ByteArray
  honestIntent     : ByteArray
  labelOf          : Query → Label
  sample           : Ω → VaultSampleV2 E Query Answer Label
  epsBinding       : ℝ
  epsFreshness     : ℝ
  epsHashModel     : ℝ
  epsReduce        : ℝ

def Tags80V2VaultExperiment.publicView {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (exp : Tags80V2VaultExperiment E Ω Query Answer Label) (ω : Ω) : AdversaryPublicViewV2 where
  shared := (exp.sample ω).shared
  bank0 := (exp.sample ω).bank0
  bank1 := (exp.sample ω).bank1
  pub := (exp.sample ω).pub
  pad := (exp.sample ω).pad
  protectedPrevout := exp.protectedPrevout
  honestIntent := exp.honestIntent
  honestBranchIf := (exp.sample ω).disclosure.branchIf
  leakedOpenings := (exp.sample ω).leakedOpenings
  leakedTags := (exp.sample ω).leakedTags

structure Tags80V2QueryAdversary {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (exp : Tags80V2VaultExperiment E Ω Query Answer Label) (Q : ℕ) where
  strategy    : AdversaryPublicViewV2 →
    AdaptiveAdversary Query Answer (CandidateSpend Label)
  query_bound : ∀ ω : Ω,
    ((strategy (exp.publicView ω)).touchedLabels exp.labelOf (exp.sample ω).oracle).card ≤ Q

def Tags80V2VaultExperiment.transcript {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (exp : Tags80V2VaultExperiment E Ω Query Answer Label) {Q : ℕ}
    (A : Tags80V2QueryAdversary exp Q) (ω : Ω) : Tags80V2ForgeTranscript E Label :=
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

/-- **Open obligation: bad hash-opening probability bound on sampled `tags-80-v2` transcripts.** -/
def BadHashOpeningV2ProbObligation {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (Q : ℕ) (exp : Tags80V2VaultExperiment E Ω Query Answer Label) : Prop :=
  0 ≤ exp.epsBinding ∧
  ∀ A : Tags80V2QueryAdversary exp Q,
    (∀ ω : Ω,
      let τ := exp.transcript A ω
      WinsChangedIntentV2 τ →
      ¬ TranscriptV2BadOpening τ.txTrace →
      (∃ c : TagV2Cert,
        TagV2Extracted τ.txTrace.exec.ops τ.txTrace.exec.curve τ.txTrace.exec.dig
          τ.txTrace.exec.decodePt τ.txTrace.exec.shared τ.txTrace.exec.bank0
          τ.txTrace.exec.bank1 τ.txTrace.exec.pub τ.txTrace.exec.pad tagV2D80
          τ.txTrace.outWitness c ∧
        TagV2OpeningBound τ.txTrace.exec.curve τ.txTrace.disclosure.branchIf
          τ.txTrace.disclosure.G τ.txTrace.disclosure.Tg
          τ.txTrace.exec.sGlobal τ.txTrace.outWitness c) ∧
      StarAllKeysEvent τ.txTrace.exec.curve tagV2D80
        (fun j => τ.txTrace.exec.sGlobal
          (PQSB.bankEmbed (nShared := 73) (kPriv := 41) τ.txTrace.disclosure.branchIf j))
        τ.txTrace.outYHub τ.txTrace.outYGate τ.txTrace.disclosure.G τ.txTrace.disclosure.Tg
        τ.txTrace.outDigests) ∧
    exp.prob.pr (fun ω => TranscriptV2BadOpening (exp.transcript A ω).txTrace) ≤ exp.epsBinding

/-- **Open obligation: classical changed-intent forgery bound for `tags-80-v2`.**
Lifts the unconditional all-16-key per-trial density bound `α < 2^(-79725/1000)` of
`tags80v2_forgery_80_script` over all `Q`-query classical adversaries (plus `+ 1` for final
verification of `finalLabel`). -/
def Tags80V2ClassicalForgeObligation {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (Q : ℕ) (exp : Tags80V2VaultExperiment E Ω Query Answer Label) : Prop :=
  0 ≤ exp.epsBinding ∧
  0 ≤ exp.epsFreshness ∧
  0 ≤ exp.epsHashModel ∧
  bip143ModBiasTerm ≤ exp.epsReduce ∧
  ∀ A : Tags80V2QueryAdversary exp Q,
    exp.prob.pr (fun ω => WinsChangedIntentV2 (exp.transcript A ω)) ≤
      exp.epsBinding + exp.epsFreshness + exp.epsHashModel +
      ((Q + 1 : ℕ) : ℝ) * (Real.rpow 2 (-(79725 : ℝ) / 1000) + exp.epsReduce)

/-! ### Bitcoin Core v26.0 consensus refinement, certification, and relay standardness -/

/-- Public on-chain specification of a funded dual-bank `tags-80-v2` vault lock. -/
structure FundedLockV2 where
  shared        : Fin 73 → ByteArray
  bank0         : Fin 41 → ByteArray
  bank1         : Fin 41 → ByteArray
  pub           : ByteArray
  pad           : ByteArray
  script        : ByteArray
  prevoutScript : ByteArray

/-- Outer P2WSH script-hash substitution bad event for `FundedLockV2`. -/
def ScriptHashSubstitutionV2 (sha256 : ByteArray → ByteArray) (wire : List ByteArray)
    (lock : FundedLockV2) : Prop :=
  ∃ s : ByteArray,
    wire.getLast? = some s ∧
    s ≠ lock.script ∧
    lock.prevoutScript = nativeP2WSH (sha256 s)

/-- **Open obligation: Core v26.0 native P2WSH consensus refinement for `tags-80-v2`.** -/
def CoreTags80V2RefinesObligation
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (Core26AcceptsNativeP2WSH : SpendContext → List ByteArray → Prop)
    (FundsTags80V2 : SpendContext → FundedLockV2 → Prop) : Prop :=
  ∀ (ctx : SpendContext) (wire : List ByteArray) (lock : FundedLockV2),
    WellFormedSpendContext impl ValidSpendInput ctx →
    Core26AcceptsNativeP2WSH ctx wire →
    FundsTags80V2 ctx lock →
    ScriptHashSubstitutionV2 impl.sha256 wire lock ∨
      (wire.getLast? = some lock.script ∧
        evalSegwitV0 ctx.bitcoinOps lock.script wire.dropLast.reverse = true)

/-- **Open obligation: real secp256k1 / BIP143 `CryptoSpec` soundness for `tags-80-v2`.** -/
def BitcoinOpsSpecV2Obligation
    [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (C : CurveData PQSB.secpQ E)
    (bip143Scalar : SpendContext → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodeSecpPoint : ByteArray → Option E) : Prop :=
  BitcoinOpsSpecObligation impl ValidSpendInput C bip143Scalar decodeSecpPoint

/-- Per-instance certification predicate tying a funded `tags-80-v2` vault lock's witness script
and native P2WSH `scriptPubKey` to `tagV2Script l.shared l.bank0 l.bank1 l.pub l.pad tagV2D80`. -/
def CertifiedTags80V2 (sha256 : ByteArray → ByteArray) (l : FundedLockV2) : Prop :=
  (∀ j : Fin 73, (l.shared j).size = 20) ∧
  (∀ j : Fin 41, (l.bank0 j).size = 20) ∧
  (∀ j : Fin 41, (l.bank1 j).size = 20) ∧
  l.pub.size = 33 ∧
  l.pad.size = 16 ∧
  castToBool l.pad = true ∧
  l.script = tagV2Script l.shared l.bank0 l.bank1 l.pub l.pad tagV2D80 ∧
  l.prevoutScript = nativeP2WSH (sha256 l.script)

/-- **Open obligation: every published production `tags-80-v2` lock is certified.** -/
def FundedTags80V2CertifiedObligation
    (sha256 : ByteArray → ByteArray)
    (PublishedProductionLockV2 : FundedLockV2 → Prop) : Prop :=
  ∀ l : FundedLockV2, PublishedProductionLockV2 l → CertifiedTags80V2 sha256 l

/-- **Open obligation: Rust `lygos-qsb` `tags-80-v2` spend assembler correctness** (48 payload
items `≤ 80` B, 3,592-byte script, `MINIMALIF` on both branches, `evalSegwitV0` acceptance). -/
def AssembleTags80V2CorrectObligation
    {Sol : Type*}
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (FundsTags80V2 : SpendContext → FundedLockV2 → Prop)
    (ValidD80V2Solution : FundedLockV2 → SpendContext → Sol → Prop)
    (RustAssembleTags80V2 : FundedLockV2 → SpendContext → Sol → Option (List ByteArray))
    (StandardP2WSHInput : SpendContext → List ByteArray → Prop) : Prop :=
  (∀ ctx wire, StandardP2WSHInput ctx wire → CoreP2WSHWitnessLimits wire) ∧
  (∃ lock ctx sol wire,
    CertifiedTags80V2 impl.sha256 lock ∧
    WellFormedSpendContext impl ValidSpendInput ctx ∧
    FundsTags80V2 ctx lock ∧
    ValidD80V2Solution lock ctx sol ∧
    RustAssembleTags80V2 lock ctx sol = some wire) ∧
  (∀ lock ctx sol,
    CertifiedTags80V2 impl.sha256 lock →
    WellFormedSpendContext impl ValidSpendInput ctx →
    FundsTags80V2 ctx lock →
    ValidD80V2Solution lock ctx sol →
    ∃ wire, RustAssembleTags80V2 lock ctx sol = some wire) ∧
  (∀ (lock : FundedLockV2) (ctx : SpendContext) (sol : Sol) (wire : List ByteArray),
    CertifiedTags80V2 impl.sha256 lock →
    WellFormedSpendContext impl ValidSpendInput ctx →
    FundsTags80V2 ctx lock →
    RustAssembleTags80V2 lock ctx sol = some wire →
    wire.getLast? = some lock.script ∧
    wire.dropLast.reverse.length = 48 ∧
    isMinimalIf (tagV2WitBranch wire.dropLast.reverse) = true ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧
    lock.script.size = 3592 ∧
    evalSegwitV0 ctx.bitcoinOps lock.script wire.dropLast.reverse = true ∧
    StandardP2WSHInput ctx wire)

/-- **Open obligation: whole-transaction Bitcoin Core v26.0 relay standardness for `tags-80-v2`.** -/
def Tags80V2StandardTxObligation
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (FundsTags80V2 : SpendContext → FundedLockV2 → Prop)
    (AssembledSpendV2 : FundedLockV2 → SpendContext → SpendTx → Prop)
    (OtherStandardTxAndInputConditions : SpendContext → SpendTx → Prop)
    (StandardTxWithInputs : SpendContext → SpendTx → Prop) : Prop :=
  (∀ ctx tx, StandardTxWithInputs ctx tx → CoreStandardTxLimits tx) ∧
  (∃ lock ctx tx,
    CertifiedTags80V2 impl.sha256 lock ∧
    WellFormedSpendContext impl ValidSpendInput ctx ∧
    FundsTags80V2 ctx lock ∧
    AssembledSpendV2 lock ctx tx ∧
    OtherStandardTxAndInputConditions ctx tx) ∧
  (∀ (lock : FundedLockV2) (ctx : SpendContext) (tx : SpendTx),
    CertifiedTags80V2 impl.sha256 lock →
    WellFormedSpendContext impl ValidSpendInput ctx →
    FundsTags80V2 ctx lock →
    AssembledSpendV2 lock ctx tx →
    OtherStandardTxAndInputConditions ctx tx →
    StandardTxWithInputs ctx tx ∧
    tx.inputWitness.getLast? = some lock.script ∧
    evalSegwitV0 ctx.bitcoinOps lock.script tx.inputWitness.dropLast.reverse = true)

end PQSB.Script
