/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Explicit, checkable open proof obligations forming the remaining trust boundary for Lygos's
`v0.5.0` pure-SHA-256 single-bank 9-gate locks (**`tags-79-h256-turbo`**, **`tags-85-h256`**,
and **`tags-87-h256`**, `PQSB.Script.tagH256Script`, `N = 91, g = 4, H = 9, m = 5`, zero
`OP_SHA1`, zero `OP_RIPEMD160`, zero `OP_HASH160`) beyond the script-level soundness,
star/all-18-key counting bridge, and wire-witness completeness proved in
`PQSB.Script.TagH256Soundness` and `PQSB.Script.TagH256Pick`.

Every declaration in this file is a `structure`, `def`, or helper `theorem` proved from
`TagH256Soundness`, `TagH256Pick`, and `Tag113Obligations` (zero `axiom`s, zero `sorry`s):

1. **`Tags79H256TurboClassicalForgeObligation`, `Tags85H256ClassicalForgeObligation`, &
   `Tags87H256ClassicalForgeObligation`**: classical `Q`-query changed-intent forgery bounds over
   a normalized finite `ProbSpace Ω` and concrete `AdaptiveAdversary` query trees (`Q` distinct
   touched candidate labels including partial queries, plus `+ 1` for final verification of
   `finalLabel`), single-disclosure discipline (`μ ≤ 1` for `W1a`, `μ ≤ 4` for `W2-Opt9`), and
   `bip143ModBiasTerm ≤ exp.epsReduce`. Uses the unconditional all-18-key density bounds
   `2^(-78854/1000)` (`tags-79-h256-turbo`), `2^(-84843/1000)` (`tags-85-h256`), and
   `2^(-86843/1000)` (`tags-87-h256`).
2. **`TranscriptH256BadOpening`, `transcriptH256_good_output_bound_and_counted`,
   `BadHashOpeningH256ProbObligation`**: defines the bad `OP_HASH256`/`OP_SHA256` opening event
   directly on the adversary's sampled transcript, proves deterministically that every good
   accepted output yields a bound witness (`TagH256OpeningBound`) landing in
   `StarH256AllKeysEvent`, and bounds the complementary bad transcript probability over
   `ProbSpace Ω` by `exp.epsBinding`.
3. **`CoreTagH256RefinesObligation`, `BitcoinOpsSpecH256Obligation`**: consensus refinement
   from an independent Bitcoin Core v26.0 native P2WSH verifier to `evalSegwitV0` modulo
   `ScriptHashSubstitutionH256` under `impl.sha256`, plus secp256k1/BIP143 `CryptoSpec` soundness.
4. **`CertifiedTags79H256Turbo`, `CertifiedTags85H256`, `CertifiedTags87H256`,
   `FundedTagH256CertifiedObligation`**: per-funded-script certification tying each published
   lock (`91` 32-byte pool commitments, 33-byte pubkey, 17-byte truthy pad, `3,345 B`, zero
   160-bit hashes) and native P2WSH `scriptPubKey` to `tagH256Script`.
5. **`AssembleTagH256CorrectObligation`, `TagH256StandardTxObligation`**: non-vacuous end-to-end
   correctness, concrete P2WSH witness limits (`52 ≤ 100` payload items `≤ 80` B,
   `3,345 ≤ 3,600` B script), and whole-transaction Bitcoin Core v26.0 relay standardness.
-/
module

public import PQSB.Script.Tag113Obligations
public import PQSB.Script.TagH256Pick
public import PQSB.Script.TagH256Soundness

@[expose] public section

set_option linter.concreteInstances false

namespace PQSB.Script

/-! ### Sampled transcripts, bad `OP_HASH256`/`OP_SHA256` opening bound, and classical game -/

/-- Sampled execution transcript of an adversary against a single-disclosure `tagH256` vault. -/
structure TagsH256Transcript (q : ℕ) [Fact q.Prime] (E : Type*) [AddCommGroup E]
    [Module (ZMod q) E] where
  exec           : TagH256Execution q E
  honestEs       : Fin 9 → Fin 91
  honestTs       : Fin 4 → Fin 91
  disclosure     : TagH256Disclosure
  leakedOpenings : Finset ByteArray
  leakedTags     : Finset ByteArray
  outWitness     : List ByteArray
  outDigests     : Fin 10 → ZMod q
  outYHub        : Fin 256 → ZMod q
  outYGate       : Fin 9 → Fin 256 → ZMod q

/-- Structural consistency of a sampled single-disclosure `tagH256` transcript `τ`
(parameterized by `muCap`, covering `W1a` with `muCap = 1` and `W2-Opt9` with `muCap = 4`). -/
structure TranscriptH256Consistent {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (muCap : ℕ) (τ : TagsH256Transcript q E) : Prop where
  hspec     : CryptoSpec τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
  hreal     : RealSingleDisclosureH256Execution τ.exec τ.disclosure
  hcoms     : ∀ j : Fin 91, (τ.exec.coms j).size = 32
  hpub      : τ.exec.pub.size ≤ MAX_PUSH
  hpad      : τ.exec.pad.size ≤ MAX_PUSH
  hlim      : TagH256LimitsValid τ.exec.limits
  hdz       : ∀ i : Fin 9, tagH256GateDeadZoneHits τ.exec.limits i = 0
  hrel      : TagsH256SignerReleased τ.exec.sched muCap τ.honestEs τ.honestTs τ.disclosure
  hleakedG  : τ.leakedOpenings = τ.disclosure.G.image τ.exec.openingBytes
  hleakedTg : τ.leakedTags = τ.disclosure.Tg.image τ.exec.tagBytes
  hz        : ∀ k : Fin 10,
    τ.exec.dig .witnessV0
      (tagH256CodeAfterSep τ.exec.sched τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits k) 1 =
        τ.outDigests k
  hyHub     : ∀ v : Fin 256, v ≠ 1 →
    τ.exec.dig .witnessV0
      (tagH256CodeAfterSep τ.exec.sched τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits (Fin.last 9)) v =
        τ.outYHub v
  hyGate    : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
    τ.exec.dig .witnessV0
      (tagH256CodeAfterSep τ.exec.sched τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits i.castSucc) v =
        τ.outYGate i v

/-- **Transcript-level bad hash/opening event for `tagH256Script`** (covers `HASH256` / `SHA256`
collisions and undisclosed openings/tags outside `disclosure.G` / `disclosure.G ∪ disclosure.Tg`). -/
def TranscriptH256BadOpening {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (τ : TagsH256Transcript q E) : Prop :=
  ∃ c : TagH256Cert,
    TagH256Extracted τ.exec.sched τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
      τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits τ.outWitness c ∧
    BadHashOpeningH256 τ.exec τ.disclosure τ.outWitness c

/-- **Deterministic good-output bridge on a sampled `tagH256` transcript:**
whenever a consistent single-disclosure transcript `τ` has an accepted adversary output witness
`τ.outWitness` outside `TranscriptH256BadOpening τ`, the output yields a bound extracted
certificate (`TagH256OpeningBound`) whose canonical `SIGHASH_ALL` digest vector `τ.outDigests`
lies in `StarH256AllKeysEvent`. -/
theorem transcriptH256_good_output_bound_and_counted
    {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    {muCap : ℕ} {τ : TagsH256Transcript q E}
    (hcon : TranscriptH256Consistent muCap τ)
    (hacc : evalSegwitV0 τ.exec.ops
      (tagH256Script τ.exec.sched τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits) τ.outWitness = true)
    (hgood : ¬ TranscriptH256BadOpening τ) :
    (∃ c : TagH256Cert,
      TagH256Extracted τ.exec.sched τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
        τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits τ.outWitness c ∧
      TagH256OpeningBound τ.exec.curve τ.disclosure.G τ.disclosure.Tg
        τ.exec.sPool τ.outWitness c) ∧
    StarH256AllKeysEvent τ.exec.sched τ.exec.curve τ.exec.limits τ.exec.sPool
      τ.outYHub τ.outYGate τ.disclosure.G τ.disclosure.Tg τ.outDigests := by
  obtain ⟨c, he⟩ := tagH256_accept_extract_of_pick (tagH256_pick_sound τ.exec.sched)
    τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt hcon.hspec
    τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits
    hcon.hcoms hcon.hpub hcon.hpad hcon.hlim hcon.hdz τ.outWitness hacc
  have hbind : TagH256OpeningBound τ.exec.curve τ.disclosure.G τ.disclosure.Tg
      τ.exec.sPool τ.outWitness c := by
    rcases extractedH256_opening_or_bad hcon.hreal he with hb | hbad
    · exact hb
    · exact absurd ⟨c, he, hbad⟩ hgood
  have hGcard : τ.disclosure.G.card = 9 := (published_tagsH256_count hcon.hrel).1
  have hcnt := tagH256_extracted_counted_allkeys τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
    τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits τ.disclosure.G τ.disclosure.Tg hGcard
    τ.exec.sPool τ.outYHub τ.outYGate τ.outDigests hcon.hz hcon.hyHub hcon.hyGate
    τ.outWitness c he hbind
  exact ⟨⟨c, he, hbind⟩, hcnt⟩

/-- Public view handed to an adversary in the single-disclosure `tagH256` game. -/
structure AdversaryPublicViewH256 where
  coms             : Fin 91 → ByteArray
  pub              : ByteArray
  pad              : ByteArray
  protectedPrevout : ByteArray
  honestIntent     : ByteArray
  leakedOpenings   : Finset ByteArray
  leakedTags       : Finset ByteArray

/-- Per-sample state of a `tagH256` single-disclosure experiment parameterized by `sched`,
`limits`, and multiplicity cap `muCap` at secp256k1 order `secpQ`. -/
structure VaultSampleH256 (sched : PQSB.TagH256Schedule) (limits : Fin 9 → ℕ) (muCap : ℕ)
    (E Query Answer Label : Type*)
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E] where
  curve          : CurveData PQSB.secpQ E
  curve_r        : curve.r.val = PQSB.secpR
  curve_c        : curve.c = PQSB.secpP - PQSB.secpQ
  coms           : Fin 91 → ByteArray
  coms_size      : ∀ j : Fin 91, (coms j).size = 32
  pub            : ByteArray
  pub_size       : pub.size ≤ MAX_PUSH
  pad            : ByteArray
  pad_size       : pad.size ≤ MAX_PUSH
  sPool          : Fin 91 → ZMod PQSB.secpQ
  sPool_dist     : ∀ a b : Fin 91, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b
  openingBytes   : Fin 91 → ByteArray
  tagBytes       : Fin 91 → ByteArray
  honestEs       : Fin 9 → Fin 91
  honestTs       : Fin 4 → Fin 91
  disclosure     : TagH256Disclosure
  disc_released  : TagsH256SignerReleased sched muCap honestEs honestTs disclosure
  leakedOpenings : Finset ByteArray
  leaked_G_eq    : leakedOpenings = disclosure.G.image openingBytes
  leakedTags     : Finset ByteArray
  leaked_Tg_eq   : leakedTags = disclosure.Tg.image tagBytes
  opsForLabel    : Label → CryptoOps
  digForLabel    : Label → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ
  decForLabel    : Label → ByteArray → Option E
  specForLabel   : ∀ lbl, CryptoSpec (opsForLabel lbl) curve (digForLabel lbl) (decForLabel lbl)
  realForLabel   : ∀ lbl, RealSingleDisclosureH256Execution
    { sched := sched, ops := opsForLabel lbl, curve := curve, dig := digForLabel lbl,
      decodePt := decForLabel lbl, coms := coms, pub := pub, pad := pad, limits := limits,
      sPool := sPool, openingBytes := openingBytes, tagBytes := tagBytes }
    disclosure
  oracle         : Query → Answer

/-- Construct the sampled `TagsH256Transcript` induced by a `VaultSampleH256` and `out`. -/
def VaultSampleH256.toTranscript {sched : PQSB.TagH256Schedule} {limits : Fin 9 → ℕ} {muCap : ℕ}
    {E Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (vs : VaultSampleH256 sched limits muCap E Query Answer Label) (out : CandidateSpend Label) :
    TagsH256Transcript PQSB.secpQ E where
  exec :=
    { sched := sched
      ops := vs.opsForLabel out.finalLabel
      curve := vs.curve
      dig := vs.digForLabel out.finalLabel
      decodePt := vs.decForLabel out.finalLabel
      coms := vs.coms
      pub := vs.pub
      pad := vs.pad
      limits := limits
      sPool := vs.sPool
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
      (tagH256CodeAfterSep sched vs.coms vs.pub vs.pad limits k) 1
  outYHub := fun v =>
    vs.digForLabel out.finalLabel .witnessV0
      (tagH256CodeAfterSep sched vs.coms vs.pub vs.pad limits (Fin.last 9)) v
  outYGate := fun i v =>
    vs.digForLabel out.finalLabel .witnessV0
      (tagH256CodeAfterSep sched vs.coms vs.pub vs.pad limits i.castSucc) v

theorem VaultSampleH256.toTranscript_consistent {sched : PQSB.TagH256Schedule} {limits : Fin 9 → ℕ}
    {muCap : ℕ}
    (hlim : TagH256LimitsValid limits) (hdz : ∀ i : Fin 9, tagH256GateDeadZoneHits limits i = 0)
    {E Query Answer Label : Type*} [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (vs : VaultSampleH256 sched limits muCap E Query Answer Label) (out : CandidateSpend Label) :
    TranscriptH256Consistent muCap (vs.toTranscript out) where
  hspec := vs.specForLabel out.finalLabel
  hreal := vs.realForLabel out.finalLabel
  hcoms := vs.coms_size
  hpub := vs.pub_size
  hpad := vs.pad_size
  hlim := hlim
  hdz := hdz
  hrel := vs.disc_released
  hleakedG := vs.leaked_G_eq
  hleakedTg := vs.leaked_Tg_eq
  hz := fun _ => rfl
  hyHub := fun _ _ => rfl
  hyGate := fun _ _ _ => rfl

/-- Full sampled forgery transcript of an adversary run against `tagH256`. -/
structure TagsH256ForgeTranscript (E Label : Type*) [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E] where
  protectedPrevout : ByteArray
  honestIntent     : ByteArray
  outputPrevout    : ByteArray
  outputIntent     : ByteArray
  touchedLabels    : Finset Label
  finalLabel       : Label
  txTrace          : TagsH256Transcript PQSB.secpQ E

/-- Concrete changed-intent forgery winning event on a sampled `tagH256` transcript `τ`. -/
def WinsChangedIntentH256 (sched : PQSB.TagH256Schedule) (limits : Fin 9 → ℕ)
    {E Label : Type*} [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (τ : TagsH256ForgeTranscript E Label) : Prop :=
  τ.outputPrevout = τ.protectedPrevout ∧
  τ.outputIntent ≠ τ.honestIntent ∧
  evalSegwitV0 τ.txTrace.exec.ops
    (tagH256Script sched τ.txTrace.exec.coms τ.txTrace.exec.pub τ.txTrace.exec.pad limits)
    τ.txTrace.outWitness = true

/-- Probabilistic single-disclosure `tagH256` vault experiment over a normalized `ProbSpace Ω`. -/
structure TagH256VaultExperiment (sched : PQSB.TagH256Schedule) (limits : Fin 9 → ℕ) (muCap : ℕ)
    (E Ω Query Answer Label : Type*)
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label] where
  prob             : ProbSpace Ω
  protectedPrevout : ByteArray
  honestIntent     : ByteArray
  labelOf          : Query → Label
  sample           : Ω → VaultSampleH256 sched limits muCap E Query Answer Label
  epsBinding       : ℝ
  epsFreshness     : ℝ
  epsHashModel     : ℝ
  epsReduce        : ℝ

def TagH256VaultExperiment.publicView {sched : PQSB.TagH256Schedule} {limits : Fin 9 → ℕ}
    {muCap : ℕ} {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (exp : TagH256VaultExperiment sched limits muCap E Ω Query Answer Label) (ω : Ω) :
    AdversaryPublicViewH256 where
  coms := (exp.sample ω).coms
  pub := (exp.sample ω).pub
  pad := (exp.sample ω).pad
  protectedPrevout := exp.protectedPrevout
  honestIntent := exp.honestIntent
  leakedOpenings := (exp.sample ω).leakedOpenings
  leakedTags := (exp.sample ω).leakedTags

structure TagH256QueryAdversary {sched : PQSB.TagH256Schedule} {limits : Fin 9 → ℕ} {muCap : ℕ}
    {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (exp : TagH256VaultExperiment sched limits muCap E Ω Query Answer Label) (Q : ℕ) where
  strategy    : AdversaryPublicViewH256 →
    AdaptiveAdversary Query Answer (CandidateSpend Label)
  query_bound : ∀ ω : Ω,
    ((strategy (exp.publicView ω)).touchedLabels exp.labelOf (exp.sample ω).oracle).card ≤ Q

def TagH256VaultExperiment.transcript {sched : PQSB.TagH256Schedule} {limits : Fin 9 → ℕ}
    {muCap : ℕ} {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (exp : TagH256VaultExperiment sched limits muCap E Ω Query Answer Label) {Q : ℕ}
    (A : TagH256QueryAdversary exp Q) (ω : Ω) : TagsH256ForgeTranscript E Label :=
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

/-- **Open obligation: bad `OP_HASH256`/`OP_SHA256` opening probability bound on sampled
`tagH256` transcripts.** -/
def BadHashOpeningH256ProbObligation {sched : PQSB.TagH256Schedule} {limits : Fin 9 → ℕ}
    {muCap : ℕ} {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (Q : ℕ) (exp : TagH256VaultExperiment sched limits muCap E Ω Query Answer Label) : Prop :=
  0 ≤ exp.epsBinding ∧
  ∀ A : TagH256QueryAdversary exp Q,
    (∀ ω : Ω,
      let τ := exp.transcript A ω
      WinsChangedIntentH256 sched limits τ →
      ¬ TranscriptH256BadOpening τ.txTrace →
      (∃ c : TagH256Cert,
        TagH256Extracted sched τ.txTrace.exec.ops τ.txTrace.exec.curve τ.txTrace.exec.dig
          τ.txTrace.exec.decodePt τ.txTrace.exec.coms τ.txTrace.exec.pub τ.txTrace.exec.pad
          limits τ.txTrace.outWitness c ∧
        TagH256OpeningBound τ.txTrace.exec.curve τ.txTrace.disclosure.G τ.txTrace.disclosure.Tg
          τ.txTrace.exec.sPool τ.txTrace.outWitness c) ∧
      StarH256AllKeysEvent sched τ.txTrace.exec.curve limits τ.txTrace.exec.sPool
        τ.txTrace.outYHub τ.txTrace.outYGate τ.txTrace.disclosure.G τ.txTrace.disclosure.Tg
        τ.txTrace.outDigests) ∧
    exp.prob.pr (fun ω => TranscriptH256BadOpening (exp.transcript A ω).txTrace) ≤ exp.epsBinding

/-- **Open obligation: classical changed-intent forgery bound for `tags-79-h256-turbo`**
(`W1a`, `μ ≤ 1`, unconditional all-18-key density bound `α < 2^(-78854/1000)`). -/
def Tags79H256TurboClassicalForgeObligation {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (Q : ℕ) (exp : TagH256VaultExperiment .w1a tag79TurboD 1 E Ω Query Answer Label) : Prop :=
  0 ≤ exp.epsBinding ∧
  0 ≤ exp.epsFreshness ∧
  0 ≤ exp.epsHashModel ∧
  bip143ModBiasTerm ≤ exp.epsReduce ∧
  ∀ A : TagH256QueryAdversary exp Q,
    exp.prob.pr (fun ω => WinsChangedIntentH256 .w1a tag79TurboD (exp.transcript A ω)) ≤
      exp.epsBinding + exp.epsFreshness + exp.epsHashModel +
      ((Q + 1 : ℕ) : ℝ) * (Real.rpow 2 (-(78854 : ℝ) / 1000) + exp.epsReduce)

/-- **Open obligation: classical changed-intent forgery bound for `tags-85-h256`**
(`W2-Opt9`, `μ ≤ 4`, unconditional all-18-key density bound `α < 2^(-84843/1000)`). -/
def Tags85H256ClassicalForgeObligation {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (Q : ℕ) (exp : TagH256VaultExperiment .w2Opt9 tag85H256D 4 E Ω Query Answer Label) : Prop :=
  0 ≤ exp.epsBinding ∧
  0 ≤ exp.epsFreshness ∧
  0 ≤ exp.epsHashModel ∧
  bip143ModBiasTerm ≤ exp.epsReduce ∧
  ∀ A : TagH256QueryAdversary exp Q,
    exp.prob.pr (fun ω => WinsChangedIntentH256 .w2Opt9 tag85H256D (exp.transcript A ω)) ≤
      exp.epsBinding + exp.epsFreshness + exp.epsHashModel +
      ((Q + 1 : ℕ) : ℝ) * (Real.rpow 2 (-(84843 : ℝ) / 1000) + exp.epsReduce)

/-- **Open obligation: classical changed-intent forgery bound for `tags-87-h256`**
(`W1a`, `μ ≤ 1`, unconditional all-18-key density bound `α < 2^(-86843/1000)`). -/
def Tags87H256ClassicalForgeObligation {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (Q : ℕ) (exp : TagH256VaultExperiment .w1a tag87H256D 1 E Ω Query Answer Label) : Prop :=
  0 ≤ exp.epsBinding ∧
  0 ≤ exp.epsFreshness ∧
  0 ≤ exp.epsHashModel ∧
  bip143ModBiasTerm ≤ exp.epsReduce ∧
  ∀ A : TagH256QueryAdversary exp Q,
    exp.prob.pr (fun ω => WinsChangedIntentH256 .w1a tag87H256D (exp.transcript A ω)) ≤
      exp.epsBinding + exp.epsFreshness + exp.epsHashModel +
      ((Q + 1 : ℕ) : ℝ) * (Real.rpow 2 (-(86843 : ℝ) / 1000) + exp.epsReduce)

/-! ### Bitcoin Core v26.0 consensus refinement, certification, and relay standardness -/

/-- Public on-chain specification of a funded single-bank `tagH256` vault lock (`N = 91`). -/
structure FundedLockH256 where
  coms          : Fin 91 → ByteArray
  pub           : ByteArray
  pad           : ByteArray
  script        : ByteArray
  prevoutScript : ByteArray

/-- Outer P2WSH script-hash substitution bad event for `FundedLockH256`. -/
def ScriptHashSubstitutionH256 (sha256 : ByteArray → ByteArray) (wire : List ByteArray)
    (lock : FundedLockH256) : Prop :=
  ∃ s : ByteArray,
    wire.getLast? = some s ∧
    s ≠ lock.script ∧
    lock.prevoutScript = nativeP2WSH (sha256 s)

/-- **Open obligation: Core v26.0 native P2WSH consensus refinement for `tagH256` locks.** -/
def CoreTagH256RefinesObligation
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (Core26AcceptsNativeP2WSH : SpendContext → List ByteArray → Prop)
    (FundsTagH256 : SpendContext → FundedLockH256 → Prop) : Prop :=
  ∀ (ctx : SpendContext) (wire : List ByteArray) (lock : FundedLockH256),
    WellFormedSpendContext impl ValidSpendInput ctx →
    Core26AcceptsNativeP2WSH ctx wire →
    FundsTagH256 ctx lock →
    ScriptHashSubstitutionH256 impl.sha256 wire lock ∨
      (wire.getLast? = some lock.script ∧
        evalSegwitV0 ctx.bitcoinOps lock.script wire.dropLast.reverse = true)

/-- **Open obligation: real secp256k1 / BIP143 `CryptoSpec` soundness for `tagH256` locks.** -/
def BitcoinOpsSpecH256Obligation
    [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (C : CurveData PQSB.secpQ E)
    (bip143Scalar : SpendContext → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodeSecpPoint : ByteArray → Option E) : Prop :=
  BitcoinOpsSpecObligation impl ValidSpendInput C bip143Scalar decodeSecpPoint

/-- Per-instance certification predicate tying a funded `tagH256` vault lock's witness script
and native P2WSH `scriptPubKey` to `tagH256Script sched l.coms l.pub l.pad limits` (`91` 32-byte
pool commitments, 33-byte pubkey, 17-byte truthy pad, zero 160-bit hashes). -/
def CertifiedTagH256 (sched : PQSB.TagH256Schedule) (limits : Fin 9 → ℕ)
    (sha256 : ByteArray → ByteArray) (l : FundedLockH256) : Prop :=
  (∀ j : Fin 91, (l.coms j).size = 32) ∧
  l.pub.size = 33 ∧
  l.pad.size = 17 ∧
  castToBool l.pad = true ∧
  l.script = tagH256Script sched l.coms l.pub l.pad limits ∧
  l.prevoutScript = nativeP2WSH (sha256 l.script)

/-- Per-instance certification for `tags-79-h256-turbo` (`W1a`). -/
abbrev CertifiedTags79H256Turbo := CertifiedTagH256 .w1a tag79TurboD

/-- Per-instance certification for `tags-85-h256` (`W2-Opt9`). -/
abbrev CertifiedTags85H256 := CertifiedTagH256 .w2Opt9 tag85H256D

/-- Per-instance certification for `tags-87-h256` (`W1a`). -/
abbrev CertifiedTags87H256 := CertifiedTagH256 .w1a tag87H256D

/-- **Open obligation: every published production `tagH256` lock is certified.** -/
def FundedTagH256CertifiedObligation
    (sched : PQSB.TagH256Schedule)
    (limits : Fin 9 → ℕ)
    (sha256 : ByteArray → ByteArray)
    (PublishedProductionLock : FundedLockH256 → Prop) : Prop :=
  ∀ l : FundedLockH256, PublishedProductionLock l → CertifiedTagH256 sched limits sha256 l

/-- **Open obligation: Rust spend assembler correctness for `tagH256Script`** (`52` payload
items `≤ 80` B, `3,345 B ≤ 3,600 B` script, `evalSegwitV0` acceptance). -/
def AssembleTagH256CorrectObligation
    (sched : PQSB.TagH256Schedule)
    (limits : Fin 9 → ℕ)
    {Sol : Type*}
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (FundsTagH256 : SpendContext → FundedLockH256 → Prop)
    (ValidSolution : FundedLockH256 → SpendContext → Sol → Prop)
    (RustAssembleTagH256 : FundedLockH256 → SpendContext → Sol → Option (List ByteArray))
    (StandardP2WSHInput : SpendContext → List ByteArray → Prop) : Prop :=
  (∀ ctx wire, StandardP2WSHInput ctx wire → CoreP2WSHWitnessLimits wire) ∧
  (∃ lock ctx sol wire,
    CertifiedTagH256 sched limits impl.sha256 lock ∧
    WellFormedSpendContext impl ValidSpendInput ctx ∧
    FundsTagH256 ctx lock ∧
    ValidSolution lock ctx sol ∧
    RustAssembleTagH256 lock ctx sol = some wire) ∧
  (∀ lock ctx sol,
    CertifiedTagH256 sched limits impl.sha256 lock →
    WellFormedSpendContext impl ValidSpendInput ctx →
    FundsTagH256 ctx lock →
    ValidSolution lock ctx sol →
    ∃ wire, RustAssembleTagH256 lock ctx sol = some wire) ∧
  (∀ (lock : FundedLockH256) (ctx : SpendContext) (sol : Sol) (wire : List ByteArray),
    CertifiedTagH256 sched limits impl.sha256 lock →
    WellFormedSpendContext impl ValidSpendInput ctx →
    FundsTagH256 ctx lock →
    RustAssembleTagH256 lock ctx sol = some wire →
    wire.getLast? = some lock.script ∧
    wire.dropLast.reverse.length = 52 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧
    lock.script.size = 3345 ∧
    evalSegwitV0 ctx.bitcoinOps lock.script wire.dropLast.reverse = true ∧
    StandardP2WSHInput ctx wire)

/-- **Open obligation: whole-transaction Bitcoin Core v26.0 relay standardness for `tagH256`.** -/
def TagH256StandardTxObligation
    (sched : PQSB.TagH256Schedule)
    (limits : Fin 9 → ℕ)
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (FundsTagH256 : SpendContext → FundedLockH256 → Prop)
    (AssembledSpend : FundedLockH256 → SpendContext → SpendTx → Prop)
    (OtherStandardTxAndInputConditions : SpendContext → SpendTx → Prop)
    (StandardTxWithInputs : SpendContext → SpendTx → Prop) : Prop :=
  (∀ ctx tx, StandardTxWithInputs ctx tx → CoreStandardTxLimits tx) ∧
  (∃ lock ctx tx,
    CertifiedTagH256 sched limits impl.sha256 lock ∧
    WellFormedSpendContext impl ValidSpendInput ctx ∧
    FundsTagH256 ctx lock ∧
    AssembledSpend lock ctx tx ∧
    OtherStandardTxAndInputConditions ctx tx) ∧
  (∀ (lock : FundedLockH256) (ctx : SpendContext) (tx : SpendTx),
    CertifiedTagH256 sched limits impl.sha256 lock →
    WellFormedSpendContext impl ValidSpendInput ctx →
    FundsTagH256 ctx lock →
    AssembledSpend lock ctx tx →
    OtherStandardTxAndInputConditions ctx tx →
    StandardTxWithInputs ctx tx ∧
    tx.inputWitness.getLast? = some lock.script ∧
    evalSegwitV0 ctx.bitcoinOps lock.script tx.inputWitness.dropLast.reverse = true)

end PQSB.Script
