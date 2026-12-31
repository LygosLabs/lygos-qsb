/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Explicit, checkable open proof obligations forming the remaining trust boundary for Lygos's
High-Security Lock (`tags-87`, `opt-87-1b-n84-d6d0`, `PQSB.Script.tag87Script`) beyond the
script-level soundness, star/all-18-key counting bridge, and wire-witness completeness proved
in `PQSB.Script.Tag87Soundness` and `PQSB.Script.Tag87Pick`.

Every declaration in this file is a `structure`, `def`, or helper `theorem` proved from
`Tag87Soundness`, `Tag87Pick`, and `Tag113Obligations` (zero `axiom`s, zero `sorry`s), mirroring
`PQSB.Script.TagV2Obligations`:

1. **`Tags87ClassicalForgeObligation`**: classical `Q`-query changed-intent forgery bound over
   a normalized finite `ProbSpace Ω` and concrete `AdaptiveAdversary` query trees (`Q` distinct
   touched candidate labels including partial queries, plus `+ 1` for final verification of
   `finalLabel`), concrete `WinsChangedIntent87` (protected prevout, changed committed economic
   intent, and `evalSegwitV0` acceptance at `tag87D87`), single-disclosure discipline (`μ ≤ 1`),
   and `bip143ModBiasTerm ≤ exp.epsReduce`. Uses the unconditional all-18-key density bound
   `2^(-82183/1000)` proved by `tags87_forgery_87_script`. No quantum query bound follows.
2. **`Transcript87BadOpening`, `transcript87_good_output_bound_and_counted`,
   `BadHashOpening87ProbObligation`**: defines the bad hash/opening event directly on the
   adversary's sampled transcript (including leaked openings/tags and `outWitness`), proves
   deterministically that every good accepted output yields a bound witness (`Tag87OpeningBound`)
   landing in `Star87AllKeysEvent`, and bounds the complementary bad transcript probability over
   `ProbSpace Ω` by `exp.epsBinding`.
3. **`CoreTags87RefinesObligation`, `BitcoinOpsSpec87Obligation`**: consensus refinement from
   an independent Bitcoin Core v26.0 native P2WSH verifier to `evalSegwitV0` modulo
   `ScriptHashSubstitution87` under `impl.sha256`, plus secp256k1/BIP143 `CryptoSpec` soundness
   on `WellFormedSpendContext`.
4. **`CertifiedTags87`, `FundedTags87CertifiedObligation`**: per-funded-script certification
   tying each published production `tags-87` vault lock (`84` 20-byte pool commitments, 33-byte
   pubkey, 17-byte truthy pad) and native P2WSH `scriptPubKey` to
   `tag87Script l.coms l.pub l.pad tag87D87`.
5. **`AssembleTags87CorrectObligation`, `Tags87StandardTxObligation`**: non-vacuous end-to-end
   correctness, D87 liveness on valid solutions, concrete P2WSH witness limits (`53 ≤ 100`
   payload items `≤ 80` B, `2,103 ≤ 3,600` B script), and whole-transaction Bitcoin Core v26.0
   relay standardness (`CoreStandardTxLimits`).
-/
module

public import PQSB.Script.Tag113Obligations
public import PQSB.Script.Tag87Pick
public import PQSB.Script.Tag87Soundness

@[expose] public section

set_option linter.concreteInstances false

namespace PQSB.Script

/-! ### Sampled transcripts, bad hash-opening bound, and classical challenge game -/

/-- Sampled execution transcript of an adversary against a single-disclosure `tags-87` vault. -/
structure Tags87Transcript (q : ℕ) [Fact q.Prime] (E : Type*) [AddCommGroup E]
    [Module (ZMod q) E] where
  exec           : Tag87Execution q E
  honestEs       : Fin 9 → Fin 84
  honestTs       : Fin 5 → Fin 84
  disclosure     : Tag87Disclosure
  leakedOpenings : Finset ByteArray
  leakedTags     : Finset ByteArray
  outWitness     : List ByteArray
  outDigests     : Fin 10 → ZMod q
  outYHub        : Fin 256 → ZMod q
  outYGate       : Fin 9 → Fin 256 → ZMod q

/-- Structural consistency of a sampled single-disclosure `tags-87` transcript `τ`. -/
structure Transcript87Consistent {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (τ : Tags87Transcript q E) : Prop where
  hspec     : CryptoSpec τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
  hreal     : RealSingleDisclosure87Execution τ.exec τ.disclosure
  hcoms     : ∀ j : Fin 84, (τ.exec.coms j).size = 20
  hpub      : τ.exec.pub.size ≤ MAX_PUSH
  hpad      : τ.exec.pad.size ≤ MAX_PUSH
  hlim      : Tag87LimitsValid τ.exec.limits
  hdz       : ∀ i : Fin 9, tag87GateDeadZoneHits τ.exec.limits i = 0
  hrel      : Tags87SignerReleased τ.honestEs τ.honestTs τ.disclosure
  hleakedG  : τ.leakedOpenings = τ.disclosure.G.image τ.exec.openingBytes
  hleakedTg : τ.leakedTags = τ.disclosure.Tg.image τ.exec.tagBytes
  hz        : ∀ k : Fin 10,
    τ.exec.dig .witnessV0
      (tag87CodeAfterSep τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits k) 1 = τ.outDigests k
  hyHub     : ∀ v : Fin 256, v ≠ 1 →
    τ.exec.dig .witnessV0
      (tag87CodeAfterSep τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits (Fin.last 9)) v =
        τ.outYHub v
  hyGate    : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
    τ.exec.dig .witnessV0
      (tag87CodeAfterSep τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits i.castSucc) v =
        τ.outYGate i v

/-- **Transcript-level bad hash/opening event for `tags-87`** (covers HASH160 / RIPEMD-160
collisions and undisclosed openings/tags outside `disclosure.G` / `disclosure.G ∪ disclosure.Tg`). -/
def Transcript87BadOpening {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E] (τ : Tags87Transcript q E) : Prop :=
  ∃ c : Tag87Cert,
    Tag87Extracted τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
      τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits τ.outWitness c ∧
    BadHashOpening87 τ.exec τ.disclosure τ.outWitness c

/-- **Deterministic good-output bridge on a sampled `tags-87` transcript:**
whenever a consistent single-disclosure transcript `τ` has an accepted adversary output witness
`τ.outWitness` outside `Transcript87BadOpening τ`, the output yields a bound extracted
certificate (`Tag87OpeningBound`) whose canonical `SIGHASH_ALL` digest vector `τ.outDigests`
lies in `Star87AllKeysEvent`. -/
theorem transcript87_good_output_bound_and_counted
    {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    {τ : Tags87Transcript q E}
    (hcon : Transcript87Consistent τ)
    (hacc : evalSegwitV0 τ.exec.ops
      (tag87Script τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits) τ.outWitness = true)
    (hgood : ¬ Transcript87BadOpening τ) :
    (∃ c : Tag87Cert,
      Tag87Extracted τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
        τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits τ.outWitness c ∧
      Tag87OpeningBound τ.exec.curve τ.disclosure.G τ.disclosure.Tg
        τ.exec.sPool τ.outWitness c) ∧
    Star87AllKeysEvent τ.exec.curve τ.exec.limits τ.exec.sPool
      τ.outYHub τ.outYGate τ.disclosure.G τ.disclosure.Tg τ.outDigests := by
  obtain ⟨c, he⟩ := tag87_accept_extract tag87_pick_sound
    τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt hcon.hspec
    τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits
    hcon.hcoms hcon.hpub hcon.hpad hcon.hlim hcon.hdz τ.outWitness hacc
  have hbind : Tag87OpeningBound τ.exec.curve τ.disclosure.G τ.disclosure.Tg
      τ.exec.sPool τ.outWitness c := by
    rcases extracted87_opening_or_bad hcon.hreal he with hb | hbad
    · exact hb
    · exact absurd ⟨c, he, hbad⟩ hgood
  have hGcard : τ.disclosure.G.card = 9 := (published_tags87_count hcon.hrel).1
  have hcnt := tag87_extracted_counted_allkeys τ.exec.ops τ.exec.curve τ.exec.dig τ.exec.decodePt
    τ.exec.coms τ.exec.pub τ.exec.pad τ.exec.limits τ.disclosure.G τ.disclosure.Tg hGcard
    τ.exec.sPool τ.outYHub τ.outYGate τ.outDigests hcon.hz hcon.hyHub hcon.hyGate
    τ.outWitness c he hbind
  exact ⟨⟨c, he, hbind⟩, hcnt⟩

/-- Public initial view handed to an adversary in the single-disclosure `tags-87` game. -/
structure AdversaryPublicView87 where
  coms             : Fin 84 → ByteArray
  pub              : ByteArray
  pad              : ByteArray
  protectedPrevout : ByteArray
  honestIntent     : ByteArray
  leakedOpenings   : Finset ByteArray
  leakedTags       : Finset ByteArray

/-- Per-sample state of a `tags-87` single-disclosure experiment at production lengths
`tag87D87` and secp256k1 order `secpQ`. -/
structure VaultSample87 (E Query Answer Label : Type*) [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E] where
  curve          : CurveData PQSB.secpQ E
  curve_r        : curve.r.val = PQSB.secpR
  curve_c        : curve.c = PQSB.secpP - PQSB.secpQ
  coms           : Fin 84 → ByteArray
  coms_size      : ∀ j : Fin 84, (coms j).size = 20
  pub            : ByteArray
  pub_size       : pub.size ≤ MAX_PUSH
  pad            : ByteArray
  pad_size       : pad.size ≤ MAX_PUSH
  sPool          : Fin 84 → ZMod PQSB.secpQ
  sPool_dist     : ∀ a b : Fin 84, a ≠ b → sPool a ≠ sPool b ∧ sPool a ≠ -sPool b
  openingBytes   : Fin 84 → ByteArray
  tagBytes       : Fin 84 → ByteArray
  honestEs       : Fin 9 → Fin 84
  honestTs       : Fin 5 → Fin 84
  disclosure     : Tag87Disclosure
  disc_released  : Tags87SignerReleased honestEs honestTs disclosure
  leakedOpenings : Finset ByteArray
  leaked_G_eq    : leakedOpenings = disclosure.G.image openingBytes
  leakedTags     : Finset ByteArray
  leaked_Tg_eq   : leakedTags = disclosure.Tg.image tagBytes
  opsForLabel    : Label → CryptoOps
  digForLabel    : Label → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ
  decForLabel    : Label → ByteArray → Option E
  specForLabel   : ∀ lbl, CryptoSpec (opsForLabel lbl) curve (digForLabel lbl) (decForLabel lbl)
  realForLabel   : ∀ lbl, RealSingleDisclosure87Execution
    { ops := opsForLabel lbl, curve := curve, dig := digForLabel lbl, decodePt := decForLabel lbl,
      coms := coms, pub := pub, pad := pad, limits := tag87D87, sPool := sPool,
      openingBytes := openingBytes, tagBytes := tagBytes }
    disclosure
  oracle         : Query → Answer

/-- Construct the sampled `Tags87Transcript` induced by a `VaultSample87` and `out`. -/
def VaultSample87.toTranscript {E Query Answer Label : Type*} [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (vs : VaultSample87 E Query Answer Label) (out : CandidateSpend Label) :
    Tags87Transcript PQSB.secpQ E where
  exec :=
    { ops := vs.opsForLabel out.finalLabel
      curve := vs.curve
      dig := vs.digForLabel out.finalLabel
      decodePt := vs.decForLabel out.finalLabel
      coms := vs.coms
      pub := vs.pub
      pad := vs.pad
      limits := tag87D87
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
      (tag87CodeAfterSep vs.coms vs.pub vs.pad tag87D87 k) 1
  outYHub := fun v =>
    vs.digForLabel out.finalLabel .witnessV0
      (tag87CodeAfterSep vs.coms vs.pub vs.pad tag87D87 (Fin.last 9)) v
  outYGate := fun i v =>
    vs.digForLabel out.finalLabel .witnessV0
      (tag87CodeAfterSep vs.coms vs.pub vs.pad tag87D87 i.castSucc) v

theorem VaultSample87.toTranscript_consistent {E Query Answer Label : Type*} [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (vs : VaultSample87 E Query Answer Label) (out : CandidateSpend Label) :
    Transcript87Consistent (vs.toTranscript out) where
  hspec := vs.specForLabel out.finalLabel
  hreal := vs.realForLabel out.finalLabel
  hcoms := vs.coms_size
  hpub := vs.pub_size
  hpad := vs.pad_size
  hlim := tag87D87_limitsValid
  hdz := Tag87Certificates.tag87D87_deadZone_zero_hits
  hrel := vs.disc_released
  hleakedG := vs.leaked_G_eq
  hleakedTg := vs.leaked_Tg_eq
  hz := fun _ => rfl
  hyHub := fun _ _ => rfl
  hyGate := fun _ _ _ => rfl

/-- Full sampled forgery transcript of an adversary run against `tags-87`. -/
structure Tags87ForgeTranscript (E Label : Type*) [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E] where
  protectedPrevout : ByteArray
  honestIntent     : ByteArray
  outputPrevout    : ByteArray
  outputIntent     : ByteArray
  touchedLabels    : Finset Label
  finalLabel       : Label
  txTrace          : Tags87Transcript PQSB.secpQ E

/-- Concrete changed-intent forgery winning event on a sampled `tags-87` transcript `τ`. -/
def WinsChangedIntent87 {E Label : Type*} [Fact PQSB.secpQ.Prime]
    [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (τ : Tags87ForgeTranscript E Label) : Prop :=
  τ.outputPrevout = τ.protectedPrevout ∧
  τ.outputIntent ≠ τ.honestIntent ∧
  evalSegwitV0 τ.txTrace.exec.ops
    (tag87Script τ.txTrace.exec.coms τ.txTrace.exec.pub τ.txTrace.exec.pad tag87D87)
    τ.txTrace.outWitness = true

/-- Probabilistic single-disclosure `tags-87` vault experiment over a normalized `ProbSpace Ω`. -/
structure Tags87VaultExperiment (E Ω Query Answer Label : Type*)
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label] where
  prob             : ProbSpace Ω
  protectedPrevout : ByteArray
  honestIntent     : ByteArray
  labelOf          : Query → Label
  sample           : Ω → VaultSample87 E Query Answer Label
  epsBinding       : ℝ
  epsFreshness     : ℝ
  epsHashModel     : ℝ
  epsReduce        : ℝ

def Tags87VaultExperiment.publicView {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (exp : Tags87VaultExperiment E Ω Query Answer Label) (ω : Ω) : AdversaryPublicView87 where
  coms := (exp.sample ω).coms
  pub := (exp.sample ω).pub
  pad := (exp.sample ω).pad
  protectedPrevout := exp.protectedPrevout
  honestIntent := exp.honestIntent
  leakedOpenings := (exp.sample ω).leakedOpenings
  leakedTags := (exp.sample ω).leakedTags

structure Tags87QueryAdversary {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (exp : Tags87VaultExperiment E Ω Query Answer Label) (Q : ℕ) where
  strategy    : AdversaryPublicView87 →
    AdaptiveAdversary Query Answer (CandidateSpend Label)
  query_bound : ∀ ω : Ω,
    ((strategy (exp.publicView ω)).touchedLabels exp.labelOf (exp.sample ω).oracle).card ≤ Q

def Tags87VaultExperiment.transcript {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (exp : Tags87VaultExperiment E Ω Query Answer Label) {Q : ℕ}
    (A : Tags87QueryAdversary exp Q) (ω : Ω) : Tags87ForgeTranscript E Label :=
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

/-- **Open obligation: bad hash-opening probability bound on sampled `tags-87` transcripts.** -/
def BadHashOpening87ProbObligation {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (Q : ℕ) (exp : Tags87VaultExperiment E Ω Query Answer Label) : Prop :=
  0 ≤ exp.epsBinding ∧
  ∀ A : Tags87QueryAdversary exp Q,
    (∀ ω : Ω,
      let τ := exp.transcript A ω
      WinsChangedIntent87 τ →
      ¬ Transcript87BadOpening τ.txTrace →
      (∃ c : Tag87Cert,
        Tag87Extracted τ.txTrace.exec.ops τ.txTrace.exec.curve τ.txTrace.exec.dig
          τ.txTrace.exec.decodePt τ.txTrace.exec.coms τ.txTrace.exec.pub τ.txTrace.exec.pad
          tag87D87 τ.txTrace.outWitness c ∧
        Tag87OpeningBound τ.txTrace.exec.curve τ.txTrace.disclosure.G τ.txTrace.disclosure.Tg
          τ.txTrace.exec.sPool τ.txTrace.outWitness c) ∧
      Star87AllKeysEvent τ.txTrace.exec.curve tag87D87 τ.txTrace.exec.sPool
        τ.txTrace.outYHub τ.txTrace.outYGate τ.txTrace.disclosure.G τ.txTrace.disclosure.Tg
        τ.txTrace.outDigests) ∧
    exp.prob.pr (fun ω => Transcript87BadOpening (exp.transcript A ω).txTrace) ≤ exp.epsBinding

/-- **Open obligation: classical changed-intent forgery bound for `tags-87`.**
Lifts the unconditional all-18-key per-trial density bound `α < 2^(-82183/1000)` of
`tags87_forgery_87_script` over all `Q`-query classical adversaries (plus `+ 1` for final
verification of `finalLabel`). -/
def Tags87ClassicalForgeObligation {E Ω Query Answer Label : Type*}
    [Fact PQSB.secpQ.Prime] [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    [Fintype Ω] [DecidableEq Label]
    (Q : ℕ) (exp : Tags87VaultExperiment E Ω Query Answer Label) : Prop :=
  0 ≤ exp.epsBinding ∧
  0 ≤ exp.epsFreshness ∧
  0 ≤ exp.epsHashModel ∧
  bip143ModBiasTerm ≤ exp.epsReduce ∧
  ∀ A : Tags87QueryAdversary exp Q,
    exp.prob.pr (fun ω => WinsChangedIntent87 (exp.transcript A ω)) ≤
      exp.epsBinding + exp.epsFreshness + exp.epsHashModel +
      ((Q + 1 : ℕ) : ℝ) * (Real.rpow 2 (-(82183 : ℝ) / 1000) + exp.epsReduce)

/-! ### Bitcoin Core v26.0 consensus refinement, certification, and relay standardness -/

/-- Public on-chain specification of a funded single-bank `tags-87` vault lock. -/
structure FundedLock87 where
  coms          : Fin 84 → ByteArray
  pub           : ByteArray
  pad           : ByteArray
  script        : ByteArray
  prevoutScript : ByteArray

/-- Outer P2WSH script-hash substitution bad event for `FundedLock87`. -/
def ScriptHashSubstitution87 (sha256 : ByteArray → ByteArray) (wire : List ByteArray)
    (lock : FundedLock87) : Prop :=
  ∃ s : ByteArray,
    wire.getLast? = some s ∧
    s ≠ lock.script ∧
    lock.prevoutScript = nativeP2WSH (sha256 s)

/-- **Open obligation: Core v26.0 native P2WSH consensus refinement for `tags-87`.** -/
def CoreTags87RefinesObligation
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (Core26AcceptsNativeP2WSH : SpendContext → List ByteArray → Prop)
    (FundsTags87 : SpendContext → FundedLock87 → Prop) : Prop :=
  ∀ (ctx : SpendContext) (wire : List ByteArray) (lock : FundedLock87),
    WellFormedSpendContext impl ValidSpendInput ctx →
    Core26AcceptsNativeP2WSH ctx wire →
    FundsTags87 ctx lock →
    ScriptHashSubstitution87 impl.sha256 wire lock ∨
      (wire.getLast? = some lock.script ∧
        evalSegwitV0 ctx.bitcoinOps lock.script wire.dropLast.reverse = true)

/-- **Open obligation: real secp256k1 / BIP143 `CryptoSpec` soundness for `tags-87`.** -/
def BitcoinOpsSpec87Obligation
    [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (C : CurveData PQSB.secpQ E)
    (bip143Scalar : SpendContext → SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodeSecpPoint : ByteArray → Option E) : Prop :=
  BitcoinOpsSpecObligation impl ValidSpendInput C bip143Scalar decodeSecpPoint

/-- Per-instance certification predicate tying a funded `tags-87` vault lock's witness script
and native P2WSH `scriptPubKey` to `tag87Script l.coms l.pub l.pad tag87D87`. -/
def CertifiedTags87 (sha256 : ByteArray → ByteArray) (l : FundedLock87) : Prop :=
  (∀ j : Fin 84, (l.coms j).size = 20) ∧
  l.pub.size = 33 ∧
  l.pad.size = 17 ∧
  castToBool l.pad = true ∧
  l.script = tag87Script l.coms l.pub l.pad tag87D87 ∧
  l.prevoutScript = nativeP2WSH (sha256 l.script)

/-- **Open obligation: every published production `tags-87` lock is certified.** -/
def FundedTags87CertifiedObligation
    (sha256 : ByteArray → ByteArray)
    (PublishedProductionLock87 : FundedLock87 → Prop) : Prop :=
  ∀ l : FundedLock87, PublishedProductionLock87 l → CertifiedTags87 sha256 l

/-- **Open obligation: Rust `lygos-qsb` `tags-87` spend assembler correctness** (53 payload
items `≤ 80` B, 2,103-byte script, `evalSegwitV0` acceptance). -/
def AssembleTags87CorrectObligation
    {Sol : Type*}
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (FundsTags87 : SpendContext → FundedLock87 → Prop)
    (ValidD87Solution : FundedLock87 → SpendContext → Sol → Prop)
    (RustAssembleTags87 : FundedLock87 → SpendContext → Sol → Option (List ByteArray))
    (StandardP2WSHInput : SpendContext → List ByteArray → Prop) : Prop :=
  (∀ ctx wire, StandardP2WSHInput ctx wire → CoreP2WSHWitnessLimits wire) ∧
  (∃ lock ctx sol wire,
    CertifiedTags87 impl.sha256 lock ∧
    WellFormedSpendContext impl ValidSpendInput ctx ∧
    FundsTags87 ctx lock ∧
    ValidD87Solution lock ctx sol ∧
    RustAssembleTags87 lock ctx sol = some wire) ∧
  (∀ lock ctx sol,
    CertifiedTags87 impl.sha256 lock →
    WellFormedSpendContext impl ValidSpendInput ctx →
    FundsTags87 ctx lock →
    ValidD87Solution lock ctx sol →
    ∃ wire, RustAssembleTags87 lock ctx sol = some wire) ∧
  (∀ (lock : FundedLock87) (ctx : SpendContext) (sol : Sol) (wire : List ByteArray),
    CertifiedTags87 impl.sha256 lock →
    WellFormedSpendContext impl ValidSpendInput ctx →
    FundsTags87 ctx lock →
    RustAssembleTags87 lock ctx sol = some wire →
    wire.getLast? = some lock.script ∧
    wire.dropLast.reverse.length = 53 ∧
    (∀ b ∈ wire.dropLast.reverse, b.size ≤ 80) ∧
    lock.script.size = 2103 ∧
    evalSegwitV0 ctx.bitcoinOps lock.script wire.dropLast.reverse = true ∧
    StandardP2WSHInput ctx wire)

/-- **Open obligation: whole-transaction Bitcoin Core v26.0 relay standardness for `tags-87`.** -/
def Tags87StandardTxObligation
    (impl : BitcoinCryptoImpl)
    (ValidSpendInput : SpendContext → Prop)
    (FundsTags87 : SpendContext → FundedLock87 → Prop)
    (AssembledSpend87 : FundedLock87 → SpendContext → SpendTx → Prop)
    (OtherStandardTxAndInputConditions : SpendContext → SpendTx → Prop)
    (StandardTxWithInputs : SpendContext → SpendTx → Prop) : Prop :=
  (∀ ctx tx, StandardTxWithInputs ctx tx → CoreStandardTxLimits tx) ∧
  (∃ lock ctx tx,
    CertifiedTags87 impl.sha256 lock ∧
    WellFormedSpendContext impl ValidSpendInput ctx ∧
    FundsTags87 ctx lock ∧
    AssembledSpend87 lock ctx tx ∧
    OtherStandardTxAndInputConditions ctx tx) ∧
  (∀ (lock : FundedLock87) (ctx : SpendContext) (tx : SpendTx),
    CertifiedTags87 impl.sha256 lock →
    WellFormedSpendContext impl ValidSpendInput ctx →
    FundsTags87 ctx lock →
    AssembledSpend87 lock ctx tx →
    OtherStandardTxAndInputConditions ctx tx →
    StandardTxWithInputs ctx tx ∧
    tx.inputWitness.getLast? = some lock.script ∧
    evalSegwitV0 ctx.bitcoinOps lock.script tx.inputWitness.dropLast.reverse = true)

end PQSB.Script
