import Introspection.Script.TwoLevel.Interface
import Introspection.Script.TwoLevel.Ratio
import Introspection.Script.TwoLevel.Step2
import Introspection.Script.Queries

/-! Workstream W2: Main two-level security theorem combinators (`MainCore.lean`),
    parameterized by W1's frozen `Interface.lean` statements (`Couple*Stmt`, `Step3*Stmt`).
    Once W1's `Step1.lean` and `Step3.lean` land, `Main.lean` instantiates these combinators
    to obtain the unconditional theorems. -/
namespace Introspection.Script.TwoLevel
open OracleComp OracleSpec Malleable Introspection.Script
open scoped ENNReal

section Covers

variable {X V K P N S_sig M S L W G : Type} {t : Nat}

/-- `patchEpoch` agrees with `chal` at every label of a message `m' ≠ m`. -/
theorem patchEpoch_of_ne [DecidableEq M] [DecidableEq S]
    {E : Nat} {sched : EpochSchedule L E}
    (chal : M × (S × L) → W) (m : M)
    (r : Option (EpochWin S L W G sched)) (l : M × (S × L)) (h : l.1 ≠ m) :
    patchEpoch chal m r l = chal l := by
  cases r with
  | none => rfl
  | some w => simp [patchEpoch, h]

/-- Ideal changed-message win decomposes into `(badHEpoch ∧ outcomeSaltFresh) ∨ varWinChanged`. -/
theorem idealWinWith_changedMessage_cover [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G)
    {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : Tree X V M (S × L) W G) (r : Option (EpochWin S L W G sched))
    (hw : idealWinWith c changedMessageRule H chal k a r)
    (hf : outcomeSaltFresh H chal a r) :
    (badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r) ∨
    varWinChanged c H chal k a r := by
  unfold idealWinWith at hw
  unfold badHEpoch varWinChanged
  cases hp : a.run H chal with
  | output m ρ g =>
    simp only [hp, Construction.verify, Bool.and_eq_true] at hw
    exact Or.inl ⟨hw.1, hf⟩
  | request m next =>
    simp only [hp, changedMessageRule, Construction.verify, Bool.and_eq_true] at hw
    obtain ⟨hne, hv, hc⟩ := hw
    rw [patchEpoch_of_ne chal m r (_, _) hne] at hc
    by_cases hm : c.baseOf ((next (EpochWin.pub r)).run H (patchEpoch chal m r)).2.2 ∈
        c.base.mall H (c.base.pk k) (releasedEpoch c r)
    · exact Or.inr ⟨hne, hc, hv, hm⟩
    · exact Or.inl ⟨⟨hv, hm⟩, hf⟩

/-- Ideal changed-label win decomposes into `(badHEpoch ∧ outcomeSaltFresh) ∨ varWinChangedLabel`. -/
theorem idealWinWith_changedLabel_cover [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G)
    {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : Tree X V M (S × L) W G) (r : Option (EpochWin S L W G sched))
    (hw : idealWinWith c changedLabelRule H chal k a r)
    (hf : outcomeSaltFresh H chal a r) :
    (badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r) ∨
    varWinChangedLabel c H chal k a r := by
  unfold idealWinWith at hw
  unfold badHEpoch varWinChangedLabel
  cases hp : a.run H chal with
  | output m ρ g =>
    simp only [hp, Construction.verify, Bool.and_eq_true] at hw
    exact Or.inl ⟨hw.1, hf⟩
  | request m next =>
    simp only [hp, Construction.verify, Bool.and_eq_true] at hw
    obtain ⟨hrule, hv, hc⟩ := hw
    by_cases hm : c.baseOf ((next (EpochWin.pub r)).run H (patchEpoch chal m r)).2.2 ∈
        c.base.mall H (c.base.pk k) (releasedEpoch c r)
    · exact Or.inr ⟨hrule, hc, hv, hm⟩
    · exact Or.inl ⟨⟨hv, hm⟩, hf⟩

/-- Ideal winner-mask-leakage win decomposes into `(badHMask ∧ outcomeSaltFreshMask) ∨ varWinMask`. -/
theorem core_idealWinMask_cover [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G)
    {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : MaskTree X V M S L W G) (r : Option (EpochWin S L W G sched))
    (hw : idealWinMask c H chal k a r)
    (hf : outcomeSaltFreshMask H chal a r) :
    (badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r) ∨
    varWinMask c H chal k a r := by
  unfold idealWinMask at hw
  unfold badHMask varWinMask
  cases hp : a.run H chal with
  | output m ρ g =>
    simp only [hp, Construction.verify, Bool.and_eq_true] at hw
    exact Or.inl ⟨hw.1, hf⟩
  | request m next =>
    simp only [hp, Construction.verify, Bool.and_eq_true] at hw
    obtain ⟨hne, hv, hc⟩ := hw
    rw [patchEpoch_of_ne chal m r (_, _) hne] at hc
    by_cases hm : c.baseOf ((next (EpochWin.pubWithMask r)).run H (patchEpoch chal m r)).2.2 ∈
        c.base.mall H (c.base.pk k) (releasedEpoch c r)
    · exact Or.inr ⟨hne, hc, hv, hm⟩
    · exact Or.inl ⟨⟨hv, hm⟩, hf⟩

end Covers

section MainCombinators

variable {X V K P N S_sig M S L W G : Type} {t : Nat}

/-- **Workstream W2 — Theorem A (Combinator)**: `UnforgeableTwoLevelStmt`, parameterized by
    W1's `CoupleChangedStmt` and `Step3ChangedStmt`. -/
theorem unforgeable_twoLevel_core
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) (B : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (Qc : Nat) (adv : Adversary X V P M (S × L) W G)
    (hCouple : CoupleChangedStmt c act sched Qc adv)
    (hStep3 : ∀ H k (a : Tree X V M (S × L) W G) r, Step3ChangedStmt c act sched α H k a Qc r) :
    UnforgeableTwoLevelStmt c act sched B sim α Γ C Qc adv := by
  intro hact hsize hα hΓ hratio hadv
  -- Step 1: couple real game to ideal patched game (with freshness)
  have h1 := hCouple hadv
  -- Step 2: bound `badHEpoch ∧ outcomeSaltFresh`
  have h2 := step2_twoLevel c act sched B sim Γ C adv hact hsize hΓ hratio
  -- Step 3: bound `varWinChanged` by `(Qc + 1) * α`
  have h3 :
      Pr{let H ← $ᵗ (X → V)
         let chal ← $ᵗ (M × (S × L) → W)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        varWinChanged c H chal k a (idealEpochs c act sched H k ss μs rows)] ≤
      (Qc + 1) * α := by
    have hmove :
        Pr{let H ← $ᵗ (X → V)
           let chal ← $ᵗ (M × (S × L) → W)
           let k ← c.base.keygen H
           let a ← adv (c.base.pk k)
           let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
          varWinChanged c H chal k a (idealEpochs c act sched H k ss μs rows)] =
        Pr{let H ← $ᵗ (X → V)
           let k ← c.base.keygen H
           let a ← adv (c.base.pk k)
           let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
           let chal ← $ᵗ (M × (S × L) → W)}[
          varWinChanged c H chal k a (idealEpochs c act sched H k ss μs rows)] := by
      refine prEvent_bind_congr' ($ᵗ (X → V)) _ _ fun H => ?_
      have h := prEvent_swap ($ᵗ (M × (S × L) → W))
        (do let k ← c.base.keygen H; let a ← adv (c.base.pk k)
            let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
            pure (k, a, ss, μs, rows))
        (fun chal z => pure (varWinChanged c H chal z.1 z.2.1
          (idealEpochs c act sched H z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
      simpa only [prEvent_norm] using h
    rw [hmove]
    refine prEvent_bind_le' _ _ _ fun H _ =>
      prEvent_bind_le' _ _ _ fun k hk =>
      prEvent_bind_le' _ _ _ fun a ha =>
      prEvent_bind_le' _ _ _ fun ss _ =>
      prEvent_bind_le' _ _ _ fun μs _ =>
      prEvent_bind_le' _ _ _ fun rows _ => ?_
    exact hStep3 H k a (idealEpochs c act sched H k ss μs rows) hα hk
      (step2_idealEpochs_honest c act sched H k ss μs rows) (hadv (c.base.pk k) a ha)
  -- Cover ideal win by Step 2 ∨ Step 3
  have hcover :
      idealPatchedAdvWith c changedMessageRule act sched adv ≤
      Pr{let H ← $ᵗ (X → V)
         let chal ← $ᵗ (M × (S × L) → W)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r] +
      Pr{let H ← $ᵗ (X → V)
         let chal ← $ᵗ (M × (S × L) → W)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        varWinChanged c H chal k a (idealEpochs c act sched H k ss μs rows)] := by
    let mAll : ProbComp ((X → V) × (M × (S × L) → W) × K × Tree X V M (S × L) W G ×
        (Fin E → S) × (Fin E → L) × (Fin E → L → W)) := do
      let H ← $ᵗ (X → V); let chal ← $ᵗ (M × (S × L) → W)
      let k ← c.base.keygen H; let a ← adv (c.base.pk k)
      let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
      pure (H, chal, k, a, ss, μs, rows)
    have hor := prEvent_or_le mAll
      (fun z => let r := idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2
        badHEpoch c z.1 z.2.1 z.2.2.1 z.2.2.2.1 r ∧ outcomeSaltFresh z.1 z.2.1 z.2.2.2.1 r)
      (fun z => varWinChanged c z.1 z.2.1 z.2.2.1 z.2.2.2.1
        (idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2))
    have hmono : idealPatchedAdvWith c changedMessageRule act sched adv ≤
        Pr{let z ← mAll}[
          (let r := idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2
           badHEpoch c z.1 z.2.1 z.2.2.1 z.2.2.2.1 r ∧ outcomeSaltFresh z.1 z.2.1 z.2.2.2.1 r) ∨
          varWinChanged c z.1 z.2.1 z.2.2.1 z.2.2.2.1
            (idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)] := by
      unfold idealPatchedAdvWith
      simp only [mAll, prEvent_norm]
      refine prEvent_bind_mono' _ _ _ fun H _ =>
        prEvent_bind_mono' _ _ _ fun chal _ =>
        prEvent_bind_mono' _ _ _ fun k _ =>
        prEvent_bind_mono' _ _ _ fun a _ =>
        prEvent_bind_mono' _ _ _ fun ss _ =>
        prEvent_bind_mono' _ _ _ fun μs _ =>
        prEvent_mono _ _ _ fun rows h =>
          idealWinWith_changedMessage_cover c H chal k a _ h.1 h.2
    exact hmono.trans (by simpa only [mAll, prEvent_norm] using hor)
  calc
    _ ≤ idealPatchedAdvWith c changedMessageRule act sched adv +
          saltError Qc E (Fintype.card S) := h1
    _ ≤ (C * Γ * Malleable.advantage c.base (c.simReduction sim adv) +
          Malleable.advantage c.base (c.botReduction adv) + (Qc + 1) * α) +
          saltError Qc E (Fintype.card S) := by
        gcongr
        exact hcover.trans (add_le_add h2 h3)
    _ = _ := by ring

/-- **Workstream W2 — Theorem B (Combinator)**: `UnforgeableTwoLevelCapStmt`,
    specializing Theorem A to `EpochSchedule.capped hB idx T`. -/
theorem unforgeable_twoLevel_cap_core
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {B : Nat} (hB : 0 < B) (idx : Fin B ↪ L) (T : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (Qc : Nat) (adv : Adversary X V P M (S × L) W G)
    (hCouple : CoupleChangedStmt c act (EpochSchedule.capped hB idx T) Qc adv)
    (hStep3 : ∀ H k (a : Tree X V M (S × L) W G) r,
      Step3ChangedStmt c act (EpochSchedule.capped hB idx T) α H k a Qc r) :
    UnforgeableTwoLevelCapStmt c act hB idx T sim α Γ C Qc adv := by
  intro hact hα hΓ hratio hadv
  exact unforgeable_twoLevel_core c act (EpochSchedule.capped hB idx T) B sim α Γ C Qc adv
    hCouple hStep3 hact (fun e => Nat.min_le_left B (T - e.val * B)) hα hΓ hratio hadv

/-- **Workstream W2 — Resource Corollary (Combinator)**: `UnforgeableTwoLevelResourcesStmt`,
    combining Theorem A with `simReduction_within` and `botReduction_within`. -/
theorem unforgeable_twoLevel_resources_core
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) (B : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (baseBound : Nat → ℝ≥0∞) (Qc Qh Qs : Nat)
    (adv : Adversary X V P M (S × L) W G)
    (hCouple : CoupleChangedStmt c act sched Qc adv)
    (hStep3 : ∀ H k (a : Tree X V M (S × L) W G) r, Step3ChangedStmt c act sched α H k a Qc r) :
    UnforgeableTwoLevelResourcesStmt c act sched B sim α Γ C baseBound Qc Qh Qs adv := by
  intro hact hsize hα hΓ hratio hbase hadv hQh hQs
  have hmain := unforgeable_twoLevel_core c act sched B sim α Γ C Qc adv hCouple hStep3
    hact hsize hα hΓ hratio hadv
  have hB1 : Malleable.advantage c.base (c.simReduction sim adv) ≤ baseBound (Qh + Qs) :=
    hbase (Qh + Qs) (c.simReduction sim adv) (c.simReduction_within sim adv Qh Qs hQh hQs)
  have hB2 : Malleable.advantage c.base (c.botReduction adv) ≤ baseBound Qh :=
    hbase Qh (c.botReduction adv) (c.botReduction_within adv Qh hQh)
  exact hmain.trans (by gcongr)

/-- **Workstream W2 — Theorem C (Combinator)**: `StrongUnforgeableTwoLevelStmt`,
    parameterized by W1's `CoupleChangedLabelStmt` and `Step3ChangedLabelStmt`. -/
theorem strong_unforgeable_twoLevel_core
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) (B : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C pMax : ℝ≥0∞)
    (Qc : Nat) (adv : Adversary X V P M (S × L) W G)
    (hCouple : CoupleChangedLabelStmt c act sched Qc adv)
    (hStep3 : Step3ChangedLabelStmt c act sched α pMax Qc adv) :
    StrongUnforgeableTwoLevelStmt c act sched B sim α Γ C pMax Qc adv := by
  intro hact hsize hα hΓ hratio hpMax hpMax_lt hadv
  have h1 := hCouple hadv
  have h2 := step2_twoLevel c act sched B sim Γ C adv hact hsize hΓ hratio
  have h3 := hStep3 hact hα hpMax hpMax_lt hadv
  have hcover :
      idealPatchedAdvWith c changedLabelRule act sched adv ≤
      Pr{let H ← $ᵗ (X → V)
         let chal ← $ᵗ (M × (S × L) → W)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r] +
      idealVariantChangedLabelAdv c act sched adv := by
    let mAll : ProbComp ((X → V) × (M × (S × L) → W) × K × Tree X V M (S × L) W G ×
        (Fin E → S) × (Fin E → L) × (Fin E → L → W)) := do
      let H ← $ᵗ (X → V); let chal ← $ᵗ (M × (S × L) → W)
      let k ← c.base.keygen H; let a ← adv (c.base.pk k)
      let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
      pure (H, chal, k, a, ss, μs, rows)
    have hor := prEvent_or_le mAll
      (fun z => let r := idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2
        badHEpoch c z.1 z.2.1 z.2.2.1 z.2.2.2.1 r ∧ outcomeSaltFresh z.1 z.2.1 z.2.2.2.1 r)
      (fun z => varWinChangedLabel c z.1 z.2.1 z.2.2.1 z.2.2.2.1
        (idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2))
    have hmono : idealPatchedAdvWith c changedLabelRule act sched adv ≤
        Pr{let z ← mAll}[
          (let r := idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2
           badHEpoch c z.1 z.2.1 z.2.2.1 z.2.2.2.1 r ∧ outcomeSaltFresh z.1 z.2.1 z.2.2.2.1 r) ∨
          varWinChangedLabel c z.1 z.2.1 z.2.2.1 z.2.2.2.1
            (idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)] := by
      unfold idealPatchedAdvWith
      simp only [mAll, prEvent_norm]
      refine prEvent_bind_mono' _ _ _ fun H _ =>
        prEvent_bind_mono' _ _ _ fun chal _ =>
        prEvent_bind_mono' _ _ _ fun k _ =>
        prEvent_bind_mono' _ _ _ fun a _ =>
        prEvent_bind_mono' _ _ _ fun ss _ =>
        prEvent_bind_mono' _ _ _ fun μs _ =>
        prEvent_mono _ _ _ fun rows h =>
          idealWinWith_changedLabel_cover c H chal k a _ h.1 h.2
    exact hmono.trans (by simpa only [mAll, idealVariantChangedLabelAdv, prEvent_norm] using hor)
  calc
    _ ≤ idealPatchedAdvWith c changedLabelRule act sched adv +
          saltError (Qc + 1) E (Fintype.card S) := h1
    _ ≤ (C * Γ * Malleable.advantage c.base (c.simReduction sim adv) +
          Malleable.advantage c.base (c.botReduction adv) + (Qc + 1) * (α / (1 - pMax))) +
          saltError (Qc + 1) E (Fintype.card S) := by
        gcongr
        exact hcover.trans (add_le_add h2 h3)
    _ = _ := by ring

/-- **Workstream W2 — Winner-Mask Leakage (Uniform Width Combinator)**:
    `UnforgeableTwoLevelMaskLeakStmt`, parameterized by W1's `CoupleMaskLeakStmt` and
    `Step3MaskLeakStmt`. -/
theorem unforgeable_twoLevel_maskLeak_core
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} [NeZero b] (idx : Fin b ↪ L) (E : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (Qc : Nat) (adv : MaskAdversary X V P M S L W G)
    (hCouple : CoupleMaskLeakStmt c act (EpochSchedule.uniform idx E) Qc adv)
    (hStep3 : ∀ H k (a : MaskTree X V M S L W G) r,
      Step3MaskLeakStmt c act (EpochSchedule.uniform idx E) α H k a Qc r) :
    UnforgeableTwoLevelMaskLeakStmt c act idx E sim α Γ C Qc adv := by
  intro hact hα hΓ hratio hadv
  set sched := EpochSchedule.uniform idx E
  have h1 := hCouple hadv
  have h2 := step2_maskLeak c act idx E sim Γ C adv hact hΓ hratio
  have h3 :
      Pr{let H ← $ᵗ (X → V)
         let chal ← $ᵗ (M × (S × L) → W)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        varWinMask c H chal k a (idealEpochs c act sched H k ss μs rows)] ≤
      (Qc + 1) * α := by
    have hmove :
        Pr{let H ← $ᵗ (X → V)
           let chal ← $ᵗ (M × (S × L) → W)
           let k ← c.base.keygen H
           let a ← adv (c.base.pk k)
           let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
          varWinMask c H chal k a (idealEpochs c act sched H k ss μs rows)] =
        Pr{let H ← $ᵗ (X → V)
           let k ← c.base.keygen H
           let a ← adv (c.base.pk k)
           let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
           let chal ← $ᵗ (M × (S × L) → W)}[
          varWinMask c H chal k a (idealEpochs c act sched H k ss μs rows)] := by
      refine prEvent_bind_congr' ($ᵗ (X → V)) _ _ fun H => ?_
      have h := prEvent_swap ($ᵗ (M × (S × L) → W))
        (do let k ← c.base.keygen H; let a ← adv (c.base.pk k)
            let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
            pure (k, a, ss, μs, rows))
        (fun chal z => pure (varWinMask c H chal z.1 z.2.1
          (idealEpochs c act sched H z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
      simpa only [prEvent_norm] using h
    rw [hmove]
    refine prEvent_bind_le' _ _ _ fun H _ =>
      prEvent_bind_le' _ _ _ fun k hk =>
      prEvent_bind_le' _ _ _ fun a ha =>
      prEvent_bind_le' _ _ _ fun ss _ =>
      prEvent_bind_le' _ _ _ fun μs _ =>
      prEvent_bind_le' _ _ _ fun rows _ => ?_
    exact hStep3 H k a (idealEpochs c act sched H k ss μs rows) hα hk
      (step2_idealEpochs_honest c act sched H k ss μs rows) (hadv (c.base.pk k) a ha)
  have hcover :
      idealPatchedMaskAdv c act sched adv ≤
      Pr{let H ← $ᵗ (X → V)
         let chal ← $ᵗ (M × (S × L) → W)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r] +
      Pr{let H ← $ᵗ (X → V)
         let chal ← $ᵗ (M × (S × L) → W)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        varWinMask c H chal k a (idealEpochs c act sched H k ss μs rows)] := by
    let mAll : ProbComp ((X → V) × (M × (S × L) → W) × K × MaskTree X V M S L W G ×
        (Fin E → S) × (Fin E → L) × (Fin E → L → W)) := do
      let H ← $ᵗ (X → V); let chal ← $ᵗ (M × (S × L) → W)
      let k ← c.base.keygen H; let a ← adv (c.base.pk k)
      let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
      pure (H, chal, k, a, ss, μs, rows)
    have hor := prEvent_or_le mAll
      (fun z => let r := idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2
        badHMask c z.1 z.2.1 z.2.2.1 z.2.2.2.1 r ∧ outcomeSaltFreshMask z.1 z.2.1 z.2.2.2.1 r)
      (fun z => varWinMask c z.1 z.2.1 z.2.2.1 z.2.2.2.1
        (idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2))
    have hmono : idealPatchedMaskAdv c act sched adv ≤
        Pr{let z ← mAll}[
          (let r := idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2
           badHMask c z.1 z.2.1 z.2.2.1 z.2.2.2.1 r ∧ outcomeSaltFreshMask z.1 z.2.1 z.2.2.2.1 r) ∨
          varWinMask c z.1 z.2.1 z.2.2.1 z.2.2.2.1
            (idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)] := by
      unfold idealPatchedMaskAdv
      simp only [mAll, prEvent_norm]
      refine prEvent_bind_mono' _ _ _ fun H _ =>
        prEvent_bind_mono' _ _ _ fun chal _ =>
        prEvent_bind_mono' _ _ _ fun k _ =>
        prEvent_bind_mono' _ _ _ fun a _ =>
        prEvent_bind_mono' _ _ _ fun ss _ =>
        prEvent_bind_mono' _ _ _ fun μs _ =>
        prEvent_mono _ _ _ fun rows h =>
          core_idealWinMask_cover c H chal k a _ h.1 h.2
    exact hmono.trans (by simpa only [mAll, prEvent_norm] using hor)
  calc
    _ ≤ idealPatchedMaskAdv c act sched adv + saltError Qc E (Fintype.card S) := h1
    _ ≤ (C * Γ * Malleable.advantage c.base (simReductionMask c act idx sim adv) +
          Malleable.advantage c.base (botReductionMask c adv) + (Qc + 1) * α) +
          saltError Qc E (Fintype.card S) := by
        gcongr
        exact hcover.trans (add_le_add h2 h3)
    _ = _ := by ring

/-- **Workstream W2 — Winner-Mask Leakage (Capped Partial Last Epoch Combinator)**:
    `UnforgeableTwoLevelMaskLeakCapStmt`, parameterized by W1's `CoupleMaskLeakStmt` and
    `Step3MaskLeakStmt`. -/
theorem unforgeable_twoLevel_maskLeak_cap_core
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {B : Nat} (hB : 0 < B) [NeZero B] (idx : Fin B ↪ L)
    (T : Nat) (_hT : 0 < T) [NeZero (EpochSchedule.tailWidth B T)]
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (Qc : Nat) (adv : MaskAdversary X V P M S L W G)
    (hCouple : CoupleMaskLeakStmt c act (EpochSchedule.capped hB idx T) Qc adv)
    (hStep3 : ∀ H k (a : MaskTree X V M S L W G) r,
      Step3MaskLeakStmt c act (EpochSchedule.capped hB idx T) α H k a Qc r) :
    UnforgeableTwoLevelMaskLeakCapStmt c act hB idx T _hT sim α Γ C Qc adv := by
  intro hact hα hΓ hratio hadv
  set E := (T + B - 1) / B
  set sched := EpochSchedule.capped hB idx T
  have h1 := hCouple hadv
  have h2 := step2_maskLeak_cap c act hB idx T _hT sim Γ C adv hact hΓ hratio
  have h3 :
      Pr{let H ← $ᵗ (X → V)
         let chal ← $ᵗ (M × (S × L) → W)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        varWinMask c H chal k a (idealEpochs c act sched H k ss μs rows)] ≤
      (Qc + 1) * α := by
    have hmove :
        Pr{let H ← $ᵗ (X → V)
           let chal ← $ᵗ (M × (S × L) → W)
           let k ← c.base.keygen H
           let a ← adv (c.base.pk k)
           let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
          varWinMask c H chal k a (idealEpochs c act sched H k ss μs rows)] =
        Pr{let H ← $ᵗ (X → V)
           let k ← c.base.keygen H
           let a ← adv (c.base.pk k)
           let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
           let chal ← $ᵗ (M × (S × L) → W)}[
          varWinMask c H chal k a (idealEpochs c act sched H k ss μs rows)] := by
      refine prEvent_bind_congr' ($ᵗ (X → V)) _ _ fun H => ?_
      have h := prEvent_swap ($ᵗ (M × (S × L) → W))
        (do let k ← c.base.keygen H; let a ← adv (c.base.pk k)
            let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
            pure (k, a, ss, μs, rows))
        (fun chal z => pure (varWinMask c H chal z.1 z.2.1
          (idealEpochs c act sched H z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))
      simpa only [prEvent_norm] using h
    rw [hmove]
    refine prEvent_bind_le' _ _ _ fun H _ =>
      prEvent_bind_le' _ _ _ fun k hk =>
      prEvent_bind_le' _ _ _ fun a ha =>
      prEvent_bind_le' _ _ _ fun ss _ =>
      prEvent_bind_le' _ _ _ fun μs _ =>
      prEvent_bind_le' _ _ _ fun rows _ => ?_
    exact hStep3 H k a (idealEpochs c act sched H k ss μs rows) hα hk
      (step2_idealEpochs_honest c act sched H k ss μs rows) (hadv (c.base.pk k) a ha)
  have hcover :
      idealPatchedMaskAdv c act sched adv ≤
      Pr{let H ← $ᵗ (X → V)
         let chal ← $ᵗ (M × (S × L) → W)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r] +
      Pr{let H ← $ᵗ (X → V)
         let chal ← $ᵗ (M × (S × L) → W)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
        varWinMask c H chal k a (idealEpochs c act sched H k ss μs rows)] := by
    let mAll : ProbComp ((X → V) × (M × (S × L) → W) × K × MaskTree X V M S L W G ×
        (Fin E → S) × (Fin E → L) × (Fin E → L → W)) := do
      let H ← $ᵗ (X → V); let chal ← $ᵗ (M × (S × L) → W)
      let k ← c.base.keygen H; let a ← adv (c.base.pk k)
      let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
      pure (H, chal, k, a, ss, μs, rows)
    have hor := prEvent_or_le mAll
      (fun z => let r := idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2
        badHMask c z.1 z.2.1 z.2.2.1 z.2.2.2.1 r ∧ outcomeSaltFreshMask z.1 z.2.1 z.2.2.2.1 r)
      (fun z => varWinMask c z.1 z.2.1 z.2.2.1 z.2.2.2.1
        (idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2))
    have hmono : idealPatchedMaskAdv c act sched adv ≤
        Pr{let z ← mAll}[
          (let r := idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2
           badHMask c z.1 z.2.1 z.2.2.1 z.2.2.2.1 r ∧ outcomeSaltFreshMask z.1 z.2.1 z.2.2.2.1 r) ∨
          varWinMask c z.1 z.2.1 z.2.2.1 z.2.2.2.1
            (idealEpochs c act sched z.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)] := by
      unfold idealPatchedMaskAdv
      simp only [mAll, prEvent_norm]
      refine prEvent_bind_mono' _ _ _ fun H _ =>
        prEvent_bind_mono' _ _ _ fun chal _ =>
        prEvent_bind_mono' _ _ _ fun k _ =>
        prEvent_bind_mono' _ _ _ fun a _ =>
        prEvent_bind_mono' _ _ _ fun ss _ =>
        prEvent_bind_mono' _ _ _ fun μs _ =>
        prEvent_mono _ _ _ fun rows h =>
          core_idealWinMask_cover c H chal k a _ h.1 h.2
    exact hmono.trans (by simpa only [mAll, prEvent_norm] using hor)
  calc
    _ ≤ idealPatchedMaskAdv c act sched adv + saltError Qc E (Fintype.card S) := h1
    _ ≤ (C * Γ * (Malleable.advantage c.base (simReductionMask c act idx sim adv) +
                  Malleable.advantage c.base
                    (simReductionMask c act (EpochSchedule.tailIndex hB idx T) sim adv)) +
          Malleable.advantage c.base (botReductionMask c adv) + (Qc + 1) * α) +
          saltError Qc E (Fintype.card S) := by
        gcongr
        exact hcover.trans (add_le_add h2 h3)
    _ = _ := by ring

end MainCombinators

end Introspection.Script.TwoLevel
