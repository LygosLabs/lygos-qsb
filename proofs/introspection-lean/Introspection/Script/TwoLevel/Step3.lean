import Introspection.Script.TwoLevel.Basic
import Introspection.Script.Step3

/-! Step 3 variant-forgery bounds for `two-level` signing (Workstream W1):
    proves `Step3ChangedStmt`, `Step3MaskLeakStmt`, and `Step3ChangedLabelStmt`. -/

namespace Introspection.Script.TwoLevel
open OracleComp OracleSpec Malleable Introspection.Script
open scoped ENNReal

variable {X V K P N S_sig M S L W G : Type} {t E : Nat}

/-! ## Step 3 for Changed-Message and Winner-Mask Leakage -/

section FixedOutcomeStep3

/-- Pointwise value transformation corresponding to `patchEpoch chal m r`. -/
def patchEpochVal [DecidableEq M] [DecidableEq S] {sched : EpochSchedule L E}
    (m : M) (r : Option (EpochWin S L W G sched)) (l : M × (S × L)) (u : W) : W :=
  patchEpoch (fun _ => u) m r l

theorem patchEpoch_eq_patchEpochVal [DecidableEq M] [DecidableEq S] {sched : EpochSchedule L E}
    (chal : M × (S × L) → W) (m : M) (r : Option (EpochWin S L W G sched)) :
    patchEpoch chal m r = fun l => patchEpochVal m r l (chal l) := by
  funext l
  rcases r with _ | w
  · rfl
  · simp only [patchEpochVal, patchEpoch]

/-- Ideal-game query program for a standard adversary tree and fixed epoch outcome `r`. -/
def programEpoch [DecidableEq M] [DecidableEq S] {sched : EpochSchedule L E}
    (H : X → V) (r : Option (EpochWin S L W G sched))
    (a : Tree X V M (S × L) W G) : OracleComp ((M × (S × L)) →ₒ W) Unit :=
  a.prog H (fun _ u => u) fun
    | .output m ρ _ => finalRead (m, ρ)
    | .request m next =>
      (next (EpochWin.pub r)).prog H (patchEpochVal m r) fun out => finalRead (out.1, out.2.1)

theorem programEpoch_budget [DecidableEq M] [DecidableEq S] {sched : EpochSchedule L E}
    (H : X → V) (r : Option (EpochWin S L W G sched))
    (a : Tree X V M (S × L) W G) (q : Nat) (ha : a.Within q) :
    IsTotalQueryBound (programEpoch H r a) (q + 1) := by
  refine Strategy.prog_budget H _ _ Move.Within ?_ a q ha
  intro out q' hout
  cases out with
  | output m ρ g => exact finalRead_budget _ _
  | request m next =>
    exact Strategy.prog_budget H _ _ (fun _ _ => True) (fun _ _ _ => finalRead_budget _ _)
      _ _ (hout (EpochWin.pub r))

theorem programEpoch_log [DecidableEq M] [DecidableEq S] {sched : EpochSchedule L E}
    (H : X → V) (r : Option (EpochWin S L W G sched))
    (a : Tree X V M (S × L) W G) (chal : M × (S × L) → W) (m : M)
    (next : Option ((S × L) × G) → Strategy X V (M × (S × L)) W (M × (S × L) × G))
    (hp : a.run H chal = .request m next) :
    let out := (next (EpochWin.pub r)).run H (patchEpoch chal m r)
    (⟨(out.1, out.2.1), chal (out.1, out.2.1)⟩ : (_ : M × (S × L)) × W) ∈
      tableQueryLog (programEpoch H r a) chal := by
  intro out
  refine Strategy.prog_log H _ _ a chal _ ?_
  rw [hp]
  refine Strategy.prog_log H _ _ _ chal _ ?_
  rw [← patchEpoch_eq_patchEpochVal]
  simp only [finalRead, tableQueryLog_query_bind, tableQueryLog_pure, List.mem_cons_self, out]

/-- Step 3 for changed-message unforgeability on any fixed honest epoch outcome `r`. -/
theorem step3_changed
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) (sched : EpochSchedule L E)
    (α : ℝ≥0∞) (H : X → V) (k : K) (a : Tree X V M (S × L) W G)
    (Qc : Nat) (r : Option (EpochWin S L W G sched)) :
    Step3ChangedStmt c act sched α H k a Qc r := by
  intro hα hk hr ha
  rcases r with _ | w
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun chal h => ?_) zero_le
    unfold varWinChanged at h
    cases hp : a.run H chal with
    | output m ρ g => simp [hp] at h
    | request m next =>
      simp only [hp, releasedEpoch] at h
      rw [c.base.mall_empty] at h
      exact h.2.2.2
  · let bad (l : M × (S × L)) (chal : M × (S × L) → W) : Prop :=
      ∃ g, c.check (c.base.pk k) (chal l) g = true ∧
        c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
        c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full w.payload)
    have hbad (l : M × (S × L)) (chal : M × (S × L) → W) :
        Pr{let u ← $ᵗ W}[bad l (Function.update chal l u)] ≤ α := by
      simpa only [bad, Function.update_self] using hα H k hk w.payload ⟨w.challenge, hr.2.2.1⟩
    have upper := prEvent_tableQueryLog_bad_le (R := fun _ : M × (S × L) => W)
      (programEpoch H (some w) a) (Qc + 1) (programEpoch_budget H _ a Qc ha) bad α hbad
    refine le_trans ?_ (by simpa only [Nat.cast_add, Nat.cast_one] using upper)
    apply prEvent_mono
    intro chal h
    unfold varWinChanged at h
    cases hp : a.run H chal with
    | output m ρ g => simp [hp] at h
    | request m next =>
      simp only [hp, releasedEpoch] at h
      exact ⟨_, programEpoch_log H (some w) a chal m next hp, _, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Ideal-game query program for a winner-mask leakage adversary tree and fixed outcome `r`. -/
def programEpochMask [DecidableEq M] [DecidableEq S] {sched : EpochSchedule L E}
    (H : X → V) (r : Option (EpochWin S L W G sched))
    (a : MaskTree X V M S L W G) : OracleComp ((M × (S × L)) →ₒ W) Unit :=
  a.prog H (fun _ u => u) fun
    | .output m ρ _ => finalRead (m, ρ)
    | .request m next =>
      (next (EpochWin.pubWithMask r)).prog H (patchEpochVal m r) fun out =>
        finalRead (out.1, out.2.1)

theorem programEpochMask_budget [DecidableEq M] [DecidableEq S] {sched : EpochSchedule L E}
    (H : X → V) (r : Option (EpochWin S L W G sched))
    (a : MaskTree X V M S L W G) (q : Nat) (ha : a.Within q) :
    IsTotalQueryBound (programEpochMask H r a) (q + 1) := by
  refine Strategy.prog_budget H _ _ MaskMove.Within ?_ a q ha
  intro out q' hout
  cases out with
  | output m ρ g => exact finalRead_budget _ _
  | request m next =>
    exact Strategy.prog_budget H _ _ (fun _ _ => True) (fun _ _ _ => finalRead_budget _ _)
      _ _ (hout (EpochWin.pubWithMask r))

theorem programEpochMask_log [DecidableEq M] [DecidableEq S] {sched : EpochSchedule L E}
    (H : X → V) (r : Option (EpochWin S L W G sched))
    (a : MaskTree X V M S L W G) (chal : M × (S × L) → W) (m : M)
    (next : Option (((S × L) × G) × L) → Strategy X V (M × (S × L)) W (M × (S × L) × G))
    (hp : a.run H chal = .request m next) :
    let out := (next (EpochWin.pubWithMask r)).run H (patchEpoch chal m r)
    (⟨(out.1, out.2.1), chal (out.1, out.2.1)⟩ : (_ : M × (S × L)) × W) ∈
      tableQueryLog (programEpochMask H r a) chal := by
  intro out
  refine Strategy.prog_log H _ _ a chal _ ?_
  rw [hp]
  refine Strategy.prog_log H _ _ _ chal _ ?_
  rw [← patchEpoch_eq_patchEpochVal]
  simp only [finalRead, tableQueryLog_query_bind, tableQueryLog_pure, List.mem_cons_self, out]

/-- Step 3 for the separate winner-mask leakage game on any fixed honest epoch outcome `r`. -/
theorem step3_maskLeak
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) (sched : EpochSchedule L E)
    (α : ℝ≥0∞) (H : X → V) (k : K) (a : MaskTree X V M S L W G)
    (Qc : Nat) (r : Option (EpochWin S L W G sched)) :
    Step3MaskLeakStmt c act sched α H k a Qc r := by
  intro hα hk hr ha
  rcases r with _ | w
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun chal h => ?_) zero_le
    unfold varWinMask at h
    cases hp : a.run H chal with
    | output m ρ g => simp [hp] at h
    | request m next =>
      simp only [hp, releasedEpoch] at h
      rw [c.base.mall_empty] at h
      exact h.2.2.2
  · let bad (l : M × (S × L)) (chal : M × (S × L) → W) : Prop :=
      ∃ g, c.check (c.base.pk k) (chal l) g = true ∧
        c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
        c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full w.payload)
    have hbad (l : M × (S × L)) (chal : M × (S × L) → W) :
        Pr{let u ← $ᵗ W}[bad l (Function.update chal l u)] ≤ α := by
      simpa only [bad, Function.update_self] using hα H k hk w.payload ⟨w.challenge, hr.2.2.1⟩
    have upper := prEvent_tableQueryLog_bad_le (R := fun _ : M × (S × L) => W)
      (programEpochMask H (some w) a) (Qc + 1) (programEpochMask_budget H _ a Qc ha) bad α hbad
    refine le_trans ?_ (by simpa only [Nat.cast_add, Nat.cast_one] using upper)
    apply prEvent_mono
    intro chal h
    unfold varWinMask at h
    cases hp : a.run H chal with
    | output m ρ g => simp [hp] at h
    | request m next =>
      simp only [hp, releasedEpoch] at h
      exact ⟨_, programEpochMask_log H (some w) a chal m next hp, _, h.2.1, h.2.2.1, h.2.2.2⟩

end FixedOutcomeStep3

/-! ## Conditioned-Product Adaptive Query Bound (for Changed-Label Step 3) -/

section ConditionedFreshQuery

variable {D W' α : Type}

/-- Monotonicity of `IsTotalQueryBound` in the query budget. -/
theorem isTotalQueryBound_mono (oa : OracleComp (D →ₒ W') α) {n m : Nat}
    (hnm : n ≤ m) (hb : IsTotalQueryBound oa n) : IsTotalQueryBound oa m := by
  induction oa using OracleComp.inductionOn generalizing n m with
  | pure a => trivial
  | query_bind t k ih =>
    obtain ⟨hn, hk⟩ := isTotalQueryBound_query_bind_iff.mp hb
    rw [isTotalQueryBound_query_bind_iff]
    exact ⟨by omega, fun u => ih u (by omega) (hk u)⟩

variable [DecidableEq D]

/-- Every uncached coordinate of `g` satisfies its per-coordinate conditioning predicate `good`. -/
def allGood (good : D → W' → Prop) (cache : (D →ₒ W').QueryCache) (g : D → W') : Prop :=
  ∀ d : D, cache d = none → good d (g d)

/-- Every uncached coordinate other than `t` satisfies `good`. -/
def allGoodExcept (good : D → W' → Prop) (cache : (D →ₒ W').QueryCache) (t : D)
    (g : D → W') : Prop :=
  ∀ d : D, d ≠ t → cache d = none → good d (g d)

theorem allGood_cacheQuery_iff (good : D → W' → Prop) (cache : (D →ₒ W').QueryCache)
    (t : D) (u : W') (g : D → W') :
    allGood good (cache.cacheQuery t u) g ↔ allGoodExcept good cache t g := by
  constructor
  · intro h d hdt hcd
    exact h d (by rw [QueryCache.cacheQuery_of_ne _ _ hdt]; exact hcd)
  · intro h d hd
    by_cases hdt : d = t
    · subst hdt
      simp at hd
    · rw [QueryCache.cacheQuery_of_ne _ _ hdt] at hd
      exact h d hdt hd

theorem allGood_update_iff (good : D → W' → Prop) (cache : (D →ₒ W').QueryCache)
    (t : D) (hc : cache t = none) (u : W') (g : D → W') :
    allGood good cache (Function.update g t u) ↔
      good t u ∧ allGoodExcept good cache t g := by
  constructor
  · intro h
    refine ⟨?_, fun d hdt hcd => ?_⟩
    · simpa using h t hc
    · simpa [Function.update_of_ne hdt] using h d hcd
  · rintro ⟨htu, hrest⟩ d hcd
    by_cases hdt : d = t
    · subst hdt; simpa using htu
    · rw [Function.update_of_ne hdt]; exact hrest d hdt hcd

variable [Finite D] [SampleableType W'] [SampleableType (D → W')]

/-- Total mass of the uncached-cell conditioning event. -/
noncomputable def goodMass (good : D → W' → Prop) (cache : (D →ₒ W').QueryCache) : ℝ≥0∞ :=
  Pr{let g ← $ᵗ (D → W')}[allGood good cache g]

theorem goodMass_split (good : D → W' → Prop) (cache : (D →ₒ W').QueryCache)
    (t : D) (hc : cache t = none) :
    goodMass good cache =
      Pr{let u ← $ᵗ W'}[good t u] * Pr{let g ← $ᵗ (D → W')}[allGoodExcept good cache t g] := by
  unfold goodMass
  rw [prEvent_uniformTable_update (R := fun _ => W') t (allGood good cache)]
  simp_rw [allGood_update_iff good cache t hc]
  exact prEvent_bind_bind_and ($ᵗ W') ($ᵗ (D → W')) (good t) (allGoodExcept good cache t)

/-- Adaptive `n`-query bound under independent per-coordinate conditioning `good`:
    if every cell `t` satisfies `Pr[good t u ∧ bad u] ≤ Pr[good t u] * β`, then encountering
    an initially uncached bad coordinate while satisfying `allGood` has mass at most
    `goodMass cache * (n * β)`. -/
theorem prEvent_freshBadQuery_good_le (oa : OracleComp (D →ₒ W') α) (n : ℕ)
    (hbound : IsTotalQueryBound oa n) (cache : (D →ₒ W').QueryCache)
    (good : D → W' → Prop) (bad : W' → Prop) (β : ℝ≥0∞)
    (hbad : ∀ t : D, Pr{let u ← $ᵗ W'}[good t u ∧ bad u] ≤ Pr{let u ← $ᵗ W'}[good t u] * β) :
    Pr{let g ← $ᵗ (D → W')}[
      allGood good cache g ∧ freshBadQuery oa cache g (fun t g' => bad (g' t))] ≤
      goodMass good cache * ((n : ℝ≥0∞) * β) := by
  induction oa using OracleComp.inductionOn generalizing n cache with
  | pure a =>
    simp [freshBadQuery]
  | query_bind t k ih =>
    obtain ⟨hn, hk⟩ := isTotalQueryBound_query_bind_iff.mp hbound
    cases hc : cache t with
    | some u =>
      simp_rw [freshBadQuery_query_bind_of_some t k cache _ _ hc]
      refine (ih u (n - 1) (hk u) cache).trans ?_
      gcongr
      exact Nat.sub_le n 1
    | none =>
      simp_rw [freshBadQuery_query_bind_of_none t k cache _ _ hc]
      have hsplit :
          Pr{let g ← $ᵗ (D → W')}[
            allGood good cache g ∧
            (bad (completeTable cache g t) ∨
             freshBadQuery (k (completeTable cache g t))
               (cache.cacheQuery t (completeTable cache g t)) g (fun d g' => bad (g' d)))] ≤
          Pr{let g ← $ᵗ (D → W')}[allGood good cache g ∧ bad (completeTable cache g t)] +
          Pr{let g ← $ᵗ (D → W')}[
            allGood good cache g ∧
            freshBadQuery (k (completeTable cache g t))
              (cache.cacheQuery t (completeTable cache g t)) g (fun d g' => bad (g' d))] := by
        refine (prEvent_mono _ _ _ fun g h => ?_).trans (prEvent_or_le _ _ _)
        rcases h.2 with h1 | h2
        · exact Or.inl ⟨h.1, h1⟩
        · exact Or.inr ⟨h.1, h2⟩
      have hfirst :
          Pr{let g ← $ᵗ (D → W')}[allGood good cache g ∧ bad (completeTable cache g t)] ≤
            goodMass good cache * β := by
        rw [prEvent_uniformTable_update (R := fun _ => W') t]
        have hiff (u : W') (g : D → W') :
            (allGood good cache (Function.update g t u) ∧
              bad (completeTable cache (Function.update g t u) t)) ↔
            (good t u ∧ bad u) ∧ allGoodExcept good cache t g := by
          have hct : completeTable cache (Function.update g t u) t = u := by
            simp [completeTable, hc]
          rw [hct, allGood_update_iff good cache t hc]
          tauto
        simp_rw [hiff]
        rw [prEvent_bind_bind_and ($ᵗ W') ($ᵗ (D → W'))
          (fun u => good t u ∧ bad u) (allGoodExcept good cache t)]
        rw [goodMass_split good cache t hc]
        calc
          _ ≤ (Pr{let u ← $ᵗ W'}[good t u] * β) *
              Pr{let g ← $ᵗ (D → W')}[allGoodExcept good cache t g] := by
            gcongr
            exact hbad t
          _ = (Pr{let u ← $ᵗ W'}[good t u] *
              Pr{let g ← $ᵗ (D → W')}[allGoodExcept good cache t g]) * β := by ring
      have hrest :
          Pr{let g ← $ᵗ (D → W')}[
            allGood good cache g ∧
            freshBadQuery (k (completeTable cache g t))
              (cache.cacheQuery t (completeTable cache g t)) g (fun d g' => bad (g' d))] ≤
            goodMass good cache * (((n - 1 : ℕ) : ℝ≥0∞) * β) := by
        rw [prEvent_uniformTable_update (R := fun _ => W') t]
        have hiff (u : W') (g : D → W') :
            (allGood good cache (Function.update g t u) ∧
              freshBadQuery (k (completeTable cache (Function.update g t u) t))
                (cache.cacheQuery t (completeTable cache (Function.update g t u) t))
                (Function.update g t u) (fun d g' => bad (g' d))) ↔
            (good t u ∧
              (allGood good (cache.cacheQuery t u) g ∧
                freshBadQuery (k u) (cache.cacheQuery t u) g (fun d g' => bad (g' d)))) := by
          have hct : completeTable cache (Function.update g t u) t = u := by
            simp [completeTable, hc]
          rw [hct, allGood_update_iff good cache t hc, allGood_cacheQuery_iff,
            freshBadQuery_update_of_some _ _ _ _ (QueryCache.cacheQuery_self _ _ _)]
          tauto
        simp_rw [hiff]
        set M_rest : ℝ≥0∞ :=
          Pr{let g ← $ᵗ (D → W')}[allGoodExcept good cache t g] * (((n - 1 : ℕ) : ℝ≥0∞) * β)
        have hstep (u : W') :
            Pr{let g ← $ᵗ (D → W')}[
              good t u ∧
              (allGood good (cache.cacheQuery t u) g ∧
                freshBadQuery (k u) (cache.cacheQuery t u) g (fun d g' => bad (g' d)))] ≤
              M_rest * prEvent (pure (good t u) : ProbComp Prop) := by
          by_cases hgu : good t u
          · have hih := ih u (n - 1) (hk u) (cache.cacheQuery t u)
            have hmass : goodMass good (cache.cacheQuery t u) =
                Pr{let g ← $ᵗ (D → W')}[allGoodExcept good cache t g] :=
              prEvent_congr _ _ _ fun g => allGood_cacheQuery_iff good cache t u g
            rw [hmass] at hih
            have hpu : prEvent (pure (good t u) : ProbComp Prop) = 1 := by
              simp [hgu]
            rw [hpu, mul_one]
            refine (prEvent_mono _ _ _ fun g h => h.2).trans hih
          · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun g h => hgu h.1) zero_le
        have havg := prEvent_bind_le_const_mul ($ᵗ W')
          (fun u => (fun g => good t u ∧
            (allGood good (cache.cacheQuery t u) g ∧
              freshBadQuery (k u) (cache.cacheQuery t u) g (fun d g' => bad (g' d)))) <$>
            ($ᵗ (D → W')))
          (fun u => pure (good t u)) M_rest (fun u _ => by simpa only [prEvent_norm] using hstep u)
        rw [goodMass_split good cache t hc]
        calc
          _ ≤ M_rest * Pr{let u ← $ᵗ W'}[good t u] := by
            simpa only [prEvent_norm] using havg
          _ = (Pr{let u ← $ᵗ W'}[good t u] *
              Pr{let g ← $ᵗ (D → W')}[allGoodExcept good cache t g]) *
              (((n - 1 : ℕ) : ℝ≥0∞) * β) := by
            simp only [M_rest]
            ring
      calc
        _ ≤ goodMass good cache * β + goodMass good cache * (((n - 1 : ℕ) : ℝ≥0∞) * β) :=
          hsplit.trans (add_le_add hfirst hrest)
        _ = goodMass good cache * (((1 + (n - 1) : ℕ) : ℝ≥0∞) * β) := by
          push_cast
          ring
        _ = goodMass good cache * ((n : ℝ≥0∞) * β) := by
          congr 2
          norm_cast
          omega

/-- Empty-cache specialization of `prEvent_freshBadQuery_good_le`. -/
theorem prEvent_tableQueryLog_good_bad_le (oa : OracleComp (D →ₒ W') α) (n : ℕ)
    (hbound : IsTotalQueryBound oa n)
    (good : D → W' → Prop) (bad : W' → Prop) (β : ℝ≥0∞)
    (hbad : ∀ t : D, Pr{let u ← $ᵗ W'}[good t u ∧ bad u] ≤ Pr{let u ← $ᵗ W'}[good t u] * β) :
    Pr{let g ← $ᵗ (D → W')}[
      (∀ d : D, good d (g d)) ∧ ∃ q ∈ tableQueryLog oa g, bad (g q.1)] ≤
      Pr{let g ← $ᵗ (D → W')}[∀ d : D, good d (g d)] * ((n : ℝ≥0∞) * β) := by
  have h := prEvent_freshBadQuery_good_le oa n hbound ∅ good bad β hbad
  have hall (g : D → W') : allGood good ∅ g ↔ ∀ d : D, good d (g d) := by
    simp [allGood]
  have hgm : goodMass good ∅ = Pr{let g ← $ᵗ (D → W')}[∀ d : D, good d (g d)] := by
    unfold goodMass
    exact prEvent_congr _ _ _ hall
  rw [hgm] at h
  have hcongr := prEvent_congr ($ᵗ (D → W'))
    (fun g => (∀ d : D, good d (g d)) ∧ ∃ q ∈ tableQueryLog oa g, bad (g q.1))
    (fun g => allGood good ∅ g ∧ freshBadQuery oa ∅ g (fun t g' => bad (g' t)))
    (fun g => by simp [hall, freshBadQuery, completeTable_empty])
  exact hcongr.le.trans h

end ConditionedFreshQuery

/-! ## Step 3 for Changed-Label Unforgeability -/

section ChangedLabelStep3

/-- Convert a strategy over `L₁` into an oracle program over `D` using a router that either
    forwards a query to `D` (`Sum.inl d`) or answers it directly with a constant (`Sum.inr w`)
    at zero query cost. -/
def progOpt {L₁ D W' α β : Type} (H : X → V)
    (route : L₁ → D ⊕ W')
    (leaf : α → OracleComp (D →ₒ W') β) :
    Strategy X V L₁ W' α → OracleComp (D →ₒ W') β
  | .done out => leaf out
  | .chal l next =>
    match route l with
    | .inl d => do
      let u ← (D →ₒ W').query d
      progOpt H route leaf (next u)
    | .inr w => progOpt H route leaf (next w)
  | .hash x next => progOpt H route leaf (next (H x))

/-- Effective table seen by `progOpt`. -/
def evalRoute {L₁ D W' : Type} (route : L₁ → D ⊕ W') (tbl : D → W') (l : L₁) : W' :=
  match route l with
  | .inl d => tbl d
  | .inr w => w

theorem progOpt_budget {L₁ D W' α β : Type} (H : X → V)
    (route : L₁ → D ⊕ W') (leaf : α → OracleComp (D →ₒ W') β) (ok : α → Nat → Prop)
    (hleaf : ∀ out q, ok out q → IsTotalQueryBound (leaf out) (q + 1))
    (s : Strategy X V L₁ W' α) (q : Nat) (h : s.Within ok q) :
    IsTotalQueryBound (progOpt H route leaf s) (q + 1) := by
  induction h with
  | done out q hl => exact hleaf out q hl
  | chal l next q _ ih =>
    simp only [progOpt]
    cases route l with
    | inl d =>
      rw [isTotalQueryBound_query_bind_iff]
      exact ⟨by omega, fun u => ih u⟩
    | inr w =>
      exact isTotalQueryBound_mono _ (by omega) (ih w)
  | hash x next q _ ih => exact ih (H x)

theorem progOpt_log {L₁ D W' α β : Type} (H : X → V)
    (route : L₁ → D ⊕ W') (leaf : α → OracleComp (D →ₒ W') β)
    (s : Strategy X V L₁ W' α) (tbl : D → W') (q : (_ : D) × W')
    (hq : q ∈ tableQueryLog (leaf (s.run H (evalRoute route tbl))) tbl) :
    q ∈ tableQueryLog (progOpt H route leaf s) tbl := by
  induction s with
  | done out => exact hq
  | chal l next ih =>
    simp only [progOpt]
    cases hrl : route l with
    | inl d =>
      simp only [tableQueryLog_query_bind]
      exact List.mem_cons_of_mem _ (ih _ (by simpa [Strategy.run, evalRoute, hrl] using hq))
    | inr w =>
      exact ih _ (by simpa [Strategy.run, evalRoute, hrl] using hq)
  | hash x next ih => exact ih _ hq

/-- Phase-2 query router for changed-label Step 3 over `D := (M × (S × L)) ⊕ L`:
    `(m, (s*, lt*))` returns fixed `w*` (0 queries); other locktimes in `(m, s*)` query `Sum.inr lt`;
    all other labels query `Sum.inl l`. -/
def changedLabelRoute [DecidableEq M] [DecidableEq S] [DecidableEq L]
    (m : M) (sStar : S) (ltStar : L) (wStar : W) (l : M × (S × L)) :
    ((M × (S × L)) ⊕ L) ⊕ W :=
  if l.1 = m ∧ l.2.1 = sStar then
    if l.2.2 = ltStar then Sum.inr wStar else Sum.inl (Sum.inr l.2.2)
  else Sum.inl (Sum.inl l)

theorem evalRoute_changedLabelRoute [DecidableEq M] [DecidableEq S] [DecidableEq L]
    {sched : EpochSchedule L E}
    (m : M) (eStar : Fin E) (jStar : Fin (sched.size eStar))
    (sStar : S) (μStar ltStar : L) (gStar : G) (wStar : W)
    (tbl : (M × (S × L)) ⊕ L → W) :
    evalRoute (changedLabelRoute m sStar ltStar wStar) tbl =
      patchEpoch (fun l => tbl (.inl l)) m (some
        { epoch := eStar, rank := jStar, salt := sStar, mask := μStar,
          locktime := ltStar, payload := gStar, challenge := wStar,
          row := Function.update (fun lt => tbl (.inr lt)) ltStar wStar }) := by
  funext l
  simp only [evalRoute, changedLabelRoute, patchEpoch]
  by_cases h1 : l.1 = m ∧ l.2.1 = sStar
  · by_cases h2 : l.2.2 = ltStar
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

/-- Oracle program over `D := (M × (S × L)) ⊕ L` capturing phase 1, phase 2, and the
    final verifier read for a fixed winning release `(sStar, ltStar, gStar, wStar)`. -/
def progChangedLabel [DecidableEq M] [DecidableEq S] [DecidableEq L]
    (H : X → V) (sStar : S) (ltStar : L) (gStar : G) (wStar : W)
    (a : Tree X V M (S × L) W G) : OracleComp (((M × (S × L)) ⊕ L) →ₒ W) Unit :=
  progOpt H (fun l => Sum.inl (Sum.inl l)) (fun
    | .output _ _ _ => pure ()
    | .request m next =>
      progOpt H (changedLabelRoute m sStar ltStar wStar)
        (fun out =>
          match changedLabelRoute m sStar ltStar wStar (out.1, out.2.1) with
          | .inl d => finalRead d
          | .inr _ => pure ())
        (next (some ((sStar, ltStar), gStar)))) a

theorem progChangedLabel_budget [DecidableEq M] [DecidableEq S] [DecidableEq L]
    (H : X → V) (sStar : S) (ltStar : L) (gStar : G) (wStar : W)
    (a : Tree X V M (S × L) W G) (Qc : Nat) (ha : a.Within Qc) :
    IsTotalQueryBound (progChangedLabel H sStar ltStar gStar wStar a) (Qc + 1) := by
  refine progOpt_budget H _ _ Move.Within ?_ a Qc ha
  intro out q' hout
  cases out with
  | output _ _ _ => trivial
  | request m next =>
    refine progOpt_budget H _ _ (fun _ _ => True) (fun out' q'' _ => ?_) _ _ (hout _)
    cases changedLabelRoute m sStar ltStar wStar (out'.1, out'.2.1) with
    | inl d => exact finalRead_budget d q''
    | inr _ => trivial

/-- Fixed `(H, k, a, ss, μs)` bound for `varWinChangedLabel`. -/
theorem step3_changedLabel_fixed
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) (sched : EpochSchedule L E)
    (α pMax : ℝ≥0∞) (Qc : Nat)
    (hact : IsMaskAction act)
    (hα : ForgerBoundOnKeygen c α)
    (H : X → V) (k : K) (hk : GeneratedKey c H k)
    (hp : successProb c H k ≤ pMax) (hlt1 : pMax < 1)
    (a : Tree X V M (S × L) W G) (ha : a.Within Qc)
    (ss : Fin E → S) (μs : Fin E → L) :
    Pr{let chal ← $ᵗ (M × (S × L) → W); let rows ← $ᵗ (Fin E → L → W)}[
      varWinChangedLabel c H chal k a (idealEpochs c act sched H k ss μs rows)] ≤
      (Qc + 1) * (α / (1 - pMax)) := by
  classical
  let β : ℝ≥0∞ := α / (1 - pMax)
  have h1sub_ne_zero : (1 : ℝ≥0∞) - pMax ≠ 0 := by
    intro h
    have hle : (1 : ℝ≥0∞) ≤ pMax := tsub_eq_zero_iff_le.mp h
    exact not_lt_of_ge hle hlt1
  have h1sub_ne_top : (1 : ℝ≥0∞) - pMax ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hα_le_β : α ≤ β := by
    have hmul : (1 - pMax) * β = α := ENNReal.mul_div_cancel h1sub_ne_zero h1sub_ne_top
    calc
      α = (1 - pMax) * β := hmul.symm
      _ ≤ 1 * β := by gcongr; exact tsub_le_self
      _ = β := one_mul β
  have hnone_ge : (1 : ℝ≥0∞) - pMax ≤ Pr{let u ← $ᵗ W}[c.search H k u = none] := by
    have hsum : successProb c H k + Pr{let u ← $ᵗ W}[c.search H k u = none] = 1 := by
      have heq : Pr{let u ← $ᵗ W}[c.search H k u = none] =
          Pr{let u ← $ᵗ W}[¬ (c.search H k u).isSome] :=
        prEvent_congr _ _ _ fun u => by simp
      rw [heq, successProb, prEvent_add_prEvent_not_eq_prEvent_true]
      simp
    have hne_top : successProb c H k ≠ ⊤ :=
      ne_top_of_le_ne_top (ne_top_of_lt hlt1) hp
    have hsub : Pr{let u ← $ᵗ W}[c.search H k u = none] = 1 - successProb c H k := by
      have := congrArg (fun x => x - successProb c H k) hsum
      simpa [ENNReal.add_sub_cancel_left hne_top] using this
    rw [hsub]
    exact tsub_le_tsub_left hp 1
  -- Partition by the winning `(epoch, rank)` pair `idx : Σ e : Fin E, Fin (sched.size e)`.
  let winAt (idx : Σ e : Fin E, Fin (sched.size e)) (rows : Fin E → L → W) : Prop :=
    ∃ w : EpochWin S L W G sched,
      idealEpochs c act sched H k ss μs rows = some w ∧
      (⟨w.epoch, w.rank⟩ : Σ e : Fin E, Fin (sched.size e)) = idx
  have hdisj (z : (M × (S × L) → W) × (Fin E → L → W))
      (i j : Σ e : Fin E, Fin (sched.size e))
      (hi : winAt i z.2) (hj : winAt j z.2) : i = j := by
    obtain ⟨w₁, hw₁, h₁⟩ := hi
    obtain ⟨w₂, hw₂, h₂⟩ := hj
    rw [hw₁] at hw₂
    cases Option.some.inj hw₂
    exact h₁.symm.trans h₂
  -- Bound each `(eStar, jStar)` slice by `((Qc + 1) * β) * Pr[winAt ⟨eStar, jStar⟩]`.
  have hslice (idx : Σ e : Fin E, Fin (sched.size e)) :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let rows ← $ᵗ (Fin E → L → W)}[
        winAt idx rows ∧
        varWinChangedLabel c H chal k a (idealEpochs c act sched H k ss μs rows)] ≤
      ((Qc + 1 : ℝ≥0∞) * β) *
        Pr{let chal ← $ᵗ (M × (S × L) → W); let rows ← $ᵗ (Fin E → L → W)}[winAt idx rows] := by
    obtain ⟨eStar, jStar⟩ := idx
    let ltStar : L := act (sched.index eStar jStar) (μs eStar)
    let otherFail (rows : Fin E → L → W) : Prop :=
      ∀ e : Fin E, e < eStar → evalEpochList c act (sched.index e) H k (μs e) (rows e) = none
    let good (d : (M × (S × L)) ⊕ L) (u : W) : Prop :=
      match d with
      | .inl _ => True
      | .inr lt =>
        (∃ i : Fin (sched.size eStar), i < jStar ∧ act (sched.index eStar i) (μs eStar) = lt) →
          c.search H k u = none
    let mkWin (gStar : G) (wStar : W) (row : L → W) : EpochWin S L W G sched :=
      { epoch := eStar, rank := jStar, salt := ss eStar, mask := μs eStar,
        locktime := ltStar, payload := gStar, challenge := wStar,
        row := Function.update row ltStar wStar }
    -- Helper: characterization of `idealEpochs` when `rows eStar` is updated at `ltStar` to `wStar`.
    have hideal_iff (rows : Fin E → L → W) (row : L → W) (wStar : W) (gStar : G)
        (hsearch : c.search H k wStar = some gStar) :
        (otherFail rows ∧
          (∀ i : Fin (sched.size eStar), i < jStar →
            c.search H k (row (act (sched.index eStar i) (μs eStar))) = none)) →
        idealEpochs c act sched H k ss μs
          (Function.update rows eStar (Function.update row ltStar wStar)) =
          some (mkWin gStar wStar row) := by
      rintro ⟨hother, hpre⟩
      rw [idealEpochs_eq_some_iff]
      refine ⟨rfl, rfl, by simp [mkWin], ?_, ?_⟩
      · simp only [mkWin, Function.update_self]
        rw [evalEpochList_eq_some_iff]
        refine ⟨rfl, by simp [ltStar], hsearch, fun i hi => ?_⟩
        have hlt_ne : act (sched.index eStar i) (μs eStar) ≠ ltStar := fun heq =>
          ne_of_lt hi ((sched.index eStar).injective ((hact.2 (μs eStar)).1 heq))
        rw [Function.update_of_ne hlt_ne]
        exact hpre i hi
      · intro e he
        rw [Function.update_of_ne (ne_of_lt he)]
        exact hother e he
    have hwinAt_iff (rows : Fin E → L → W) (tbl : (M × (S × L)) ⊕ L → W) (wStar : W) :
        winAt ⟨eStar, jStar⟩
          (Function.update rows eStar (Function.update (fun lt => tbl (.inr lt)) ltStar wStar)) ↔
        (c.search H k wStar).isSome ∧ otherFail rows ∧ (∀ d, good d (tbl d)) := by
      constructor
      · rintro ⟨w, hw, hidx⟩
        obtain ⟨_, hmask, hrow, hev, hother⟩ :=
          (idealEpochs_eq_some_iff c act sched H k ss μs _ w).mp hw
        rcases w with ⟨we, wr, ws, wm, wlt, wg, wch, wrow⟩
        simp only [Sigma.mk.inj_iff] at hidx
        obtain ⟨rfl, hrw⟩ := hidx
        have hrew : wr = jStar := eq_of_heq hrw
        subst hrew
        dsimp only at hev hother
        simp only [Function.update_self] at hev
        obtain ⟨hlt, hch, hsearch, hpre⟩ :=
          (evalEpochList_eq_some_iff c act (sched.index we) H k (μs we) _ _ _ _ _).mp hev
        have hch' : wch = wStar := by
          rw [hch, hlt]
          simp [ltStar]
        rw [hch'] at hsearch
        refine ⟨by simp [hsearch], fun e he => ?_, fun d => ?_⟩
        · have := hother e he
          rwa [Function.update_of_ne (ne_of_lt he)] at this
        · cases d with
          | inl _ => trivial
          | inr lt =>
            rintro ⟨i, hi, rfl⟩
            have hlt_ne : act (sched.index we i) (μs we) ≠ ltStar := fun heq =>
              ne_of_lt hi ((sched.index we).injective ((hact.2 (μs we)).1 heq))
            have hpi := hpre i hi
            rwa [Function.update_of_ne hlt_ne] at hpi
      · rintro ⟨hsome, hother, hgood⟩
        cases hsearch : c.search H k wStar with
        | none => simp [hsearch] at hsome
        | some gStar =>
          refine ⟨mkWin gStar wStar (fun lt => tbl (.inr lt)),
            hideal_iff rows (fun lt => tbl (.inr lt)) wStar gStar hsearch
              ⟨hother, fun i hi => hgood (.inr (act (sched.index eStar i) (μs eStar))) ⟨i, hi, rfl⟩⟩,
            rfl⟩
    -- Rewrite both LHS and RHS by pulling out `wStar ← $ᵗ W`, `rows`, and combining `(chal, row)` into `tbl`.
    have hrewrite (E_pred : (M × (S × L) → W) → (Fin E → L → W) → Prop) :
        Pr{let chal ← $ᵗ (M × (S × L) → W); let rows ← $ᵗ (Fin E → L → W)}[E_pred chal rows] =
        Pr{let wStar ← $ᵗ W; let rows ← $ᵗ (Fin E → L → W)
           let tbl ← $ᵗ ((M × (S × L)) ⊕ L → W)}[
          E_pred (fun l => tbl (.inl l))
            (Function.update rows eStar
              (Function.update (fun lt => tbl (.inr lt)) ltStar wStar))] := by
      calc
        _ = Pr{let chal ← $ᵗ (M × (S × L) → W); let row ← $ᵗ (L → W)
               let rows ← $ᵗ (Fin E → L → W)}[
              E_pred chal (Function.update rows eStar row)] := by
          refine prEvent_bind_congr' _ _ _ fun chal => ?_
          exact prEvent_uniformTable_update_const eStar (fun rows => E_pred chal rows)
        _ = Pr{let chal ← $ᵗ (M × (S × L) → W); let wStar ← $ᵗ W; let row ← $ᵗ (L → W)
               let rows ← $ᵗ (Fin E → L → W)}[
              E_pred chal (Function.update rows eStar (Function.update row ltStar wStar))] := by
          refine prEvent_bind_congr' _ _ _ fun chal => ?_
          rw [pr_swap ($ᵗ (L → W)) ($ᵗ (Fin E → L → W))
            (fun row rows => E_pred chal (Function.update rows eStar row))]
          have h2 : Pr{let rows ← $ᵗ (Fin E → L → W); let row ← $ᵗ (L → W)}[
                E_pred chal (Function.update rows eStar row)] =
              Pr{let rows ← $ᵗ (Fin E → L → W); let wStar ← $ᵗ W; let row ← $ᵗ (L → W)}[
                E_pred chal (Function.update rows eStar (Function.update row ltStar wStar))] :=
            prEvent_bind_congr' _ _ _ fun rows =>
              prEvent_uniformTable_update_const ltStar
                (fun row => E_pred chal (Function.update rows eStar row))
          rw [h2]
          have h3 := prEvent_swap ($ᵗ (Fin E → L → W))
            (do let wStar ← $ᵗ W; let row ← $ᵗ (L → W); pure (wStar, row))
            (fun rows p => pure (E_pred chal (Function.update rows eStar (Function.update p.2 ltStar p.1))))
          simpa only [prEvent_norm] using h3
        _ = Pr{let wStar ← $ᵗ W; let rows ← $ᵗ (Fin E → L → W)
               let chal ← $ᵗ (M × (S × L) → W); let row ← $ᵗ (L → W)}[
              E_pred chal (Function.update rows eStar (Function.update row ltStar wStar))] := by
          have h1 := prEvent_swap ($ᵗ (M × (S × L) → W)) ($ᵗ W)
            (fun chal wStar => do
              let row ← $ᵗ (L → W)
              let rows ← $ᵗ (Fin E → L → W)
              pure (E_pred chal (Function.update rows eStar (Function.update row ltStar wStar))))
          rw [show Pr{let chal ← $ᵗ (M × (S × L) → W); let wStar ← $ᵗ W; let row ← $ᵗ (L → W)
                      let rows ← $ᵗ (Fin E → L → W)}[
                     E_pred chal (Function.update rows eStar (Function.update row ltStar wStar))] =
                   Pr{let wStar ← $ᵗ W; let chal ← $ᵗ (M × (S × L) → W); let row ← $ᵗ (L → W)
                      let rows ← $ᵗ (Fin E → L → W)}[
                     E_pred chal (Function.update rows eStar (Function.update row ltStar wStar))] from by
            simpa only [prEvent_norm] using h1]
          refine prEvent_bind_congr' _ _ _ fun wStar => ?_
          have h2 := pr_rotate ($ᵗ (M × (S × L) → W)) ($ᵗ (L → W)) ($ᵗ (Fin E → L → W))
            (fun chal row rows => E_pred chal (Function.update rows eStar (Function.update row ltStar wStar)))
          have h3 := pr_rotate ($ᵗ (L → W)) ($ᵗ (Fin E → L → W)) ($ᵗ (M × (S × L) → W))
            (fun row rows chal => E_pred chal (Function.update rows eStar (Function.update row ltStar wStar)))
          rw [h2, h3]
        _ = _ := by
          refine prEvent_bind_congr' _ _ _ fun wStar => prEvent_bind_congr' _ _ _ fun rows => ?_
          exact (prEvent_uniformTable_sum (fun tbl =>
            E_pred (fun l => tbl (.inl l))
              (Function.update rows eStar
                (Function.update (fun lt => tbl (.inr lt)) ltStar wStar)))).symm
    rw [hrewrite, hrewrite]
    -- Now compare pointwise for each `wStar ← $ᵗ W`.
    suffices hmul :
        prEvent (do
          let wStar ← $ᵗ W
          let rows ← $ᵗ (Fin E → L → W)
          let tbl ← $ᵗ ((M × (S × L)) ⊕ L → W)
          pure (winAt ⟨eStar, jStar⟩
            (Function.update rows eStar (Function.update (fun lt => tbl (.inr lt)) ltStar wStar)) ∧
            varWinChangedLabel c H (fun l => tbl (.inl l)) k a
              (idealEpochs c act sched H k ss μs
                (Function.update rows eStar (Function.update (fun lt => tbl (.inr lt)) ltStar wStar))))) ≤
        ((Qc + 1 : ℝ≥0∞) * β) *
        prEvent (do
          let wStar ← $ᵗ W
          let rows ← $ᵗ (Fin E → L → W)
          let tbl ← $ᵗ ((M × (S × L)) ⊕ L → W)
          pure (winAt ⟨eStar, jStar⟩
            (Function.update rows eStar (Function.update (fun lt => tbl (.inr lt)) ltStar wStar)))) by
      simpa only [prEvent_norm] using hmul
    refine prEvent_bind_le_const_mul ($ᵗ W)
      (fun wStar => do
        let rows ← $ᵗ (Fin E → L → W)
        let tbl ← $ᵗ ((M × (S × L)) ⊕ L → W)
        pure (winAt ⟨eStar, jStar⟩
          (Function.update rows eStar (Function.update (fun lt => tbl (.inr lt)) ltStar wStar)) ∧
          varWinChangedLabel c H (fun l => tbl (.inl l)) k a
            (idealEpochs c act sched H k ss μs
              (Function.update rows eStar (Function.update (fun lt => tbl (.inr lt)) ltStar wStar)))))
      (fun wStar => do
        let rows ← $ᵗ (Fin E → L → W)
        let tbl ← $ᵗ ((M × (S × L)) ⊕ L → W)
        pure (winAt ⟨eStar, jStar⟩
          (Function.update rows eStar (Function.update (fun lt => tbl (.inr lt)) ltStar wStar))))
      ((Qc + 1 : ℝ≥0∞) * β) fun wStar _ => ?_
    simp only [prEvent_norm]
    cases hsearch : c.search H k wStar with
    | none =>
      refine le_trans (prEvent_bind_le' _ _ _ fun rows _ =>
        le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun tbl h => ?_) le_rfl) zero_le
      have hw := (hwinAt_iff rows tbl wStar).mp h.1
      simp [hsearch] at hw
    | some gStar =>
      let bad (u : W) : Prop :=
        ∃ g, c.check (c.base.pk k) u g = true ∧
          c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
          c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full gStar)
      have hbad_cell (d : (M × (S × L)) ⊕ L) :
          Pr{let u ← $ᵗ W}[good d u ∧ bad u] ≤ Pr{let u ← $ᵗ W}[good d u] * β := by
        have hbad_le : Pr{let u ← $ᵗ W}[bad u] ≤ α := hα H k hk gStar ⟨wStar, hsearch⟩
        cases d with
        | inl l =>
          simp only [good, true_and]
          have h1 : Pr{let _ ← $ᵗ W}[True] = 1 := by simp
          rw [h1, one_mul]
          exact hbad_le.trans hα_le_β
        | inr lt =>
          by_cases hpre : ∃ i : Fin (sched.size eStar),
              i < jStar ∧ act (sched.index eStar i) (μs eStar) = lt
          · have hgood_eq : ∀ u, good (.inr lt) u ↔ c.search H k u = none := fun u =>
              ⟨fun h => h hpre, fun h _ => h⟩
            rw [prEvent_congr ($ᵗ W) (good (.inr lt)) (fun u => c.search H k u = none) hgood_eq]
            have hmul : (1 - pMax) * β = α := ENNReal.mul_div_cancel h1sub_ne_zero h1sub_ne_top
            calc
              Pr{let u ← $ᵗ W}[good (.inr lt) u ∧ bad u]
                ≤ Pr{let u ← $ᵗ W}[bad u] := prEvent_mono _ _ _ fun u h => h.2
              _ ≤ α := hbad_le
              _ = (1 - pMax) * β := hmul.symm
              _ ≤ Pr{let u ← $ᵗ W}[c.search H k u = none] * β := by gcongr
          · have hgood_eq : ∀ u, good (.inr lt) u ↔ True := fun u =>
              ⟨fun _ => trivial, fun _ h => absurd h hpre⟩
            rw [prEvent_congr ($ᵗ W) (good (.inr lt)) (fun _ => True) hgood_eq]
            have h1 : Pr{let _ ← $ᵗ W}[True] = 1 := by simp
            rw [h1, one_mul]
            exact (prEvent_mono _ _ _ fun u h => h.2).trans (hbad_le.trans hα_le_β)
      have htrace (tbl : (M × (S × L)) ⊕ L → W) :
          varWinChangedLabel c H (fun l => tbl (.inl l)) k a
            (some (mkWin gStar wStar (fun lt => tbl (.inr lt)))) →
          ∃ q ∈ tableQueryLog (progChangedLabel H (ss eStar) ltStar gStar wStar a) tbl,
            bad (tbl q.1) := by
        intro hvar
        unfold varWinChangedLabel at hvar
        cases hp : a.run H (fun l => tbl (.inl l)) with
        | output _ _ _ => simp [hp] at hvar
        | request m next =>
          simp only [hp, releasedEpoch, EpochWin.pub, Option.map_some, mkWin] at hvar
          obtain ⟨hrule, hcheck, hbv, hmall⟩ := hvar
          set r := some (mkWin gStar wStar (fun lt => tbl (.inr lt)))
          set chal' := patchEpoch (fun l => tbl (.inl l)) m r
          set out := (next (some ((ss eStar, ltStar), gStar))).run H chal'
          have hne_rel : (out.1, out.2.1) ≠ (m, (ss eStar, ltStar)) :=
            hrule (ss eStar, ltStar) gStar rfl
          have hroute_ne : ∀ w', changedLabelRoute m (ss eStar) ltStar wStar (out.1, out.2.1) ≠
              Sum.inr w' := by
            intro w' heq
            unfold changedLabelRoute at heq
            by_cases h1 : out.1 = m ∧ out.2.1.1 = ss eStar
            · by_cases h2 : out.2.1.2 = ltStar
              · exact hne_rel (Prod.ext h1.1 (Prod.ext h1.2 h2))
              · simp [h1, h2] at heq
            · simp [h1] at heq
          cases hr_out : changedLabelRoute m (ss eStar) ltStar wStar (out.1, out.2.1) with
          | inr w' => exact absurd hr_out (hroute_ne w')
          | inl d =>
            have htbl_d : tbl d = chal' (out.1, out.2.1) := by
              have hev := congrFun (evalRoute_changedLabelRoute (sched := sched) m eStar jStar
                (ss eStar) (μs eStar) ltStar gStar wStar tbl) (out.1, out.2.1)
              simpa [evalRoute, hr_out, chal', r, mkWin] using hev
            refine ⟨(⟨d, tbl d⟩ : (_ : (M × (S × L)) ⊕ L) × W), ?_, out.2.2,
              htbl_d ▸ hcheck, hbv, hmall⟩
            refine progOpt_log H _ _ a tbl _ ?_
            have hp' : a.run H (evalRoute (fun l => Sum.inl (Sum.inl l)) tbl) = .request m next :=
              hp
            rw [hp']
            refine progOpt_log H _ _ _ tbl _ ?_
            have hrun2 : (next (some ((ss eStar, ltStar), gStar))).run H
                (evalRoute (changedLabelRoute m (ss eStar) ltStar wStar) tbl) = out := by
              rw [evalRoute_changedLabelRoute (sched := sched) m eStar jStar
                (ss eStar) (μs eStar) ltStar gStar wStar tbl]
            rw [hrun2]
            simp only [hr_out, finalRead, tableQueryLog_query_bind, tableQueryLog_pure,
              List.mem_cons_self]
      have hquery := prEvent_tableQueryLog_good_bad_le
        (progChangedLabel H (ss eStar) ltStar gStar wStar a) (Qc + 1)
        (progChangedLabel_budget H (ss eStar) ltStar gStar wStar a Qc ha)
        good bad β hbad_cell
      have htbl_le :
          Pr{let tbl ← $ᵗ ((M × (S × L)) ⊕ L → W)}[
            (∀ d, good d (tbl d)) ∧
            varWinChangedLabel c H (fun l => tbl (.inl l)) k a
              (some (mkWin gStar wStar (fun lt => tbl (.inr lt))))] ≤
          Pr{let tbl ← $ᵗ ((M × (S × L)) ⊕ L → W)}[∀ d, good d (tbl d)] *
            ((Qc + 1 : ℝ≥0∞) * β) := by
        refine (prEvent_mono _ _
          (fun tbl => (∀ d, good d (tbl d)) ∧
            ∃ q ∈ tableQueryLog (progChangedLabel H (ss eStar) ltStar gStar wStar a) tbl,
              bad (tbl q.1))
          fun tbl h => ⟨h.1, htrace tbl h.2⟩).trans ?_
        simpa only [Nat.cast_add, Nat.cast_one] using hquery
      have hlhs :
          Pr{let rows ← $ᵗ (Fin E → L → W); let tbl ← $ᵗ ((M × (S × L)) ⊕ L → W)}[
            winAt ⟨eStar, jStar⟩
              (Function.update rows eStar
                (Function.update (fun lt => tbl (.inr lt)) ltStar wStar)) ∧
            varWinChangedLabel c H (fun l => tbl (.inl l)) k a
              (idealEpochs c act sched H k ss μs
                (Function.update rows eStar
                  (Function.update (fun lt => tbl (.inr lt)) ltStar wStar)))] =
          Pr{let rows ← $ᵗ (Fin E → L → W)}[otherFail rows] *
          Pr{let tbl ← $ᵗ ((M × (S × L)) ⊕ L → W)}[
            (∀ d, good d (tbl d)) ∧
            varWinChangedLabel c H (fun l => tbl (.inl l)) k a
              (some (mkWin gStar wStar (fun lt => tbl (.inr lt))))] := by
        rw [← prEvent_bind_bind_and]
        refine prEvent_bind_congr' _ _ _ fun rows => prEvent_congr _ _ _ fun tbl => ?_
        rw [hwinAt_iff rows tbl wStar]
        simp only [hsearch, Option.isSome_some, true_and]
        constructor
        · rintro ⟨⟨hother, hgood⟩, hvar⟩
          have hideal := hideal_iff rows (fun lt => tbl (.inr lt)) wStar gStar hsearch
            ⟨hother, fun i hi => hgood (.inr (act (sched.index eStar i) (μs eStar))) ⟨i, hi, rfl⟩⟩
          rw [hideal] at hvar
          exact ⟨hother, hgood, hvar⟩
        · rintro ⟨hother, hgood, hvar⟩
          have hideal := hideal_iff rows (fun lt => tbl (.inr lt)) wStar gStar hsearch
            ⟨hother, fun i hi => hgood (.inr (act (sched.index eStar i) (μs eStar))) ⟨i, hi, rfl⟩⟩
          rw [hideal]
          exact ⟨⟨hother, hgood⟩, hvar⟩
      have hrhs :
          Pr{let rows ← $ᵗ (Fin E → L → W); let tbl ← $ᵗ ((M × (S × L)) ⊕ L → W)}[
            winAt ⟨eStar, jStar⟩
              (Function.update rows eStar
                (Function.update (fun lt => tbl (.inr lt)) ltStar wStar))] =
          Pr{let rows ← $ᵗ (Fin E → L → W)}[otherFail rows] *
          Pr{let tbl ← $ᵗ ((M × (S × L)) ⊕ L → W)}[∀ d, good d (tbl d)] := by
        rw [← prEvent_bind_bind_and]
        refine prEvent_bind_congr' _ _ _ fun rows => prEvent_congr _ _ _ fun tbl => ?_
        rw [hwinAt_iff rows tbl wStar]
        simp [hsearch]
      rw [hlhs, hrhs]
      calc
        _ ≤ Pr{let rows ← $ᵗ (Fin E → L → W)}[otherFail rows] *
            (Pr{let tbl ← $ᵗ ((M × (S × L)) ⊕ L → W)}[∀ d, good d (tbl d)] *
              ((Qc + 1 : ℝ≥0∞) * β)) := by
          gcongr
        _ = ((Qc + 1 : ℝ≥0∞) * β) *
            (Pr{let rows ← $ᵗ (Fin E → L → W)}[otherFail rows] *
              Pr{let tbl ← $ᵗ ((M × (S × L)) ⊕ L → W)}[∀ d, good d (tbl d)]) := by ring
  -- Sum `hslice` over all `(eStar, jStar)` pairs.
  let joint : ProbComp ((M × (S × L) → W) × (Fin E → L → W)) := do
    let chal ← $ᵗ (M × (S × L) → W)
    let rows ← $ᵗ (Fin E → L → W)
    pure (chal, rows)
  have hcover :
      Pr{let z ← joint}[varWinChangedLabel c H z.1 k a (idealEpochs c act sched H k ss μs z.2)] ≤
      Pr{let z ← joint}[∃ idx : Σ e : Fin E, Fin (sched.size e),
        winAt idx z.2 ∧
        varWinChangedLabel c H z.1 k a (idealEpochs c act sched H k ss μs z.2)] := by
    refine prEvent_mono _ _ _ fun z hvar => ?_
    cases hr : idealEpochs c act sched H k ss μs z.2 with
    | none =>
      unfold varWinChangedLabel at hvar
      cases hp : a.run H z.1 with
      | output _ _ _ => simp [hp] at hvar
      | request m next =>
        simp only [hp, hr, releasedEpoch] at hvar
        rw [c.base.mall_empty] at hvar
        exact False.elim hvar.2.2.2
    | some w =>
      rw [hr] at hvar
      exact ⟨⟨w.epoch, w.rank⟩, ⟨w, hr, rfl⟩, hvar⟩
  calc
    Pr{let chal ← $ᵗ (M × (S × L) → W); let rows ← $ᵗ (Fin E → L → W)}[
      varWinChangedLabel c H chal k a (idealEpochs c act sched H k ss μs rows)]
      = Pr{let z ← joint}[
          varWinChangedLabel c H z.1 k a (idealEpochs c act sched H k ss μs z.2)] := by
        simp [joint, prEvent_norm]
    _ ≤ Pr{let z ← joint}[∃ idx : Σ e : Fin E, Fin (sched.size e),
          winAt idx z.2 ∧
          varWinChangedLabel c H z.1 k a (idealEpochs c act sched H k ss μs z.2)] := hcover
    _ = ∑ idx : Σ e : Fin E, Fin (sched.size e),
          Pr{let z ← joint}[
            winAt idx z.2 ∧
            varWinChangedLabel c H z.1 k a (idealEpochs c act sched H k ss μs z.2)] :=
        prEvent_exists_disjoint_eq_sum joint _ fun z i j hi hj => hdisj z i j hi.1 hj.1
    _ ≤ ∑ idx : Σ e : Fin E, Fin (sched.size e),
          ((Qc + 1 : ℝ≥0∞) * β) * Pr{let z ← joint}[winAt idx z.2] := by
        refine Finset.sum_le_sum fun idx _ => ?_
        simpa [joint, prEvent_norm] using hslice idx
    _ = ((Qc + 1 : ℝ≥0∞) * β) *
          ∑ idx : Σ e : Fin E, Fin (sched.size e), Pr{let z ← joint}[winAt idx z.2] :=
        (Finset.mul_sum _ _ _).symm
    _ = ((Qc + 1 : ℝ≥0∞) * β) *
          Pr{let z ← joint}[∃ idx : Σ e : Fin E, Fin (sched.size e), winAt idx z.2] := by
        rw [prEvent_exists_disjoint_eq_sum joint _ hdisj]
    _ ≤ ((Qc + 1 : ℝ≥0∞) * β) * 1 := by
        gcongr
        exact prEvent_le_one _
    _ = (Qc + 1) * (α / (1 - pMax)) := by
        rw [mul_one]

/-- Averaged Step 3 bound for changed-label unforgeability. -/
theorem step3_changedLabel
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) (sched : EpochSchedule L E)
    (α pMax : ℝ≥0∞) (Qc : Nat) (adv : Adversary X V P M (S × L) W G) :
    Step3ChangedLabelStmt c act sched α pMax Qc adv := by
  intro hact hα hp hlt1 hadv
  have hreord : idealVariantChangedLabelAdv c act sched adv = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let ss ← $ᵗ (Fin E → S)
      let μs ← $ᵗ (Fin E → L)
      let chal ← $ᵗ (M × (S × L) → W)
      let rows ← $ᵗ (Fin E → L → W)
      pure (varWinChangedLabel c H chal k a (idealEpochs c act sched H k ss μs rows))) := by
    unfold idealVariantChangedLabelAdv
    simp only [prEvent_norm]
    refine prEvent_bind_congr' _ _ _ fun H => ?_
    have h := prEvent_swap ($ᵗ (M × (S × L) → W))
      (do
        let k ← c.base.keygen H
        let a ← adv (c.base.pk k)
        let ss ← $ᵗ (Fin E → S)
        let μs ← $ᵗ (Fin E → L)
        pure (k, a, ss, μs))
      (fun chal z =>
        (fun rows => varWinChangedLabel c H chal z.1 z.2.1
          (idealEpochs c act sched H z.1 z.2.2.1 z.2.2.2 rows)) <$> ($ᵗ (Fin E → L → W)))
    simpa only [prEvent_norm] using h
  rw [hreord]
  refine prEvent_bind_le' _ _ _ fun H _ => ?_
  refine prEvent_bind_le' _ _ _ fun k hk => ?_
  refine prEvent_bind_le' _ _ _ fun a ha => ?_
  refine prEvent_bind_le' _ _ _ fun ss _ => ?_
  refine prEvent_bind_le' _ _ _ fun μs _ => ?_
  have h := step3_changedLabel_fixed c act sched α pMax Qc hact hα H k hk (hp H k hk) hlt1
    a (hadv _ a ha) ss μs
  simpa only [prEvent_norm] using h

end ChangedLabelStep3

end Introspection.Script.TwoLevel
