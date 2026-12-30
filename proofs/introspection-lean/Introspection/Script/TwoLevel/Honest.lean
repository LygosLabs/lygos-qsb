import Introspection.Script.TwoLevel.Interface
import Introspection.Script.Prob
import Introspection.Script.Step1

/-! Workstream W3 (`Honest.lean`):
    * Theorem D (`locktime_mass` : `LocktimeMassStmt`): identity-free mask uniformity.
    * Exact fixed-schedule honest success (`honest_success_fixed` : `HonestSuccessFixedStmt`).
    * Theorem E (`honest_success_twoLevel` : `HonestSuccessTwoLevelStmt`): averaged honest
      success sandwich without `E ≤ |S|`.
    * Exact stopping-index law with timeout atom (`stopIndex_law` : `StopIndexLawStmt`).
    * Capped expected logical tests (`mean_tests_distinct` : `MeanTestsDistinctStmt`).
    * Bitcoin Core `IsFinalTx` finality (`allFinal_locktime` : `AllFinalLocktimeStmt`). -/

namespace Introspection.Script.TwoLevel
open OracleComp OracleSpec Malleable Introspection.Script
open scoped ENNReal

section HonestAndMask

variable {X V K P N S_sig M S L W G : Type} {t : Nat}

/-! ### Helper lemmas for `SampleableType`, `List.findSome?`, and independent table cells -/

private theorem prEvent_iff {α : Type} (mx : ProbComp α) (p q : α → Prop)
    (h : ∀ x, p x ↔ q x) :
    Pr{let x ← mx}[p x] = Pr{let x ← mx}[q x] :=
  le_antisymm (prEvent_mono mx p q fun x hx => (h x).mp hx)
    (prEvent_mono mx q p fun x hx => (h x).mpr hx)

private theorem prEvent_uniformSample_true (α : Type) [SampleableType α] :
    Pr{let _ ← $ᵗ α}[True] = 1 := by
  rw [SampleableType.prEvent_uniformSample_eq_one_iff]
  intro _
  trivial

private theorem prEvent_not_eq_one_sub {α : Type} [SampleableType α] (p : α → Prop) :
    Pr{let x ← $ᵗ α}[¬ p x] = 1 - Pr{let x ← $ᵗ α}[p x] := by
  have h := prEvent_add_prEvent_not_eq_prEvent_true ($ᵗ α) p
  rw [prEvent_uniformSample_true α, add_comm] at h
  have hne : Pr{let x ← $ᵗ α}[p x] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  exact ENNReal.eq_sub_of_add_eq hne h

private theorem prEvent_eq_one_sub_not {α : Type} [SampleableType α] (p : α → Prop) :
    Pr{let x ← $ᵗ α}[p x] = 1 - Pr{let x ← $ᵗ α}[¬ p x] := by
  have h := prEvent_add_prEvent_not_eq_prEvent_true ($ᵗ α) p
  rw [prEvent_uniformSample_true α] at h
  have hne : Pr{let x ← $ᵗ α}[¬ p x] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  exact ENNReal.eq_sub_of_add_eq hne h

private theorem successProb_le_one [SampleableType W]
    (c : Construction X V K P N S_sig t W G) (H : X → V) (k : K) :
    successProb c H k ≤ 1 :=
  prEvent_le_one _

/-- For any injective `f : A ↪ B` between finite types, pushing a uniform table `B → W`
    forward along `fun row a => row (f a)` yields the uniform table `A → W` (with any
    `SampleableType (A → W)` instance). -/
private theorem prEvent_uniformTable_comp_emb
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [SampleableType W]
    (instA : SampleableType (A → W))
    (f : A ↪ B) (P : (A → W) → Prop) :
    Pr{let row ← $ᵗ (B → W)}[P (fun a => row (f a))] =
      Pr{let ws ← @uniformSample (A → W) instA}[P ws] := by
  classical
  let R := {b : B // b ∉ Set.range f}
  let e : (B → W) ≃ (A → W) × (R → W) :=
    { toFun := fun row => (fun a => row (f a), fun r => row r.1)
      invFun := fun p b =>
        if hb : b ∈ Set.range f then p.1 hb.choose else p.2 ⟨b, hb⟩
      left_inv := fun row => by
        funext b
        by_cases hb : b ∈ Set.range f
        · simp only [hb, ↓reduceDIte]
          exact congrArg row hb.choose_spec
        · simp only [hb, ↓reduceDIte]
      right_inv := fun ⟨ws, rest⟩ => by
        refine Prod.ext (funext fun a => ?_) (funext fun ⟨b, hb⟩ => ?_)
        · have hmem : f a ∈ Set.range f := ⟨a, rfl⟩
          simp only [hmem, ↓reduceDIte]
          exact congrArg ws (f.injective hmem.choose_spec)
        · simp only [hb, ↓reduceDIte] }
  have h1 :
      Pr{let row ← $ᵗ (B → W)}[P (e row).1] =
        Pr{let p ← $ᵗ ((A → W) × (R → W))}[P p.1] :=
    SampleableType.prEvent_uniformSample_equiv e (fun p => P p.1)
  have h2 : Pr{let p ← $ᵗ ((A → W) × (R → W))}[P p.1] = Pr{let ws ← $ᵗ (A → W)}[P ws] :=
    SampleableType.prEvent_uniformSample_fst P
  exact h1.trans (h2.trans (SampleableType.prEvent_uniformSample_inst_irrel _ instA P))

/-- Relating `evalEpochList` on `row` to `orderedWinner` on the reindexed slice
    `fun j => row (act (idx j) μ)`. -/
private theorem evalEpochList_eq_some_iff
    (c : Construction X V K P N S_sig t W G) (act : L → L → L) {b : Nat} (idx : Fin b ↪ L)
    (H : X → V) (k : K) (μ : L) (row : L → W)
    (j : Fin b) (lt₀ : L) (g : G) (w : W) :
    evalEpochList c act idx H k μ row = some (j, lt₀, g, w) ↔
      orderedWinner c H k (fun i => row (act (idx i) μ)) = some (j, g, w) ∧
        act (idx j) μ = lt₀ := by
  unfold evalEpochList orderedWinner
  have hgen : ∀ (l : List (Fin b)),
      (l.findSome? fun i =>
        (c.search H k (row (act (idx i) μ))).map fun g' =>
          (i, act (idx i) μ, g', row (act (idx i) μ))) = some (j, lt₀, g, w) ↔
      (l.findSome? fun i =>
        (c.search H k (row (act (idx i) μ))).map fun g' =>
          (i, g', row (act (idx i) μ))) = some (j, g, w) ∧ act (idx j) μ = lt₀ := by
    intro l
    induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.findSome?_cons]
      cases hs : c.search H k (row (act (idx i) μ)) with
      | none => simpa using ih
      | some g' =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        · rintro ⟨⟨rfl, rfl, rfl⟩, hlt⟩
          exact ⟨rfl, hlt, rfl, rfl⟩
  exact hgen (List.finRange b)

/-- **Owner: W3 (`Honest.lean`) — Theorem D (`LocktimeMassStmt`).**
    Identity-free mask uniformity: for any mask action `act` and partial epoch injection
    `idx : Fin b ↪ L`, the subprobability mass at locktime `lt₀` equals `|L|⁻¹` times
    the identity-free ordered reference mass. -/
theorem locktime_mass
    [Fintype L] [DecidableEq L] [SampleableType L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} (idx : Fin b ↪ L)
    (H : X → V) (k : K) (lt₀ : L) (P : Fin b × G × W → Prop) :
    LocktimeMassStmt c act idx H k lt₀ P := by
  intro hact
  unfold winnerMassAt orderedWinnerMass
  -- Step 1: for each fixed `μ`, reindex `row` by the bijection `l ↦ act l μ`.
  have hstep1 :
      Pr{let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
        ∃ j g w, evalEpochList c act idx H k μ row = some (j, lt₀, g, w) ∧ P (j, g, w)] =
      Pr{let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
        ∃ j g w, orderedWinner c H k (fun i => row (idx i)) = some (j, g, w) ∧
          act (idx j) μ = lt₀ ∧ P (j, g, w)] := by
    refine prEvent_bind_congr' ($ᵗ L) _ _ fun μ => ?_
    let eL : L ≃ L := Equiv.ofBijective (fun l => act l μ) (hact.2 μ)
    let eRow : (L → W) ≃ (L → W) := Equiv.arrowCongr eL (Equiv.refl W)
    have hbij : Function.Bijective (fun (row : L → W) (l : L) => row (act l μ)) :=
      eRow.symm.bijective
    rw [← SampleableType.prEvent_uniformSample_comp_of_bijective hbij
      (fun row => ∃ j g w, orderedWinner c H k (fun i => row (idx i)) = some (j, g, w) ∧
        act (idx j) μ = lt₀ ∧ P (j, g, w))]
    refine prEvent_iff _ _ _ fun row => ?_
    constructor
    · rintro ⟨j, g, w, hev, hP⟩
      obtain ⟨hord, hlt⟩ := (evalEpochList_eq_some_iff c act idx H k μ row j lt₀ g w).mp hev
      exact ⟨j, g, w, hord, hlt, hP⟩
    · rintro ⟨j, g, w, hord, hlt, hP⟩
      exact ⟨j, g, w, (evalEpochList_eq_some_iff c act idx H k μ row j lt₀ g w).mpr ⟨hord, hlt⟩, hP⟩
  rw [hstep1, pr_swap ($ᵗ L) ($ᵗ (L → W))]
  -- Step 2: push `row` forward along `idx : Fin b ↪ L` to `ws : Fin b → W`.
  have hstep2 :
      Pr{let row ← $ᵗ (L → W); let μ ← $ᵗ L}[
        ∃ j g w, orderedWinner c H k (fun i => row (idx i)) = some (j, g, w) ∧
          act (idx j) μ = lt₀ ∧ P (j, g, w)] =
      Pr{let ws ← $ᵗ (Fin b → W); let μ ← $ᵗ L}[
        ∃ j g w, orderedWinner c H k ws = some (j, g, w) ∧
          act (idx j) μ = lt₀ ∧ P (j, g, w)] := by
    rw [pr_swap ($ᵗ (L → W)) ($ᵗ L), pr_swap ($ᵗ (Fin b → W)) ($ᵗ L)]
    refine prEvent_bind_congr' ($ᵗ L) _ _ fun μ => ?_
    exact prEvent_uniformTable_comp_emb (inferInstanceAs (SampleableType (Fin b → W))) idx
      (fun ws => ∃ j g w, orderedWinner c H k ws = some (j, g, w) ∧
        act (idx j) μ = lt₀ ∧ P (j, g, w))
  rw [hstep2]
  -- Step 3: for each fixed `ws`, evaluate the inner probability over `μ` using bijectivity
  -- of `act (idx j)`, yielding `(card L)⁻¹` when `∃ x ∈ orderedWinner c H k ws, P x` and `0` otherwise.
  have hinner (ws : Fin b → W) :
      Pr{let μ ← $ᵗ L}[
        ∃ j g w, orderedWinner c H k ws = some (j, g, w) ∧
          act (idx j) μ = lt₀ ∧ P (j, g, w)] =
      (Fintype.card L : ℝ≥0∞)⁻¹ *
        prEvent (pure (∃ x ∈ orderedWinner c H k ws, P x) : ProbComp Prop) := by
    cases hord : orderedWinner c H k ws with
    | none =>
      have h0 : Pr{let μ ← $ᵗ L}[∃ j g w, (none : Option _) = some (j, g, w) ∧
          act (idx j) μ = lt₀ ∧ P (j, g, w)] = 0 :=
        prEvent_eq_zero_of_forall_not _ _ fun _ ⟨_, _, _, h, _⟩ => by simp at h
      rw [h0]
      simp
    | some x =>
      rcases x with ⟨j₀, g₀, w₀⟩
      by_cases hP : P (j₀, g₀, w₀)
      · have hiff : ∀ μ : L,
            (∃ j g w, some (j₀, g₀, w₀) = some (j, g, w) ∧
              act (idx j) μ = lt₀ ∧ P (j, g, w)) ↔ act (idx j₀) μ = lt₀ := by
          intro μ
          constructor
          · rintro ⟨j, g, w, h, hlt, -⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact hlt
          · intro hlt
            exact ⟨j₀, g₀, w₀, rfl, hlt, hP⟩
        rw [prEvent_iff _ _ _ hiff]
        have hbij : Function.Bijective (act (idx j₀)) := hact.1 (idx j₀)
        rw [SampleableType.prEvent_uniformSample_comp_of_bijective hbij (fun l => l = lt₀)]
        rw [SampleableType.prEvent_uniformSample_eq_singleton]
        have hpure : prEvent (pure (∃ x ∈ (some (j₀, g₀, w₀) : Option _), P x) : ProbComp Prop) = 1 := by
          simp [hP]
        rw [hpure, mul_one]
      · have h0 : Pr{let μ ← $ᵗ L}[∃ j g w, some (j₀, g₀, w₀) = some (j, g, w) ∧
            act (idx j) μ = lt₀ ∧ P (j, g, w)] = 0 := by
          refine prEvent_eq_zero_of_forall_not _ _ fun μ ⟨j, g, w, h, _, hPj⟩ => ?_
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact hP hPj
        have hpure : prEvent (pure (∃ x ∈ (some (j₀, g₀, w₀) : Option _), P x) : ProbComp Prop) = 0 := by
          simp [hP]
        rw [h0, hpure, mul_zero]
  -- Integrate `hinner` over `ws ← $ᵗ (Fin b → W)`.
  let : MeasurableSpace (Fin b → W) := ⊤
  rw [prEvent_bind_of_discrete]
  simp_rw [show ∀ ws : Fin b → W,
      prEvent ((fun μ => ∃ j g w, orderedWinner c H k ws = some (j, g, w) ∧
        act (idx j) μ = lt₀ ∧ P (j, g, w)) <$> ($ᵗ L)) =
      (Fintype.card L : ℝ≥0∞)⁻¹ *
        prEvent (pure (∃ x ∈ orderedWinner c H k ws, P x) : ProbComp Prop) from hinner]
  rw [MeasureTheory.lintegral_const_mul _ Measurable.of_discrete]
  congr 1
  rw [← prEvent_bind_of_discrete]
  simp only [bind_pure_comp, Functor.map]

/-! ### Independent cells over duplicate-free label lists -/

/-- Exact product law for independent predicates over a duplicate-free list of labels `ls`. -/
private theorem prEvent_forall_mem_nodup
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L] [SampleableType W]
    (m : M) (P : S × L → W → Prop) :
    ∀ (ls : List (S × L)), ls.Nodup →
      Pr{let chal ← $ᵗ (M × (S × L) → W)}[∀ ρ ∈ ls, P ρ (chal (m, ρ))] =
        (ls.map fun ρ => Pr{let w ← $ᵗ W}[P ρ w]).prod
  | [], _ => by
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.map_nil, List.prod_nil]
    exact prEvent_uniformSample_true _
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ha, hnd_as⟩ := hnd
    rw [List.map_cons, List.prod_cons]
    rw [prEvent_uniformTable_update (R := fun _ => W) (m, a)]
    have hiff : ∀ (u : W) (chal : M × (S × L) → W),
        (∀ ρ ∈ a :: as, P ρ (Function.update chal (m, a) u (m, ρ))) ↔
          P a u ∧ ∀ ρ ∈ as, P ρ (chal (m, ρ)) := by
      intro u chal
      constructor
      · intro h
        refine ⟨by simpa using h a List.mem_cons_self, fun ρ hρ => ?_⟩
        have hne : (m, ρ) ≠ (m, a) := fun heq => ha ((Prod.mk.inj heq).2 ▸ hρ)
        simpa [Function.update_of_ne hne] using h ρ (List.mem_cons_of_mem a hρ)
      · rintro ⟨h1, h2⟩ ρ hρ
        rcases List.mem_cons.mp hρ with rfl | hρ'
        · simpa using h1
        · have hne : (m, ρ) ≠ (m, a) := fun heq => ha ((Prod.mk.inj heq).2 ▸ hρ')
          simpa [Function.update_of_ne hne] using h2 ρ hρ'
    have heq :
        Pr{let u ← $ᵗ W; let chal ← $ᵗ (M × (S × L) → W)}[
          ∀ ρ ∈ a :: as, P ρ (Function.update chal (m, a) u (m, ρ))] =
        Pr{let u ← $ᵗ W; let chal ← $ᵗ (M × (S × L) → W)}[
          P a u ∧ ∀ ρ ∈ as, P ρ (chal (m, ρ))] :=
      prEvent_bind_congr' ($ᵗ W) _ _ fun u => prEvent_iff _ _ _ (hiff u)
    rw [heq, prEvent_bind_bind_and, prEvent_forall_mem_nodup m P as hnd_as]

/-- Exact failure probability over a duplicate-free list of labels `ls`: `(1 - p) ^ ls.length`. -/
private theorem prEvent_all_fail_nodup
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (H : X → V) (k : K) (m : M) (ls : List (S × L)) (hnd : ls.Nodup) :
    Pr{let chal ← $ᵗ (M × (S × L) → W)}[
      ∀ ρ ∈ ls, ¬ (c.search H k (chal (m, ρ))).isSome] =
      (1 - successProb c H k) ^ ls.length := by
  rw [prEvent_forall_mem_nodup m (fun _ w => ¬ (c.search H k w).isSome) ls hnd]
  have h1 : Pr{let w ← $ᵗ W}[¬ (c.search H k w).isSome] = 1 - successProb c H k :=
    prEvent_not_eq_one_sub (fun w => (c.search H k w).isSome)
  rw [List.map_const', List.prod_replicate, h1]

private theorem evalEpochList_isSome_iff
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} (idx : Fin b ↪ L)
    (H : X → V) (k : K) (μ : L) (row : L → W) :
    (evalEpochList c act idx H k μ row).isSome ↔
      ∃ j : Fin b, (c.search H k (row (act (idx j) μ))).isSome := by
  unfold evalEpochList
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨_, j, _, _, hsome, -⟩ := List.findSome?_eq_some_iff.mp hv
    obtain ⟨g, hg, -⟩ := Option.map_eq_some_iff.mp hsome
    exact ⟨j, by simp [hg]⟩
  · rintro ⟨j, hj⟩
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hj
    by_contra hnone
    have heq : (List.finRange b).findSome? (fun j' =>
        (c.search H k (row (act (idx j') μ))).map fun g' =>
          (j', act (idx j') μ, g', row (act (idx j') μ))) = none := by
      cases h : (List.finRange b).findSome? _ with
      | none => rfl
      | some v => exact absurd ⟨v, h⟩ hnone
    have hj' := List.findSome?_eq_none_iff.mp heq j (List.mem_finRange j)
    simp [hg] at hj'

/-- `signTwoLevel` succeeds iff some label in `scheduleLabels` passes `c.search`. -/
private theorem signTwoLevel_isSome_iff
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (chal : M × (S × L) → W) (k : K) (m : M)
    (ss : Fin E → S) (μs : Fin E → L) :
    (signTwoLevel c act sched H chal k m ss μs).isSome ↔
      ∃ ρ ∈ scheduleLabels act sched ss μs, (c.search H k (chal (m, ρ))).isSome := by
  unfold signTwoLevel EpochWin.pub idealEpochs scheduleLabels
  rw [Option.isSome_map, Option.isSome_iff_exists]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨_, e, _, _, hsome, -⟩ := List.findSome?_eq_some_iff.mp hw
    obtain ⟨v, heval, -⟩ := Option.map_eq_some_iff.mp hsome
    have hex : (evalEpochList c act (sched.index e) H k (μs e) (fun lt => chal (m, (ss e, lt)))).isSome := by
      simp [heval]
    obtain ⟨j, hj⟩ := (evalEpochList_isSome_iff c act (sched.index e) H k (μs e) _).mp hex
    refine ⟨(ss e, act (sched.index e j) (μs e)), ?_, hj⟩
    rw [List.mem_flatMap]
    refine ⟨e, List.mem_finRange e, ?_⟩
    rw [List.mem_map]
    exact ⟨j, List.mem_finRange j, rfl⟩
  · rintro ⟨ρ, hρ, hsome⟩
    rw [List.mem_flatMap] at hρ
    obtain ⟨e, -, hρe⟩ := hρ
    rw [List.mem_map] at hρe
    obtain ⟨j, -, rfl⟩ := hρe
    have hex_e : (evalEpochList c act (sched.index e) H k (μs e)
        (fun lt => chal (m, (ss e, lt)))).isSome :=
      (evalEpochList_isSome_iff c act (sched.index e) H k (μs e) _).mpr ⟨j, hsome⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hex_e
    by_contra hnone
    have heq : (List.finRange E).findSome? (fun e' =>
        (evalEpochList c act (sched.index e') H k (μs e') (fun lt => chal (m, (ss e', lt)))).map
          fun ⟨j', lt, g, w⟩ =>
            ({ epoch := e', rank := j', salt := ss e', mask := μs e',
               locktime := lt, payload := g, challenge := w,
               row := fun lt' => chal (m, (ss e', lt')) } : EpochWin S L W G sched)) = none := by
      cases h : (List.finRange E).findSome? _ with
      | none => rfl
      | some w => exact absurd ⟨w, h⟩ hnone
    have he' := List.findSome?_eq_none_iff.mp heq e (List.mem_finRange e)
    simp [hv] at he'

/-- **Owner: W3 (`Honest.lean`).**
    Exact fixed-schedule honest success probability: `1 - (1 - p)^d` where
    `d = (scheduleLabels act sched ss μs).dedup.length`. -/
theorem honest_success_fixed
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (k : K) (m : M) (ss : Fin E → S) (μs : Fin E → L) :
    HonestSuccessFixedStmt c act sched H k m ss μs := by
  unfold HonestSuccessFixedStmt
  rw [prEvent_eq_one_sub_not]
  congr 1
  have hiff : ∀ chal : M × (S × L) → W,
      (¬ (signTwoLevel c act sched H chal k m ss μs).isSome) ↔
        ∀ ρ ∈ (scheduleLabels act sched ss μs).dedup,
          ¬ (c.search H k (chal (m, ρ))).isSome := by
    intro chal
    rw [signTwoLevel_isSome_iff]
    simp only [not_exists, not_and, List.mem_dedup]
  rw [prEvent_iff _ _ _ hiff]
  exact prEvent_all_fail_nodup c H k m _ (List.nodup_dedup _)

private theorem scheduleLabels_length
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (ss : Fin E → S) (μs : Fin E → L) :
    (scheduleLabels act sched ss μs).length = sched.totalTries := by
  unfold scheduleLabels EpochSchedule.totalTries
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange]
  rw [← Fin.sum_univ_def]

private theorem scheduleLabels_nodup_of_injective
    (act : L → L → L) (hact : IsMaskAction act) {E : Nat} (sched : EpochSchedule L E)
    (ss : Fin E → S) (μs : Fin E → L) (hinj : Function.Injective ss) :
    (scheduleLabels act sched ss μs).Nodup := by
  unfold scheduleLabels
  rw [List.nodup_flatMap]
  refine ⟨fun e _ => ?_, ?_⟩
  · refine (List.nodup_finRange (sched.size e)).map ?_
    intro j₁ j₂ h
    have hlt : act (sched.index e j₁) (μs e) = act (sched.index e j₂) (μs e) :=
      (Prod.mk.inj h).2
    exact (sched.index e).injective ((hact.2 (μs e)).injective hlt)
  · refine (List.nodup_finRange E).pairwise_of_forall_ne fun e₁ _ e₂ _ hne => ?_
    intro ρ h₁ h₂
    rw [List.mem_map] at h₁ h₂
    obtain ⟨j₁, -, rfl⟩ := h₁
    obtain ⟨j₂, -, heq⟩ := h₂
    exact hne (hinj (Prod.mk.inj heq).1.symm)

/-- **Owner: W3 (`Honest.lean`) — Theorem E (`HonestSuccessTwoLevelStmt`).**
    Averaged honest success sandwich over uniform salts/masks for any `EpochSchedule L E`
    (no `E ≤ |S|` restriction). -/
theorem honest_success_twoLevel
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (k : K) (m : M) :
    HonestSuccessTwoLevelStmt (S := S) c act sched H k m := by
  intro hact
  dsimp only
  set p := successProb c H k
  set T := sched.totalTries
  set P := Pr{let chal ← $ᵗ (M × (S × L) → W)
              let ss ← $ᵗ (Fin E → S)
              let μs ← $ᵗ (Fin E → L)}[
    (signTwoLevel c act sched H chal k m ss μs).isSome] with hP_def
  have hP_swap :
      P = Pr{let ss ← $ᵗ (Fin E → S)
             let μs ← $ᵗ (Fin E → L)
             let chal ← $ᵗ (M × (S × L) → W)}[
        (signTwoLevel c act sched H chal k m ss μs).isSome] := by
    rw [hP_def]
    exact pr_rotate ($ᵗ (M × (S × L) → W)) ($ᵗ (Fin E → S)) ($ᵗ (Fin E → L))
      (fun chal ss μs => (signTwoLevel c act sched H chal k m ss μs).isSome)
  have h1mp_le : 1 - p ≤ 1 := tsub_le_self
  constructor
  · -- Lower bound: `(1 - (1 - p)^T) - choose(E,2)/|S| ≤ P`.
    have hlow : 1 - (1 - p) ^ T ≤ P + Pr{let ss ← $ᵗ (Fin E → S)}[¬ Function.Injective ss] := by
      have hsplit :
          1 - (1 - p) ^ T =
            Pr{let ss ← $ᵗ (Fin E → S)}[Function.Injective ss] * (1 - (1 - p) ^ T) +
            Pr{let ss ← $ᵗ (Fin E → S)}[¬ Function.Injective ss] * (1 - (1 - p) ^ T) := by
        rw [← add_mul, prEvent_add_prEvent_not_eq_prEvent_true ($ᵗ (Fin E → S)) Function.Injective,
          prEvent_uniformSample_true (Fin E → S), one_mul]
      rw [hsplit]
      refine add_le_add ?_ (mul_le_of_le_one_right' tsub_le_self)
      rw [hP_swap]
      have hge :
          Pr{let ss ← $ᵗ (Fin E → S)
             let μs ← $ᵗ (Fin E → L)
             let chal ← $ᵗ (M × (S × L) → W)}[
            Function.Injective ss ∧ (signTwoLevel c act sched H chal k m ss μs).isSome] ≤
          Pr{let ss ← $ᵗ (Fin E → S)
             let μs ← $ᵗ (Fin E → L)
             let chal ← $ᵗ (M × (S × L) → W)}[
            (signTwoLevel c act sched H chal k m ss μs).isSome] :=
        prEvent_bind_mono' _ _ _ fun ss _ => prEvent_bind_mono' _ _ _ fun μs _ =>
          prEvent_mono _ _ _ fun _ h => h.2
      refine le_trans ?_ hge
      let : MeasurableSpace (Fin E → S) := ⊤
      rw [prEvent_bind_of_discrete]
      have hterm (ss : Fin E → S) :
          Pr{let μs ← $ᵗ (Fin E → L)
             let chal ← $ᵗ (M × (S × L) → W)}[
            Function.Injective ss ∧
              (signTwoLevel c act sched H chal k m ss μs).isSome] =
          prEvent (pure (Function.Injective ss) : ProbComp Prop) * (1 - (1 - p) ^ T) := by
        by_cases hinj : Function.Injective ss
        · have hconst (μs : Fin E → L) :
              Pr{let chal ← $ᵗ (M × (S × L) → W)}[
                Function.Injective ss ∧ (signTwoLevel c act sched H chal k m ss μs).isSome] =
              1 - (1 - p) ^ T := by
            rw [prEvent_iff _ _ (fun chal => (signTwoLevel c act sched H chal k m ss μs).isSome = true)
              (fun chal => by simp [hinj])]
            rw [honest_success_fixed c act sched H k m ss μs]
            have hnd := scheduleLabels_nodup_of_injective act hact sched ss μs hinj
            rw [List.Nodup.dedup hnd, scheduleLabels_length]
          have hbind :
              Pr{let μs ← $ᵗ (Fin E → L); let chal ← $ᵗ (M × (S × L) → W)}[
                Function.Injective ss ∧ (signTwoLevel c act sched H chal k m ss μs).isSome] =
              1 - (1 - p) ^ T := by
            let : MeasurableSpace (Fin E → L) := ⊤
            rw [prEvent_bind_of_discrete]
            simp_rw [show ∀ μs : Fin E → L,
                prEvent ((fun chal => Function.Injective ss ∧
                  (signTwoLevel c act sched H chal k m ss μs).isSome) <$>
                  ($ᵗ (M × (S × L) → W))) = 1 - (1 - p) ^ T from hconst]
            rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
          simpa [hinj] using hbind
        · simp [hinj]
      have hsimp :
          (∫⁻ ss, Pr{let μs ← $ᵗ (Fin E → L)
                     let chal ← $ᵗ (M × (S × L) → W)}[
            Function.Injective ss ∧
              (signTwoLevel c act sched H chal k m ss μs).isSome] ∂𝒟[$ᵗ (Fin E → S)]) =
          Pr{let ss ← $ᵗ (Fin E → S)}[Function.Injective ss] * (1 - (1 - p) ^ T) := by
        simp_rw [hterm]
        rw [MeasureTheory.lintegral_mul_const _ Measurable.of_discrete]
        congr 1
        rw [← prEvent_bind_of_discrete]
        simp only [bind_pure_comp, Functor.map]
      exact le_of_eq hsimp.symm
    have hcol :
        Pr{let ss ← $ᵗ (Fin E → S)}[¬ Function.Injective ss] ≤
          ((E * (E - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card S := by
      have h := nonces_collide (T := E) (R := S)
      simpa [div_eq_mul_inv] using h
    exact tsub_le_iff_right.mpr (hlow.trans (add_le_add le_rfl hcol))
  · -- Upper bound: `P ≤ 1 - (1 - p)^T`.
    rw [hP_swap]
    refine prEvent_bind_le' _ _ _ fun ss _ => prEvent_bind_le' _ _ _ fun μs _ => ?_
    rw [honest_success_fixed c act sched H k m ss μs]
    have hlen : (scheduleLabels act sched ss μs).dedup.length ≤ T := by
      calc (scheduleLabels act sched ss μs).dedup.length
          ≤ (scheduleLabels act sched ss μs).length := List.Sublist.length_le (List.dedup_sublist _)
        _ = T := scheduleLabels_length act sched ss μs
    have hpow : (1 - p) ^ T ≤ (1 - p) ^ (scheduleLabels act sched ss μs).dedup.length :=
      pow_le_pow_of_le_one zero_le h1mp_le hlen
    exact tsub_le_tsub_left hpow 1

/-! ### Stopping-index law and capped expected tests -/

private theorem stopIndex_eq_none_iff
    (c : Construction X V K P N S_sig t W G)
    (H : X → V) (chal : M × (S × L) → W) (k : K) (m : M) (ls : List (S × L)) :
    stopIndex c H chal k m ls = none ↔
      ∀ ρ ∈ ls, ¬ (c.search H k (chal (m, ρ))).isSome := by
  unfold stopIndex
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h ρ hρ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
    have hi' := h ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩)
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false] at hi'
    exact hi'
  · intro h i _
    have hi := h ls[i.val] (List.getElem_mem i.isLt)
    simp [hi]

private theorem finRange_split {n : Nat} (i : Fin n) :
    List.finRange n =
      (List.finRange n).take i.val ++ i :: (List.finRange n).drop (i.val + 1) := by
  have h1 := (List.take_append_drop i.val (List.finRange n)).symm
  have hi : i.val < (List.finRange n).length := by simp [i.isLt]
  have hdrop : (List.finRange n).drop i.val =
      (List.finRange n)[i.val]'hi :: (List.finRange n).drop (i.val + 1) :=
    List.drop_eq_getElem_cons hi
  rw [hdrop, List.getElem_finRange] at h1
  exact h1

private theorem stopIndex_eq_some_iff
    (c : Construction X V K P N S_sig t W G)
    (H : X → V) (chal : M × (S × L) → W) (k : K) (m : M) (ls : List (S × L))
    (i : Fin ls.length) :
    stopIndex c H chal k m ls = some i ↔
      (∀ j : Fin ls.length, j < i → ¬ (c.search H k (chal (m, ls[j]))).isSome) ∧
        (c.search H k (chal (m, ls[i]))).isSome := by
  unfold stopIndex
  rw [List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨l₁, j, l₂, hsplit, hsome, hprev⟩
    split_ifs at hsome with hs
    obtain rfl := Option.some.inj hsome
    refine ⟨fun j' hj' => ?_, hs⟩
    have hj'_mem : j' ∈ l₁ := by
      have hmem : j' ∈ l₁ ++ j :: l₂ := by rw [← hsplit]; exact List.mem_finRange j'
      have hord : (l₁ ++ j :: l₂).Pairwise (· < ·) := by
        rw [← hsplit]
        exact List.pairwise_lt_finRange ls.length
      rw [List.pairwise_append] at hord
      rcases List.mem_append.mp hmem with h1 | h2
      · exact h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact absurd hj' (lt_irrefl _)
        · have hlt : j < j' := (List.pairwise_cons.mp hord.2.1).1 j' h3
          exact absurd (lt_trans hj' hlt) (lt_irrefl _)
    have hp := hprev j' hj'_mem
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false] at hp
    exact hp
  · rintro ⟨hprev, hs⟩
    refine ⟨(List.finRange ls.length).take i.val, i,
      (List.finRange ls.length).drop (i.val + 1), finRange_split i, ?_, fun j' hj' => ?_⟩
    · simp only [hs, ↓reduceIte]
    · have hlt : j' < i := by
        obtain ⟨k', hk', hget⟩ := List.getElem_of_mem hj'
        rw [List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt i.isLt)] at hk'
        rw [List.getElem_take, List.getElem_finRange] at hget
        rw [← hget]
        exact hk'
      have hf := hprev j' hlt
      exact ite_eq_right hf

/-- **Owner: W3 (`Honest.lean`).**
    Exact stopping-index law on a duplicate-free schedule `ls.Nodup`, including the
    explicit timeout atom `Pr[stopIndex = none] = (1 - p)^|ls|`. -/
theorem stopIndex_law
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (H : X → V) (k : K) (m : M) (ls : List (S × L)) :
    StopIndexLawStmt c H k m ls := by
  intro hnd
  dsimp only
  constructor
  · intro i
    have htake_nd : (ls.take i.val).Nodup := hnd.sublist (List.take_sublist i.val ls)
    have hnotmem : ls[i.val] ∉ ls.take i.val := by
      intro hmem
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt i.isLt)] at hj
      rw [List.getElem_take] at hget
      have heq := (List.Nodup.getElem_inj_iff hnd).mp hget
      omega
    have hiff : ∀ chal : M × (S × L) → W,
        stopIndex c H chal k m ls = some i ↔
          ∀ ρ ∈ ls[i.val] :: ls.take i.val,
            (if ρ = ls[i.val] then (c.search H k (chal (m, ρ))).isSome
             else ¬ (c.search H k (chal (m, ρ))).isSome) := by
      intro chal
      rw [stopIndex_eq_some_iff]
      constructor
      · rintro ⟨hprev, hs⟩ ρ hρ
        rcases List.mem_cons.mp hρ with rfl | hρ'
        · simpa using hs
        · have hne : ρ ≠ ls[i.val] := fun h => hnotmem (h ▸ hρ')
          simp only [hne, ↓reduceIte]
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hρ'
          rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt i.isLt)] at hj
          rw [List.getElem_take]
          exact hprev ⟨j, lt_trans hj i.isLt⟩ hj
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have hmem : ls[j.val] ∈ ls.take i.val := by
            rw [List.mem_iff_getElem]
            refine ⟨j.val, ?_, by rw [List.getElem_take]⟩
            rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt i.isLt)]
            exact hj
          have hne : ls[j.val] ≠ ls[i.val] := fun heq =>
            (ne_of_lt hj) (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq))
          have := h ls[j.val] (List.mem_cons_of_mem _ hmem)
          simpa [hne] using this
        · simpa using h ls[i.val] List.mem_cons_self
    rw [prEvent_iff _ _ _ hiff]
    let Q : S × L → W → Prop := fun ρ w =>
      if ρ = ls[i.val] then (c.search H k w).isSome = true else ¬ (c.search H k w).isSome = true
    rw [prEvent_forall_mem_nodup m Q (ls[i.val] :: ls.take i.val)
      (List.nodup_cons.mpr ⟨hnotmem, htake_nd⟩)]
    rw [List.map_cons, List.prod_cons, mul_comm]
    congr 1
    · have hmap :
          (ls.take i.val).map (fun ρ => Pr{let w ← $ᵗ W}[Q ρ w]) =
          List.replicate i.val (1 - successProb c H k) := by
        refine List.ext_getElem ?_ fun j hj₁ hj₂ => ?_
        · simp [Nat.le_of_lt i.isLt]
        · rw [List.getElem_map, List.getElem_take, List.getElem_replicate]
          have hj_lt : j < i.val := by simpa [Nat.le_of_lt i.isLt] using hj₁
          have hne : ls[j]'(lt_trans hj_lt i.isLt) ≠ ls[i.val] := fun heq =>
            (ne_of_lt hj_lt) ((List.Nodup.getElem_inj_iff hnd).mp heq)
          simp only [Q, hne, ↓reduceIte]
          exact prEvent_not_eq_one_sub (fun w => (c.search H k w).isSome)
      rw [hmap, List.prod_replicate]
    · simp [Q, successProb]
  · rw [prEvent_iff _ _ _ (stopIndex_eq_none_iff c H · k m ls)]
    exact prEvent_all_fail_nodup c H k m ls hnd

private theorem lt_testsRun_iff
    (c : Construction X V K P N S_sig t W G)
    (H : X → V) (chal : M × (S × L) → W) (k : K) (m : M) (ls : List (S × L))
    (i : Nat) (hi : i < ls.length) :
    i < testsRun c H chal k m ls ↔
      ∀ ρ ∈ ls.take i, ¬ (c.search H k (chal (m, ρ))).isSome := by
  unfold testsRun
  cases hst : stopIndex c H chal k m ls with
  | none =>
    simp only [hi, true_iff]
    intro ρ hρ
    exact (stopIndex_eq_none_iff c H chal k m ls).mp hst ρ (List.mem_of_mem_take hρ)
  | some j =>
    dsimp only
    obtain ⟨hprev, hs⟩ := (stopIndex_eq_some_iff c H chal k m ls j).mp hst
    constructor
    · intro hlt ρ hρ
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hρ
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] at hr
      rw [List.getElem_take]
      exact hprev ⟨r, lt_trans hr hi⟩ (Fin.mk_lt_mk.mpr (by omega))
    · intro hfail
      by_contra hge
      have hj_lt : j.val < i := by omega
      have hmem : ls[j.val] ∈ ls.take i := by
        rw [List.mem_iff_getElem]
        refine ⟨j.val, ?_, by rw [List.getElem_take]⟩
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
        exact hj_lt
      exact hfail ls[j.val] hmem hs

private theorem mul_sum_one_sub_pow (p : ℝ≥0∞) (hp : p ≤ 1) :
    ∀ n : Nat, p * (∑ i ∈ Finset.range n, (1 - p) ^ i) = 1 - (1 - p) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, mul_sum_one_sub_pow p hp n]
    have hadd : p + (1 - p) = 1 := add_tsub_cancel_of_le hp
    have hpow_le : (1 - p) ^ n ≤ 1 := pow_le_one' tsub_le_self n
    have hpow_succ_ne_top : (1 - p) ^ (n + 1) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pow_le_one' tsub_le_self (n + 1))
    refine ENNReal.eq_sub_of_add_eq hpow_succ_ne_top ?_
    calc (1 - (1 - p) ^ n) + p * (1 - p) ^ n + (1 - p) ^ (n + 1)
        = (1 - (1 - p) ^ n) + (p * (1 - p) ^ n + (1 - p) * (1 - p) ^ n) := by
          rw [pow_succ', add_assoc]
      _ = (1 - (1 - p) ^ n) + (p + (1 - p)) * (1 - p) ^ n := by rw [← add_mul]
      _ = (1 - (1 - p) ^ n) + (1 - p) ^ n := by rw [hadd, one_mul]
      _ = 1 := tsub_add_cancel_of_le hpow_le

/-- **Owner: W3 (`Honest.lean`).**
    Exact capped expected logical tests on a duplicate-free schedule `ls.Nodup`:
    `∑_{i < T} (1 - p)^i`, satisfying `p * E[N] = 1 - (1 - p)^T`. -/
theorem mean_tests_distinct
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (H : X → V) (k : K) (m : M) (ls : List (S × L)) :
    MeanTestsDistinctStmt c H k m ls := by
  intro hnd
  dsimp only
  have hsum : expectedTests c H k m ls = ∑ i ∈ Finset.range ls.length, (1 - successProb c H k) ^ i := by
    unfold expectedTests
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < ls.length := Finset.mem_range.mp hi
    rw [prEvent_iff _ _ _ (fun chal => lt_testsRun_iff c H chal k m ls i hlt)]
    rw [prEvent_all_fail_nodup c H k m (ls.take i) (hnd.sublist (List.take_sublist i ls))]
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
  refine ⟨hsum, ?_⟩
  rw [hsum]
  exact mul_sum_one_sub_pow (successProb c H k) (successProb_le_one c H k) ls.length

end HonestAndMask

section LocktimeFinalityProof

/-- **Owner: W3 (`Honest.lean`).**
    Bitcoin Core `IsFinalTx` finality for arbitrary 32-bit locktime when every input has
    `nSequence = 0xffffffff`. -/
theorem allFinal_locktime (tx : LocktimeTx) : AllFinalLocktimeStmt tx := by
  intro hfinal l height mtp
  unfold isFinalTx withLocktime
  split_ifs <;> first | rfl | exact List.all_eq_true.mpr fun i hi => beq_iff_eq.mpr (hfinal i hi)

end LocktimeFinalityProof

end Introspection.Script.TwoLevel
