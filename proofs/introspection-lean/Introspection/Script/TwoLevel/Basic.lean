import Introspection.Script.TwoLevel.Interface
import Introspection.Script.Prob

/-! Shared helper lemmas for the `two-level` signing security proof (Workstream W1):
    characterizations of `evalEpochList` and `idealEpochs`, `HonestEpochOutcome`,
    `patchEpoch` simplification lemmas, ideal-win cover splits, and probability helpers. -/

namespace Introspection.Script.TwoLevel
open OracleComp OracleSpec Malleable Introspection.Script MeasureTheory
open scoped ENNReal

section EpochHelpers

variable {X V K P N S_sig M S L W G : Type} {t : Nat}

/-- General characterization of `List.findSome?` on `List.finRange n`:
    it returns `some y` iff there is an index `i : Fin n` with `f i = some y` and
    every strictly smaller index maps to `none`. -/
theorem findSome?_finRange_eq_some_iff {n : Nat} {α : Type} (f : Fin n → Option α) (y : α) :
    (List.finRange n).findSome? f = some y ↔
      ∃ i : Fin n, f i = some y ∧ ∀ j : Fin n, j < i → f j = none := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [List.finRange_succ, List.findSome?_cons]
    cases hf0 : f 0 with
    | some z =>
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨0, hf0, fun j hj => absurd hj (Nat.not_lt_zero j.val)⟩
      · rintro ⟨i, hi, hlt⟩
        cases i using Fin.cases with
        | zero =>
          rw [hf0] at hi
          exact Option.some.inj hi
        | succ i' =>
          have h0 := hlt 0 (Fin.succ_pos i')
          rw [hf0] at h0
          exact absurd h0 (by simp)
    | none =>
      simp only [List.findSome?_map]
      rw [ih (f ∘ Fin.succ)]
      constructor
      · rintro ⟨i, hi, hlt⟩
        refine ⟨i.succ, hi, fun j hj => ?_⟩
        cases j using Fin.cases with
        | zero => exact hf0
        | succ j' => exact hlt j' (Fin.succ_lt_succ_iff.mp hj)
      · rintro ⟨i, hi, hlt⟩
        cases i using Fin.cases with
        | zero =>
          rw [hf0] at hi
          exact absurd hi (by simp)
        | succ i' =>
          exact ⟨i', hi, fun j hj => hlt j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩

/-- General characterization of `List.findSome?` returning `none` on `List.finRange n`. -/
theorem findSome?_finRange_eq_none_iff {n : Nat} {α : Type} (f : Fin n → Option α) :
    (List.finRange n).findSome? f = none ↔ ∀ i : Fin n, f i = none := by
  rw [List.findSome?_eq_none_iff]
  simp

/-- Exact characterization of `evalEpochList` returning `some (j, lt, g, w)`. -/
theorem evalEpochList_eq_some_iff (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} (idx : Fin b ↪ L)
    (H : X → V) (k : K) (μ : L) (row : L → W)
    (j : Fin b) (lt : L) (g : G) (w : W) :
    evalEpochList c act idx H k μ row = some (j, lt, g, w) ↔
      lt = act (idx j) μ ∧
      w = row lt ∧
      c.search H k w = some g ∧
      ∀ i : Fin b, i < j → c.search H k (row (act (idx i) μ)) = none := by
  unfold evalEpochList
  rw [findSome?_finRange_eq_some_iff]
  constructor
  · rintro ⟨j', hj', hlt⟩
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hj'
    obtain ⟨g', hg', rfl, rfl, rfl, rfl⟩ := hj'
    refine ⟨rfl, rfl, hg', fun i hi => ?_⟩
    have hnone := hlt i hi
    simpa [Option.map_eq_none_iff] using hnone
  · rintro ⟨rfl, rfl, hg, hlt⟩
    refine ⟨j, ?_, fun i hi => ?_⟩
    · simp [hg]
    · simp [hlt i hi]

/-- Exact characterization of `evalEpochList` returning `none`. -/
theorem evalEpochList_eq_none_iff (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} (idx : Fin b ↪ L)
    (H : X → V) (k : K) (μ : L) (row : L → W) :
    evalEpochList c act idx H k μ row = none ↔
      ∀ j : Fin b, c.search H k (row (act (idx j) μ)) = none := by
  unfold evalEpochList
  rw [findSome?_finRange_eq_none_iff]
  simp [Option.map_eq_none_iff]

/-- Exact characterization of `idealEpochs` returning `some w`. -/
theorem idealEpochs_eq_some_iff (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (k : K) (ss : Fin E → S) (μs : Fin E → L) (rows : Fin E → L → W)
    (w : EpochWin S L W G sched) :
    idealEpochs c act sched H k ss μs rows = some w ↔
      w.salt = ss w.epoch ∧
      w.mask = μs w.epoch ∧
      w.row = rows w.epoch ∧
      evalEpochList c act (sched.index w.epoch) H k (μs w.epoch) (rows w.epoch) =
        some (w.rank, w.locktime, w.payload, w.challenge) ∧
      ∀ e : Fin E, e < w.epoch →
        evalEpochList c act (sched.index e) H k (μs e) (rows e) = none := by
  unfold idealEpochs
  rw [findSome?_finRange_eq_some_iff]
  constructor
  · rintro ⟨e, he, hlt⟩
    simp only [Option.map_eq_some_iff] at he
    obtain ⟨⟨j, lt, g, ch⟩, hev, rfl⟩ := he
    refine ⟨rfl, rfl, rfl, hev, fun e' he' => ?_⟩
    have hnone := hlt e' he'
    simpa [Option.map_eq_none_iff] using hnone
  · rintro ⟨hsalt, hmask, hrow, hev, hlt⟩
    refine ⟨w.epoch, ?_, fun e' he' => ?_⟩
    · simp only [Option.map_eq_some_iff]
      refine ⟨(w.rank, w.locktime, w.payload, w.challenge), hev, ?_⟩
      cases w
      dsimp only at hsalt hmask hrow
      subst hsalt hmask hrow
      rfl
    · simp [hlt e' he']

/-- Exact characterization of `idealEpochs` returning `none`. -/
theorem idealEpochs_eq_none_iff (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (k : K) (ss : Fin E → S) (μs : Fin E → L) (rows : Fin E → L → W) :
    idealEpochs c act sched H k ss μs rows = none ↔
      ∀ e : Fin E, evalEpochList c act (sched.index e) H k (μs e) (rows e) = none := by
  unfold idealEpochs
  rw [findSome?_finRange_eq_none_iff]
  simp [Option.map_eq_none_iff]

/-- Any outcome of `idealEpochs` satisfies `HonestEpochOutcome`. -/
theorem idealEpochs_honest (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (k : K) (ss : Fin E → S) (μs : Fin E → L) (rows : Fin E → L → W) :
    HonestEpochOutcome c act sched H k (idealEpochs c act sched H k ss μs rows) := by
  cases hr : idealEpochs c act sched H k ss μs rows with
  | none => trivial
  | some w =>
    obtain ⟨_, hmask, hrow, hev, _⟩ := (idealEpochs_eq_some_iff c act sched H k ss μs rows w).mp hr
    obtain ⟨hlt, hch, hsearch, hpre⟩ :=
      (evalEpochList_eq_some_iff c act (sched.index w.epoch) H k (μs w.epoch) (rows w.epoch)
        w.rank w.locktime w.payload w.challenge).mp hev
    rw [← hmask] at hlt hpre
    rw [← hrow] at hch hpre
    exact ⟨hlt, hch, hsearch, hpre⟩

/-- Which epoch succeeds and with which `(rank, locktime, payload, challenge)` depends only
    on `(H, k, μs, rows)`, not on the salts `ss`. -/
theorem idealEpochs_cases (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (k : K) (μs : Fin E → L) (rows : Fin E → L → W) :
    (∀ ss : Fin E → S, idealEpochs c act sched H k ss μs rows = none) ∨
    ∃ (e : Fin E) (j : Fin (sched.size e)) (lt : L) (g : G) (w : W),
      ∀ ss : Fin E → S,
        idealEpochs c act sched H k ss μs rows = some
          { epoch := e
            rank := j
            salt := ss e
            mask := μs e
            locktime := lt
            payload := g
            challenge := w
            row := rows e } := by
  let f : Fin E → Option (Σ e : Fin E, Fin (sched.size e) × L × G × W) := fun e =>
    (evalEpochList c act (sched.index e) H k (μs e) (rows e)).map fun x => ⟨e, x⟩
  cases hf : (List.finRange E).findSome? f with
  | none =>
    left
    intro ss
    rw [idealEpochs_eq_none_iff]
    intro e
    have hnone := (findSome?_finRange_eq_none_iff f).mp hf e
    simpa [f, Option.map_eq_none_iff] using hnone
  | some p =>
    obtain ⟨e, j, lt, g, w⟩ := p
    obtain ⟨e', he', hlt⟩ := (findSome?_finRange_eq_some_iff f ⟨e, j, lt, g, w⟩).mp hf
    simp only [f, Option.map_eq_some_iff] at he'
    obtain ⟨⟨j', lt', g', w'⟩, hev, heq⟩ := he'
    cases heq
    right
    refine ⟨e, j, lt, g, w, fun ss => ?_⟩
    rw [idealEpochs_eq_some_iff]
    refine ⟨rfl, rfl, rfl, hev, fun e₀ he₀ => ?_⟩
    have hnone := hlt e₀ he₀
    simpa [f, Option.map_eq_none_iff] using hnone

/-- `patchEpoch` leaves every label with a different message unchanged. -/
theorem patchEpoch_of_ne_msg [DecidableEq M] [DecidableEq S] {E : Nat} {sched : EpochSchedule L E}
    (chal : M × (S × L) → W) (m : M) (r : Option (EpochWin S L W G sched))
    (l : M × (S × L)) (h : l.1 ≠ m) :
    patchEpoch chal m r l = chal l := by
  rcases r with _ | w
  · rfl
  · simp [patchEpoch, h]

/-- `patchEpoch` leaves every label whose salt differs from the winning salt unchanged. -/
theorem patchEpoch_of_ne_salt [DecidableEq M] [DecidableEq S] {E : Nat} {sched : EpochSchedule L E}
    (chal : M × (S × L) → W) (m : M) (r : Option (EpochWin S L W G sched))
    (l : M × (S × L)) (h : ∀ w, r = some w → l.2.1 ≠ w.salt) :
    patchEpoch chal m r l = chal l := by
  rcases r with _ | w
  · rfl
  · simp [patchEpoch, h w rfl]

/-- `patchEpoch` reads from `w.row` at the winning salt and requested message. -/
theorem patchEpoch_some_apply [DecidableEq M] [DecidableEq S] {E : Nat} {sched : EpochSchedule L E}
    (chal : M × (S × L) → W) (m : M) (w : EpochWin S L W G sched) (lt : L) :
    patchEpoch chal m (some w) (m, (w.salt, lt)) = w.row lt := by
  simp [patchEpoch]

/-- Splitting `idealWinWith` (changed-message rule) into `badHEpoch` or `varWinChanged`. -/
theorem idealWinChanged_cover [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G) {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : Tree X V M (S × L) W G) (r : Option (EpochWin S L W G sched))
    (h : idealWinWith c changedMessageRule H chal k a r) :
    badHEpoch c H chal k a r ∨ varWinChanged c H chal k a r := by
  unfold idealWinWith at h
  unfold badHEpoch varWinChanged
  cases hp : a.run H chal with
  | output m ρ g =>
    simp only [hp, Construction.verify, Bool.and_eq_true] at h
    exact Or.inl h.1
  | request m next =>
    simp only [hp, changedMessageRule, Construction.verify, Bool.and_eq_true] at h
    obtain ⟨hne, hv, hc⟩ := h
    rw [patchEpoch_of_ne_msg chal m r (_, _) hne] at hc
    by_cases hm : c.baseOf ((next (EpochWin.pub r)).run H (patchEpoch chal m r)).2.2 ∈
        c.base.mall H (c.base.pk k) (releasedEpoch c r)
    · exact Or.inr ⟨hne, hc, hv, hm⟩
    · exact Or.inl ⟨hv, hm⟩

/-- Splitting `idealWinWith` (changed-label rule) into `badHEpoch` or `varWinChangedLabel`. -/
theorem idealWinChangedLabel_cover [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G) {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : Tree X V M (S × L) W G) (r : Option (EpochWin S L W G sched))
    (h : idealWinWith c changedLabelRule H chal k a r) :
    badHEpoch c H chal k a r ∨ varWinChangedLabel c H chal k a r := by
  unfold idealWinWith at h
  unfold badHEpoch varWinChangedLabel
  cases hp : a.run H chal with
  | output m ρ g =>
    simp only [hp, Construction.verify, Bool.and_eq_true] at h
    exact Or.inl h.1
  | request m next =>
    simp only [hp, Construction.verify, Bool.and_eq_true] at h
    obtain ⟨hrule, hv, hc⟩ := h
    by_cases hm : c.baseOf ((next (EpochWin.pub r)).run H (patchEpoch chal m r)).2.2 ∈
        c.base.mall H (c.base.pk k) (releasedEpoch c r)
    · exact Or.inr ⟨hrule, hc, hv, hm⟩
    · exact Or.inl ⟨hv, hm⟩

/-- Splitting `idealWinMask` into `badHMask` or `varWinMask`. -/
theorem idealWinMask_cover [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G) {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : MaskTree X V M S L W G) (r : Option (EpochWin S L W G sched))
    (h : idealWinMask c H chal k a r) :
    badHMask c H chal k a r ∨ varWinMask c H chal k a r := by
  unfold idealWinMask at h
  unfold badHMask varWinMask
  cases hp : a.run H chal with
  | output m ρ g =>
    simp only [hp, Construction.verify, Bool.and_eq_true] at h
    exact Or.inl h.1
  | request m next =>
    simp only [hp, Construction.verify, Bool.and_eq_true] at h
    obtain ⟨hne, hv, hc⟩ := h
    rw [patchEpoch_of_ne_msg chal m r (_, _) hne] at hc
    by_cases hm : c.baseOf ((next (EpochWin.pubWithMask r)).run H (patchEpoch chal m r)).2.2 ∈
        c.base.mall H (c.base.pk k) (releasedEpoch c r)
    · exact Or.inr ⟨hne, hc, hv, hm⟩
    · exact Or.inl ⟨hv, hm⟩

end EpochHelpers

section ProbHelpers

/-- Continuation events equal on the support remain equal after a common draw. -/
theorem prEvent_bind_congr_of_support {α : Type} (mx : ProbComp α)
    (f g : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) = prEvent (g a)) :
    prEvent (mx >>= f) = prEvent (mx >>= g) :=
  le_antisymm
    (prEvent_bind_mono' mx f g fun a ha => le_of_eq (h a ha))
    (prEvent_bind_mono' mx g f fun a ha => le_of_eq (h a ha).symm)

/-- A bound `prEvent (f a) ≤ prEvent (g a) + ε` on the support survives a common draw. -/
theorem prEvent_bind_le_add_of_support {α : Type} (mx : ProbComp α)
    (f g : α → ProbComp Prop) (ε : ℝ≥0∞)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a) + ε) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) + ε := by
  have hcombo := prEvent_bind_le_combo mx f g (fun _ => pure False) 1 ε
    (fun a ha => by simpa using h a ha)
  simpa using hcombo

/-- Disjoint finite union of events has probability equal to the sum of probabilities. -/
theorem prEvent_exists_disjoint_eq_sum {α ι : Type} [Fintype ι] (mx : ProbComp α)
    (P : ι → α → Prop) (hdisj : ∀ a i j, P i a → P j a → i = j) :
    Pr{let a ← mx}[∃ i : ι, P i a] = ∑ i : ι, Pr{let a ← mx}[P i a] := by
  classical
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist mx _ measurable_from_top]
  simp_rw [prEvent_eq_evalDist mx _ measurable_from_top]
  have hset : {a : α | ∃ i : ι, P i a} = ⋃ i ∈ (Finset.univ : Finset ι), {a : α | P i a} := by
    ext a
    simp
  rw [hset, measure_biUnion_finset]
  · intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro a hi hj
    exact hij (hdisj a i j hi hj)
  · intro i _
    exact MeasurableSet.of_discrete

/-- Splitting a uniform table on `D₁ ⊕ D₂` into two independent uniform tables. -/
theorem prEvent_uniformTable_sum {D₁ D₂ W : Type}
    [Fintype D₁] [Fintype D₂] [DecidableEq D₁] [DecidableEq D₂] [SampleableType W]
    (E : (D₁ ⊕ D₂ → W) → Prop) :
    Pr{let g ← $ᵗ (D₁ ⊕ D₂ → W)}[E g] =
      Pr{let g₁ ← $ᵗ (D₁ → W); let g₂ ← $ᵗ (D₂ → W)}[E (Sum.elim g₁ g₂)] := by
  refine (SampleableType.prEvent_uniformSample_pair_of_bijective
    (g := fun (g₁ : D₁ → W) (g₂ : D₂ → W) => (Sum.elim g₁ g₂ : D₁ ⊕ D₂ → W)) ?_ E).symm
  refine ⟨fun x y h => ?_, fun g => ⟨(fun d₁ => g (.inl d₁), fun d₂ => g (.inr d₂)), ?_⟩⟩
  · obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    simp only [Function.uncurry_apply_pair] at h
    refine Prod.ext (funext fun d₁ => ?_) (funext fun d₂ => ?_)
    · simpa using congrFun h (.inl d₁)
    · simpa using congrFun h (.inr d₂)
  · funext d
    cases d <;> rfl

/-- Splitting a uniform `Fin E → α` table at a chosen index `e₀` into a uniform value at `e₀`
    and an independent uniform `Fin E → α` table (whose `e₀` entry is overwritten). -/
theorem prEvent_uniformTable_update_const {D A : Type} [DecidableEq D] [Finite D]
    [SampleableType A] [SampleableType (D → A)] (j : D) (E : (D → A) → Prop) :
    Pr{let g ← $ᵗ (D → A)}[E g] =
      Pr{let u ← $ᵗ A; let g ← $ᵗ (D → A)}[E (Function.update g j u)] :=
  prEvent_uniformTable_update (R := fun _ => A) j E

end ProbHelpers

end Introspection.Script.TwoLevel
