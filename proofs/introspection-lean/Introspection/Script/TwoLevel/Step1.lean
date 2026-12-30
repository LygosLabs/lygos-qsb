import Introspection.Script.TwoLevel.Basic
import Introspection.Script.Step1

/-! Step 1 whole-transcript coupling for `two-level` signing (Workstream W1):
    proves `BadSaltBoundStmt`, `CoupleChangedStmt`, `BadSaltChangedLabelBoundStmt`,
    `CoupleChangedLabelStmt`, and `CoupleMaskLeakStmt`. -/

namespace Introspection.Script.TwoLevel
open OracleComp OracleSpec Malleable Introspection.Script
open scoped ENNReal

variable {X V K P N S_sig M S L W G : Type} {t E : Nat}

/-! ## Shared Whole-Row Exchange Involution -/

section ExchangeEpoch

/-- Splice `E` fresh rows `rows e` into table `chal` at message `m` on salts `ss e`. -/
noncomputable def spliceRows (chal : M × (S × L) → W) (m : M)
    (ss : Fin E → S) (rows : Fin E → L → W) : M × (S × L) → W :=
  open Classical in
  fun l =>
    if h : l.1 = m ∧ ∃ e : Fin E, ss e = l.2.1 then
      rows h.2.choose l.2.2
    else chal l

theorem spliceRows_apply_epoch (chal : M × (S × L) → W) (m : M)
    (ss : Fin E → S) (hinj : Function.Injective ss) (rows : Fin E → L → W)
    (e : Fin E) (lt : L) :
    spliceRows chal m ss rows (m, (ss e, lt)) = rows e lt := by
  classical
  have h : (m, (ss e, lt)).1 = m ∧ ∃ e' : Fin E, ss e' = (m, (ss e, lt)).2.1 :=
    ⟨rfl, ⟨e, rfl⟩⟩
  unfold spliceRows
  rw [dite_eq_left h]
  have heq : h.2.choose = e := hinj h.2.choose_spec
  rw [heq]

theorem spliceRows_of_not (chal : M × (S × L) → W) (m : M)
    (ss : Fin E → S) (rows : Fin E → L → W) (l : M × (S × L))
    (hl : ¬ (l.1 = m ∧ ∃ e : Fin E, ss e = l.2.1)) :
    spliceRows chal m ss rows l = chal l := by
  classical
  unfold spliceRows
  rw [dite_eq_right hl]

/-- Outside the hidden-salt event, `spliceRows` agrees pointwise with `patchEpoch`. -/
theorem spliceRows_eq_patchEpoch_of_not_hidden [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G) (act : L → L → L)
    (sched : EpochSchedule L E) (H : X → V) (k : K)
    (chal : M × (S × L) → W) (m : M)
    (ss : Fin E → S) (hinj : Function.Injective ss)
    (μs : Fin E → L) (rows : Fin E → L → W) (l : M × (S × L))
    (hnot : ¬ (l.1 = m ∧ (∃ e : Fin E, l.2.1 = ss e) ∧
      ∀ w : EpochWin S L W G sched,
        idealEpochs c act sched H k ss μs rows = some w → l.2.1 ≠ w.salt)) :
    spliceRows chal m ss rows l =
      patchEpoch chal m (idealEpochs c act sched H k ss μs rows) l := by
  classical
  set r := idealEpochs c act sched H k ss μs rows with hr
  by_cases hl : l.1 = m ∧ ∃ e : Fin E, ss e = l.2.1
  · have hex : ∃ w : EpochWin S L W G sched, r = some w ∧ l.2.1 = w.salt := by
      by_contra hcon
      refine hnot ⟨hl.1, ?_, fun w hw hEq => hcon ⟨w, hw, hEq⟩⟩
      obtain ⟨e, he⟩ := hl.2
      exact ⟨e, he.symm⟩
    obtain ⟨w, hw, hlsalt⟩ := hex
    obtain ⟨hwsalt, _, hwrow, _, _⟩ :=
      (idealEpochs_eq_some_iff c act sched H k ss μs rows w).mp (hr ▸ hw)
    have hchoose : hl.2.choose = w.epoch :=
      hinj (hl.2.choose_spec.trans (hlsalt.trans hwsalt))
    unfold spliceRows
    rw [dite_eq_left hl, hchoose, ← hwrow, hw]
    simp [patchEpoch, hl.1, hlsalt]
  · rw [spliceRows_of_not chal m ss rows l hl]
    cases hw : r with
    | none => rfl
    | some w =>
      obtain ⟨hwsalt, _, _, _, _⟩ :=
        (idealEpochs_eq_some_iff c act sched H k ss μs rows w).mp (hr ▸ hw)
      have hne : ¬ (l.1 = m ∧ l.2.1 = w.salt) := fun ⟨hm, hs⟩ =>
        hl ⟨hm, w.epoch, hwsalt.symm.trans hs.symm⟩
      simp [patchEpoch, hne]

/-- Whole-row exchange coupling for any phase-1 strategy with a message extractor `reqMsg`:
    when `ss` is injective and phase 1 never queries `(m, (ss e, _))`, exchange the `E`
    table rows at `(m, ss e)` with the fresh `rows`. -/
noncomputable def exchangeEpoch {α : Type} (H : X → V) (reqMsg : α → Option M)
    (a : Strategy X V (M × (S × L)) W α) (ss : Fin E → S)
    (x : (M × (S × L) → W) × (Fin E → L → W)) :
    (M × (S × L) → W) × (Fin E → L → W) :=
  open Classical in
  match reqMsg (a.run H x.1) with
  | none => x
  | some m =>
    if Function.Injective ss ∧
        ∀ l ∈ a.labels H x.1, l.1 = m → ∀ e : Fin E, l.2.1 ≠ ss e then
      (spliceRows x.1 m ss x.2, fun e lt => x.1 (m, (ss e, lt)))
    else x

theorem exchangeEpoch_involutive {α : Type} (H : X → V) (reqMsg : α → Option M)
    (a : Strategy X V (M × (S × L)) W α) (ss : Fin E → S)
    (x : (M × (S × L) → W) × (Fin E → L → W)) :
    exchangeEpoch H reqMsg a ss (exchangeEpoch H reqMsg a ss x) = x := by
  classical
  obtain ⟨chal, rows⟩ := x
  cases hp : reqMsg (a.run H chal) with
  | none =>
    have e : exchangeEpoch H reqMsg a ss (chal, rows) = (chal, rows) := by
      simp only [exchangeEpoch, hp]
    rw [e, e]
  | some m =>
    by_cases hg : Function.Injective ss ∧
        ∀ l ∈ a.labels H chal, l.1 = m → ∀ e : Fin E, l.2.1 ≠ ss e
    · have e : exchangeEpoch H reqMsg a ss (chal, rows) =
          (spliceRows chal m ss rows, fun e lt => chal (m, (ss e, lt))) := by
        simp only [exchangeEpoch, hp, ite_eq_left hg]
      set chal' := spliceRows chal m ss rows with hchal'
      have hagree : ∀ l ∈ a.labels H chal, chal' l = chal l := fun l hl =>
        spliceRows_of_not chal m ss rows l fun ⟨hm, e, he⟩ => hg.2 l hl hm e he.symm
      obtain ⟨hrun, hlab⟩ := Strategy.run_congr H chal chal' a hagree
      have hg' : Function.Injective ss ∧
          ∀ l ∈ a.labels H chal', l.1 = m → ∀ e : Fin E, l.2.1 ≠ ss e := by
        rw [hlab]; exact hg
      have e' : exchangeEpoch H reqMsg a ss (chal', fun e lt => chal (m, (ss e, lt))) =
          (spliceRows chal' m ss (fun e lt => chal (m, (ss e, lt))),
           fun e lt => chal' (m, (ss e, lt))) := by
        simp only [exchangeEpoch, hrun, hp, ite_eq_left hg']
      rw [e, e']
      refine Prod.ext (funext fun l => ?_) (funext fun i => funext fun lt => ?_)
      · dsimp only
        by_cases hl : l.1 = m ∧ ∃ i : Fin E, ss i = l.2.1
        · unfold spliceRows
          rw [dite_eq_left hl]
          have hpair : (m, (ss hl.2.choose, l.2.2)) = l :=
            Prod.ext hl.1.symm (Prod.ext hl.2.choose_spec rfl)
          exact congrArg chal hpair
        · rw [spliceRows_of_not chal' m ss _ l hl, hchal', spliceRows_of_not chal m ss rows l hl]
      · exact spliceRows_apply_epoch chal m ss hg.1 rows i lt
    · have e : exchangeEpoch H reqMsg a ss (chal, rows) = (chal, rows) := by
        simp only [exchangeEpoch, hp, ite_eq_right hg]
      rw [e, e]

theorem exchangeEpoch_bijective {α : Type} (H : X → V) (reqMsg : α → Option M)
    (a : Strategy X V (M × (S × L)) W α) (ss : Fin E → S) :
    Function.Bijective (exchangeEpoch (W := W) H reqMsg a ss) :=
  Function.Involutive.bijective (exchangeEpoch_involutive H reqMsg a ss)

def Move.reqMsg : Move X V M (S × L) W G → Option M
  | .output _ _ _ => none
  | .request m _ => some m

def MaskMove.reqMsg : MaskMove X V M S L W G → Option M
  | .output _ _ _ => none
  | .request m _ => some m

end ExchangeEpoch

/-! ## Shared Salt-Hit Probability Bound -/

section SaltBound

/-- Generic salt-hit + collision bound covering `badSalt`, `badSaltChangedLabel`,
    and `badSaltMask` uniformly. -/
theorem salt_hit_union_bound [Fintype S] [SampleableType S]
    (L₁ : List S) (F : (Fin E → S) → List S) (q₁ q₂ : Nat)
    (hL₁ : L₁.length ≤ q₁) (eOpt : Option (Fin E))
    (hF_indep : ∀ e : Fin E, (∀ e₀, eOpt = some e₀ → e ≠ e₀) →
      ∀ ss u, F (Function.update ss e u) = F ss)
    (hF_len : ∀ ss, (F ss).length ≤ q₂) :
    Pr{let ss ← $ᵗ (Fin E → S)}[
      (∃ e, ss e ∈ L₁) ∨ ¬ Function.Injective ss ∨
      (∃ e, (∀ e₀, eOpt = some e₀ → e ≠ e₀) ∧ ss e ∈ F ss)] ≤
      saltError (q₁ + q₂) E (Fintype.card S) := by
  have h₁ : Pr{let ss ← $ᵗ (Fin E → S)}[∃ e, ss e ∈ L₁] ≤
      E * ((q₁ : ℝ≥0∞) / Fintype.card S) :=
    nonces_hit L₁ q₁ hL₁
  have h₂ : Pr{let ss ← $ᵗ (Fin E → S)}[¬ Function.Injective ss] ≤
      ((E * (E - 1) / 2 : ℕ) : ℝ≥0∞) * ((1 : ℕ) / Fintype.card S) :=
    nonces_collide
  have h₃ : Pr{let ss ← $ᵗ (Fin E → S)}[
      ∃ e, (∀ e₀, eOpt = some e₀ → e ≠ e₀) ∧ ss e ∈ F ss] ≤
      E * ((q₂ : ℝ≥0∞) / Fintype.card S) := by
    have hstep (e : Fin E) :
        Pr{let ss ← $ᵗ (Fin E → S)}[(∀ e₀, eOpt = some e₀ → e ≠ e₀) ∧ ss e ∈ F ss] ≤
          (q₂ : ℝ≥0∞) / Fintype.card S := by
      by_cases he : ∀ e₀, eOpt = some e₀ → e ≠ e₀
      · refine le_trans (prEvent_mono _ _ _ fun ss h => h.2)
          (nonce_hit e F (hF_indep e he) q₂ hF_len)
      · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun ss h => he h.1) zero_le
    simpa using prEvent_exists_le_card_mul ($ᵗ (Fin E → S))
      (fun e ss => (∀ e₀, eOpt = some e₀ → e ≠ e₀) ∧ ss e ∈ F ss) hstep
  calc
    _ ≤ Pr{let ss ← $ᵗ (Fin E → S)}[
          ((∃ e, ss e ∈ L₁) ∨ ¬ Function.Injective ss) ∨
          (∃ e, (∀ e₀, eOpt = some e₀ → e ≠ e₀) ∧ ss e ∈ F ss)] :=
      prEvent_mono _ _ _ fun ss h => by tauto
    _ ≤ E * ((q₁ : ℝ≥0∞) / Fintype.card S) +
        ((E * (E - 1) / 2 : ℕ) : ℝ≥0∞) * ((1 : ℕ) / Fintype.card S) +
        E * ((q₂ : ℝ≥0∞) / Fintype.card S) :=
      (prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add h₁ h₂)) h₃)
    _ = saltError (q₁ + q₂) E (Fintype.card S) := by
      unfold saltError
      simp only [div_eq_mul_inv]
      push_cast
      ring

/-- Fixed-table probability bound on `badSalt` over uniform salts. -/
theorem badSalt_bound [Fintype S] [DecidableEq M] [DecidableEq S] [SampleableType S]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) (sched : EpochSchedule L E)
    (H : X → V) (k : K) (a : Tree X V M (S × L) W G)
    (chal : M × (S × L) → W) (μs : Fin E → L) (rows : Fin E → L → W)
    (Qc : Nat) :
    BadSaltBoundStmt c act sched H k a chal μs rows Qc := by
  intro ha
  cases hp : a.run H chal with
  | output m ρ g =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun ss h => ?_) zero_le
    unfold badSalt at h
    simp only [hp] at h
  | request m next =>
    obtain ⟨q', hq, hleaf⟩ := Strategy.within_run Move.Within H chal a Qc ha
    rw [hp] at hleaf
    have hpostlen (r : Option ((S × L) × G)) (chal' : M × (S × L) → W) :
        ((next r).labels H chal').length ≤ q' := by
      obtain ⟨q'', hq'', -⟩ := Strategy.within_run _ H chal' (next r) q' (hleaf r)
      omega
    rcases idealEpochs_cases (S := S) c act sched H k μs rows with
        hnone | ⟨e₀, j₀, lt₀, g₀, w₀, hsome⟩
    · let F : (Fin E → S) → List S := fun _ =>
        ((next none).labels H chal).map fun l => l.2.1
      rw [← hq]
      refine le_trans (prEvent_mono _ _ _ fun ss h => ?_)
        (salt_hit_union_bound ((a.labels H chal).map fun l => l.2.1) F
          (a.labels H chal).length q' (by simp) none (fun _ _ _ _ => rfl)
          (fun _ => by simpa [F] using hpostlen none chal))
      unfold badSalt at h
      simp only [hp, hnone ss, EpochWin.pub, Option.map_none, patchEpoch] at h
      rcases h with ⟨l, hl, _, e, he⟩ | hinj | ⟨l, hl, _, ⟨e, he⟩, _⟩
      · exact Or.inl ⟨e, List.mem_map.mpr ⟨l, hl, he⟩⟩
      · exact Or.inr (Or.inl hinj)
      · exact Or.inr (Or.inr ⟨e, fun _ h => absurd h (by simp),
          List.mem_map.mpr ⟨l, hl, he⟩⟩)
    · let win (s : S) : EpochWin S L W G sched :=
        { epoch := e₀, rank := j₀, salt := s, mask := μs e₀,
          locktime := lt₀, payload := g₀, challenge := w₀, row := rows e₀ }
      let F (ss : Fin E → S) : List S :=
        ((next (some ((ss e₀, lt₀), g₀))).labels H (patchEpoch chal m (some (win (ss e₀))))).map
          fun l => l.2.1
      rw [← hq]
      refine le_trans (prEvent_mono _ _ _ fun ss h => ?_)
        (salt_hit_union_bound ((a.labels H chal).map fun l => l.2.1) F
          (a.labels H chal).length q' (by simp) (some e₀)
          (fun e he ss u => by
            have hne : e₀ ≠ e := Ne.symm (he e₀ rfl)
            simp only [F, Function.update_of_ne hne])
          (fun ss => by simpa [F] using hpostlen _ _))
      unfold badSalt at h
      simp only [hp, hsome ss, EpochWin.pub, Option.map_some] at h
      rcases h with ⟨l, hl, _, e, he⟩ | hinj | ⟨l, hl, _, ⟨e, he⟩, hne⟩
      · exact Or.inl ⟨e, List.mem_map.mpr ⟨l, hl, he⟩⟩
      · exact Or.inr (Or.inl hinj)
      · refine Or.inr (Or.inr ⟨e, fun e' he' => ?_, List.mem_map.mpr ⟨l, hl, he⟩⟩)
        cases Option.some.inj he'
        intro hEq
        exact hne (win (ss e₀)) rfl (he.trans (by rw [hEq]))

/-- Fixed-table probability bound on `badSaltChangedLabel` (charging the final read). -/
theorem badSaltChangedLabel_bound [Fintype S] [DecidableEq M] [DecidableEq S] [SampleableType S]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) (sched : EpochSchedule L E)
    (H : X → V) (k : K) (a : Tree X V M (S × L) W G)
    (chal : M × (S × L) → W) (μs : Fin E → L) (rows : Fin E → L → W)
    (Qc : Nat) :
    BadSaltChangedLabelBoundStmt c act sched H k a chal μs rows Qc := by
  intro ha
  cases hp : a.run H chal with
  | output m ρ g =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun ss h => ?_) zero_le
    unfold badSaltChangedLabel badSalt at h
    simp only [hp, or_self] at h
  | request m next =>
    obtain ⟨q', hq, hleaf⟩ := Strategy.within_run Move.Within H chal a Qc ha
    rw [hp] at hleaf
    have hpostlen (r : Option ((S × L) × G)) (chal' : M × (S × L) → W) :
        ((next r).labels H chal').length ≤ q' := by
      obtain ⟨q'', hq'', -⟩ := Strategy.within_run _ H chal' (next r) q' (hleaf r)
      omega
    have hq1 : (a.labels H chal).length + (q' + 1) = Qc + 1 := by omega
    rcases idealEpochs_cases (S := S) c act sched H k μs rows with
        hnone | ⟨e₀, j₀, lt₀, g₀, w₀, hsome⟩
    · let F : (Fin E → S) → List S := fun _ =>
        ((next none).run H chal).2.1.1 :: (((next none).labels H chal).map fun l => l.2.1)
      rw [← hq1]
      refine le_trans (prEvent_mono _ _ _ fun ss h => ?_)
        (salt_hit_union_bound ((a.labels H chal).map fun l => l.2.1) F
          (a.labels H chal).length (q' + 1) (by simp) none (fun _ _ _ _ => rfl)
          (fun _ => by
            simp only [F, List.length_cons, List.length_map]
            exact Nat.succ_le_succ (hpostlen none chal)))
      unfold badSaltChangedLabel badSalt at h
      simp only [hp, hnone ss, EpochWin.pub, Option.map_none, patchEpoch] at h
      rcases h with (⟨l, hl, _, e, he⟩ | hinj | ⟨l, hl, _, ⟨e, he⟩, _⟩) | ⟨_, ⟨e, he⟩, _⟩
      · exact Or.inl ⟨e, List.mem_map.mpr ⟨l, hl, he⟩⟩
      · exact Or.inr (Or.inl hinj)
      · exact Or.inr (Or.inr ⟨e, fun _ h => absurd h (by simp),
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, he⟩)⟩)
      · exact Or.inr (Or.inr ⟨e, fun _ h => absurd h (by simp),
          List.mem_cons.mpr (Or.inl he.symm)⟩)
    · let win (s : S) : EpochWin S L W G sched :=
        { epoch := e₀, rank := j₀, salt := s, mask := μs e₀,
          locktime := lt₀, payload := g₀, challenge := w₀, row := rows e₀ }
      let F (ss : Fin E → S) : List S :=
        let chal' := patchEpoch chal m (some (win (ss e₀)))
        let rep := some ((ss e₀, lt₀), g₀)
        ((next rep).run H chal').2.1.1 :: (((next rep).labels H chal').map fun l => l.2.1)
      rw [← hq1]
      refine le_trans (prEvent_mono _ _ _ fun ss h => ?_)
        (salt_hit_union_bound ((a.labels H chal).map fun l => l.2.1) F
          (a.labels H chal).length (q' + 1) (by simp) (some e₀)
          (fun e he ss u => by
            have hne : e₀ ≠ e := Ne.symm (he e₀ rfl)
            simp only [F, Function.update_of_ne hne])
          (fun ss => by
            simp only [F, List.length_cons, List.length_map]
            exact Nat.succ_le_succ (hpostlen _ _)))
      unfold badSaltChangedLabel badSalt at h
      simp only [hp, hsome ss, EpochWin.pub, Option.map_some] at h
      rcases h with (⟨l, hl, _, e, he⟩ | hinj | ⟨l, hl, _, ⟨e, he⟩, hne⟩) | ⟨_, ⟨e, he⟩, hne⟩
      · exact Or.inl ⟨e, List.mem_map.mpr ⟨l, hl, he⟩⟩
      · exact Or.inr (Or.inl hinj)
      · refine Or.inr (Or.inr ⟨e, fun e' he' => ?_,
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, he⟩)⟩)
        cases Option.some.inj he'
        intro hEq
        exact hne (win (ss e₀)) rfl (he.trans (by rw [hEq]))
      · refine Or.inr (Or.inr ⟨e, fun e' he' => ?_, List.mem_cons.mpr (Or.inl he.symm)⟩)
        cases Option.some.inj he'
        intro hEq
        exact hne (win (ss e₀)) rfl (he.trans (by rw [hEq]))

/-- Fixed-table probability bound on `badSaltMask` for the winner-mask leakage game. -/
theorem badSaltMask_bound [Fintype S] [DecidableEq M] [DecidableEq S] [SampleableType S]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) (sched : EpochSchedule L E)
    (H : X → V) (k : K) (a : MaskTree X V M S L W G)
    (chal : M × (S × L) → W) (μs : Fin E → L) (rows : Fin E → L → W)
    (Qc : Nat) (ha : a.Within Qc) :
    Pr{let ss ← $ᵗ (Fin E → S)}[badSaltMask c act sched H chal k a ss μs rows] ≤
      saltError Qc E (Fintype.card S) := by
  cases hp : a.run H chal with
  | output m ρ g =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun ss h => ?_) zero_le
    unfold badSaltMask at h
    simp only [hp] at h
  | request m next =>
    obtain ⟨q', hq, hleaf⟩ := Strategy.within_run MaskMove.Within H chal a Qc ha
    rw [hp] at hleaf
    have hpostlen (r : Option (((S × L) × G) × L)) (chal' : M × (S × L) → W) :
        ((next r).labels H chal').length ≤ q' := by
      obtain ⟨q'', hq'', -⟩ := Strategy.within_run _ H chal' (next r) q' (hleaf r)
      omega
    rcases idealEpochs_cases (S := S) c act sched H k μs rows with
        hnone | ⟨e₀, j₀, lt₀, g₀, w₀, hsome⟩
    · let F : (Fin E → S) → List S := fun _ =>
        ((next none).labels H chal).map fun l => l.2.1
      rw [← hq]
      refine le_trans (prEvent_mono _ _ _ fun ss h => ?_)
        (salt_hit_union_bound ((a.labels H chal).map fun l => l.2.1) F
          (a.labels H chal).length q' (by simp) none (fun _ _ _ _ => rfl)
          (fun _ => by simpa [F] using hpostlen none chal))
      unfold badSaltMask at h
      simp only [hp, hnone ss, EpochWin.pubWithMask, Option.map_none, patchEpoch] at h
      rcases h with ⟨l, hl, _, e, he⟩ | hinj | ⟨l, hl, _, ⟨e, he⟩, _⟩
      · exact Or.inl ⟨e, List.mem_map.mpr ⟨l, hl, he⟩⟩
      · exact Or.inr (Or.inl hinj)
      · exact Or.inr (Or.inr ⟨e, fun _ h => absurd h (by simp),
          List.mem_map.mpr ⟨l, hl, he⟩⟩)
    · let win (s : S) : EpochWin S L W G sched :=
        { epoch := e₀, rank := j₀, salt := s, mask := μs e₀,
          locktime := lt₀, payload := g₀, challenge := w₀, row := rows e₀ }
      let F (ss : Fin E → S) : List S :=
        ((next (some (((ss e₀, lt₀), g₀), μs e₀))).labels H
          (patchEpoch chal m (some (win (ss e₀))))).map fun l => l.2.1
      rw [← hq]
      refine le_trans (prEvent_mono _ _ _ fun ss h => ?_)
        (salt_hit_union_bound ((a.labels H chal).map fun l => l.2.1) F
          (a.labels H chal).length q' (by simp) (some e₀)
          (fun e he ss u => by
            have hne : e₀ ≠ e := Ne.symm (he e₀ rfl)
            simp only [F, Function.update_of_ne hne])
          (fun ss => by simpa [F] using hpostlen _ _))
      unfold badSaltMask at h
      simp only [hp, hsome ss, EpochWin.pubWithMask, Option.map_some] at h
      rcases h with ⟨l, hl, _, e, he⟩ | hinj | ⟨l, hl, _, ⟨e, he⟩, hne⟩
      · exact Or.inl ⟨e, List.mem_map.mpr ⟨l, hl, he⟩⟩
      · exact Or.inr (Or.inl hinj)
      · refine Or.inr (Or.inr ⟨e, fun e' he' => ?_, List.mem_map.mpr ⟨l, hl, he⟩⟩)
        cases Option.some.inj he'
        intro hEq
        exact hne (win (ss e₀)) rfl (he.trans (by rw [hEq]))

end SaltBound

/-! ## Pointwise Coupling Under `exchangeEpoch` -/

section PointwiseCoupling

/-- Deterministic real-game win predicate for a fixed `(ss, μs)`. -/
def realWinTwoLevel (c : Construction X V K P N S_sig t W G)
    (rule : WinRule M (S × L) G) (act : L → L → L) (sched : EpochSchedule L E)
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : Tree X V M (S × L) W G) (ss : Fin E → S) (μs : Fin E → L) : Prop :=
  match a.run H chal with
  | .output m ρ g => c.verify H chal (c.base.pk k) m ρ g = true
  | .request m next =>
    let rep := signTwoLevel c act sched H chal k m ss μs
    let out := (next rep).run H chal
    rule m rep out ∧ c.verify H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true

/-- Pointwise Step 1 coupling for changed-message unforgeability, preserving `outcomeSaltFresh`. -/
theorem realWinChanged_exchange [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G) (act : L → L → L) (sched : EpochSchedule L E)
    (H : X → V) (k : K) (a : Tree X V M (S × L) W G)
    (ss : Fin E → S) (μs : Fin E → L) (chal : M × (S × L) → W) (rows : Fin E → L → W)
    (h : realWinTwoLevel c changedMessageRule act sched H
      (exchangeEpoch H Move.reqMsg a ss (chal, rows)).1 k a ss μs) :
    (let r := idealEpochs c act sched H k ss μs rows
     idealWinWith c changedMessageRule H chal k a r ∧ outcomeSaltFresh H chal a r) ∨
    badSalt c act sched H chal k a ss μs rows := by
  classical
  cases hp : a.run H chal with
  | output m ρ g =>
    have e : exchangeEpoch H Move.reqMsg a ss (chal, rows) = (chal, rows) := by
      simp only [exchangeEpoch, hp, Move.reqMsg]
    rw [e] at h
    left
    unfold realWinTwoLevel at h
    unfold idealWinWith outcomeSaltFresh
    simp only [hp] at h ⊢
    exact ⟨h, trivial⟩
  | request m next =>
    by_cases hg : Function.Injective ss ∧
        ∀ l ∈ a.labels H chal, l.1 = m → ∀ e : Fin E, l.2.1 ≠ ss e
    · have e : exchangeEpoch H Move.reqMsg a ss (chal, rows) =
          (spliceRows chal m ss rows, fun e lt => chal (m, (ss e, lt))) := by
        simp only [exchangeEpoch, hp, Move.reqMsg, ite_eq_left hg]
      rw [e] at h
      set chal' := spliceRows chal m ss rows with hchal'
      have hagree : ∀ l ∈ a.labels H chal, chal' l = chal l := fun l hl =>
        spliceRows_of_not chal m ss rows l fun ⟨hm, e, he⟩ => hg.2 l hl hm e he.symm
      obtain ⟨hrun, -⟩ := Strategy.run_congr H chal chal' a hagree
      set r := idealEpochs c act sched H k ss μs rows with hr
      have hsign : signTwoLevel c act sched H chal' k m ss μs = EpochWin.pub r := by
        unfold signTwoLevel
        have hrows : (fun e lt => chal' (m, (ss e, lt))) = rows :=
          funext fun e => funext fun lt => spliceRows_apply_epoch chal m ss hg.1 rows e lt
        rw [hrows, ← hr]
      unfold realWinTwoLevel at h
      simp only [hrun, hp, hsign, changedMessageRule] at h
      obtain ⟨hne, hv⟩ := h
      by_cases hb : ∃ l ∈ (next (EpochWin.pub r)).labels H (patchEpoch chal m r),
          l.1 = m ∧ (∃ e : Fin E, l.2.1 = ss e) ∧
          ∀ w : EpochWin S L W G sched, r = some w → l.2.1 ≠ w.salt
      · right
        unfold badSalt
        simp only [hp]
        exact Or.inr (Or.inr hb)
      · left
        have hpost : ∀ l ∈ (next (EpochWin.pub r)).labels H (patchEpoch chal m r),
            chal' l = patchEpoch chal m r l := by
          intro l hl
          exact spliceRows_eq_patchEpoch_of_not_hidden c act sched H k chal m ss hg.1 μs rows l
            fun hbad => hb ⟨l, hl, hbad⟩
        obtain ⟨hrun', -⟩ := Strategy.run_congr H (patchEpoch chal m r) chal' _ hpost
        rw [hrun'] at hne hv
        refine ⟨?_, ?_⟩
        · unfold idealWinWith
          simp only [hp, changedMessageRule]
          refine ⟨hne, ?_⟩
          rw [← hv]
          refine c.verify_congr H _ _ _ _ _ _ ?_
          exact (spliceRows_eq_patchEpoch_of_not_hidden c act sched H k chal m ss hg.1 μs rows _
            fun hbad => hne hbad.1).symm
        · unfold outcomeSaltFresh
          simp only [hp]
          cases hw : r with
          | none => trivial
          | some w =>
            obtain ⟨hwsalt, _, _, _, _⟩ :=
              (idealEpochs_eq_some_iff c act sched H k ss μs rows w).mp (hr ▸ hw)
            intro l hl hm
            rw [hwsalt]
            exact hg.2 l hl hm w.epoch
    · right
      unfold badSalt
      simp only [hp]
      by_cases hinj : Function.Injective ss
      · left
        by_contra hcon
        exact hg ⟨hinj, fun l hl hm e he => hcon ⟨l, hl, hm, e, he⟩⟩
      · exact Or.inr (Or.inl hinj)

/-- Pointwise Step 1 coupling for changed-label unforgeability, preserving `outcomeSaltFresh`. -/
theorem realWinChangedLabel_exchange [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G) (act : L → L → L) (sched : EpochSchedule L E)
    (H : X → V) (k : K) (a : Tree X V M (S × L) W G)
    (ss : Fin E → S) (μs : Fin E → L) (chal : M × (S × L) → W) (rows : Fin E → L → W)
    (h : realWinTwoLevel c changedLabelRule act sched H
      (exchangeEpoch H Move.reqMsg a ss (chal, rows)).1 k a ss μs) :
    (let r := idealEpochs c act sched H k ss μs rows
     idealWinWith c changedLabelRule H chal k a r ∧ outcomeSaltFresh H chal a r) ∨
    badSaltChangedLabel c act sched H chal k a ss μs rows := by
  classical
  cases hp : a.run H chal with
  | output m ρ g =>
    have e : exchangeEpoch H Move.reqMsg a ss (chal, rows) = (chal, rows) := by
      simp only [exchangeEpoch, hp, Move.reqMsg]
    rw [e] at h
    left
    unfold realWinTwoLevel at h
    unfold idealWinWith outcomeSaltFresh
    simp only [hp] at h ⊢
    exact ⟨h, trivial⟩
  | request m next =>
    by_cases hg : Function.Injective ss ∧
        ∀ l ∈ a.labels H chal, l.1 = m → ∀ e : Fin E, l.2.1 ≠ ss e
    · have e : exchangeEpoch H Move.reqMsg a ss (chal, rows) =
          (spliceRows chal m ss rows, fun e lt => chal (m, (ss e, lt))) := by
        simp only [exchangeEpoch, hp, Move.reqMsg, ite_eq_left hg]
      rw [e] at h
      set chal' := spliceRows chal m ss rows with hchal'
      have hagree : ∀ l ∈ a.labels H chal, chal' l = chal l := fun l hl =>
        spliceRows_of_not chal m ss rows l fun ⟨hm, e, he⟩ => hg.2 l hl hm e he.symm
      obtain ⟨hrun, -⟩ := Strategy.run_congr H chal chal' a hagree
      set r := idealEpochs c act sched H k ss μs rows with hr
      have hsign : signTwoLevel c act sched H chal' k m ss μs = EpochWin.pub r := by
        unfold signTwoLevel
        have hrows : (fun e lt => chal' (m, (ss e, lt))) = rows :=
          funext fun e => funext fun lt => spliceRows_apply_epoch chal m ss hg.1 rows e lt
        rw [hrows, ← hr]
      unfold realWinTwoLevel at h
      simp only [hrun, hp, hsign] at h
      obtain ⟨hrule, hv⟩ := h
      by_cases hb : ∃ l ∈ (next (EpochWin.pub r)).labels H (patchEpoch chal m r),
          l.1 = m ∧ (∃ e : Fin E, l.2.1 = ss e) ∧
          ∀ w : EpochWin S L W G sched, r = some w → l.2.1 ≠ w.salt
      · right
        left
        unfold badSalt
        simp only [hp]
        exact Or.inr (Or.inr hb)
      · have hpost : ∀ l ∈ (next (EpochWin.pub r)).labels H (patchEpoch chal m r),
            chal' l = patchEpoch chal m r l := fun l hl =>
          spliceRows_eq_patchEpoch_of_not_hidden c act sched H k chal m ss hg.1 μs rows l
            fun hbad => hb ⟨l, hl, hbad⟩
        obtain ⟨hrun', -⟩ := Strategy.run_congr H (patchEpoch chal m r) chal' _ hpost
        rw [hrun'] at hrule hv
        set out := (next (EpochWin.pub r)).run H (patchEpoch chal m r) with hout
        by_cases hfin : out.1 = m ∧ (∃ e : Fin E, out.2.1.1 = ss e) ∧
            ∀ w : EpochWin S L W G sched, r = some w → out.2.1.1 ≠ w.salt
        · right
          right
          simp only [hp]
          exact hfin
        · left
          refine ⟨?_, ?_⟩
          · unfold idealWinWith
            simp only [hp]
            refine ⟨hrule, ?_⟩
            rw [← hv]
            refine c.verify_congr H _ _ _ _ _ _ ?_
            exact (spliceRows_eq_patchEpoch_of_not_hidden c act sched H k chal m ss hg.1 μs rows
              (out.1, out.2.1) hfin).symm
          · unfold outcomeSaltFresh
            simp only [hp]
            cases hw : r with
            | none => trivial
            | some w =>
              obtain ⟨hwsalt, _, _, _, _⟩ :=
                (idealEpochs_eq_some_iff c act sched H k ss μs rows w).mp (hr ▸ hw)
              intro l hl hm
              rw [hwsalt]
              exact hg.2 l hl hm w.epoch
    · right
      left
      unfold badSalt
      simp only [hp]
      by_cases hinj : Function.Injective ss
      · left
        by_contra hcon
        exact hg ⟨hinj, fun l hl hm e he => hcon ⟨l, hl, hm, e, he⟩⟩
      · exact Or.inr (Or.inl hinj)

/-- Deterministic real-game win predicate for winner-mask leakage. -/
def realWinMask (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) (sched : EpochSchedule L E)
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : MaskTree X V M S L W G) (ss : Fin E → S) (μs : Fin E → L) : Prop :=
  match a.run H chal with
  | .output m ρ g => c.verify H chal (c.base.pk k) m ρ g = true
  | .request m next =>
    let rep := signTwoLevelWithMask c act sched H chal k m ss μs
    let out := (next rep).run H chal
    out.1 ≠ m ∧ c.verify H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true

/-- Pointwise Step 1 coupling for winner-mask leakage, preserving `outcomeSaltFreshMask`. -/
theorem realWinMask_exchange [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G) (act : L → L → L) (sched : EpochSchedule L E)
    (H : X → V) (k : K) (a : MaskTree X V M S L W G)
    (ss : Fin E → S) (μs : Fin E → L) (chal : M × (S × L) → W) (rows : Fin E → L → W)
    (h : realWinMask c act sched H
      (exchangeEpoch H MaskMove.reqMsg a ss (chal, rows)).1 k a ss μs) :
    (let r := idealEpochs c act sched H k ss μs rows
     idealWinMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r) ∨
    badSaltMask c act sched H chal k a ss μs rows := by
  classical
  cases hp : a.run H chal with
  | output m ρ g =>
    have e : exchangeEpoch H MaskMove.reqMsg a ss (chal, rows) = (chal, rows) := by
      simp only [exchangeEpoch, hp, MaskMove.reqMsg]
    rw [e] at h
    left
    unfold realWinMask at h
    unfold idealWinMask outcomeSaltFreshMask
    simp only [hp] at h ⊢
    exact ⟨h, trivial⟩
  | request m next =>
    by_cases hg : Function.Injective ss ∧
        ∀ l ∈ a.labels H chal, l.1 = m → ∀ e : Fin E, l.2.1 ≠ ss e
    · have e : exchangeEpoch H MaskMove.reqMsg a ss (chal, rows) =
          (spliceRows chal m ss rows, fun e lt => chal (m, (ss e, lt))) := by
        simp only [exchangeEpoch, hp, MaskMove.reqMsg, ite_eq_left hg]
      rw [e] at h
      set chal' := spliceRows chal m ss rows with hchal'
      have hagree : ∀ l ∈ a.labels H chal, chal' l = chal l := fun l hl =>
        spliceRows_of_not chal m ss rows l fun ⟨hm, e, he⟩ => hg.2 l hl hm e he.symm
      obtain ⟨hrun, -⟩ := Strategy.run_congr H chal chal' a hagree
      set r := idealEpochs c act sched H k ss μs rows with hr
      have hsign : signTwoLevelWithMask c act sched H chal' k m ss μs = EpochWin.pubWithMask r := by
        unfold signTwoLevelWithMask
        have hrows : (fun e lt => chal' (m, (ss e, lt))) = rows :=
          funext fun e => funext fun lt => spliceRows_apply_epoch chal m ss hg.1 rows e lt
        rw [hrows, ← hr]
      unfold realWinMask at h
      simp only [hrun, hp, hsign] at h
      obtain ⟨hne, hv⟩ := h
      by_cases hb : ∃ l ∈ (next (EpochWin.pubWithMask r)).labels H (patchEpoch chal m r),
          l.1 = m ∧ (∃ e : Fin E, l.2.1 = ss e) ∧
          ∀ w : EpochWin S L W G sched, r = some w → l.2.1 ≠ w.salt
      · right
        unfold badSaltMask
        simp only [hp]
        exact Or.inr (Or.inr hb)
      · left
        have hpost : ∀ l ∈ (next (EpochWin.pubWithMask r)).labels H (patchEpoch chal m r),
            chal' l = patchEpoch chal m r l := fun l hl =>
          spliceRows_eq_patchEpoch_of_not_hidden c act sched H k chal m ss hg.1 μs rows l
            fun hbad => hb ⟨l, hl, hbad⟩
        obtain ⟨hrun', -⟩ := Strategy.run_congr H (patchEpoch chal m r) chal' _ hpost
        rw [hrun'] at hne hv
        refine ⟨?_, ?_⟩
        · unfold idealWinMask
          simp only [hp]
          refine ⟨hne, ?_⟩
          rw [← hv]
          refine c.verify_congr H _ _ _ _ _ _ ?_
          exact (spliceRows_eq_patchEpoch_of_not_hidden c act sched H k chal m ss hg.1 μs rows _
            fun hbad => hne hbad.1).symm
        · unfold outcomeSaltFreshMask
          simp only [hp]
          cases hw : r with
          | none => trivial
          | some w =>
            obtain ⟨hwsalt, _, _, _, _⟩ :=
              (idealEpochs_eq_some_iff c act sched H k ss μs rows w).mp (hr ▸ hw)
            intro l hl hm
            rw [hwsalt]
            exact hg.2 l hl hm w.epoch
    · right
      unfold badSaltMask
      simp only [hp]
      by_cases hinj : Function.Injective ss
      · left
        by_contra hcon
        exact hg ⟨hinj, fun l hl hm e he => hcon ⟨l, hl, hm, e, he⟩⟩
      · exact Or.inr (Or.inl hinj)

end PointwiseCoupling

/-! ## Averaged Step 1 Coupling Theorems -/

section AveragedCoupling

/-- Generic fixed-`(H, k, a)` Step 1 lifting: given an exchange-coupling implication and
    a fixed-table bad-event bound `ε`, lifts to the `(chal, ss, μs)` integral. -/
theorem step1_fixed_lift
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    {α : Type} (H : X → V) (reqMsg : α → Option M) (a : Strategy X V (M × (S × L)) W α)
    (realP : (M × (S × L) → W) → (Fin E → S) → (Fin E → L) → Prop)
    (idealP : (M × (S × L) → W) → (Fin E → S) → (Fin E → L) → (Fin E → L → W) → Prop)
    (badP : (M × (S × L) → W) → (Fin E → S) → (Fin E → L) → (Fin E → L → W) → Prop)
    (ε : ℝ≥0∞)
    (hcouple : ∀ ss μs chal rows,
      realP (exchangeEpoch H reqMsg a ss (chal, rows)).1 ss μs →
        idealP chal ss μs rows ∨ badP chal ss μs rows)
    (hbad : ∀ chal μs rows, Pr{let ss ← $ᵗ (Fin E → S)}[badP chal ss μs rows] ≤ ε) :
    Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)}[
      realP chal ss μs] ≤
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → W)}[
        idealP chal ss μs rows] + ε := by
  calc
    _ = Pr{let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let chal ← $ᵗ (M × (S × L) → W)}[
          realP chal ss μs] := by
      exact pr_rotate ($ᵗ (M × (S × L) → W)) ($ᵗ (Fin E → S)) ($ᵗ (Fin E → L)) realP
    _ = Pr{let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let chal ← $ᵗ (M × (S × L) → W)
           let rows ← $ᵗ (Fin E → L → W)}[
          realP (exchangeEpoch H reqMsg a ss (chal, rows)).1 ss μs] := by
      refine prEvent_bind_congr' _ _ _ fun ss => prEvent_bind_congr' _ _ _ fun μs => ?_
      have hb : Function.Bijective (Function.uncurry fun (chal : M × (S × L) → W)
          (rows : Fin E → L → W) => exchangeEpoch H reqMsg a ss (chal, rows)) :=
        exchangeEpoch_bijective H reqMsg a ss
      rw [← SampleableType.prEvent_uniformSample_fst (β := Fin E → L → W)
        (fun chal => realP chal ss μs)]
      exact (SampleableType.prEvent_uniformSample_pair_of_bijective hb
        (fun z => realP z.1 ss μs)).symm
    _ ≤ Pr{let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let chal ← $ᵗ (M × (S × L) → W)
           let rows ← $ᵗ (Fin E → L → W)}[
          idealP chal ss μs rows ∨ badP chal ss μs rows] :=
      prEvent_bind_mono' _ _ _ fun ss _ => prEvent_bind_mono' _ _ _ fun μs _ =>
        prEvent_bind_mono' _ _ _ fun chal _ =>
          prEvent_mono _ _ _ fun rows h => hcouple ss μs chal rows h
    _ ≤ Pr{let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let chal ← $ᵗ (M × (S × L) → W)
           let rows ← $ᵗ (Fin E → L → W)}[
          idealP chal ss μs rows] +
        Pr{let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let chal ← $ᵗ (M × (S × L) → W)
           let rows ← $ᵗ (Fin E → L → W)}[
          badP chal ss μs rows] := by
      have h := prEvent_or_le
        (do
          let ss ← $ᵗ (Fin E → S)
          let μs ← $ᵗ (Fin E → L)
          let chal ← $ᵗ (M × (S × L) → W)
          let rows ← $ᵗ (Fin E → L → W)
          pure (ss, μs, chal, rows) : ProbComp _)
        (fun z => idealP z.2.2.1 z.1 z.2.1 z.2.2.2)
        (fun z => badP z.2.2.1 z.1 z.2.1 z.2.2.2)
      simpa only [prEvent_norm] using h
    _ = Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
           let rows ← $ᵗ (Fin E → L → W)}[
          idealP chal ss μs rows] +
        Pr{let chal ← $ᵗ (M × (S × L) → W); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
           let ss ← $ᵗ (Fin E → S)}[
          badP chal ss μs rows] := by
      congr 1
      · have h1 := prEvent_swap
          (do let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); pure (ss, μs))
          ($ᵗ (M × (S × L) → W))
          (fun p chal => (fun rows => idealP chal p.1 p.2 rows) <$> ($ᵗ (Fin E → L → W)))
        simpa only [prEvent_norm] using h1
      · have h2 := prEvent_swap ($ᵗ (Fin E → S))
          (do
            let μs ← $ᵗ (Fin E → L)
            let chal ← $ᵗ (M × (S × L) → W)
            let rows ← $ᵗ (Fin E → L → W)
            pure (μs, chal, rows))
          (fun ss z => pure (badP z.2.1 ss z.1 z.2.2))
        have h3 := pr_swap_first ($ᵗ (Fin E → L)) ($ᵗ (M × (S × L) → W))
          (do let rows ← $ᵗ (Fin E → L → W); let ss ← $ᵗ (Fin E → S); pure (rows, ss))
          (fun μs chal z => badP chal z.2 μs z.1)
        calc
          _ = Pr{let μs ← $ᵗ (Fin E → L); let chal ← $ᵗ (M × (S × L) → W)
                 let rows ← $ᵗ (Fin E → L → W); let ss ← $ᵗ (Fin E → S)}[
                badP chal ss μs rows] := by simpa only [prEvent_norm] using h2
          _ = _ := by simpa only [prEvent_norm] using h3
    _ ≤ _ := by
      gcongr
      exact prEvent_bind_le' _ _ _ fun chal _ => prEvent_bind_le' _ _ _ fun μs _ =>
        prEvent_bind_le' _ _ _ fun rows _ => hbad chal μs rows

/-- Rewrite `advWith` for `twoLevelSigner` with `(H, k, a)` outer and `(chal, ss, μs)` inner. -/
theorem advWith_twoLevel_eq
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (rule : WinRule M (S × L) G) (act : L → L → L) (sched : EpochSchedule L E)
    (adv : Adversary X V P M (S × L) W G) :
    advWith c rule (twoLevelSigner c act sched) adv = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (S × L) → W)
      let ss ← $ᵗ (Fin E → S)
      let μs ← $ᵗ (Fin E → L)
      pure (realWinTwoLevel c rule act sched H chal k a ss μs)) := by
  have hpoint (H : X → V) (chal : M × (S × L) → W) (k : K) (a : Tree X V M (S × L) W G) :
      prEvent (winProbWith c rule (twoLevelSigner c act sched) H chal k a) =
        prEvent (do
          let ss ← $ᵗ (Fin E → S)
          let μs ← $ᵗ (Fin E → L)
          pure (realWinTwoLevel c rule act sched H chal k a ss μs)) := by
    unfold winProbWith realWinTwoLevel
    cases hp : a.run H chal with
    | output m ρ g =>
      have h1 := OracleComp.prEvent_bind_const ($ᵗ (Fin E → L) : ProbComp (Fin E → L))
        (pure (c.verify H chal (c.base.pk k) m ρ g = true))
      have h2 := OracleComp.prEvent_bind_const ($ᵗ (Fin E → S) : ProbComp (Fin E → S))
        (do let _ ← $ᵗ (Fin E → L); pure (c.verify H chal (c.base.pk k) m ρ g = true))
      simpa only [prEvent_norm] using (h2.trans h1).symm
    | request m next =>
      simp only [twoLevelSigner, prEvent_norm]
  unfold advWith
  have h1 : prEvent (do
      let H ← $ᵗ (X → V)
      let chal ← $ᵗ (M × (S × L) → W)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      winProbWith c rule (twoLevelSigner c act sched) H chal k a) =
    prEvent (do
      let H ← $ᵗ (X → V)
      let chal ← $ᵗ (M × (S × L) → W)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let ss ← $ᵗ (Fin E → S)
      let μs ← $ᵗ (Fin E → L)
      pure (realWinTwoLevel c rule act sched H chal k a ss μs)) :=
    prEvent_bind_congr' _ _ _ fun H =>
    prEvent_bind_congr' _ _ _ fun chal =>
    prEvent_bind_congr' _ _ _ fun k =>
    prEvent_bind_congr' _ _ _ fun a => hpoint H chal k a
  rw [h1]
  refine prEvent_bind_congr' _ _ _ fun H => ?_
  have h := prEvent_swap ($ᵗ (M × (S × L) → W))
    (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
    (fun chal ka => do
      let ss ← $ᵗ (Fin E → S)
      let μs ← $ᵗ (Fin E → L)
      pure (realWinTwoLevel c rule act sched H chal ka.1 ka.2 ss μs))
  simpa only [prEvent_norm] using h

/-- Rewrite `idealPatchedAdvWith` with `(H, k, a)` outer and `(chal, ss, μs, rows)` inner. -/
theorem idealPatchedAdvWith_eq
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (rule : WinRule M (S × L) G) (act : L → L → L) (sched : EpochSchedule L E)
    (adv : Adversary X V P M (S × L) W G) :
    idealPatchedAdvWith c rule act sched adv = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (S × L) → W)
      let ss ← $ᵗ (Fin E → S)
      let μs ← $ᵗ (Fin E → L)
      let rows ← $ᵗ (Fin E → L → W)
      pure (let r := idealEpochs c act sched H k ss μs rows
            idealWinWith c rule H chal k a r ∧ outcomeSaltFresh H chal a r)) := by
  unfold idealPatchedAdvWith
  simp only [prEvent_norm]
  refine prEvent_bind_congr' _ _ _ fun H => ?_
  have h := prEvent_swap ($ᵗ (M × (S × L) → W))
    (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
    (fun chal ka => do
      let ss ← $ᵗ (Fin E → S)
      let μs ← $ᵗ (Fin E → L)
      let rows ← $ᵗ (Fin E → L → W)
      pure (let r := idealEpochs c act sched H ka.1 ss μs rows
            idealWinWith c rule H chal ka.1 ka.2 r ∧ outcomeSaltFresh H chal ka.2 r))
  simpa only [prEvent_norm] using h

/-- Step 1 whole-transcript coupling for changed-message two-level signing. -/
theorem couple_changed
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) (sched : EpochSchedule L E)
    (Qc : Nat) (adv : Adversary X V P M (S × L) W G) :
    CoupleChangedStmt c act sched Qc adv := by
  intro hadv
  rw [advWith_twoLevel_eq, idealPatchedAdvWith_eq]
  refine prEvent_bind_le_add_of_support _ _ _ _ fun H _ => ?_
  refine prEvent_bind_le_add_of_support _ _ _ _ fun k _ => ?_
  refine prEvent_bind_le_add_of_support _ _ _ _ fun a ha => ?_
  have h := step1_fixed_lift H Move.reqMsg a
    (fun chal ss μs => realWinTwoLevel c changedMessageRule act sched H chal k a ss μs)
    (fun chal ss μs rows =>
      let r := idealEpochs c act sched H k ss μs rows
      idealWinWith c changedMessageRule H chal k a r ∧ outcomeSaltFresh H chal a r)
    (fun chal ss μs rows => badSalt c act sched H chal k a ss μs rows)
    (saltError Qc E (Fintype.card S))
    (fun ss μs chal rows => realWinChanged_exchange c act sched H k a ss μs chal rows)
    (fun chal μs rows => badSalt_bound c act sched H k a chal μs rows Qc (hadv _ a ha))
  simpa only [prEvent_norm] using h

/-- Step 1 whole-transcript coupling for changed-label two-level signing. -/
theorem couple_changedLabel
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) (sched : EpochSchedule L E)
    (Qc : Nat) (adv : Adversary X V P M (S × L) W G) :
    CoupleChangedLabelStmt c act sched Qc adv := by
  intro hadv
  rw [advWith_twoLevel_eq, idealPatchedAdvWith_eq]
  refine prEvent_bind_le_add_of_support _ _ _ _ fun H _ => ?_
  refine prEvent_bind_le_add_of_support _ _ _ _ fun k _ => ?_
  refine prEvent_bind_le_add_of_support _ _ _ _ fun a ha => ?_
  have h := step1_fixed_lift H Move.reqMsg a
    (fun chal ss μs => realWinTwoLevel c changedLabelRule act sched H chal k a ss μs)
    (fun chal ss μs rows =>
      let r := idealEpochs c act sched H k ss μs rows
      idealWinWith c changedLabelRule H chal k a r ∧ outcomeSaltFresh H chal a r)
    (fun chal ss μs rows => badSaltChangedLabel c act sched H chal k a ss μs rows)
    (saltError (Qc + 1) E (Fintype.card S))
    (fun ss μs chal rows => realWinChangedLabel_exchange c act sched H k a ss μs chal rows)
    (fun chal μs rows =>
      badSaltChangedLabel_bound c act sched H k a chal μs rows Qc (hadv _ a ha))
  simpa only [prEvent_norm] using h

/-- Step 1 whole-transcript coupling for the separate winner-mask leakage game. -/
theorem couple_maskLeak
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) (sched : EpochSchedule L E)
    (Qc : Nat) (adv : MaskAdversary X V P M S L W G) :
    CoupleMaskLeakStmt c act sched Qc adv := by
  intro hadv
  have hreal : advLeakWinnerMask c act sched adv = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (S × L) → W)
      let ss ← $ᵗ (Fin E → S)
      let μs ← $ᵗ (Fin E → L)
      pure (realWinMask c act sched H chal k a ss μs)) := by
    unfold advLeakWinnerMask
    simp only [prEvent_norm]
    refine prEvent_bind_congr' _ _ _ fun H => ?_
    have h := prEvent_swap ($ᵗ (M × (S × L) → W))
      (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
      (fun chal ka => do
        let ss ← $ᵗ (Fin E → S)
        let μs ← $ᵗ (Fin E → L)
        pure (realWinMask c act sched H chal ka.1 ka.2 ss μs))
    change Pr{let chal ← $ᵗ (M × (S × L) → W); let k ← c.base.keygen H; let a ← adv (c.base.pk k)
              let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)}[
            realWinMask c act sched H chal k a ss μs] = _
    simpa only [prEvent_norm] using h
  have hideal : idealPatchedMaskAdv c act sched adv = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × (S × L) → W)
      let ss ← $ᵗ (Fin E → S)
      let μs ← $ᵗ (Fin E → L)
      let rows ← $ᵗ (Fin E → L → W)
      pure (let r := idealEpochs c act sched H k ss μs rows
            idealWinMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r)) := by
    unfold idealPatchedMaskAdv
    simp only [prEvent_norm]
    refine prEvent_bind_congr' _ _ _ fun H => ?_
    have h := prEvent_swap ($ᵗ (M × (S × L) → W))
      (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
      (fun chal ka => do
        let ss ← $ᵗ (Fin E → S)
        let μs ← $ᵗ (Fin E → L)
        let rows ← $ᵗ (Fin E → L → W)
        pure (let r := idealEpochs c act sched H ka.1 ss μs rows
              idealWinMask c H chal ka.1 ka.2 r ∧ outcomeSaltFreshMask H chal ka.2 r))
    simpa only [prEvent_norm] using h
  rw [hreal, hideal]
  refine prEvent_bind_le_add_of_support _ _ _ _ fun H _ => ?_
  refine prEvent_bind_le_add_of_support _ _ _ _ fun k _ => ?_
  refine prEvent_bind_le_add_of_support _ _ _ _ fun a ha => ?_
  have h := step1_fixed_lift H MaskMove.reqMsg a
    (fun chal ss μs => realWinMask c act sched H chal k a ss μs)
    (fun chal ss μs rows =>
      let r := idealEpochs c act sched H k ss μs rows
      idealWinMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r)
    (fun chal ss μs rows => badSaltMask c act sched H chal k a ss μs rows)
    (saltError Qc E (Fintype.card S))
    (fun ss μs chal rows => realWinMask_exchange c act sched H k a ss μs chal rows)
    (fun chal μs rows => badSaltMask_bound c act sched H k a chal μs rows Qc (hadv _ a ha))
  simpa only [prEvent_norm] using h

end AveragedCoupling

end Introspection.Script.TwoLevel
