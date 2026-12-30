import Introspection.Script.TwoLevel.MainCore
import Introspection.Script.TwoLevel.Step1
import Introspection.Script.TwoLevel.Step3

/-! Workstream W2: Unconditional main two-level security theorems, wiring `MainCore`
    with Workstream W1's `Step1` (`couple_*`) and `Step3` (`step3_*`). -/
namespace Introspection.Script.TwoLevel
open OracleComp OracleSpec Malleable Introspection.Script
open scoped ENNReal

section MainTheorems

variable {X V K P N S_sig M S L W G : Type} {t : Nat}

/-- **Theorem A (Unconditional)**: `UnforgeableTwoLevelStmt`. -/
theorem unforgeable_twoLevel
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) (B : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (Qc : Nat) (adv : Adversary X V P M (S × L) W G) :
    UnforgeableTwoLevelStmt c act sched B sim α Γ C Qc adv :=
  unforgeable_twoLevel_core c act sched B sim α Γ C Qc adv
    (couple_changed c act sched Qc adv)
    (fun H k a r => step3_changed c act sched α H k a Qc r)

/-- **Theorem B (Unconditional)**: `UnforgeableTwoLevelCapStmt`. -/
theorem unforgeable_twoLevel_cap
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {B : Nat} (hB : 0 < B) (idx : Fin B ↪ L) (T : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (Qc : Nat) (adv : Adversary X V P M (S × L) W G) :
    UnforgeableTwoLevelCapStmt c act hB idx T sim α Γ C Qc adv :=
  unforgeable_twoLevel_cap_core c act hB idx T sim α Γ C Qc adv
    (couple_changed c act (EpochSchedule.capped hB idx T) Qc adv)
    (fun H k a r => step3_changed c act (EpochSchedule.capped hB idx T) α H k a Qc r)

/-- **Resource Corollary (Unconditional)**: `UnforgeableTwoLevelResourcesStmt`. -/
theorem unforgeable_twoLevel_resources
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) (B : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (baseBound : Nat → ℝ≥0∞) (Qc Qh Qs : Nat)
    (adv : Adversary X V P M (S × L) W G) :
    UnforgeableTwoLevelResourcesStmt c act sched B sim α Γ C baseBound Qc Qh Qs adv :=
  unforgeable_twoLevel_resources_core c act sched B sim α Γ C baseBound Qc Qh Qs adv
    (couple_changed c act sched Qc adv)
    (fun H k a r => step3_changed c act sched α H k a Qc r)

/-- **Theorem C (Unconditional)**: `StrongUnforgeableTwoLevelStmt`. -/
theorem strong_unforgeable_twoLevel
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) (B : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C pMax : ℝ≥0∞)
    (Qc : Nat) (adv : Adversary X V P M (S × L) W G) :
    StrongUnforgeableTwoLevelStmt c act sched B sim α Γ C pMax Qc adv :=
  strong_unforgeable_twoLevel_core c act sched B sim α Γ C pMax Qc adv
    (couple_changedLabel c act sched Qc adv)
    (step3_changedLabel c act sched α pMax Qc adv)

/-- **Winner-Mask Leakage — Uniform Width (Unconditional)**:
    `UnforgeableTwoLevelMaskLeakStmt`. -/
theorem unforgeable_twoLevel_maskLeak
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} [NeZero b] (idx : Fin b ↪ L) (E : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (Qc : Nat) (adv : MaskAdversary X V P M S L W G) :
    UnforgeableTwoLevelMaskLeakStmt c act idx E sim α Γ C Qc adv :=
  unforgeable_twoLevel_maskLeak_core c act idx E sim α Γ C Qc adv
    (couple_maskLeak c act (EpochSchedule.uniform idx E) Qc adv)
    (fun H k a r => step3_maskLeak c act (EpochSchedule.uniform idx E) α H k a Qc r)

/-- **Winner-Mask Leakage — Capped Partial Last Epoch (Unconditional)**:
    `UnforgeableTwoLevelMaskLeakCapStmt`. -/
theorem unforgeable_twoLevel_maskLeak_cap
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {B : Nat} (hB : 0 < B) [NeZero B] (idx : Fin B ↪ L)
    (T : Nat) (hT : 0 < T) [NeZero (EpochSchedule.tailWidth B T)]
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (Qc : Nat) (adv : MaskAdversary X V P M S L W G) :
    UnforgeableTwoLevelMaskLeakCapStmt c act hB idx T hT sim α Γ C Qc adv :=
  unforgeable_twoLevel_maskLeak_cap_core c act hB idx T hT sim α Γ C Qc adv
    (couple_maskLeak c act (EpochSchedule.capped hB idx T) Qc adv)
    (fun H k a r => step3_maskLeak c act (EpochSchedule.capped hB idx T) α H k a Qc r)

end MainTheorems

end Introspection.Script.TwoLevel
