import Introspection.Script.Basic
import Introspection.Script.Ideal
import Introspection.Script.Queries

/-! Frozen shared interfaces and theorem statements for the `two-level` signing
    security formalization (`Introspection.Script.TwoLevel`).

    This file contains ONLY definitions and theorem statements packaged as
    `def ...Stmt : Prop` (zero `sorry`, zero axioms). Every statement carries a
    docstring identifying its owner workstream:

    * **W1** (`Basic.lean`, `Fresh.lean`, `Step1.lean`, `Step3.lean`):
      common-game at-rest equality, embedded `fresh` bound and query budgets,
      whole-transcript Step 1 salt coupling (changed-message, changed-label,
      mask-leakage), and Step 3 variant bounds.
    * **W2** (`Ratio.lean`, `Step2.lean`, `MainCore.lean`/`Main.lean`, `Toy.lean`):
      division-free `ratioOK` algebra, Step 2 joint-row domination and
      `swapSlice` involution, main Theorems A/B/C + resource corollary +
      mask-leakage endpoints, and the non-vacuous toy instance.
    * **W3** (`Honest.lean`, `Layer2.lean`):
      identity-free mask uniformity (`locktime_mass`), honest signer success
      and capped work with explicit timeout atom, Bitcoin Core `IsFinalTx`
      model (`allFinal_locktime`), Layer-2 public-hash simulation bridge with
      fixed-vault `d`-suffix BIP-143 encoding and proved scalar-reduction bias
      (`layer2_simulation`, `layer2_bad_bounds`, `fresh_kdf_bridge`), and concrete literal
      BIP-143 byte-layout satisfiability (`bip143_encoding_satisfiable`). The single public
      byte-string random-oracle model and cross-role reduction live in `SingleRO.lean`.
    * **W4** (`pqsb-lean/PQSB/TwoLevelParams.lean`, separate Lake project):
      kernel-checked rational `ratioOK` certificates for `pins-80`,
      `mpins-80-dev`, `tags-80`, and `tags-88`. -/

namespace Introspection.Script.TwoLevel
open OracleComp OracleSpec Malleable Introspection.Script
open scoped ENNReal

section ScheduleAndCommonGame

variable {X V K P N S_sig M R R₀ S L W G : Type} {t : Nat}

/-! ## 1. Wire-Width-Independent Schedule, Embeddings, and Common Game -/

/-- An epoch schedule over `E` epochs, independent of wire width.
    Epoch `e` tests `size e` distinct locktime indices via `index e : Fin (size e) ↪ L`. -/
structure EpochSchedule (L : Type) (E : Nat) where
  size : Fin E → Nat
  index : (e : Fin E) → Fin (size e) ↪ L

namespace EpochSchedule

/-- Total number of scheduled tries across all `E` epochs. -/
def totalTries {E : Nat} (sched : EpochSchedule L E) : Nat :=
  ∑ e : Fin E, sched.size e

/-- Uniform-width schedule: every epoch has width `b` and uses the same index injection `idx`. -/
def uniform {b : Nat} (idx : Fin b ↪ L) (E : Nat) : EpochSchedule L E where
  size := fun _ => b
  index := fun _ => idx

/-- Full-width schedule: every epoch covers all of `L` via `enum : Fin B ≃ L`. -/
def full {B : Nat} (enum : Fin B ≃ L) (E : Nat) : EpochSchedule L E :=
  uniform enum.toEmbedding E

/-- Capped schedule for an arbitrary try cap `T` with maximum epoch width `B > 0`
    and base index injection `idx : Fin B ↪ L`. Uses `E = (T + B - 1) / B` epochs,
    with full epochs of width `B` followed by a final epoch of width `min B (T - e * B)`. -/
def capped {B : Nat} (_hB : 0 < B) (idx : Fin B ↪ L) (T : Nat) :
    EpochSchedule L ((T + B - 1) / B) where
  size e := min B (T - e.val * B)
  index e := (Fin.castLEEmb (Nat.min_le_left B (T - e.val * B))).trans idx

/-- Width of the final epoch of a non-empty capped schedule (`1 ≤ tailWidth ≤ B`). -/
def tailWidth (B T : Nat) : Nat :=
  if T % B = 0 then B else T % B

theorem tailWidth_le {B : Nat} (hB : 0 < B) (T : Nat) : tailWidth B T ≤ B := by
  unfold tailWidth
  split_ifs
  · exact le_rfl
  · exact Nat.le_of_lt (Nat.mod_lt T hB)

/-- Base index injection for the final epoch of a capped schedule. -/
def tailIndex {B : Nat} (hB : 0 < B) (idx : Fin B ↪ L) (T : Nat) :
    Fin (tailWidth B T) ↪ L :=
  (Fin.castLEEmb (tailWidth_le hB T)).trans idx

end EpochSchedule

/-- Zero-locktime embedding of salts into the product nonce space `S × BitVec 32`.
    `fresh` uses this embedding inside the common product-nonce game rather than
    sampling uniform locktimes over `S × BitVec 32`. -/
def freshLabel (S : Type) : S ↪ S × BitVec 32 where
  toFun s := (s, 0)
  inj' _ _ h := (Prod.mk.inj h).1

/-- A mask action `act : L → L → L` is bijective in each argument
    (instantiated by `BitVec.xor` on `BitVec 32`). -/
def IsMaskAction (act : L → L → L) : Prop :=
  (∀ l, Function.Bijective (act l)) ∧ (∀ μ, Function.Bijective (fun l => act l μ))

/-- A randomized signer in the common game over nonce space `R`. -/
abbrev Signer (X V K M R W G : Type) :=
  (X → V) → (M × R → W) → K → M → ProbComp (Option (R × G))

/-- Freshness / non-replay winning rule for a signing request: given requested message `m`,
    signer reply `rep`, and adversary output `out = (m*, ρ*, g*)`, determines whether `out`
    is an admissible forgery target (independently of `c.verify`). -/
abbrev WinRule (M R G : Type) :=
  M → Option (R × G) → M × R × G → Prop

/-- Standard changed-message (changed payment intent) rule: `m* ≠ m`. -/
def changedMessageRule : WinRule M R G :=
  fun m _ out => out.1 ≠ m

/-- Changed-label (strong nonce-level) rule: on a release `some (ρ₀, g₀)`, the output
    label `(m*, ρ*)` must differ from the released label `(m, ρ₀)` (excluding replay and
    witness malleation on the original label); on timeout `none`, any valid output wins. -/
def changedLabelRule : WinRule M R G :=
  fun m rep out => ∀ ρ₀ g₀, rep = some (ρ₀, g₀) → (out.1, out.2.1) ≠ (m, ρ₀)

/-- Verification with an explicit label-dependent puzzle check `checkL p (m, ρ) w g`
    (used when non-`SIGHASH_ALL` BIP-143 digest tables depend on the transaction label `(m, ρ)`).
    When `checkL p _ w g = c.check p w g`, this coincides definitionally with `c.verify`. -/
def verifyWith (c : Construction X V K P N S_sig t W G)
    (checkL : P → M × R → W → G → Bool)
    (H : X → V) (chal : M × R → W) (p : P) (m : M) (ρ : R) (g : G) : Bool :=
  c.base.verify H p (c.baseOf g).1 (c.baseOf g).2 && checkL p (m, ρ) (chal (m, ρ)) g

/-- Common per-instance winning computation with a common verifier `c.verify` over the
    entire label space `M × R`. When the adversary outputs without requesting a signature,
    the signer is never invoked. -/
def winProbWith (c : Construction X V K P N S_sig t W G)
    (rule : WinRule M R G) (signer : Signer X V K M R W G)
    (H : X → V) (chal : M × R → W) (k : K) (a : Tree X V M R W G) : ProbComp Prop :=
  match a.run H chal with
  | .output m ρ g => pure (c.verify H chal (c.base.pk k) m ρ g = true)
  | .request m next => do
    let rep ← signer H chal k m
    let out := (next rep).run H chal
    return rule m rep out ∧ c.verify H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true

/-- Advantage of `adv` in the common game with winning rule `rule`, common verifier
    `c.verify` over all of `M × R`, and signer `signer`. -/
noncomputable def advWith [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (rule : WinRule M R G) (signer : Signer X V K M R W G)
    (adv : Adversary X V P M R W G) : ℝ≥0∞ :=
  prEvent (do
    let H ← $ᵗ (X → V)
    let chal ← $ᵗ (M × R → W)
    let k ← c.base.keygen H
    let a ← adv (c.base.pk k)
    winProbWith c rule signer H chal k a)

/-- Challenge-oracle query budget `Qc` on every supported tree of `adv`. -/
def ChalBudget (adv : Adversary X V P M R W G) (Qc : Nat) : Prop :=
  ∀ p, ∀ a ∈ support (adv p), a.Within Qc

/-- Base-hash-oracle query budget `Qh` on every supported tree of `adv`. -/
def HashBudget (adv : Adversary X V P M R W G) (Qh : Nat) : Prop :=
  ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh

/-- Base-hash-oracle query budget `Qs` on every supported tree of `sim`. -/
def SimBudget (sim : Simulator X V P N S_sig t G W) (Qs : Nat) : Prop :=
  ∀ p, ∀ s ∈ support (sim p), s.Within Qs

/-- An at-rest adversary: never issues a signing `.request` on any oracle table. -/
def NeverRequests (adv : Adversary X V P M R W G) : Prop :=
  ∀ p, ∀ a ∈ support (adv p), ∀ H chal,
    match a.run H chal with
    | .output _ _ _ => True
    | .request _ _ => False

/-- `fresh` signer embedded via `ι : R₀ ↪ R` (e.g. `freshLabel S : S ↪ S × BitVec 32`)
    inside the common game over `M × R`. -/
noncomputable def freshSignerVia [Fintype R₀] [SampleableType R₀]
    (c : Construction X V K P N S_sig t W G) (ι : R₀ ↪ R) (T : Nat) :
    Signer X V K M R W G :=
  fun H chal k m => do
    let ρs ← $ᵗ (Fin T → R₀)
    return c.sign H chal k m (fun j => ι (ρs j))

/-- Base adversary `B₁` for `fresh` embedded via `ι : R₀ ↪ R`: holds a full table
    `chal : M × R → W` (answering off-slice reads consistently), samples `r₀ ← $ᵗ R₀`,
    and programs `(m, ι r₀)`. -/
noncomputable def simReductionVia [Fintype M] [Fintype R] [Fintype R₀]
    [DecidableEq M] [DecidableEq R] [SampleableType W] [SampleableType R₀]
    (c : Construction X V K P N S_sig t W G) (ι : R₀ ↪ R)
    (sim : Simulator X V P N S_sig t G W)
    (adv : Adversary X V P M R W G) : Malleable.Adversary X V P N S_sig t := fun p => do
  let a ← adv p
  let chal ← $ᵗ (M × R → W)
  let r₀ ← $ᵗ R₀
  let s ← sim p
  return c.simTree chal (ι r₀) s a

/-- Nonce/salt pre-query and collision error `(Q * E + E * (E - 1) / 2) / cardSpace`. -/
noncomputable def saltError (Q E cardSpace : Nat) : ℝ≥0∞ :=
  ((Q * E + E * (E - 1) / 2 : ℕ) : ℝ≥0∞) / cardSpace

end ScheduleAndCommonGame

section TwoLevelModelAndIdeal

variable {X V K P N S_sig M S L W G : Type} {t : Nat}

/-! ## 2. Full Ideal Reply, Real Two-Level Signer, and Keygen-Scoped Hypotheses -/

/-- Full private ideal outcome of a successful two-level signing run: winning epoch,
    winning rank inside that epoch, winning salt, winning mask, winning locktime,
    released payload, winning challenge, and the entire winning epoch's challenge row. -/
structure EpochWin (S L W G : Type) {E : Nat} (sched : EpochSchedule L E) where
  epoch : Fin E
  rank : Fin (sched.size epoch)
  salt : S
  mask : L
  locktime : L
  payload : G
  challenge : W
  row : L → W

namespace EpochWin

/-- Public projection revealed to a standard adversary: `some ((salt, locktime), payload)`. -/
def pub {E : Nat} {sched : EpochSchedule L E} (r : Option (EpochWin S L W G sched)) :
    Option ((S × L) × G) :=
  r.map fun w => ((w.salt, w.locktime), w.payload)

/-- Public projection plus winning mask, for the separate winner-mask leakage game. -/
def pubWithMask {E : Nat} {sched : EpochSchedule L E} (r : Option (EpochWin S L W G sched)) :
    Option (((S × L) × G) × L) :=
  r.map fun w => (((w.salt, w.locktime), w.payload), w.mask)

end EpochWin

/-- Evaluate one epoch of width `b` on challenge row `row : L → W` with mask `μ`,
    returning the first rank `j : Fin b` where `c.search` succeeds. -/
def evalEpochList (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} (idx : Fin b ↪ L)
    (H : X → V) (k : K) (μ : L) (row : L → W) :
    Option (Fin b × L × G × W) :=
  (List.finRange b).findSome? fun j =>
    let lt := act (idx j) μ
    let w := row lt
    (c.search H k w).map fun g => (j, lt, g, w)

/-- Evaluate all `E` epochs of `sched` on salts `ss`, masks `μs`, and per-epoch rows `rows`,
    returning the full `EpochWin` of the first succeeding epoch (or `none` on timeout). -/
def idealEpochs (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (k : K) (ss : Fin E → S) (μs : Fin E → L) (rows : Fin E → L → W) :
    Option (EpochWin S L W G sched) :=
  (List.finRange E).findSome? fun e =>
    (evalEpochList c act (sched.index e) H k (μs e) (rows e)).map fun ⟨j, lt, g, w⟩ =>
      { epoch := e
        rank := j
        salt := ss e
        mask := μs e
        locktime := lt
        payload := g
        challenge := w
        row := rows e }

/-- Consistency invariant satisfied by any honest `EpochWin` outcome: `locktime` is
    `act (index epoch rank) mask`, `challenge = row locktime`, `search` returns `payload`,
    and every strictly earlier rank in the winning epoch failed `search`. -/
def HonestEpochOutcome (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (k : K) (r : Option (EpochWin S L W G sched)) : Prop :=
  match r with
  | none => True
  | some w =>
    w.locktime = act (sched.index w.epoch w.rank) w.mask ∧
    w.challenge = w.row w.locktime ∧
    c.search H k w.challenge = some w.payload ∧
    ∀ i : Fin (sched.size w.epoch), i < w.rank →
      c.search H k (w.row (act (sched.index w.epoch i) w.mask)) = none

/-- Real deterministic two-level signer reading from the shared oracle `chal`. -/
def signTwoLevel (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (chal : M × (S × L) → W) (k : K) (m : M)
    (ss : Fin E → S) (μs : Fin E → L) : Option ((S × L) × G) :=
  EpochWin.pub (idealEpochs c act sched H k ss μs (fun e lt => chal (m, (ss e, lt))))

/-- Real two-level signer inside the common game over `M × (S × L)`. -/
noncomputable def twoLevelSigner [Fintype S] [Fintype L] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) :
    Signer X V K M (S × L) W G :=
  fun H chal k m => do
    let ss ← $ᵗ (Fin E → S)
    let μs ← $ᵗ (Fin E → L)
    return signTwoLevel c act sched H chal k m ss μs

/-- Ideal table after a signing request for `m`: patches the ENTIRE winning salt's row
    `(m, (w.salt, lt)) ↦ w.row lt` for all `lt : L` (including rejected prefix and
    untouched suffix), leaving all other messages and salts unchanged. -/
def patchEpoch [DecidableEq M] [DecidableEq S] {E : Nat} {sched : EpochSchedule L E}
    (chal : M × (S × L) → W) (m : M)
    (r : Option (EpochWin S L W G sched)) : M × (S × L) → W :=
  match r with
  | none => chal
  | some w => fun l => if l.1 = m ∧ l.2.1 = w.salt then w.row l.2.2 else chal l

/-- Released base-signature requests in the ideal epoch game. -/
def releasedEpoch (c : Construction X V K P N S_sig t W G)
    {E : Nat} {sched : EpochSchedule L E}
    (r : Option (EpochWin S L W G sched)) : Requests N S_sig t :=
  match r with
  | none => Requests.empty
  | some w => c.full w.payload

/-- Key `k` lies in the support of `c.base.keygen H`. Restricting fixed-key hypotheses to
    `GeneratedKey` allows concrete locks (such as `tags-80`) to rely on keygen invariants. -/
def GeneratedKey (c : Construction X V K P N S_sig t W G) (H : X → V) (k : K) : Prop :=
  k ∈ support (c.base.keygen H)

/-- Per-challenge search success probability `p_{H,k}` for key `k` under oracle `H`. -/
noncomputable def successProb [SampleableType W]
    (c : Construction X V K P N S_sig t W G) (H : X → V) (k : K) : ℝ≥0∞ :=
  Pr{let w ← $ᵗ W}[(c.search H k w).isSome]

/-- Division-free rational epoch likelihood-ratio certificate:
    `B * p ≤ C * (1 - (1 - p)^B)`. Handles `p = 0` automatically. -/
def ratioOK (B : Nat) (p C : ℚ) : Prop :=
  (B : ℚ) * p ≤ C * (1 - (1 - p) ^ B)

/-- Division-free `ℝ≥0∞` epoch likelihood-ratio predicate:
    `B * p ≤ C * (1 - (1 - p)^B)`. Handles `p = 0` automatically. -/
def ratioOKENN (B : Nat) (p C : ℝ≥0∞) : Prop :=
  (B : ℝ≥0∞) * p ≤ C * (1 - (1 - p) ^ B)

/-- Per-generated-key epoch likelihood-ratio bound for maximum epoch width `B`. -/
def EpochRatioBound [SampleableType W]
    (c : Construction X V K P N S_sig t W G) (B : Nat) (C : ℝ≥0∞) : Prop :=
  ∀ H k, GeneratedKey c H k → ratioOKENN B (successProb c H k) C

/-- Keygen-scoped `ForgerBound`: identical to `c.ForgerBound α` on `GeneratedKey c H k`. -/
def ForgerBoundOnKeygen [SampleableType W]
    (c : Construction X V K P N S_sig t W G) (α : ℝ≥0∞) : Prop :=
  ∀ H k, GeneratedKey c H k → ∀ g₀, (∃ w, c.search H k w = some g₀) →
    Pr{let w ← $ᵗ W}[∃ g, c.check (c.base.pk k) w g = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
      c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full g₀)] ≤ α

/-- Keygen-scoped `Simulatable`: identical to `c.Simulatable sim Γ` on `GeneratedKey c H k`. -/
structure SimulatableOnKeygen [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (sim : Simulator X V P N S_sig t G W) (Γ : ℝ≥0∞) : Prop where
  requests : ∀ H k, GeneratedKey c H k → ∀ s ∈ support (sim (c.base.pk k)),
    ∃ g w, s.run c.base H k Requests.empty = some ((g, w), c.full g)
  dominates : ∀ H k, GeneratedKey c H k → ∀ (E : Set (G × W)),
    Pr{let w ← $ᵗ W}[∃ g, c.search H k w = some g ∧ (g, w) ∈ E] ≤
      Γ * successProb c H k *
        Pr{let s ← sim (c.base.pk k)}[∃ o ∈ c.simOut H k s, o ∈ E]

/-! ## 3. Step 1 Freshness, Bad Events (Independent of Winning), and Ideal Game Events -/

/-- Phase-1 freshness of salt `s` at message `m`: phase 1 of `a` makes no query to
    `(m, (s, lt))` for any locktime `lt`. Preserved out of Step 1 for Step 2's
    `swapSlice` involution. -/
def saltFresh (H : X → V) (chal : M × (S × L) → W)
    (a : Tree X V M (S × L) W G) (m : M) (s : S) : Prop :=
  ∀ l ∈ a.labels H chal, l.1 = m → l.2.1 ≠ s

/-- Freshness invariant carried from Step 1 into Step 2: on a signing request that
    succeeds with outcome `some w`, phase 1 never queried `(m, (w.salt, _))`. -/
def outcomeSaltFresh {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W)
    (a : Tree X V M (S × L) W G) (r : Option (EpochWin S L W G sched)) : Prop :=
  match a.run H chal, r with
  | .request m _, some w => saltFresh H chal a m w.salt
  | _, _ => True

/-- Step 1 bad event for changed-message coupling, defined independently of winning:
    (1) phase 1 queries any scheduled salt at `m`, or
    (2) two scheduled epochs share a salt (`¬ Injective ss`, even if masked/failed), or
    (3) phase 2 queries a hidden scheduled salt at `m` (any scheduled salt other than
        `w.salt` on release, or any scheduled salt on timeout).
    Post-release reads of `(m, (w.salt, lt'))` for ANY `lt'` are allowed and NOT bad. -/
def badSalt [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : Tree X V M (S × L) W G)
    (ss : Fin E → S) (μs : Fin E → L) (rows : Fin E → L → W) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m next =>
    (∃ l ∈ a.labels H chal, l.1 = m ∧ ∃ e : Fin E, l.2.1 = ss e) ∨
    ¬ Function.Injective ss ∨
    let r := idealEpochs c act sched H k ss μs rows
    ∃ l ∈ (next (EpochWin.pub r)).labels H (patchEpoch chal m r),
      l.1 = m ∧ (∃ e : Fin E, l.2.1 = ss e) ∧
      ∀ w : EpochWin S L W G sched, r = some w → l.2.1 ≠ w.salt

/-- Step 1 bad event for changed-label coupling, defined independently of winning:
    `badSalt` OR the final verifier read `(out.1, out.2.1)` hits a hidden scheduled salt
    at the requested message `m`. -/
def badSaltChangedLabel [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : Tree X V M (S × L) W G)
    (ss : Fin E → S) (μs : Fin E → L) (rows : Fin E → L → W) : Prop :=
  badSalt c act sched H chal k a ss μs rows ∨
  match a.run H chal with
  | .output _ _ _ => False
  | .request m next =>
    let r := idealEpochs c act sched H k ss μs rows
    let out := (next (EpochWin.pub r)).run H (patchEpoch chal m r)
    out.1 = m ∧ (∃ e : Fin E, out.2.1.1 = ss e) ∧
      ∀ w : EpochWin S L W G sched, r = some w → out.2.1.1 ≠ w.salt

/-- Ideal-game win under winning rule `rule` with full epoch outcome `r` and whole-row
    patching `patchEpoch`. -/
def idealWinWith [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G)
    (rule : WinRule M (S × L) G) {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : Tree X V M (S × L) W G) (r : Option (EpochWin S L W G sched)) : Prop :=
  match a.run H chal with
  | .output m ρ g => c.verify H chal (c.base.pk k) m ρ g = true
  | .request m next =>
    let chal' := patchEpoch chal m r
    let out := (next (EpochWin.pub r)).run H chal'
    rule m (EpochWin.pub r) out ∧
      c.verify H chal' (c.base.pk k) out.1 out.2.1 out.2.2 = true

/-- `Bad_H` in the ideal epoch game (common to changed-message and changed-label):
    output carries a valid base signature outside `mall H pk (releasedEpoch c r)`. -/
def badHEpoch [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G) {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : Tree X V M (S × L) W G) (r : Option (EpochWin S L W G sched)) : Prop :=
  match a.run H chal with
  | .output _ _ g => c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true
  | .request m next =>
    let out := (next (EpochWin.pub r)).run H (patchEpoch chal m r)
    c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
      c.baseOf out.2.2 ∉ c.base.mall H (c.base.pk k) (releasedEpoch c r)

/-- Step 3 event for changed-message unforgeability: `out.1 ≠ m`, output passes puzzle
    check at `chal (out.1, out.2.1)`, and its base signature is a valid variant of the
    released base signature. -/
def varWinChanged [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G) {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : Tree X V M (S × L) W G) (r : Option (EpochWin S L W G sched)) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m next =>
    let out := (next (EpochWin.pub r)).run H (patchEpoch chal m r)
    out.1 ≠ m ∧
      c.check (c.base.pk k) (chal (out.1, out.2.1)) out.2.2 = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
      c.baseOf out.2.2 ∈ c.base.mall H (c.base.pk k) (releasedEpoch c r)

/-- Step 3 event for changed-label unforgeability: satisfies `changedLabelRule`, passes
    puzzle check at `patchEpoch chal m r (out.1, out.2.1)` (which may lie in the winning
    salt's row at another locktime `lt' ≠ w.locktime`), and its base signature is a valid
    variant of the released base signature. -/
def varWinChangedLabel [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G) {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : Tree X V M (S × L) W G) (r : Option (EpochWin S L W G sched)) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m next =>
    let chal' := patchEpoch chal m r
    let out := (next (EpochWin.pub r)).run H chal'
    changedLabelRule m (EpochWin.pub r) out ∧
      c.check (c.base.pk k) (chal' (out.1, out.2.1)) out.2.2 = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
      c.baseOf out.2.2 ∈ c.base.mall H (c.base.pk k) (releasedEpoch c r)

/-- Averaged ideal-game advantage (preserving `outcomeSaltFresh` for Step 2's swap). -/
noncomputable def idealPatchedAdvWith
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (rule : WinRule M (S × L) G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (adv : Adversary X V P M (S × L) W G) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → V)
     let chal ← $ᵗ (M × (S × L) → W)
     let k ← c.base.keygen H
     let a ← adv (c.base.pk k)
     let ss ← $ᵗ (Fin E → S)
     let μs ← $ᵗ (Fin E → L)
     let rows ← $ᵗ (Fin E → L → W)}[
    let r := idealEpochs c act sched H k ss μs rows
    idealWinWith c rule H chal k a r ∧ outcomeSaltFresh H chal a r]

/-- Averaged ideal Step 3 variant probability for changed-label unforgeability. -/
noncomputable def idealVariantChangedLabelAdv
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (adv : Adversary X V P M (S × L) W G) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → V)
     let chal ← $ᵗ (M × (S × L) → W)
     let k ← c.base.keygen H
     let a ← adv (c.base.pk k)
     let ss ← $ᵗ (Fin E → S)
     let μs ← $ᵗ (Fin E → L)
     let rows ← $ᵗ (Fin E → L → W)}[
    varWinChangedLabel c H chal k a (idealEpochs c act sched H k ss μs rows)]

/-! ## 4. Separate Winner-Mask Leakage Game -/

/-- Phase-1 ending move for an adversary that also learns the winning epoch's mask `μ*`
    upon a successful release (distinct from standard `Move`). -/
inductive MaskMove (X V M S L W G : Type) where
  | output (m : M) (ρ : S × L) (g : G)
  | request (m : M)
      (next : Option (((S × L) × G) × L) → Strategy X V (M × (S × L)) W (M × (S × L) × G))

abbrev MaskTree (X V M S L W G : Type) :=
  Strategy X V (M × (S × L)) W (MaskMove X V M S L W G)

def MaskMove.Within : MaskMove X V M S L W G → Nat → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).Within (fun _ _ => True) q

def MaskTree.Within (a : MaskTree X V M S L W G) (q : Nat) : Prop :=
  Strategy.Within MaskMove.Within a q

def MaskMove.HashWithin : MaskMove X V M S L W G → Nat → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).HashWithin (fun _ _ => True) q

def MaskTree.HashWithin (a : MaskTree X V M S L W G) (q : Nat) : Prop :=
  Strategy.HashWithin MaskMove.HashWithin a q

abbrev MaskAdversary (X V P M S L W G : Type) :=
  P → ProbComp (MaskTree X V M S L W G)

def MaskChalBudget (adv : MaskAdversary X V P M S L W G) (Qc : Nat) : Prop :=
  ∀ p, ∀ a ∈ support (adv p), a.Within Qc

def MaskHashBudget (adv : MaskAdversary X V P M S L W G) (Qh : Nat) : Prop :=
  ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh

/-- Real two-level signer that also leaks the winning mask `μ*` on release. -/
def signTwoLevelWithMask (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (chal : M × (S × L) → W) (k : K) (m : M)
    (ss : Fin E → S) (μs : Fin E → L) : Option (((S × L) × G) × L) :=
  EpochWin.pubWithMask (idealEpochs c act sched H k ss μs (fun e lt => chal (m, (ss e, lt))))

/-- Advantage in the separate changed-message game with post-release winner-mask leakage. -/
noncomputable def advLeakWinnerMask
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (adv : MaskAdversary X V P M S L W G) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → V)
     let chal ← $ᵗ (M × (S × L) → W)
     let k ← c.base.keygen H
     let a ← adv (c.base.pk k)
     let ss ← $ᵗ (Fin E → S)
     let μs ← $ᵗ (Fin E → L)}[
    match a.run H chal with
    | .output m ρ g => c.verify H chal (c.base.pk k) m ρ g = true
    | .request m next =>
      let rep := signTwoLevelWithMask c act sched H chal k m ss μs
      let out := (next rep).run H chal
      out.1 ≠ m ∧ c.verify H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true]

/-- Base adversary tree `B₁` for winner-mask leakage: supplies `(s, lt, o.1, μ)` where
    `lt = act (idx j) μ` so the decoded rank `j : Fin b` is always in range. -/
def simTreeMask [DecidableEq M] [DecidableEq S] [DecidableEq L]
    (c : Construction X V K P N S_sig t W G)
    (chal : M × (S × L) → W) (s : S) (lt μ : L)
    (simT : SimTree X V N S_sig t (G × W))
    (a : MaskTree X V M S L W G) : Malleable.Tree X V N S_sig t :=
  a.toBase chal fun
    | .output m ρ' g => c.outTree (m, ρ', g)
    | .request m next => simT.toBase fun o =>
        (next (some (((s, lt), o.1), μ))).toBase
          (Function.update chal (m, (s, lt)) o.2) c.outTree

/-- Base adversary tree `B₂` for winner-mask leakage (replies `none`). -/
def botTreeMask (c : Construction X V K P N S_sig t W G)
    (chal : M × (S × L) → W) (a : MaskTree X V M S L W G) :
    Malleable.Tree X V N S_sig t :=
  a.toBase chal fun
    | .output m ρ' g => c.outTree (m, ρ', g)
    | .request _ next => (next none).toBase chal c.outTree

/-- Base adversary `B₁` for winner-mask leakage on an epoch index `idx : Fin b ↪ L` (`b > 0`),
    supplying the exact joint law of `(rank, mask, locktime)`: `j ← $ᵗ Fin b`, `μ ← $ᵗ L`,
    `lt := act (idx j) μ`. -/
noncomputable def simReductionMask
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} [NeZero b] (idx : Fin b ↪ L)
    (sim : Simulator X V P N S_sig t G W)
    (adv : MaskAdversary X V P M S L W G) : Malleable.Adversary X V P N S_sig t := fun p => do
  let a ← adv p
  let chal ← $ᵗ (M × (S × L) → W)
  let s ← $ᵗ S
  let j ← $ᵗ (Fin b)
  let μ ← $ᵗ L
  let simT ← sim p
  return simTreeMask c chal s (act (idx j) μ) μ simT a

/-- Base adversary `B₂` for winner-mask leakage. -/
noncomputable def botReductionMask
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (adv : MaskAdversary X V P M S L W G) : Malleable.Adversary X V P N S_sig t := fun p => do
  let a ← adv p
  let chal ← $ᵗ (M × (S × L) → W)
  return botTreeMask c chal a

def outcomeSaltFreshMask {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W)
    (a : MaskTree X V M S L W G) (r : Option (EpochWin S L W G sched)) : Prop :=
  match a.run H chal, r with
  | .request m _, some w => ∀ l ∈ a.labels H chal, l.1 = m → l.2.1 ≠ w.salt
  | _, _ => True

def badSaltMask [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : MaskTree X V M S L W G)
    (ss : Fin E → S) (μs : Fin E → L) (rows : Fin E → L → W) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m next =>
    (∃ l ∈ a.labels H chal, l.1 = m ∧ ∃ e : Fin E, l.2.1 = ss e) ∨
    ¬ Function.Injective ss ∨
    let r := idealEpochs c act sched H k ss μs rows
    ∃ l ∈ (next (EpochWin.pubWithMask r)).labels H (patchEpoch chal m r),
      l.1 = m ∧ (∃ e : Fin E, l.2.1 = ss e) ∧
      ∀ w : EpochWin S L W G sched, r = some w → l.2.1 ≠ w.salt

def idealWinMask [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G) {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : MaskTree X V M S L W G) (r : Option (EpochWin S L W G sched)) : Prop :=
  match a.run H chal with
  | .output m ρ g => c.verify H chal (c.base.pk k) m ρ g = true
  | .request m next =>
    let chal' := patchEpoch chal m r
    let out := (next (EpochWin.pubWithMask r)).run H chal'
    out.1 ≠ m ∧ c.verify H chal' (c.base.pk k) out.1 out.2.1 out.2.2 = true

def badHMask [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G) {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : MaskTree X V M S L W G) (r : Option (EpochWin S L W G sched)) : Prop :=
  match a.run H chal with
  | .output _ _ g => c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true
  | .request m next =>
    let out := (next (EpochWin.pubWithMask r)).run H (patchEpoch chal m r)
    c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
      c.baseOf out.2.2 ∉ c.base.mall H (c.base.pk k) (releasedEpoch c r)

def varWinMask [DecidableEq M] [DecidableEq S]
    (c : Construction X V K P N S_sig t W G) {E : Nat} {sched : EpochSchedule L E}
    (H : X → V) (chal : M × (S × L) → W) (k : K)
    (a : MaskTree X V M S L W G) (r : Option (EpochWin S L W G sched)) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m next =>
    let out := (next (EpochWin.pubWithMask r)).run H (patchEpoch chal m r)
    out.1 ≠ m ∧
      c.check (c.base.pk k) (chal (out.1, out.2.1)) out.2.2 = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
      c.baseOf out.2.2 ∈ c.base.mall H (c.base.pk k) (releasedEpoch c r)

noncomputable def idealPatchedMaskAdv
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (adv : MaskAdversary X V P M S L W G) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → V)
     let chal ← $ᵗ (M × (S × L) → W)
     let k ← c.base.keygen H
     let a ← adv (c.base.pk k)
     let ss ← $ᵗ (Fin E → S)
     let μs ← $ᵗ (Fin E → L)
     let rows ← $ᵗ (Fin E → L → W)}[
    let r := idealEpochs c act sched H k ss μs rows
    idealWinMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r]

/-! ## 5. Identity-Free Mask Uniformity, Honest Signer, Capped Work, and Locktime Finality -/

/-- Identity-free reference stream of `b` independent challenges: returns the first
    winning rank, payload, and challenge. -/
def orderedWinner (c : Construction X V K P N S_sig t W G)
    (H : X → V) (k : K) {b : Nat} (ws : Fin b → W) : Option (Fin b × G × W) :=
  (List.finRange b).findSome? fun j =>
    (c.search H k (ws j)).map fun g => (j, g, ws j)

/-- Subprobability mass of predicate `P` on the identity-free ordered reference stream. -/
noncomputable def orderedWinnerMass [SampleableType W]
    (c : Construction X V K P N S_sig t W G) (H : X → V) (k : K) (b : Nat)
    (P : Fin b × G × W → Prop) : ℝ≥0∞ :=
  Pr{let ws ← $ᵗ (Fin b → W)}[∃ x ∈ orderedWinner c H k ws, P x]

/-- Subprobability mass that a single ideal epoch (with partial-epoch injection `idx`)
    wins specifically at locktime `lt₀` and satisfies `P (rank, payload, challenge)`. -/
noncomputable def winnerMassAt [Fintype L] [DecidableEq L] [SampleableType L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G) (act : L → L → L)
    {b : Nat} (idx : Fin b ↪ L) (H : X → V) (k : K) (lt₀ : L)
    (P : Fin b × G × W → Prop) : ℝ≥0∞ :=
  Pr{let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
    ∃ j g w, evalEpochList c act idx H k μ row = some (j, lt₀, g, w) ∧ P (j, g, w)]

/-- Full scheduled sequence of `(salt, locktime)` labels visited across all `E` epochs,
    counting the entire planned prefix even if execution stops early. -/
def scheduleLabels (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (ss : Fin E → S) (μs : Fin E → L) : List (S × L) :=
  (List.finRange E).flatMap fun e =>
    (List.finRange (sched.size e)).map fun j =>
      (ss e, act (sched.index e j) (μs e))

/-- Logical stopping index on a fixed label schedule `ls`: `some i` if index `i` is the
    first accepting label, or `none` for the explicit timeout atom. -/
def stopIndex (c : Construction X V K P N S_sig t W G)
    (H : X → V) (chal : M × (S × L) → W) (k : K) (m : M)
    (ls : List (S × L)) : Option (Fin ls.length) :=
  (List.finRange ls.length).findSome? fun i =>
    if (c.search H k (chal (m, ls[i]))).isSome then some i else none

/-- Number of tests executed before stopping (or `ls.length` on timeout). -/
def testsRun (c : Construction X V K P N S_sig t W G)
    (H : X → V) (chal : M × (S × L) → W) (k : K) (m : M)
    (ls : List (S × L)) : Nat :=
  match stopIndex c H chal k m ls with
  | some i => i.val + 1
  | none => ls.length

/-- Expected number of logical tests executed on a fixed label schedule `ls`, computed
    via the exact tail-sum identity `E[N] = ∑_{i < |ls|} Pr[i < N]`. -/
noncomputable def expectedTests [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G) (H : X → V) (k : K) (m : M)
    (ls : List (S × L)) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range ls.length,
    Pr{let chal ← $ᵗ (M × (S × L) → W)}[i < testsRun c H chal k m ls]

end TwoLevelModelAndIdeal

section LocktimeFinality

/-! ## 6. Bitcoin Core `IsFinalTx` Model (Isolated from Relay Policy) -/

/-- Bitcoin Core `LOCKTIME_THRESHOLD` (`500_000_000`). Values below are block heights;
    values at or above are Unix timestamps. -/
def locktimeThreshold : UInt32 := 500000000

/-- Bitcoin Core `CTxIn::SEQUENCE_FINAL` (`0xffffffff`). -/
def sequenceFinal : UInt32 := 0xffffffff

/-- Minimal transaction input carrying `nSequence`. -/
structure TxInput where
  sequence : UInt32
deriving DecidableEq, Repr

/-- Minimal transaction model carrying inputs and `nLockTime`, isolated from script
    verification, CLTV/CSV checks, standardness, fees, and local relay policy. -/
structure LocktimeTx where
  inputs : List TxInput
  locktime : UInt32
deriving DecidableEq, Repr

/-- Replace a transaction's `nLockTime` field. -/
def withLocktime (tx : LocktimeTx) (l : UInt32) : LocktimeTx :=
  { tx with locktime := l }

/-- Bitcoin Core's `IsFinalTx` (`src/consensus/tx_verify.cpp`). -/
def isFinalTx (tx : LocktimeTx) (height : Int) (mtp : Int) : Bool :=
  if tx.locktime == 0 then true
  else if (tx.locktime.toNat : Int) <
      (if tx.locktime < locktimeThreshold then height else mtp) then true
  else tx.inputs.all fun i => i.sequence == sequenceFinal

end LocktimeFinality

section Layer2PublicHash

variable {X V K P N S_sig M S L G : Type} {t : Nat}
variable {Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest Scalar : Type}

/-! ## 7. Layer-2 Public-Hash Model (KDF + `hashOutputs` + Fixed-Vault `d`-Suffix BIP-143) -/

/-- Canonical encoding maps from Layer-1 output intents and fixed-vault BIP-143 sighash
    fields to Layer-2 public-oracle preimages, for a vault witness script with `d`
    `OP_CODESEPARATOR` suffixes (e.g. `d = h + 1` in Mode 5 pins/tags, `d = 1` for a
    single-digest spend).

    Crucially, `encodeSig` takes ONLY the fields actually serialized in a fixed-vault
    BIP-143 preimage: the script-suffix index `i : Fin d`, the 32-byte `hashOutputs`
    digest `h : HashOut`, and the 32-bit `nLockTime` `lt : L`. Payment intent `m` is NOT
    an argument to `encodeSig`; it is committed solely via `Hout (encodeOut (m, s))` and
    recovered on reachable transcripts through the collision-free output-hash table. -/
structure Layer2Encoding (M S L OutPreimage HashOut SigPreimage : Type) (d : Nat) where
  encodeOut : M × S → OutPreimage
  encodeSig : Fin d × HashOut × L → SigPreimage

/-- A deterministic reduction `reduce : RawDigest → Scalar` from raw public-hash digests
    (e.g. 256-bit SHA-256d outputs `Fin (2 ^ 256)`) to challenge scalars (e.g. `Fin secpQ`),
    packaged with an explicit fiber lift `lift : Fiber → Scalar → RawDigest` satisfying
    `reduce (lift f s) = s` and a proved single-query statistical domination bound `bias`.

    Unlike an unconstrained slack parameter, `dom` is a mathematical obligation: `bias`
    must genuinely dominate the statistical deviation incurred by replacing uniform
    `RawDigest` outputs with `lift` applied to uniform `(Fiber, Scalar)` pairs. -/
structure DigestReduction (RawDigest Scalar : Type)
    [SampleableType RawDigest] [SampleableType Scalar] where
  reduce : RawDigest → Scalar
  Fiber : Type
  [instFintypeFiber : Fintype Fiber]
  [instDecEqFiber : DecidableEq Fiber]
  [instSampleFiber : SampleableType Fiber]
  lift : Fiber → Scalar → RawDigest
  reduce_lift : ∀ f s, reduce (lift f s) = s
  bias : ℝ≥0∞
  dom : ∀ (P : RawDigest → ProbComp Prop),
    prEvent (do let z ← $ᵗ RawDigest; P z) ≤
      prEvent (do let f ← $ᵗ Fiber; let s ← $ᵗ Scalar; P (lift f s)) + bias

attribute [instance] DigestReduction.instFintypeFiber
attribute [instance] DigestReduction.instDecEqFiber
attribute [instance] DigestReduction.instSampleFiber

/-- Group order `n` of secp256k1 (`crates/lygos-qsb/src/u256.rs`). -/
def secpQ : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- Modular reduction `Fin M → Fin q` for any positive modulus `q`. -/
def reduceMod (M q : Nat) (hq : 0 < q) : Fin M → Fin q :=
  fun z => ⟨z.val % q, Nat.mod_lt _ hq⟩

/-- Query budget across all four Layer-2 oracle interfaces. `qSig` counts individual
    component `Hsig` calls (one script-suffix digest per call, not a whole `Fin d`
    vector). -/
structure Layer2Budget where
  qH : Nat
  qKdf : Nat
  qOut : Nat
  qSig : Nat

/-- Bundle of typed independent Layer-2 random oracles:
    base hash `H`, domain-separated KDF salt/mask oracles over finite non-wrapping index
    space `KdfIdx`, public `hashOutputs` oracle `Hout`, and public per-digest sighash
    oracle `Hsig` returning raw digests `RawDigest` (e.g. 256-bit SHA-256d outputs). -/
structure Layer2Oracles
    (X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L : Type) where
  H : X → V
  HkdfSalt : Seed × KdfIdx → S
  HkdfMask : Seed × KdfIdx → L
  Hout : OutPreimage → HashOut
  Hsig : SigPreimage → RawDigest

/-- Deterministic Layer-2 strategy with adaptive public access to `H`, `HkdfSalt`,
    `HkdfMask`, `Hout`, and individual per-digest `Hsig` queries (allowing `Hsig`
    pre-queries before `Hout` in any order). -/
inductive Layer2Strategy
    (X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α : Type) where
  | done (out : α)
  | hash (x : X)
      (next : V → Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α)
  | kdfSalt (seed : Seed) (idx : KdfIdx)
      (next : S → Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α)
  | kdfMask (seed : Seed) (idx : KdfIdx)
      (next : L → Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α)
  | hashOut (p : OutPreimage)
      (next : HashOut →
        Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α)
  | hashSig (p : SigPreimage)
      (next : RawDigest →
        Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α)

namespace Layer2Strategy

/-- Execute a Layer-2 strategy and record its chronological transcript:
    `(result, queriedKdfSeeds, queriedOutPreimages, sigQueriesWithSeenHashOuts, finalSeen)`. -/
def trace
    (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L) :
    List HashOut →
    Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α →
    α × List Seed × List OutPreimage × List (SigPreimage × List HashOut) × List HashOut
  | seen, .done out => (out, [], [], [], seen)
  | seen, .hash x next => trace o seen (next (o.H x))
  | seen, .kdfSalt sd idx next =>
    let (res, ks, os, ss, s') := trace o seen (next (o.HkdfSalt (sd, idx)))
    (res, sd :: ks, os, ss, s')
  | seen, .kdfMask sd idx next =>
    let (res, ks, os, ss, s') := trace o seen (next (o.HkdfMask (sd, idx)))
    (res, sd :: ks, os, ss, s')
  | seen, .hashOut p next =>
    let h := o.Hout p
    let (res, ks, os, ss, s') := trace o (h :: seen) (next h)
    (res, ks, p :: os, ss, s')
  | seen, .hashSig p next =>
    let (res, ks, os, ss, s') := trace o seen (next (o.Hsig p))
    (res, ks, os, (p, seen) :: ss, s')

/-- Result of executing a Layer-2 strategy on `o`. -/
def run (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
    (st : Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α) : α :=
  (st.trace o []).1

inductive HashWithin (leaf : α → Nat → Prop) :
    Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α → Nat → Prop where
  | done (out : α) (q : Nat) : leaf out q → HashWithin leaf (.done out) q
  | hash (x : X) (next : _) (q : Nat) :
      (∀ v, HashWithin leaf (next v) q) → HashWithin leaf (.hash x next) (q + 1)
  | kdfSalt (sd : Seed) (idx : KdfIdx) (next : _) (q : Nat) :
      (∀ s, HashWithin leaf (next s) q) → HashWithin leaf (.kdfSalt sd idx next) q
  | kdfMask (sd : Seed) (idx : KdfIdx) (next : _) (q : Nat) :
      (∀ l, HashWithin leaf (next l) q) → HashWithin leaf (.kdfMask sd idx next) q
  | hashOut (p : OutPreimage) (next : _) (q : Nat) :
      (∀ h, HashWithin leaf (next h) q) → HashWithin leaf (.hashOut p next) q
  | hashSig (p : SigPreimage) (next : _) (q : Nat) :
      (∀ z, HashWithin leaf (next z) q) → HashWithin leaf (.hashSig p next) q

inductive KdfWithin (leaf : α → Nat → Prop) :
    Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α → Nat → Prop where
  | done (out : α) (q : Nat) : leaf out q → KdfWithin leaf (.done out) q
  | hash (x : X) (next : _) (q : Nat) :
      (∀ v, KdfWithin leaf (next v) q) → KdfWithin leaf (.hash x next) q
  | kdfSalt (sd : Seed) (idx : KdfIdx) (next : _) (q : Nat) :
      (∀ s, KdfWithin leaf (next s) q) → KdfWithin leaf (.kdfSalt sd idx next) (q + 1)
  | kdfMask (sd : Seed) (idx : KdfIdx) (next : _) (q : Nat) :
      (∀ l, KdfWithin leaf (next l) q) → KdfWithin leaf (.kdfMask sd idx next) (q + 1)
  | hashOut (p : OutPreimage) (next : _) (q : Nat) :
      (∀ h, KdfWithin leaf (next h) q) → KdfWithin leaf (.hashOut p next) q
  | hashSig (p : SigPreimage) (next : _) (q : Nat) :
      (∀ z, KdfWithin leaf (next z) q) → KdfWithin leaf (.hashSig p next) q

inductive OutWithin (leaf : α → Nat → Prop) :
    Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α → Nat → Prop where
  | done (out : α) (q : Nat) : leaf out q → OutWithin leaf (.done out) q
  | hash (x : X) (next : _) (q : Nat) :
      (∀ v, OutWithin leaf (next v) q) → OutWithin leaf (.hash x next) q
  | kdfSalt (sd : Seed) (idx : KdfIdx) (next : _) (q : Nat) :
      (∀ s, OutWithin leaf (next s) q) → OutWithin leaf (.kdfSalt sd idx next) q
  | kdfMask (sd : Seed) (idx : KdfIdx) (next : _) (q : Nat) :
      (∀ l, OutWithin leaf (next l) q) → OutWithin leaf (.kdfMask sd idx next) q
  | hashOut (p : OutPreimage) (next : _) (q : Nat) :
      (∀ h, OutWithin leaf (next h) q) → OutWithin leaf (.hashOut p next) (q + 1)
  | hashSig (p : SigPreimage) (next : _) (q : Nat) :
      (∀ z, OutWithin leaf (next z) q) → OutWithin leaf (.hashSig p next) q

inductive SigWithin (leaf : α → Nat → Prop) :
    Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L α → Nat → Prop where
  | done (out : α) (q : Nat) : leaf out q → SigWithin leaf (.done out) q
  | hash (x : X) (next : _) (q : Nat) :
      (∀ v, SigWithin leaf (next v) q) → SigWithin leaf (.hash x next) q
  | kdfSalt (sd : Seed) (idx : KdfIdx) (next : _) (q : Nat) :
      (∀ s, SigWithin leaf (next s) q) → SigWithin leaf (.kdfSalt sd idx next) q
  | kdfMask (sd : Seed) (idx : KdfIdx) (next : _) (q : Nat) :
      (∀ l, SigWithin leaf (next l) q) → SigWithin leaf (.kdfMask sd idx next) q
  | hashOut (p : OutPreimage) (next : _) (q : Nat) :
      (∀ h, SigWithin leaf (next h) q) → SigWithin leaf (.hashOut p next) q
  | hashSig (p : SigPreimage) (next : _) (q : Nat) :
      (∀ z, SigWithin leaf (next z) q) → SigWithin leaf (.hashSig p next) (q + 1)

end Layer2Strategy

/-- Phase-1 ending move of a Layer-2 public-hash adversary. -/
inductive Layer2Move
    (X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage : Type) where
  | output (m : M) (ρ : S × L) (g : G)
  | request (m : M)
      (next : Option ((S × L) × G) →
        Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L
          (M × (S × L) × G))

abbrev Layer2Tree
    (X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage : Type) :=
  Layer2Strategy X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L
    (Layer2Move X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)

abbrev Layer2Adversary
    (X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage : Type) :=
  P → ProbComp (Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)

def Layer2Move.HashWithin :
    Layer2Move X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage → Nat → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).HashWithin (fun _ _ => True) q

def Layer2Move.KdfWithin :
    Layer2Move X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage → Nat → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).KdfWithin (fun _ _ => True) q

def Layer2Move.OutWithin :
    Layer2Move X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage → Nat → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).OutWithin (fun _ _ => True) q

def Layer2Move.SigWithin :
    Layer2Move X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage → Nat → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).SigWithin (fun _ _ => True) q

/-- Combined Layer-2 query budget across phase 1 and phase 2 for every supported tree. -/
def Layer2BudgetOK
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage)
    (b : Layer2Budget) : Prop :=
  ∀ p, ∀ a ∈ support (adv p),
    a.HashWithin Layer2Move.HashWithin b.qH ∧
    a.KdfWithin Layer2Move.KdfWithin b.qKdf ∧
    a.OutWithin Layer2Move.OutWithin b.qOut ∧
    a.SigWithin Layer2Move.SigWithin b.qSig

/-- Derived Layer-2 `d`-suffix challenge vector:
    `chal(m, (s, lt))(i) = red.reduce (Hsig (encodeSig (i, Hout (encodeOut (m, s)), lt)))`.
    Models Mode 5's `h + 1` individual script-suffix digests reduced modulo `secpQ` with
    no `m` serialized directly in the final BIP-143 preimage. -/
def layer2Chal {d : Nat} [SampleableType RawDigest] [SampleableType Scalar]
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (Hout : OutPreimage → HashOut) (Hsig : SigPreimage → RawDigest) :
    M × (S × L) → (Fin d → Scalar) :=
  fun l i => red.reduce (Hsig (enc.encodeSig (i, Hout (enc.encodeOut (l.1, l.2.1)), l.2.2)))

/-- Uniform draw of the typed Layer-2 oracle bundle (with raw `Hsig` digests). -/
noncomputable def sampleLayer2Oracles
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype Seed] [DecidableEq Seed] [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage] [SampleableType RawDigest]
    [SampleableType S] [SampleableType L] :
    ProbComp (Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L) := do
  let H ← $ᵗ (X → V)
  let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
  let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
  let Hout ← $ᵗ (OutPreimage → HashOut)
  let Hsig ← $ᵗ (SigPreimage → RawDigest)
  return { H, HkdfSalt, HkdfMask, Hout, Hsig }

/-- Full Layer-2 execution trace of a two-level run (adversary + honest signer + final
    verifier), used to define bad events strictly independently of winning. -/
def layer2TwoLevelTranscript {d : Nat} [SampleableType RawDigest] [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (embedIdx : Fin E ↪ KdfIdx)
    (o : Layer2Oracles X V Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest S L)
    (k : K) (seed : Seed)
    (a : Layer2Tree X V M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    List Seed × List OutPreimage × List (SigPreimage × List HashOut) :=
  let (mv, kdf1, out1, sig1, seen1) := a.trace o []
  match mv with
  | .output m ρ _ =>
    (kdf1, out1 ++ [enc.encodeOut (m, ρ.1)], sig1)
  | .request m next =>
    let ss : Fin E → S := fun e => o.HkdfSalt (seed, embedIdx e)
    let μs : Fin E → L := fun e => o.HkdfMask (seed, embedIdx e)
    let chal := layer2Chal enc red o.Hout o.Hsig
    let rep := signTwoLevel c act sched o.H chal k m ss μs
    let (out, kdf2, out2, sig2, _) := (next rep).trace o seen1
    let honestOut := List.ofFn (fun e : Fin E => enc.encodeOut (m, ss e))
    (kdf1 ++ kdf2, out1 ++ honestOut ++ out2 ++ [enc.encodeOut (out.1, out.2.1.1)], sig1 ++ sig2)

/-- Bad encoding event (independent of winning): failure of injectivity of `encodeOut`
    on `(m, s)` or of `encodeSig` on the fixed-vault BIP-143 fields `(i, h, lt)`. -/
def badEncoding {d : Nat}
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d) : Prop :=
  ¬ Function.Injective enc.encodeOut ∨ ¬ Function.Injective enc.encodeSig

/-- Bad seed-hit event (independent of winning): some adversarial KDF query names the
    honest signer's fresh `seed`. -/
def badSeedHit (seed : Seed) (kdfSeeds : List Seed) : Prop :=
  seed ∈ kdfSeeds

/-- Bad hash-transcript event (independent of winning):
    (a) any two distinct `OutPreimage` evaluations across adversarial queries, honest
        epoch outputs, and the final verifier collide under `Hout`, OR
    (b) any `Hsig` query on a canonical fixed-vault preimage `encodeSig (i, h, lt')` made
        before `h` appeared in `seen` matches `Hout p'` for some `p'` in `allOut`. -/
def badHashTranscript {d : Nat}
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (Hout : OutPreimage → HashOut)
    (allOut : List OutPreimage) (allSig : List (SigPreimage × List HashOut)) : Prop :=
  (∃ p₁ ∈ allOut, ∃ p₂ ∈ allOut, p₁ ≠ p₂ ∧ Hout p₁ = Hout p₂) ∨
  (∃ x ∈ allSig, ∃ (i : Fin d) (h : HashOut) (lt' : L),
    enc.encodeSig (i, h, lt') = x.1 ∧ h ∉ x.2 ∧ ∃ p' ∈ allOut, Hout p' = h)

/-- Advantage of a Layer-2 public-hash adversary in the two-level game under `rule`. -/
noncomputable def advLayer2 {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (rule : WinRule M (S × L) G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (embedIdx : Fin E ↪ KdfIdx)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    ℝ≥0∞ :=
  Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
        (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
        (RawDigest := RawDigest) (S := S) (L := L)
     let k ← c.base.keygen o.H
     let a ← adv (c.base.pk k)
     let seed ← $ᵗ Seed}[
    let chal := layer2Chal enc red o.Hout o.Hsig
    match a.run o with
    | .output m ρ g => c.verify o.H chal (c.base.pk k) m ρ g = true
    | .request m next =>
      let ss : Fin E → S := fun e => o.HkdfSalt (seed, embedIdx e)
      let μs : Fin E → L := fun e => o.HkdfMask (seed, embedIdx e)
      let rep := signTwoLevel c act sched o.H chal k m ss μs
      let out := (next rep).run o
      rule m rep out ∧ c.verify o.H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true]

/-- Probability of `badEncoding` in the Layer-2 experiment. -/
noncomputable def prBadEncoding {d : Nat}
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d) : ℝ≥0∞ :=
  prEvent (pure (badEncoding enc) : ProbComp Prop)

/-- Probability of `badSeedHit` in the Layer-2 two-level experiment (independent of winning). -/
noncomputable def prSeedHit {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (embedIdx : Fin E ↪ KdfIdx)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    ℝ≥0∞ :=
  Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
        (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
        (RawDigest := RawDigest) (S := S) (L := L)
     let k ← c.base.keygen o.H
     let a ← adv (c.base.pk k)
     let seed ← $ᵗ Seed}[
    let tr := layer2TwoLevelTranscript c enc red act sched embedIdx o k seed a
    badSeedHit seed tr.1]

/-- Probability of `badHashTranscript` in the Layer-2 two-level experiment
    (independent of winning). -/
noncomputable def prBadHashTranscript {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (embedIdx : Fin E ↪ KdfIdx)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    ℝ≥0∞ :=
  Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
        (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
        (RawDigest := RawDigest) (S := S) (L := L)
     let k ← c.base.keygen o.H
     let a ← adv (c.base.pk k)
     let seed ← $ᵗ Seed}[
    let tr := layer2TwoLevelTranscript c enc red act sched embedIdx o k seed a
    badHashTranscript enc o.Hout tr.2.1 tr.2.2]

/-- Advantage of a Layer-2 public-hash adversary against KDF-derived `fresh` embedded via
    `ι : S ↪ S × L` (e.g. `freshLabel S` at `L = BitVec 32`) with `T` tries, on the exact
    same `d`-suffix fixed-vault BIP-143 model and `DigestReduction` as two-level. -/
noncomputable def advLayer2Fresh {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (rule : WinRule M (S × L) G)
    (ι : S ↪ S × L) {T : Nat} (embedIdx : Fin T ↪ KdfIdx)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    ℝ≥0∞ :=
  Pr{let o ← sampleLayer2Oracles (X := X) (V := V) (Seed := Seed) (KdfIdx := KdfIdx)
        (OutPreimage := OutPreimage) (HashOut := HashOut) (SigPreimage := SigPreimage)
        (RawDigest := RawDigest) (S := S) (L := L)
     let k ← c.base.keygen o.H
     let a ← adv (c.base.pk k)
     let seed ← $ᵗ Seed}[
    let chal := layer2Chal enc red o.Hout o.Hsig
    match a.run o with
    | .output m ρ g => c.verify o.H chal (c.base.pk k) m ρ g = true
    | .request m next =>
      let ρs : Fin T → S × L := fun j => ι (o.HkdfSalt (seed, embedIdx j))
      let rep := c.sign o.H chal k m ρs
      let out := (next rep).run o
      rule m rep out ∧ c.verify o.H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true]

/-! ### 7b. Literal BIP-143 Byte Layout (`crates/lygos-qsb/src/tx.rs`) -/

/-- Fixed-size 32-byte array (txid, `hashPrevouts`, `hashSequence`, `hashOutputs`, salt). -/
abbrev Bytes32 := Fin 32 → UInt8

/-- Fixed-size 36-byte array (serialized outpoint: `txid || le32(vout)`). -/
abbrev Bytes36 := Fin 36 → UInt8

/-- Convert a `Bytes32` into its 32-element byte list. -/
def bytes32ToList (b : Bytes32) : List UInt8 :=
  List.ofFn b

/-- Convert a `Bytes36` into its 36-element byte list. -/
def bytes36ToList (b : Bytes36) : List UInt8 :=
  List.ofFn b

/-- Little-endian 2-byte encoding of a `Nat`. -/
def le16 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256)]

/-- Little-endian 4-byte encoding of a `UInt32`. -/
def le32 (n : UInt32) : List UInt8 :=
  let v := n.toNat
  [UInt8.ofNat (v % 256),
   UInt8.ofNat ((v / 256) % 256),
   UInt8.ofNat ((v / 65536) % 256),
   UInt8.ofNat ((v / 16777216) % 256)]

/-- Little-endian 8-byte encoding of a `UInt64`. -/
def le64 (n : UInt64) : List UInt8 :=
  let v := n.toNat
  [UInt8.ofNat (v % 256),
   UInt8.ofNat ((v / 256) % 256),
   UInt8.ofNat ((v / 65536) % 256),
   UInt8.ofNat ((v / 16777216) % 256),
   UInt8.ofNat ((v / 4294967296) % 256),
   UInt8.ofNat ((v / 1099511627776) % 256),
   UInt8.ofNat ((v / 281474976710656) % 256),
   UInt8.ofNat ((v / 72057594037927936) % 256)]

/-- Bitcoin CompactSize (`varint` in `crates/lygos-qsb/src/tx.rs`). -/
def compactSize (n : Nat) : List UInt8 :=
  if n ≤ 0xfc then
    [UInt8.ofNat n]
  else if n ≤ 0xffff then
    0xfd :: le16 n
  else if n ≤ 0xffffffff then
    0xfe :: le32 (UInt32.ofNat n)
  else
    0xff :: le64 (UInt64.ofNat n)

/-- A Bitcoin transaction output (`CTxOut`: 8-byte value + length-prefixed `scriptPubKey`). -/
structure Bip143TxOut where
  value : UInt64
  scriptPubKey : List UInt8
  spk_lt : scriptPubKey.length < 2 ^ 64
deriving DecidableEq

/-- Literal serialization of one `CTxOut` (`outputs_bytes` loop body in `tx.rs`). -/
def serializeTxOut (out : Bip143TxOut) : List UInt8 :=
  le64 out.value ++ compactSize out.scriptPubKey.length ++ out.scriptPubKey

/-- Literal serialization of a list of payment outputs (`outputs_bytes` in `tx.rs`). -/
def serializeOutputs (outs : List Bip143TxOut) : List UInt8 :=
  outs.flatMap serializeTxOut

/-- Literal serialization of the trailing zero-value 34-byte `OP_RETURN <32-byte salt>`
    nonce output (`nonce_script` in `spend.rs`, 43 bytes total). -/
def serializeNonceOut (salt : Bytes32) : List UInt8 :=
  le64 0 ++ [0x22, 0x6a, 0x20] ++ bytes32ToList salt

/-- Literal `hashOutputs` preimage for payment intent `m` and 32-byte salt `s`. -/
def bip143EncodeOut : List Bip143TxOut × Bytes32 → List UInt8
  | (m, s) => serializeOutputs m ++ serializeNonceOut s

/-- Fixed single-vault BIP-143 context for a witness script with `d` distinct
    `OP_CODESEPARATOR` suffixes (version, `hashPrevouts`, `hashSequence`, single funding
    outpoint, `d` script-code suffixes, funding amount, final sequence, `SIGHASH_ALL`). -/
structure Bip143VaultContext (d : Nat) where
  version : UInt32
  hashPrevouts : Bytes32
  hashSequence : Bytes32
  outpoint : Bytes36
  scriptCodes : Fin d → List UInt8
  scriptCodes_lt : ∀ i, (scriptCodes i).length < 2 ^ 64
  scriptCodes_inj : Function.Injective scriptCodes
  amount : UInt64
  sequence : UInt32
  hashType : UInt32

/-- Literal BIP-143 final sighash preimage matching `bip143_preimage` (`tx.rs:141`)
    byte-for-byte for a fixed vault context `ctx`, parameterized ONLY by script-suffix
    index `i : Fin d`, 32-byte `hashOutputs`, and 32-bit `nLockTime`. -/
def bip143EncodeSig {d : Nat} (ctx : Bip143VaultContext d) :
    Fin d × Bytes32 × UInt32 → List UInt8
  | (i, hashOutputs, locktime) =>
    le32 ctx.version ++
    bytes32ToList ctx.hashPrevouts ++
    bytes32ToList ctx.hashSequence ++
    bytes36ToList ctx.outpoint ++
    compactSize (ctx.scriptCodes i).length ++
    ctx.scriptCodes i ++
    le64 ctx.amount ++
    le32 ctx.sequence ++
    bytes32ToList hashOutputs ++
    le32 locktime ++
    le32 ctx.hashType

/-- Concrete `Layer2Encoding` instantiated by the literal BIP-143 byte layout for a fixed
    vault context `ctx`. -/
def bip143Encoding {d : Nat} (ctx : Bip143VaultContext d) :
    Layer2Encoding (List Bip143TxOut) Bytes32 UInt32 (List UInt8) Bytes32 (List UInt8) d where
  encodeOut := bip143EncodeOut
  encodeSig := bip143EncodeSig ctx

/-- Finite byte-string type of length at most `maxLen`, used to exhibit a `Fintype`
    instantiation of `Layer2Encoding` under the literal BIP-143 serializer. -/
abbrev BoundedBytes (maxLen : Nat) := (n : Fin (maxLen + 1)) × (Fin n.val → UInt8)

/-- Convert a byte list of length `≤ maxLen` into `BoundedBytes maxLen`. -/
def toBoundedBytes {maxLen : Nat} (bs : List UInt8) (h : bs.length ≤ maxLen) :
    BoundedBytes maxLen :=
  ⟨⟨bs.length, Nat.lt_succ_of_le h⟩, fun i => bs[i.val]'i.isLt⟩

end Layer2PublicHash

/-! ## 8. Frozen Theorem Statements (`def ...Stmt : Prop`) by Owner Workstream -/

section FrozenStatements

variable {X V K P N S_sig M R R₀ S L W G : Type} {t : Nat}

/-! ### Workstream W1: Common Game, Embedded `fresh`, Step 1 Coupling, and Step 3 -/

/-- **Owner: W1 (`Introspection/Script/TwoLevel/Fresh.lean`).**
    At-rest equality in the common game: when `adv` never issues a signing request,
    `advWith` is identical for any two signers `s₁, s₂` (in particular, `freshSignerVia
    (freshLabel S) T` and `twoLevelSigner c act sched`). -/
def AtRestEqStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (rule : WinRule M R G) (s₁ s₂ : Signer X V K M R W G)
    (adv : Adversary X V P M R W G) : Prop :=
  NeverRequests adv →
    advWith c rule s₁ adv = advWith c rule s₂ adv

/-- **Owner: W1 (`Introspection/Script/TwoLevel/Fresh.lean`).**
    Unforgeability of `fresh` embedded via `ι : R₀ ↪ R` inside the common verifier game
    over `M × R` (simulating off-slice reads consistently via `simReductionVia`). -/
def FreshEmbeddedBoundStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype R] [Fintype R₀]
    [DecidableEq M] [DecidableEq R] [DecidableEq R₀]
    [SampleableType W] [SampleableType R₀]
    (c : Construction X V K P N S_sig t W G)
    (ι : R₀ ↪ R) (sim : Simulator X V P N S_sig t G W) (α Γ : ℝ≥0∞)
    (T Qc : Nat) (adv : Adversary X V P M R W G) : Prop :=
  ForgerBoundOnKeygen c α →
  SimulatableOnKeygen c sim Γ →
  ChalBudget adv Qc →
    advWith c changedMessageRule (freshSignerVia c ι T) adv ≤
      Γ * Malleable.advantage c.base (simReductionVia c ι sim adv) +
      Malleable.advantage c.base (c.botReduction adv) +
      saltError Qc T (Fintype.card R₀) + (Qc + 1) * α

/-- **Owner: W1 (`Introspection/Script/TwoLevel/Fresh.lean`).**
    Hash-query resource bounds for `simReductionVia` (`≤ Qh + Qs`) and `botReduction` (`≤ Qh`). -/
def FreshEmbeddedQueriesStmt
    [Fintype M] [Fintype R] [Fintype R₀]
    [DecidableEq M] [DecidableEq R] [SampleableType W] [SampleableType R₀]
    (c : Construction X V K P N S_sig t W G)
    (ι : R₀ ↪ R) (sim : Simulator X V P N S_sig t G W)
    (adv : Adversary X V P M R W G) (Qh Qs : Nat) : Prop :=
  HashBudget adv Qh →
  SimBudget sim Qs →
    (∀ p, ∀ b ∈ support (simReductionVia c ι sim adv p), b.Within (Qh + Qs)) ∧
    (∀ p, ∀ b ∈ support (c.botReduction adv p), b.Within Qh)

/-- **Owner: W1 (`Introspection/Script/TwoLevel/Step1.lean`).**
    Fixed-table probability bound on the independent `badSalt` event over uniform salts. -/
def BadSaltBoundStmt
    [Fintype S] [DecidableEq M] [DecidableEq S] [SampleableType S]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (k : K) (a : Tree X V M (S × L) W G)
    (chal : M × (S × L) → W) (μs : Fin E → L) (rows : Fin E → L → W)
    (Qc : Nat) : Prop :=
  a.Within Qc →
    Pr{let ss ← $ᵗ (Fin E → S)}[badSalt c act sched H chal k a ss μs rows] ≤
      saltError Qc E (Fintype.card S)

/-- **Owner: W1 (`Introspection/Script/TwoLevel/Step1.lean`).**
    Step 1 whole-transcript coupling for changed-message two-level signing, preserving
    `outcomeSaltFresh` for Step 2's `swapSlice` involution. -/
def CoupleChangedStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (Qc : Nat) (adv : Adversary X V P M (S × L) W G) : Prop :=
  ChalBudget adv Qc →
    advWith c changedMessageRule (twoLevelSigner c act sched) adv ≤
      idealPatchedAdvWith c changedMessageRule act sched adv +
      saltError Qc E (Fintype.card S)

/-- **Owner: W1 (`Introspection/Script/TwoLevel/Step1.lean`).**
    Fixed-table probability bound on `badSaltChangedLabel` (charging the final read). -/
def BadSaltChangedLabelBoundStmt
    [Fintype S] [DecidableEq M] [DecidableEq S] [SampleableType S]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (k : K) (a : Tree X V M (S × L) W G)
    (chal : M × (S × L) → W) (μs : Fin E → L) (rows : Fin E → L → W)
    (Qc : Nat) : Prop :=
  a.Within Qc →
    Pr{let ss ← $ᵗ (Fin E → S)}[badSaltChangedLabel c act sched H chal k a ss μs rows] ≤
      saltError (Qc + 1) E (Fintype.card S)

/-- **Owner: W1 (`Introspection/Script/TwoLevel/Step1.lean`).**
    Step 1 whole-transcript coupling for changed-label unforgeability (coupling the final
    same-message read as well, with conservative error `saltError (Qc + 1) E |S|`). -/
def CoupleChangedLabelStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (Qc : Nat) (adv : Adversary X V P M (S × L) W G) : Prop :=
  ChalBudget adv Qc →
    advWith c changedLabelRule (twoLevelSigner c act sched) adv ≤
      idealPatchedAdvWith c changedLabelRule act sched adv +
      saltError (Qc + 1) E (Fintype.card S)

/-- **Owner: W1 (`Introspection/Script/TwoLevel/Step1.lean`).**
    Step 1 whole-transcript coupling for the separate winner-mask leakage game. -/
def CoupleMaskLeakStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (Qc : Nat) (adv : MaskAdversary X V P M S L W G) : Prop :=
  MaskChalBudget adv Qc →
    advLeakWinnerMask c act sched adv ≤
      idealPatchedMaskAdv c act sched adv +
      saltError Qc E (Fintype.card S)

/-- **Owner: W1 (`Introspection/Script/TwoLevel/Step3.lean`).**
    Step 3 for changed-message unforgeability: for any fixed independent honest epoch
    outcome `r` (including its full row and disclosure), variant forgery on a new message
    occurs with probability at most `(Qc + 1) * α` (identical coefficient to `fresh`). -/
def Step3ChangedStmt
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (α : ℝ≥0∞) (H : X → V) (k : K) (a : Tree X V M (S × L) W G)
    (Qc : Nat) (r : Option (EpochWin S L W G sched)) : Prop :=
  ForgerBoundOnKeygen c α →
  GeneratedKey c H k →
  HonestEpochOutcome c act sched H k r →
  a.Within Qc →
    Pr{let chal ← $ᵗ (M × (S × L) → W)}[varWinChanged c H chal k a r] ≤
      (Qc + 1) * α

/-- **Owner: W1 (`Introspection/Script/TwoLevel/Step3.lean`).**
    Step 3 averaged bound for changed-label unforgeability: lazily resamples fresh cells
    in the winning row under their prefix-failure density `≤ 1 / (1 - pMax)`. -/
def Step3ChangedLabelStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (α pMax : ℝ≥0∞) (Qc : Nat) (adv : Adversary X V P M (S × L) W G) : Prop :=
  IsMaskAction act →
  ForgerBoundOnKeygen c α →
  (∀ H k, GeneratedKey c H k → successProb c H k ≤ pMax) →
  pMax < 1 →
  ChalBudget adv Qc →
    idealVariantChangedLabelAdv c act sched adv ≤
      (Qc + 1) * (α / (1 - pMax))

/-- **Owner: W1 (`Introspection/Script/TwoLevel/Step3.lean`).**
    Step 3 for the separate winner-mask leakage game (changed-message target): identical
    `(Qc + 1) * α` bound for every fixed honest epoch outcome `r`. -/
def Step3MaskLeakStmt
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (α : ℝ≥0∞) (H : X → V) (k : K) (a : MaskTree X V M S L W G)
    (Qc : Nat) (r : Option (EpochWin S L W G sched)) : Prop :=
  ForgerBoundOnKeygen c α →
  GeneratedKey c H k →
  HonestEpochOutcome c act sched H k r →
  a.Within Qc →
    Pr{let chal ← $ᵗ (M × (S × L) → W)}[varWinMask c H chal k a r] ≤
      (Qc + 1) * α

/-! ### Workstream W2: `ratioOK`, Step 2 Joint-Row Domination, Main Theorems, and Toy -/

/-- **Owner: W2 (`Introspection/Script/TwoLevel/Ratio.lean`).**
    Monotonic transfer of division-free `ratioOK` to smaller acceptance probability `p₁ ≤ p₂`. -/
def RatioOKMonoPStmt (B : Nat) (p₁ p₂ C : ℚ) : Prop :=
  0 ≤ p₁ → p₁ ≤ p₂ → p₂ ≤ 1 → ratioOK B p₂ C → ratioOK B p₁ C

/-- **Owner: W2 (`Introspection/Script/TwoLevel/Ratio.lean`).**
    Monotonic transfer of division-free `ratioOK` to smaller epoch width `b ≤ B`
    (discharges partial last epochs under the full-epoch constant `C`). -/
def RatioOKMonoWidthStmt (b B : Nat) (p C : ℚ) : Prop :=
  b ≤ B → 0 ≤ p → p ≤ 1 → ratioOK B p C → ratioOK b p C

/-- **Owner: W2 (`Introspection/Script/TwoLevel/Ratio.lean`).**
    `ℝ≥0∞` monotonic transfer of `EpochRatioBound` to any smaller epoch width `b ≤ B`
    (used directly by `EpochRoundsDominatedStmt` and `UnforgeableTwoLevelCapStmt`). -/
def EpochRatioBoundMonoWidthStmt [SampleableType W]
    (c : Construction X V K P N S_sig t W G) (b B : Nat) (C : ℝ≥0∞) : Prop :=
  b ≤ B → EpochRatioBound c B C → EpochRatioBound c b C

/-- **Owner: W2 (`Introspection/Script/TwoLevel/Ratio.lean`).**
    Universal Bernoulli bound: if `successProb c H k ≤ pMax ≤ 1` for every generated key,
    then `EpochRatioBound c B (1 + B * pMax)` holds. -/
def EpochRatioBoundOfLeStmt [SampleableType W]
    (c : Construction X V K P N S_sig t W G) (B : Nat) (pMax : ℝ≥0∞) : Prop :=
  pMax ≤ 1 →
  (∀ H k, GeneratedKey c H k → successProb c H k ≤ pMax) →
    EpochRatioBound c B (1 + (B : ℝ≥0∞) * pMax)

/-- **Owner: W2 (`Introspection/Script/TwoLevel/Step2.lean`).**
    Single-epoch joint-row domination: unnormalized per-epoch real mass of any joint
    event `Event (salt, locktime, payload, full_row)` is bounded by `C * (1 - (1 - p)^b) * Γ`
    times the comparison mass with one programmed cell and the remaining `|L| - 1` cells uniform. -/
def EpochJointDominatedStmt
    [Fintype S] [Fintype L] [DecidableEq L]
    [SampleableType S] [SampleableType L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} (idx : Fin b ↪ L)
    (sim : Simulator X V P N S_sig t G W) (Γ C : ℝ≥0∞)
    (H : X → V) (k : K) (Event : S × L × G × (L → W) → Prop) : Prop :=
  IsMaskAction act →
  GeneratedKey c H k →
  SimulatableOnKeygen c sim Γ →
  ratioOKENN b (successProb c H k) C →
    Pr{let s ← $ᵗ S; let μ ← $ᵗ L; let row ← $ᵗ (L → W)}[
      ∃ j lt g w, evalEpochList c act idx H k μ row = some (j, lt, g, w) ∧
        Event (s, lt, g, row)] ≤
      C * (1 - (1 - successProb c H k) ^ b) * Γ *
        Pr{let s ← $ᵗ S; let lt ← $ᵗ L; let row ← $ᵗ (L → W); let simT ← sim (c.base.pk k)}[
          ∃ o ∈ c.simOut H k simT, Event (s, lt, o.1, Function.update row lt o.2)]

/-- **Owner: W2 (`Introspection/Script/TwoLevel/Step2.lean`).**
    `E`-epoch induction over any `EpochSchedule L E` with epoch widths `≤ B`:
    dominates `Event` on the winning `(salt, locktime, payload, full_row)` (or timeout `ι`)
    by `C * Γ * P_comp + ι`. -/
def EpochRoundsDominatedStmt
    [Fintype S] [Fintype L] [DecidableEq L]
    [SampleableType S] [SampleableType L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) (B : Nat)
    (sim : Simulator X V P N S_sig t G W) (Γ C : ℝ≥0∞)
    (H : X → V) (k : K) (Event : Option (S × L × G × (L → W)) → Prop) (ι : ℝ≥0∞) : Prop :=
  IsMaskAction act →
  (∀ e, sched.size e ≤ B) →
  GeneratedKey c H k →
  SimulatableOnKeygen c sim Γ →
  EpochRatioBound c B C →
  (Event none → 1 ≤ ι) →
    Pr{let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)}[
      Event ((idealEpochs c act sched H k ss μs rows).map fun w =>
        (w.salt, w.locktime, w.payload, w.row))] ≤
      C * Γ *
        Pr{let s ← $ᵗ S; let lt ← $ᵗ L; let row ← $ᵗ (L → W); let simT ← sim (c.base.pk k)}[
          ∃ o ∈ c.simOut H k simT, Event (some (s, lt, o.1, Function.update row lt o.2))] + ι

/-- **Owner: W2 (`Introspection/Script/TwoLevel/Step2.lean`).**
    Step 2 bound via `swapSlice` involution (consuming `outcomeSaltFresh` from Step 1):
    connects `badHEpoch ∧ outcomeSaltFresh` verbatim to `c.simReduction` and `c.botReduction`. -/
def Step2TwoLevelStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) (B : Nat)
    (sim : Simulator X V P N S_sig t G W) (Γ C : ℝ≥0∞)
    (adv : Adversary X V P M (S × L) W G) : Prop :=
  IsMaskAction act →
  (∀ e, sched.size e ≤ B) →
  SimulatableOnKeygen c sim Γ →
  EpochRatioBound c B C →
    Pr{let H ← $ᵗ (X → V)
       let chal ← $ᵗ (M × (S × L) → W)
       let k ← c.base.keygen H
       let a ← adv (c.base.pk k)
       let ss ← $ᵗ (Fin E → S)
       let μs ← $ᵗ (Fin E → L)
       let rows ← $ᵗ (Fin E → L → W)}[
      let r := idealEpochs c act sched H k ss μs rows
      badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r] ≤
      C * Γ * Malleable.advantage c.base (c.simReduction sim adv) +
      Malleable.advantage c.base (c.botReduction adv)

/-- **Owner: W2 (`Introspection/Script/TwoLevel/Step2.lean`).**
    Step 2 bound for the separate winner-mask leakage game on uniform-width schedules
    `EpochSchedule.uniform idx E` (`b > 0`), using `simReductionMask act idx sim adv`. -/
def Step2MaskLeakStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} [NeZero b] (idx : Fin b ↪ L) (E : Nat)
    (sim : Simulator X V P N S_sig t G W) (Γ C : ℝ≥0∞)
    (adv : MaskAdversary X V P M S L W G) : Prop :=
  IsMaskAction act →
  SimulatableOnKeygen c sim Γ →
  EpochRatioBound c b C →
    Pr{let H ← $ᵗ (X → V)
       let chal ← $ᵗ (M × (S × L) → W)
       let k ← c.base.keygen H
       let a ← adv (c.base.pk k)
       let ss ← $ᵗ (Fin E → S)
       let μs ← $ᵗ (Fin E → L)
       let rows ← $ᵗ (Fin E → L → W)}[
      let r := idealEpochs c act (EpochSchedule.uniform idx E) H k ss μs rows
      badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r] ≤
      C * Γ * Malleable.advantage c.base (simReductionMask c act idx sim adv) +
      Malleable.advantage c.base (botReductionMask c adv)

/-- **Owner: W2 (`Introspection/Script/TwoLevel/Step2.lean`).**
    Step 2 bound for winner-mask leakage on `EpochSchedule.capped hB idx T` (`T > 0`),
    bounding full epochs by `simReductionMask ... idx` and the final epoch by
    `simReductionMask ... (tailIndex hB idx T)`. -/
def Step2MaskLeakCapStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {B : Nat} (hB : 0 < B) [NeZero B] (idx : Fin B ↪ L)
    (T : Nat) (_hT : 0 < T) [NeZero (EpochSchedule.tailWidth B T)]
    (sim : Simulator X V P N S_sig t G W) (Γ C : ℝ≥0∞)
    (adv : MaskAdversary X V P M S L W G) : Prop :=
  IsMaskAction act →
  SimulatableOnKeygen c sim Γ →
  EpochRatioBound c B C →
    Pr{let H ← $ᵗ (X → V)
       let chal ← $ᵗ (M × (S × L) → W)
       let k ← c.base.keygen H
       let a ← adv (c.base.pk k)
       let ss ← $ᵗ (Fin ((T + B - 1) / B) → S)
       let μs ← $ᵗ (Fin ((T + B - 1) / B) → L)
       let rows ← $ᵗ (Fin ((T + B - 1) / B) → L → W)}[
      let r := idealEpochs c act (EpochSchedule.capped hB idx T) H k ss μs rows
      badHMask c H chal k a r ∧ outcomeSaltFreshMask H chal a r] ≤
      C * Γ * (Malleable.advantage c.base (simReductionMask c act idx sim adv) +
               Malleable.advantage c.base
                 (simReductionMask c act (EpochSchedule.tailIndex hB idx T) sim adv)) +
      Malleable.advantage c.base (botReductionMask c adv)

/-- **Owner: W2 (`Introspection/Script/TwoLevel/MainCore.lean` + `Main.lean`).**
    **Theorem A (Main)**: Changed-message one-time unforgeability of `two-level` for any
    `EpochSchedule L E` with epoch widths `≤ B`, reusing `c.simReduction` and
    `c.botReduction` verbatim on the product nonce space `S × L`. -/
def UnforgeableTwoLevelStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) (B : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (Qc : Nat) (adv : Adversary X V P M (S × L) W G) : Prop :=
  IsMaskAction act →
  (∀ e, sched.size e ≤ B) →
  ForgerBoundOnKeygen c α →
  SimulatableOnKeygen c sim Γ →
  EpochRatioBound c B C →
  ChalBudget adv Qc →
    advWith c changedMessageRule (twoLevelSigner c act sched) adv ≤
      C * Γ * Malleable.advantage c.base (c.simReduction sim adv) +
      Malleable.advantage c.base (c.botReduction adv) +
      saltError Qc E (Fintype.card S) + (Qc + 1) * α

/-- **Owner: W2 (`Introspection/Script/TwoLevel/MainCore.lean` + `Main.lean`).**
    **Theorem B (Arbitrary Try Cap)**: specialization of Theorem A to
    `EpochSchedule.capped hB idx T` with `E = (T + B - 1) / B` and identical RHS. -/
def UnforgeableTwoLevelCapStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {B : Nat} (hB : 0 < B) (idx : Fin B ↪ L) (T : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (Qc : Nat) (adv : Adversary X V P M (S × L) W G) : Prop :=
  IsMaskAction act →
  ForgerBoundOnKeygen c α →
  SimulatableOnKeygen c sim Γ →
  EpochRatioBound c B C →
  ChalBudget adv Qc →
    advWith c changedMessageRule (twoLevelSigner c act (EpochSchedule.capped hB idx T)) adv ≤
      C * Γ * Malleable.advantage c.base (c.simReduction sim adv) +
      Malleable.advantage c.base (c.botReduction adv) +
      saltError Qc ((T + B - 1) / B) (Fintype.card S) + (Qc + 1) * α

/-- **Owner: W2 (`Introspection/Script/TwoLevel/MainCore.lean` + `Main.lean`).**
    **Resource Corollary**: combines Theorem A with `simReduction_within` (`Qh + Qs`) and
    `botReduction_within` (`Qh`) against any base-scheme query bound `baseBound`
    (such as `HashChain.advantage_le_tight`). -/
def UnforgeableTwoLevelResourcesStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) (B : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (baseBound : Nat → ℝ≥0∞) (Qc Qh Qs : Nat)
    (adv : Adversary X V P M (S × L) W G) : Prop :=
  IsMaskAction act →
  (∀ e, sched.size e ≤ B) →
  ForgerBoundOnKeygen c α →
  SimulatableOnKeygen c sim Γ →
  EpochRatioBound c B C →
  (∀ q (B_adv : Malleable.Adversary X V P N S_sig t),
    (∀ p, ∀ b ∈ support (B_adv p), b.Within q) →
    Malleable.advantage c.base B_adv ≤ baseBound q) →
  ChalBudget adv Qc →
  HashBudget adv Qh →
  SimBudget sim Qs →
    advWith c changedMessageRule (twoLevelSigner c act sched) adv ≤
      C * Γ * baseBound (Qh + Qs) + baseBound Qh +
      saltError Qc E (Fintype.card S) + (Qc + 1) * α

/-- **Owner: W2 (`Introspection/Script/TwoLevel/MainCore.lean` + `Main.lean`).**
    **Theorem C (Changed-Label Unforgeability)**: strengthens `changedMessageRule` to
    `changedLabelRule` (`outLabel ≠ releasedLabel`, any valid output on timeout), incurring
    `saltError (Qc + 1) E |S|` and `(Qc + 1) * (α / (1 - pMax))`. -/
def StrongUnforgeableTwoLevelStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) (B : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C pMax : ℝ≥0∞)
    (Qc : Nat) (adv : Adversary X V P M (S × L) W G) : Prop :=
  IsMaskAction act →
  (∀ e, sched.size e ≤ B) →
  ForgerBoundOnKeygen c α →
  SimulatableOnKeygen c sim Γ →
  EpochRatioBound c B C →
  (∀ H k, GeneratedKey c H k → successProb c H k ≤ pMax) →
  pMax < 1 →
  ChalBudget adv Qc →
    advWith c changedLabelRule (twoLevelSigner c act sched) adv ≤
      C * Γ * Malleable.advantage c.base (c.simReduction sim adv) +
      Malleable.advantage c.base (c.botReduction adv) +
      saltError (Qc + 1) E (Fintype.card S) + (Qc + 1) * (α / (1 - pMax))

/-- **Owner: W2 (`Introspection/Script/TwoLevel/MainCore.lean` + `Main.lean`).**
    **Winner-Mask Leakage Unforgeability (Uniform Epoch Width)**: changed-message bound
    when the winning epoch's mask `μ*` is leaked post-release, on `EpochSchedule.uniform idx E`. -/
def UnforgeableTwoLevelMaskLeakStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} [NeZero b] (idx : Fin b ↪ L) (E : Nat)
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (Qc : Nat) (adv : MaskAdversary X V P M S L W G) : Prop :=
  IsMaskAction act →
  ForgerBoundOnKeygen c α →
  SimulatableOnKeygen c sim Γ →
  EpochRatioBound c b C →
  MaskChalBudget adv Qc →
    advLeakWinnerMask c act (EpochSchedule.uniform idx E) adv ≤
      C * Γ * Malleable.advantage c.base (simReductionMask c act idx sim adv) +
      Malleable.advantage c.base (botReductionMask c adv) +
      saltError Qc E (Fintype.card S) + (Qc + 1) * α

/-- **Owner: W2 (`Introspection/Script/TwoLevel/MainCore.lean` + `Main.lean`).**
    **Winner-Mask Leakage Unforgeability (Capped Partial Last Epoch)**: on
    `EpochSchedule.capped hB idx T` (`T > 0`), uses at most two in-range mask reductions
    (one for full epochs of width `B`, one for the final epoch of width `tailWidth B T`). -/
def UnforgeableTwoLevelMaskLeakCapStmt
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {B : Nat} (hB : 0 < B) [NeZero B] (idx : Fin B ↪ L)
    (T : Nat) (_hT : 0 < T) [NeZero (EpochSchedule.tailWidth B T)]
    (sim : Simulator X V P N S_sig t G W) (α Γ C : ℝ≥0∞)
    (Qc : Nat) (adv : MaskAdversary X V P M S L W G) : Prop :=
  IsMaskAction act →
  ForgerBoundOnKeygen c α →
  SimulatableOnKeygen c sim Γ →
  EpochRatioBound c B C →
  MaskChalBudget adv Qc →
    advLeakWinnerMask c act (EpochSchedule.capped hB idx T) adv ≤
      C * Γ * (Malleable.advantage c.base (simReductionMask c act idx sim adv) +
               Malleable.advantage c.base
                 (simReductionMask c act (EpochSchedule.tailIndex hB idx T) sim adv)) +
      Malleable.advantage c.base (botReductionMask c adv) +
      saltError Qc ((T + B - 1) / B) (Fintype.card S) + (Qc + 1) * α

/-- **Owner: W2 (`Introspection/Script/TwoLevel/Toy.lean`).**
    Exact two-cell epoch sanity arithmetic (`p = 1/2`, `B = 2`): epoch success `3/4`,
    explicit timeout atom `1/4`, expected tests `3/2`, and `ratioOK 2 (1/2) (4/3)`. -/
def ToyTwoCellsStmt (toyEpochSuccess toyTimeout toyExpectedTests : ℚ) : Prop :=
  toyEpochSuccess = 3 / 4 ∧
  toyTimeout = 1 / 4 ∧
  toyExpectedTests = 3 / 2 ∧
  ratioOK 2 (1 / 2) (4 / 3)

/-- **Owner: W2 (`Introspection/Script/TwoLevel/Toy.lean`).**
    Numerical non-vacuity requirement for the toy instance: concrete two-message
    construction and release-making adversary `A` whose real advantage and Theorem A upper
    bound satisfy `0 < toyAdv ∧ toyAdv ≤ toyBound ∧ toyBound < 1`. -/
def ToyNonVacuousStmt (toyAdv toyBound : ℝ≥0∞) : Prop :=
  0 < toyAdv ∧ toyAdv ≤ toyBound ∧ toyBound < 1

/-! ### Workstream W3: Mask Law, Honest Signer, Capped Work, Finality, and Layer-2 Bridge -/

/-- **Owner: W3 (`Introspection/Script/TwoLevel/Honest.lean`).**
    **Theorem D (Identity-Free Mask Uniformity)**: for any mask action `act` and partial
    epoch injection `idx : Fin b ↪ L`, the subprobability mass at locktime `lt₀` equals
    `|L|⁻¹` times the identity-free ordered reference mass (valid even at `p = 0`). -/
def LocktimeMassStmt
    [Fintype L] [DecidableEq L] [SampleableType L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {b : Nat} (idx : Fin b ↪ L)
    (H : X → V) (k : K) (lt₀ : L) (P : Fin b × G × W → Prop) : Prop :=
  IsMaskAction act →
    winnerMassAt c act idx H k lt₀ P =
      (Fintype.card L : ℝ≥0∞)⁻¹ * orderedWinnerMass c H k b P

/-- **Owner: W3 (`Introspection/Script/TwoLevel/Honest.lean`).**
    Exact fixed-schedule honest success probability: for any fixed `ss, μs`, success
    equals `1 - (1 - p)^d` where `d = (scheduleLabels act sched ss μs).dedup.length`
    counts all distinct labels in the planned prefix. -/
def HonestSuccessFixedStmt
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (k : K) (m : M) (ss : Fin E → S) (μs : Fin E → L) : Prop :=
  Pr{let chal ← $ᵗ (M × (S × L) → W)}[
    (signTwoLevel c act sched H chal k m ss μs).isSome] =
    1 - (1 - successProb c H k) ^ (scheduleLabels act sched ss μs).dedup.length

/-- **Owner: W3 (`Introspection/Script/TwoLevel/Honest.lean`).**
    **Theorem E (Averaged Honest Success Sandwich)**: two-sided bound over uniform
    salts/masks for any `EpochSchedule L E` (no `E ≤ |S|` assumption required). -/
def HonestSuccessTwoLevelStmt
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (H : X → V) (k : K) (m : M) : Prop :=
  IsMaskAction act →
    let p := successProb c H k
    let T := sched.totalTries
    let P := Pr{let chal ← $ᵗ (M × (S × L) → W)
                let ss ← $ᵗ (Fin E → S)
                let μs ← $ᵗ (Fin E → L)}[
      (signTwoLevel c act sched H chal k m ss μs).isSome]
    (1 - (1 - p) ^ T) - ((E * (E - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card S ≤ P ∧
    P ≤ 1 - (1 - p) ^ T

/-- **Owner: W3 (`Introspection/Script/TwoLevel/Honest.lean`).**
    Exact stopping-index law on a duplicate-free schedule `ls.Nodup`, including the
    explicit timeout atom `Pr[stopIndex = none] = (1 - p)^|ls|`. -/
def StopIndexLawStmt
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (H : X → V) (k : K) (m : M) (ls : List (S × L)) : Prop :=
  ls.Nodup →
    let p := successProb c H k
    (∀ i : Fin ls.length,
      Pr{let chal ← $ᵗ (M × (S × L) → W)}[stopIndex c H chal k m ls = some i] =
        (1 - p) ^ i.val * p) ∧
    Pr{let chal ← $ᵗ (M × (S × L) → W)}[stopIndex c H chal k m ls = none] =
      (1 - p) ^ ls.length

/-- **Owner: W3 (`Introspection/Script/TwoLevel/Honest.lean`).**
    Exact capped expected logical tests on a duplicate-free schedule `ls.Nodup`:
    `∑_{i < T} (1 - p)^i`, satisfying `p * E[N] = 1 - (1 - p)^T` (hence `(1 - (1 - p)^T) / p`
    for `p > 0` and `T` for `p = 0`). -/
def MeanTestsDistinctStmt
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L] [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    (H : X → V) (k : K) (m : M) (ls : List (S × L)) : Prop :=
  ls.Nodup →
    let p := successProb c H k
    expectedTests c H k m ls = ∑ i ∈ Finset.range ls.length, (1 - p) ^ i ∧
    p * expectedTests c H k m ls = 1 - (1 - p) ^ ls.length

/-- **Owner: W3 (`Introspection/Script/TwoLevel/Honest.lean`).**
    Bitcoin Core `IsFinalTx` finality for arbitrary 32-bit locktime when every input has
    `nSequence = 0xffffffff` (isolated from relay policy, fees, and CLTV/CSV). -/
def AllFinalLocktimeStmt (tx : LocktimeTx) : Prop :=
  (∀ i ∈ tx.inputs, i.sequence = sequenceFinal) →
    ∀ (l : UInt32) (height mtp : Int), isFinalTx (withLocktime tx l) height mtp = true

/-- **Owner: W3 (`Introspection/Script/TwoLevel/Layer2.lean`).**
    **Theorem F (Layer-2 Simulation Bridge)**: every Layer-2 public-hash adversary `adv`
    within `budget` (making up to `budget.qSig` individual component `Hsig` calls on a
    fixed-vault `d`-suffix BIP-143 encoding, with raw digests reduced via `red`) simulates
    to a Layer-1 adversary `A₁` over challenge vectors `Fin d → Scalar` with
    `ChalBudget A₁ budget.qSig` and `HashBudget A₁ budget.qH`, up to the independently
    defined bad events `prBadEncoding`, `prBadHashTranscript`, `prSeedHit`, and the
    proved scalar-reduction hybrid bound `(budget.qSig + d * sched.totalTries + d) * red.bias`
    covering adversarial, honest-signer, and final-verifier `Hsig` evaluations. -/
def Layer2SimulationStmt
    {Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest Scalar : Type} {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (rule : WinRule M (S × L) G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (embedIdx : Fin E ↪ KdfIdx)
    (budget : Layer2Budget)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    Prop :=
  Layer2BudgetOK adv budget →
    ∃ A₁ : Adversary X V P M (S × L) (Fin d → Scalar) G,
      ChalBudget A₁ budget.qSig ∧
      HashBudget A₁ budget.qH ∧
      advLayer2 c enc red rule act sched embedIdx adv ≤
        advWith c rule (twoLevelSigner c act sched) A₁ +
        prBadEncoding enc +
        prBadHashTranscript c enc red act sched embedIdx adv +
        prSeedHit c enc red act sched embedIdx adv +
        ((budget.qSig + d * sched.totalTries + d : ℕ) : ℝ≥0∞) * red.bias

/-- **Owner: W3 (`Introspection/Script/TwoLevel/Layer2.lean`).**
    Explicit upper bounds on the independently defined Layer-2 bad events:
    * `prBadEncoding = 0` when `encodeOut : M × S → OutPreimage` and
      `encodeSig : Fin d × HashOut × L → SigPreimage` are injective;
    * `prSeedHit ≤ budget.qKdf / |Seed|`;
    * `prBadHashTranscript ≤ (choose(nOut, 2) + budget.qSig * nOut) / |HashOut|`
      where `nOut = budget.qOut + E + 1` (covering adversary-to-adversary,
      adversary-to-honest, honest-to-honest, final-verifier output collisions, and
      public `Hsig` pre-queries against subsequently sampled `Hout` digests). -/
def Layer2BadBoundsStmt
    {Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest Scalar : Type} {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage]
    [Fintype HashOut] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (embedIdx : Fin E ↪ KdfIdx)
    (budget : Layer2Budget)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    Prop :=
  Function.Injective enc.encodeOut →
  Function.Injective enc.encodeSig →
  Layer2BudgetOK adv budget →
    let nOut := budget.qOut + E + 1
    prBadEncoding enc = 0 ∧
    prSeedHit c enc red act sched embedIdx adv ≤
      (budget.qKdf : ℝ≥0∞) / Fintype.card Seed ∧
    prBadHashTranscript c enc red act sched embedIdx adv ≤
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / Fintype.card HashOut

/-- **Owner: W3 (`Introspection/Script/TwoLevel/Layer2.lean`).**
    Analogous Layer-2 simulation bridge for KDF-derived `fresh` embedded via `ι : S ↪ S × L`
    on the exact same `d`-suffix fixed-vault BIP-143 model and `DigestReduction`
    (with `nOut = budget.qOut + T + 1` output-hash evaluations and
    `nSig = budget.qSig + d * T + d` sighash evaluations). -/
def FreshKdfBridgeStmt
    {Seed KdfIdx OutPreimage HashOut SigPreimage RawDigest Scalar : Type} {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype OutPreimage] [DecidableEq OutPreimage]
    [Fintype HashOut] [SampleableType HashOut]
    [Fintype SigPreimage] [DecidableEq SigPreimage]
    [SampleableType RawDigest] [SampleableType Scalar]
    [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (enc : Layer2Encoding M S L OutPreimage HashOut SigPreimage d)
    (red : DigestReduction RawDigest Scalar)
    (rule : WinRule M (S × L) G)
    (ι : S ↪ S × L) {T : Nat} (embedIdx : Fin T ↪ KdfIdx)
    (budget : Layer2Budget)
    (adv : Layer2Adversary X V P M S L RawDigest G Seed KdfIdx OutPreimage HashOut SigPreimage) :
    Prop :=
  Function.Injective enc.encodeOut →
  Function.Injective enc.encodeSig →
  Layer2BudgetOK adv budget →
    let nOut := budget.qOut + T + 1
    let nSig := budget.qSig + d * T + d
    ∃ A₁ : Adversary X V P M (S × L) (Fin d → Scalar) G,
      ChalBudget A₁ budget.qSig ∧
      HashBudget A₁ budget.qH ∧
      advLayer2Fresh c enc red rule ι embedIdx adv ≤
        advWith c rule (freshSignerVia c ι T) A₁ +
        (budget.qKdf : ℝ≥0∞) / Fintype.card Seed +
        ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / Fintype.card HashOut +
        (nSig : ℝ≥0∞) * red.bias

/-- **Owner: W3 (`Introspection/Script/TwoLevel/Layer2.lean`).**
    Concrete satisfiability of the remodeled `Layer2Encoding` by the literal BIP-143 byte
    layout (`crates/lygos-qsb/src/tx.rs:141`) for any fixed vault context `ctx`: both
    `encodeOut` and `encodeSig` are injective and `prBadEncoding = 0`. -/
def Bip143EncodingSatisfiableStmt {d : Nat} (ctx : Bip143VaultContext d) : Prop :=
  Function.Injective (bip143Encoding ctx).encodeOut ∧
  Function.Injective (bip143Encoding ctx).encodeSig ∧
  prBadEncoding (bip143Encoding ctx) = 0

end FrozenStatements

end Introspection.Script.TwoLevel
