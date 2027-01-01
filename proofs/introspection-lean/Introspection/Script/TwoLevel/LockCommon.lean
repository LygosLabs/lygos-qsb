import Introspection.Script.TwoLevel.Main
import Introspection.Script.TwoLevel.SingleRO
import Introspection.Script.TwoLevel.Ratio
import Introspection.Malleable.HashChainExample
import PQSB.TwoLevelParams
import PQSB.Packing
import PQSB.Counting
import PQSB.PinsAlpha
import PQSB.ECDSA

/-! Shared infrastructure for specializing the generic two-level signing theorem
    (`Introspection.Script.TwoLevel.Main`) to concrete SegWit PQSB locks (`pins-80` and `tags-80`).

    Provides:
    1. `NeZero PQSB.secpQ` and an opaque `SampleableType (ZMod PQSB.secpQ)` instance
       (never unfolding the 256-bit literal in the kernel).
    2. `IsMaskAction BitVec.xor` on `BitVec 32` and the `B = 2^32` / `B = 2^28` epoch index
       embeddings into `BitVec 32`.
    3. Exact rational-to-`ℝ≥0∞` transfer (`ratioOKENN_of_rat_cert`, `epochRatioBound_of_rat_cert`)
       bringing `PQSB.TwoLevelParams` kernel-checked tight `C_K` certificates directly into
       `EpochRatioBound`.
    4. Exact-length distance acceptance sets (`annulus`, `exactAccSet`), their unconditional
       cardinality bound `≤ 4 * (L - L')` (no key-separation assumption needed), and their
       secret-independent bijection `Bool × annulus ≃ exactAccSet` for separated scalars.
    5. Bucketed key generation (`bucketWidth`, `bucketSpan`, `bucketScalar`, `IsSeparated`),
       matching Section 5.2.1 of the paper, and its `Malleable.HashChain` base-scheme bound
       via `HashChain.advantage_uniform_le_of_disjoint`.
    6. Multi-component `SimTree` requester (`requestAll`, `SimBudget = 0`).
    7. Explicit inverse `diffsInv` of `PQSB.diffs`, ECDSA key non-degeneracy (`keysNonDegen`,
       modeling `A_i ≠ 0 ∧ B_i ≠ 0` key retries), the `≤ 2h` bad-`z₀` bound, and generic
       `successProb` upper-bound and `SimulatableOnKeygen` (`Γ = secpQ / (secpQ - 2h)`) engines.
    8. Generic `HashChain` malleability extraction (`mall_extract_gate`, `mall_extract_tag`)
       binding every variant opening under injective commitments to the disclosed sets `(G₀, Tg₀)`.
    9. Single-RO BIP-143 / `secp256k1` reduction helpers (`secp256k1ZModReduction`,
       `bip143NonAllZModDigest`, `kdfIdxUInt64`, `freshLabelAt`) and the narrow
       `BitcoinRefinementAssumptions` record naming only the remaining external refinement
       boundary (Bitcoin Core P2WSH consensus refinement and Rust signer/keygen implementation
       equivalence; the SHA-256d / KDF random oracle, cross-role separation, BIP-143 encoding,
       and mod-`secpQ` reduction bias are proved inside the Lean kernel via `SingleRO.lean`).

    **Hidden-input term (`ε_hid = 0`):** In both `pins-80` and `tags-80`, the BIP143 challenge
    digests `z₀, …, z_h` are hashes of the transaction template, salt, locktime, and the *public*
    witnessScript (containing only the public commitments `C₁, …, C_N` and ordinary pubkey `pub`).
    No challenge-oracle input ever depends on an unopened secret scalar or tag, so Construction 2's
    zero-hidden-input model (`ε_hid = 0`) applies directly. -/

namespace Introspection.Script.TwoLevel.Locks
open OracleComp OracleSpec Malleable Introspection.Script Introspection.Script.TwoLevel
open Finset
open scoped ENNReal

set_option linter.concreteInstances false

/-! ## 1. `ZMod secpQ` Sampling and `BitVec` Locktime Action -/

instance instNeZeroSecpQ : NeZero PQSB.secpQ := ⟨PQSB.secpQ_pos.ne'⟩

/-- Equivalence between `Fin PQSB.secpQ` and `ZMod PQSB.secpQ` without unfolding `secpQ`. -/
def finEquivZModSecpQ : Fin PQSB.secpQ ≃ ZMod PQSB.secpQ where
  toFun i := (i.val : ZMod PQSB.secpQ)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_cast_of_lt i.isLt)
  right_inv z := ZMod.natCast_zmod_val z

/-- Canonical uniform sampler on `ZMod PQSB.secpQ` transported along `finEquivZModSecpQ`. -/
instance instSampleableTypeZModSecpQ : SampleableType (ZMod PQSB.secpQ) :=
  SampleableType.ofEquiv finEquivZModSecpQ

/-- `BitVec.xor` on 32-bit locktimes is a bijective mask action. -/
theorem bitVecXor_isMaskAction : IsMaskAction (BitVec.xor : BitVec 32 → BitVec 32 → BitVec 32) := by
  have hL : ∀ l y : BitVec 32, BitVec.xor l (BitVec.xor l y) = y := fun l y => by
    change l ^^^ (l ^^^ y) = y
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  have hR : ∀ μ y : BitVec 32, BitVec.xor (BitVec.xor y μ) μ = y := fun μ y => by
    change (y ^^^ μ) ^^^ μ = y
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  constructor
  · intro l
    refine ⟨fun a b h => ?_, fun y => ⟨BitVec.xor l y, hL l y⟩⟩
    have h' := congrArg (BitVec.xor l) h
    rwa [hL l a, hL l b] at h'
  · intro μ
    refine ⟨fun a b h => ?_, fun y => ⟨BitVec.xor y μ, hR μ y⟩⟩
    have h' := congrArg (fun x => BitVec.xor x μ) h
    rwa [hR μ a, hR μ b] at h'

/-- Full 32-bit locktime index embedding `Fin (2^32) ↪ BitVec 32` (`j ↦ BitVec.ofNat 32 j`). -/
def locktimeIdx32 : Fin (2 ^ 32) ↪ BitVec 32 where
  toFun j := BitVec.ofNat 32 j.val
  inj' i j h := by
    have hv := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hv
    exact Fin.ext hv

/-- Reduced 28-bit locktime index embedding `Fin (2^28) ↪ BitVec 32` (`j ↦ BitVec.ofNat 32 j`). -/
def locktimeIdx28 : Fin (2 ^ 28) ↪ BitVec 32 where
  toFun j := BitVec.ofNat 32 j.val
  inj' i j h := by
    have hv := congrArg BitVec.toNat h
    have hi : i.val < 2 ^ 32 := lt_trans i.isLt (by norm_num)
    have hj : j.val < 2 ^ 32 := lt_trans j.isLt (by norm_num)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
    exact Fin.ext hv

/-- `card (BitVec 256) = 2^256`. -/
theorem card_bitVec256 : Fintype.card (BitVec 256) = 2 ^ 256 := by
  simp

/-- `card (BitVec 160) = 2^160`. -/
theorem card_bitVec160 : Fintype.card (BitVec 160) = 2 ^ 160 := by
  simp

/-! ## 2. Transporting Tight Rational `C_K` Certificates into `EpochRatioBound` -/

/-- Convert a nonnegative rational `a / b` cast via `ENNReal.ofReal` to `a / b` in `ℝ≥0∞`. -/
theorem ofReal_rat_div (a b : ℕ) (hb : 0 < b) :
    ENNReal.ofReal (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) = (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
  push_cast
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hb), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

/-- Transport any rational division-free epoch-ratio certificate
    `B * pMax ≤ (cNum / cDen) * (1 - (1 - pMax)^B)` directly into `ratioOKENN` in `ℝ≥0∞`. -/
theorem ratioOKENN_of_rat_cert {B cNum cDen : ℕ} (hcDen : 0 < cDen)
    {pMax : ℚ} (hp0 : 0 ≤ pMax) (hp1 : pMax ≤ 1)
    (hrat : (B : ℚ) * pMax ≤ ((cNum : ℚ) / (cDen : ℚ)) * (1 - (1 - pMax) ^ B)) :
    ratioOKENN B (ENNReal.ofReal (pMax : ℝ)) ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) := by
  unfold ratioOKENN
  have hpR0 : (0 : ℝ) ≤ (pMax : ℝ) := by exact_mod_cast hp0
  have hpR1 : (pMax : ℝ) ≤ 1 := by exact_mod_cast hp1
  have hpE1 : ENNReal.ofReal (pMax : ℝ) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hpR1
  have hreal : (B : ℝ) * (pMax : ℝ) ≤
      ((cNum : ℝ) / (cDen : ℝ)) * (1 - (1 - (pMax : ℝ)) ^ B) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hrat
    push_cast at h
    exact h
  have hL : (B : ℝ≥0∞) * ENNReal.ofReal (pMax : ℝ) =
      ENNReal.ofReal ((B : ℝ) * (pMax : ℝ)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg B), ENNReal.ofReal_natCast]
  have hC : (cNum : ℝ≥0∞) / (cDen : ℝ≥0∞) = ENNReal.ofReal ((cNum : ℝ) / (cDen : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hcDen), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  have hR : ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) * (1 - (1 - ENNReal.ofReal (pMax : ℝ)) ^ B) =
      ENNReal.ofReal (((cNum : ℝ) / (cDen : ℝ)) * (1 - (1 - (pMax : ℝ)) ^ B)) := by
    have hden0 : 0 ≤ 1 - (1 - (pMax : ℝ)) ^ B :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hpR1) (by linarith))
    rw [ennreal_one_sub_one_sub_pow_eq B hpE1, ENNReal.toReal_ofReal hpR0, hC,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hL, hR]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Transport a rational certificate at `pMax` plus a per-key `successProb ≤ pMax` bound
    into `EpochRatioBound c B (cNum / cDen)`. -/
theorem epochRatioBound_of_rat_cert
    {X V K P N S_sig W G : Type} {t : Nat} [SampleableType W]
    (c : Construction X V K P N S_sig t W G)
    {B cNum cDen : ℕ} (hcDen : 0 < cDen)
    {pMax : ℚ} (hp0 : 0 ≤ pMax) (hp1 : pMax ≤ 1)
    (hrat : (B : ℚ) * pMax ≤ ((cNum : ℚ) / (cDen : ℚ)) * (1 - (1 - pMax) ^ B))
    (hprob : ∀ H k, GeneratedKey c H k → successProb c H k ≤ ENNReal.ofReal (pMax : ℝ)) :
    EpochRatioBound c B ((cNum : ℝ≥0∞) / (cDen : ℝ≥0∞)) := by
  intro H k hk
  have hpE1 : ENNReal.ofReal (pMax : ℝ) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hp1)
  exact ratioOKENN_mono_p (hprob H k hk) hpE1
    (ratioOKENN_of_rat_cert hcDen hp0 hp1 hrat)

/-! ## 3. Exact-Length Distance Acceptance Sets (Unconditional Upper Bound & Bijection) -/

/-- The exact-length difference annulus `W_L \ W_{L'}` inside `ZMod q` (secret-independent). -/
def annulus (q L' L : ℕ) : Finset (ZMod q) :=
  PQSB.window q L \ PQSB.window q L'

/-- Exact cardinality of `annulus q L' L`: `2 * (L - L')` whenever `L' ≤ L` and `2 * L < q`. -/
theorem card_annulus {q L' L : ℕ} [NeZero q] (hL : 2 * L < q) (hle : L' ≤ L) :
    (annulus q L' L).card = 2 * (L - L') := by
  unfold annulus
  rw [card_sdiff_of_subset (PQSB.window_subset hle), PQSB.card_window hL,
    PQSB.card_window (by omega)]
  omega

/-- The set of differences `d : ZMod q` accepted by `PQSB.DistPredExact L' L d s`. -/
def exactAccSet (q L' L : ℕ) (s : ZMod q) : Finset (ZMod q) :=
  (annulus q L' L).image (fun w => w + s) ∪ (annulus q L' L).image (fun w => w - s)

/-- Unconditional equivalence between `PQSB.DistPredExact L' L d s` and `d ∈ exactAccSet q L' L s`,
    requiring NO self-disjointness assumption on `s`. -/
theorem distPredExact_iff_mem_exactAccSet {q L' L : ℕ} [NeZero q] (hL : 2 * L < q) (hle : L' ≤ L)
    (d s : ZMod q) :
    PQSB.DistPredExact L' L d s ↔ d ∈ exactAccSet q L' L s := by
  unfold PQSB.DistPredExact exactAccSet annulus
  rw [PQSB.distq_exact_iff hL hle, PQSB.distq_exact_iff hL hle, sub_neg_eq_add, add_comm s d]
  have hsym : ∀ M : ℕ, s - d ∈ PQSB.window q M ↔ d - s ∈ PQSB.window q M := by
    intro M
    constructor <;> intro hm <;> have := PQSB.neg_mem_window hm <;> rwa [neg_sub] at this
  rw [hsym L, hsym L']
  simp only [mem_union, mem_image, mem_sdiff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨d - s, ⟨h1, h2⟩, sub_add_cancel d s⟩
    · exact Or.inr ⟨d + s, ⟨h1, h2⟩, add_sub_cancel_right d s⟩
  · rintro (⟨w, ⟨h1, h2⟩, rfl⟩ | ⟨w, ⟨h1, h2⟩, rfl⟩)
    · left; simpa [add_sub_cancel_right] using And.intro h1 h2
    · right; simpa [sub_add_cancel] using And.intro h1 h2

/-- Unconditional upper bound `|(exactAccSet q L' L s)| ≤ 4 * (L - L')`, valid for **every**
    scalar `s : ZMod q` with no separation assumption. -/
theorem card_exactAccSet_le {q L' L : ℕ} [NeZero q] (hL : 2 * L < q) (hle : L' ≤ L) (s : ZMod q) :
    (exactAccSet q L' L s).card ≤ 4 * (L - L') := by
  unfold exactAccSet
  calc ((annulus q L' L).image (fun w => w + s) ∪ (annulus q L' L).image (fun w => w - s)).card
      ≤ ((annulus q L' L).image (fun w => w + s)).card +
        ((annulus q L' L).image (fun w => w - s)).card := card_union_le _ _
    _ ≤ (annulus q L' L).card + (annulus q L' L).card :=
        Nat.add_le_add card_image_le card_image_le
    _ = 4 * (L - L') := by rw [card_annulus hL hle]; omega

/-- Under self-disjointness of `(W_L - s)` and `(W_L + s)`, `exactAccSet` agrees with
    `accSet q L s \ accSet q L' s`. -/
theorem exactAccSet_eq_sdiff {q L' L : ℕ} [NeZero q] (hL : 2 * L < q) (hle : L' ≤ L) (s : ZMod q)
    (hdisj : Disjoint ((PQSB.window q L).image (fun w => w - s))
                      ((PQSB.window q L).image (fun w => w + s))) :
    exactAccSet q L' L s = PQSB.accSet q L s \ PQSB.accSet q L' s := by
  ext d
  rw [← distPredExact_iff_mem_exactAccSet hL hle, PQSB.distPredExact_iff hL hle d s hdisj]

/-- Every element of `exactAccSet q L' L s` lies in `accSet q L s`. -/
theorem exactAccSet_subset_accSet {q L' L : ℕ} (s : ZMod q) :
    exactAccSet q L' L s ⊆ PQSB.accSet q L s := by
  intro d hd
  unfold exactAccSet annulus at hd
  unfold PQSB.accSet
  rcases mem_union.mp hd with h1 | h2
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp h1
    exact mem_union_right _ (mem_image.mpr ⟨w, (mem_sdiff.mp hw).1, rfl⟩)
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp h2
    exact mem_union_left _ (mem_image.mpr ⟨w, (mem_sdiff.mp hw).1, rfl⟩)

/-- Secret-independent parameterization of `exactAccSet q L' L s`:
    `(sgn, w) ↦ if sgn then w + s else w - s`. -/
def exactAccParam {q L' L : ℕ} (s : ZMod q) (p : Bool × {w : ZMod q // w ∈ annulus q L' L}) :
    ZMod q :=
  if p.1 then p.2.1 + s else p.2.1 - s

theorem exactAccParam_mem {q L' L : ℕ} (s : ZMod q)
    (p : Bool × {w : ZMod q // w ∈ annulus q L' L}) :
    exactAccParam s p ∈ exactAccSet q L' L s := by
  unfold exactAccParam exactAccSet
  cases p.1
  · exact mem_union_right _ (mem_image.mpr ⟨p.2.1, p.2.2, rfl⟩)
  · exact mem_union_left _ (mem_image.mpr ⟨p.2.1, p.2.2, rfl⟩)

/-- Under self-disjointness of `(W_L - s)` and `(W_L + s)`, `exactAccParam s` is a bijection from
    `Bool × annulus q L' L` onto `exactAccSet q L' L s`. -/
theorem exactAccParam_bijOn {q L' L : ℕ} (s : ZMod q)
    (hdisj : Disjoint ((PQSB.window q L).image (fun w => w - s))
                      ((PQSB.window q L).image (fun w => w + s))) :
    Set.BijOn (exactAccParam (L' := L') (L := L) s) Set.univ
      (exactAccSet q L' L s : Set (ZMod q)) := by
  refine ⟨fun p _ => exactAccParam_mem s p, ?_, ?_⟩
  · intro ⟨b₁, ⟨w₁, hw₁⟩⟩ _ ⟨b₂, ⟨w₂, hw₂⟩⟩ _ heq
    unfold exactAccParam at heq
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      have : w₁ = w₂ := sub_left_injective heq
      subst this; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      have h1 : w₁ - s ∈ (PQSB.window q L).image (fun w => w - s) :=
        mem_image.mpr ⟨w₁, (mem_sdiff.mp hw₁).1, rfl⟩
      have h2 : w₁ - s ∈ (PQSB.window q L).image (fun w => w + s) :=
        mem_image.mpr ⟨w₂, (mem_sdiff.mp hw₂).1, heq.symm⟩
      exact (disjoint_left.mp hdisj h1 h2).elim
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      have h1 : w₂ - s ∈ (PQSB.window q L).image (fun w => w - s) :=
        mem_image.mpr ⟨w₂, (mem_sdiff.mp hw₂).1, rfl⟩
      have h2 : w₂ - s ∈ (PQSB.window q L).image (fun w => w + s) :=
        mem_image.mpr ⟨w₁, (mem_sdiff.mp hw₁).1, heq⟩
      exact (disjoint_left.mp hdisj h1 h2).elim
    · simp only [↓reduceIte] at heq
      have : w₁ = w₂ := add_left_injective s heq
      subst this; rfl
  · intro d hd
    rw [mem_coe] at hd
    unfold exactAccSet at hd
    rcases mem_union.mp hd with h1 | h2
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h1
      exact ⟨(true, ⟨w, hw⟩), Set.mem_univ _, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h2
      exact ⟨(false, ⟨w, hw⟩), Set.mem_univ _, rfl⟩

/-! ## 4. Bucketed Key Generation and `HashChain` Base Bound (Section 5.2.1) -/

/-- Maximum window half-width for SegWit 80-bit locks (`D ≤ 59`, so `b = 59 - 28 = 31`). -/
def segwitLMax : ℕ := PQSB.Lmax 31

theorem segwitLMax_pos : 0 < segwitLMax := by decide +kernel

/-- Separation invariant for a pool of `N` scalars at `L = Lmax 31`:
    every scalar is nonzero, `(W_L - s_j)` is disjoint from `(W_L + s_j)`, and the `N`
    acceptance sets `accSet secpQ L (s_j)` are pairwise disjoint. -/
def IsSeparated (N : ℕ) (s : Fin N → ZMod PQSB.secpQ) : Prop :=
  (∀ j, s j ≠ 0) ∧
  (∀ j, Disjoint ((PQSB.window PQSB.secpQ segwitLMax).image (fun w => w - s j))
                 ((PQSB.window PQSB.secpQ segwitLMax).image (fun w => w + s j))) ∧
  (∀ i j, i ≠ j → Disjoint (PQSB.accSet PQSB.secpQ segwitLMax (s i))
                           (PQSB.accSet PQSB.secpQ segwitLMax (s j)))

theorem IsSeparated.selfDisj_of_le {N : ℕ} {s : Fin N → ZMod PQSB.secpQ}
    (hsep : IsSeparated N s) {L : ℕ} (hL : L ≤ segwitLMax) (j : Fin N) :
    Disjoint ((PQSB.window PQSB.secpQ L).image (fun w => w - s j))
             ((PQSB.window PQSB.secpQ L).image (fun w => w + s j)) :=
  (hsep.2.1 j).mono (image_subset_image (PQSB.window_subset hL))
    (image_subset_image (PQSB.window_subset hL))

theorem IsSeparated.pairDisj_of_le {N : ℕ} {s : Fin N → ZMod PQSB.secpQ}
    (hsep : IsSeparated N s) {L : ℕ} (hL : L ≤ segwitLMax) {i j : Fin N} (hij : i ≠ j) :
    Disjoint (PQSB.accSet PQSB.secpQ L (s i)) (PQSB.accSet PQSB.secpQ L (s j)) :=
  (hsep.2.2 i j hij).mono (PQSB.accSet_subset hL (s i)) (PQSB.accSet_subset hL (s j))

theorem IsSeparated.exactPairDisj {N : ℕ} {s : Fin N → ZMod PQSB.secpQ}
    (hsep : IsSeparated N s) {L' L : ℕ} (hL : L ≤ segwitLMax) {i j : Fin N} (hij : i ≠ j) :
    Disjoint (exactAccSet PQSB.secpQ L' L (s i)) (exactAccSet PQSB.secpQ L' L (s j)) :=
  (hsep.pairDisj_of_le hL hij).mono (exactAccSet_subset_accSet (s i))
    (exactAccSet_subset_accSet (s j))

/-- Bucket width `w_b = ⌊((q - 1)/2 - 2L) / N⌋` of Section 5.2.1. -/
def bucketWidth (N : ℕ) : ℕ :=
  ((PQSB.secpQ - 1) / 2 - 2 * segwitLMax) / N

/-- Independent uniform sampling span inside each bucket: `w_b - 2L - 1`. -/
def bucketSpan (N : ℕ) : ℕ :=
  bucketWidth N - 2 * segwitLMax - 1

/-- The scalar at bucket `j : Fin N` and offset `a : Fin (bucketSpan N)`. -/
def bucketScalar (N : ℕ) (j : Fin N) (a : Fin (bucketSpan N)) : ZMod PQSB.secpQ :=
  (((segwitLMax + 1) + j.val * bucketWidth N + a.val : ℕ) : ZMod PQSB.secpQ)

theorem secpQ_odd : PQSB.secpQ % 2 = 1 := by decide +kernel

private theorem bucket_val_bounds {N : ℕ} (hspan : 0 < bucketSpan N) (j : Fin N)
    (a : Fin (bucketSpan N)) :
    let u := (segwitLMax + 1) + j.val * bucketWidth N + a.val
    segwitLMax + 1 ≤ u ∧
    u + segwitLMax ≤ (PQSB.secpQ - 1) / 2 ∧
    u + segwitLMax < (j.val + 1) * bucketWidth N := by
  have hNw : N * bucketWidth N ≤ (PQSB.secpQ - 1) / 2 - 2 * segwitLMax :=
    Nat.mul_div_le _ N
  have hj1 : j.val + 1 ≤ N := j.isLt
  have hjw : (j.val + 1) * bucketWidth N ≤ N * bucketWidth N := Nat.mul_le_mul_right _ hj1
  have ha : a.val < bucketWidth N - 2 * segwitLMax - 1 := a.isLt
  have hwb : 2 * segwitLMax + 1 < bucketWidth N := by unfold bucketSpan at hspan; omega
  have hexp : (j.val + 1) * bucketWidth N = j.val * bucketWidth N + bucketWidth N := by ring
  dsimp only
  omega

private theorem bucket_plus_range {N : ℕ} (hspan : 0 < bucketSpan N)
    (j : Fin N) (a : Fin (bucketSpan N)) {x : ZMod PQSB.secpQ}
    (hx : x ∈ (PQSB.window PQSB.secpQ segwitLMax).image (fun w => w + bucketScalar N j a)) :
    j.val * bucketWidth N < x.val ∧
    x.val < (j.val + 1) * bucketWidth N ∧
    0 < x.val ∧ x.val ≤ (PQSB.secpQ - 1) / 2 := by
  obtain ⟨hlo, hhi, hblk⟩ := bucket_val_bounds hspan j a
  have hqhalf : (PQSB.secpQ - 1) / 2 < PQSB.secpQ := by
    have := PQSB.secpQ_pos; omega
  rw [mem_image] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  rw [PQSB.mem_window] at hw
  obtain ⟨i, hi1, hiL, rfl | rfl⟩ := hw
  · have e : ((i : ℕ) : ZMod PQSB.secpQ) + bucketScalar N j a =
        ((i + ((segwitLMax + 1) + j.val * bucketWidth N + a.val) : ℕ) : ZMod PQSB.secpQ) := by
      unfold bucketScalar; push_cast; ring
    rw [e, ZMod.val_cast_of_lt (by omega)]
    omega
  · have e : -((i : ℕ) : ZMod PQSB.secpQ) + bucketScalar N j a =
        ((((segwitLMax + 1) + j.val * bucketWidth N + a.val) - i : ℕ) : ZMod PQSB.secpQ) := by
      unfold bucketScalar
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, ZMod.val_cast_of_lt (by omega)]
    omega

theorem bucketScalar_injective {N : ℕ} (hspan : 0 < bucketSpan N) (j : Fin N) :
    Function.Injective (bucketScalar N j) := by
  intro a b h
  have ha := bucket_val_bounds hspan j a
  have hb := bucket_val_bounds hspan j b
  have hq : (PQSB.secpQ - 1) / 2 < PQSB.secpQ := by have := PQSB.secpQ_pos; omega
  have hv := congrArg ZMod.val h
  unfold bucketScalar at hv
  rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at hv
  exact Fin.ext (by omega)

theorem bucketScalar_disjoint {N : ℕ} (hspan : 0 < bucketSpan N)
    (i j : Fin N) (a b : Fin (bucketSpan N)) (hij : i ≠ j) :
    bucketScalar N i a ≠ bucketScalar N j b := by
  intro h
  have hi := bucket_val_bounds hspan i a
  have hj := bucket_val_bounds hspan j b
  have hq : (PQSB.secpQ - 1) / 2 < PQSB.secpQ := by have := PQSB.secpQ_pos; omega
  have hv := congrArg ZMod.val h
  unfold bucketScalar at hv
  rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at hv
  have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hmul : (i.val + 1) * bucketWidth N ≤ j.val * bucketWidth N :=
      Nat.mul_le_mul_right _ hlt
    omega
  · have hmul : (j.val + 1) * bucketWidth N ≤ i.val * bucketWidth N :=
      Nat.mul_le_mul_right _ hlt
    omega

theorem bucketScalar_isSeparated {N : ℕ} (hspan : 0 < bucketSpan N)
    (a : Fin N → Fin (bucketSpan N)) :
    IsSeparated N (fun j => bucketScalar N j (a j)) := by
  have hodd := secpQ_odd
  have hq : (PQSB.secpQ - 1) / 2 < PQSB.secpQ := by have := PQSB.secpQ_pos; omega
  have hmp : ∀ (i j : Fin N),
      Disjoint ((PQSB.window PQSB.secpQ segwitLMax).image (fun w => w - bucketScalar N i (a i)))
               ((PQSB.window PQSB.secpQ segwitLMax).image (fun w => w + bucketScalar N j (a j))) := by
    intro i j
    rw [disjoint_left]
    intro x hxi hxj
    have h1 := bucket_plus_range hspan i (a i) (PQSB.neg_mem_plus hxi)
    have h2 := bucket_plus_range hspan j (a j) hxj
    have hx0 : x ≠ 0 := by intro h0; rw [h0, ZMod.val_zero] at h2; omega
    have hneg : (-x).val = PQSB.secpQ - x.val := by rw [ZMod.neg_val, ite_eq_right hx0]
    omega
  have hpp : ∀ (i j : Fin N), i ≠ j →
      Disjoint ((PQSB.window PQSB.secpQ segwitLMax).image (fun w => w + bucketScalar N i (a i)))
               ((PQSB.window PQSB.secpQ segwitLMax).image (fun w => w + bucketScalar N j (a j))) := by
    intro i j hij
    rw [disjoint_left]
    intro x hxi hxj
    have h1 := bucket_plus_range hspan i (a i) hxi
    have h2 := bucket_plus_range hspan j (a j) hxj
    have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hmul : (i.val + 1) * bucketWidth N ≤ j.val * bucketWidth N :=
        Nat.mul_le_mul_right _ hlt
      omega
    · have hmul : (j.val + 1) * bucketWidth N ≤ i.val * bucketWidth N :=
        Nat.mul_le_mul_right _ hlt
      omega
  refine ⟨?_, fun j => hmp j j, fun i j hij => ?_⟩
  · intro j h0
    have hb := bucket_val_bounds hspan j (a j)
    have hv := congrArg ZMod.val h0
    unfold bucketScalar at hv
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  · unfold PQSB.accSet
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨?_, hmp i j⟩, ⟨(hmp j i).symm, hpp i j hij⟩⟩
    rw [disjoint_left]
    intro x hxi hxj
    exact disjoint_left.mp (hpp i j hij) (PQSB.neg_mem_plus hxi) (PQSB.neg_mem_plus hxj)

/-- Independent bucketed key generation `ProbComp (Fin N → ZMod secpQ)` (Section 5.2.1). -/
noncomputable def bucketedSecrets (N : ℕ) [NeZero (bucketSpan N)] :
    ProbComp (Fin N → ZMod PQSB.secpQ) :=
  CommitReveal.uniformSecrets (bucketScalar N)

theorem mem_support_bucketedSecrets_isSeparated {N : ℕ} (hspan : 0 < bucketSpan N)
    [NeZero (bucketSpan N)] {s : Fin N → ZMod PQSB.secpQ}
    (hs : s ∈ support (bucketedSecrets N)) :
    IsSeparated N s := by
  unfold bucketedSecrets CommitReveal.uniformSecrets at hs
  simp only [support_map, Set.mem_image] at hs
  obtain ⟨a, -, rfl⟩ := hs
  exact bucketScalar_isSeparated hspan a

/-- Closed-form Proposition 1 base-scheme advantage bound for a two-link (`d = 1`, `HASH160`)
    commit-and-reveal pool of `N` entries (`E = 2N` links, `|V| = 2^160`, bucket span `|A|`):
    `((q + 1) * 2N) * (2 / 2^160 + 1 / bucketSpan N) + choose(2N, 2) / 2^160`. -/
noncomputable def hashChainBaseBound (N q : ℕ) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) + 1) * ((N * 2 : ℕ) : ℝ≥0∞) *
      (2 * ((2 ^ 160 : ℕ) : ℝ≥0∞)⁻¹ + (bucketSpan N : ℝ≥0∞)⁻¹) +
    (((N * 2).choose 2 : ℕ) : ℝ≥0∞) * ((2 ^ 160 : ℕ) : ℝ≥0∞)⁻¹

theorem hashChain_baseBound_le {N t : ℕ} (hspan : 0 < bucketSpan N) [NeZero (bucketSpan N)]
    (allowed : (Fin t → Option (HashChain.Sel N 1)) → Fin t → HashChain.Sel N 1 → Bool)
    (adm : (Fin t → HashChain.Sel N 1) → Bool) (ht : 0 < t)
    (q : ℕ)
    (B_adv : Malleable.Adversary (HashChain.In (ZMod PQSB.secpQ) (BitVec 160) 1) (BitVec 160)
      (Fin N → BitVec 160) (HashChain.Sel N 1) (HashChain.Val (ZMod PQSB.secpQ) (BitVec 160)) t)
    (hQ : ∀ p, ∀ b ∈ support (B_adv p), b.Within q) :
    Malleable.advantage
        (HashChain.scheme (V := BitVec 160) (d := 1) (bucketedSecrets N) allowed adm ht) B_adv ≤
      hashChainBaseBound N q := by
  have h := HashChain.advantage_uniform_le_of_disjoint (V := BitVec 160) (d := 1)
    (bucketScalar N) (bucketScalar_injective hspan) (bucketScalar_disjoint hspan)
    allowed adm ht B_adv q hQ
  simpa only [bucketedSecrets, hashChainBaseBound, Fintype.card_fin, card_bitVec160] using h

/-! ## 5. Multi-Component `SimTree` Requester (`SimBudget = 0`) -/

section RequestAll

variable {X V K P N S_sig α : Type} {t : ℕ}

/-- Structural recursion requesting components `t - r, …, t - 1` sequentially with zero hash queries. -/
def requestAllAux (sel : Fin t → N) (cont : (Fin t → S_sig) → α) :
    (r : ℕ) → (hr : r ≤ t) → (Fin (t - r) → S_sig) → SimTree X V N S_sig t α
  | 0, _, acc => .done (cont fun i => acc ⟨i.val, by omega⟩)
  | r + 1, hr, acc =>
    let idx : Fin t := ⟨t - (r + 1), by omega⟩
    .request idx (sel idx) fun s =>
      requestAllAux sel cont r (by omega) (fun i =>
        if hi : i.val < t - (r + 1) then acc ⟨i.val, hi⟩ else s)

/-- Request all `t` components of `sel` in order `0, …, t - 1` and apply `cont` to the replies. -/
def requestAll (sel : Fin t → N) (cont : (Fin t → S_sig) → α) : SimTree X V N S_sig t α :=
  requestAllAux sel cont t le_rfl (fun i => Fin.elim0 ⟨i.val, by omega⟩)

theorem requestAllAux_within (sel : Fin t → N) (cont : (Fin t → S_sig) → α) :
    ∀ (r : ℕ) (hr : r ≤ t) (acc : Fin (t - r) → S_sig),
      (requestAllAux (X := X) (V := V) sel cont r hr acc).Within 0
  | 0, _, _ => .done _ 0
  | r + 1, hr, acc => .request _ _ _ 0 fun s => requestAllAux_within sel cont r (by omega) _

theorem requestAll_within (sel : Fin t → N) (cont : (Fin t → S_sig) → α) :
    (requestAll (X := X) (V := V) sel cont).Within 0 :=
  requestAllAux_within sel cont t le_rfl _

private theorem requestAllAux_run
    (sch : Malleable.Scheme X V K P N S_sig t) (hallow : ∀ τ i n, sch.allowed τ i n = true)
    (H : X → V) (k : K) (sel : Fin t → N) (cont : (Fin t → S_sig) → α) :
    ∀ (r : ℕ) (hr : r ≤ t) (acc : Fin (t - r) → S_sig) (τ : Requests N S_sig t),
      (∀ i : Fin (t - r), acc i = sch.sign H k ⟨i.val, by omega⟩ (sel ⟨i.val, by omega⟩)) →
      (∀ i : Fin t, τ i = if i.val < t - r
        then some (sel i, sch.sign H k i (sel i)) else none) →
      (requestAllAux sel cont r hr acc).run sch H k τ =
        some (cont (fun i => sch.sign H k i (sel i)),
              fun i => some (sel i, sch.sign H k i (sel i)))
  | 0, hr, acc, τ, hacc, hτ => by
    simp only [requestAllAux, SimTree.run, Option.some.injEq, Prod.mk.injEq]
    refine ⟨congrArg cont (funext fun i => hacc ⟨i.val, by omega⟩), funext fun i => ?_⟩
    rw [hτ i, ite_eq_left (by omega)]
  | r + 1, hr, acc, τ, hacc, hτ => by
    let idx : Fin t := ⟨t - (r + 1), by omega⟩
    have hnone : (τ idx).isNone = true := by
      rw [hτ idx, ite_eq_right (by simp [idx])]
      rfl
    change (if ((τ idx).isNone && sch.allowed τ.asked idx (sel idx)) = true then
      (requestAllAux sel cont r (by omega) (fun i =>
        if hi : i.val < t - (r + 1) then acc ⟨i.val, hi⟩ else sch.sign H k idx (sel idx))).run
        sch H k (Function.update τ idx (some (sel idx, sch.sign H k idx (sel idx))))
      else none) = _
    rw [hnone, hallow, Bool.and_self, ite_eq_left rfl]
    refine requestAllAux_run sch hallow H k sel cont r (by omega) _ _ ?_ ?_
    · intro i
      split_ifs with hi
      · exact hacc ⟨i.val, hi⟩
      · have heq : (⟨i.val, by omega⟩ : Fin t) = idx := Fin.ext (by simp [idx]; omega)
        rw [heq]
    · intro i
      by_cases hi : i = idx
      · subst hi
        simp only [Function.update_self, idx]
        rw [ite_eq_left (by omega)]
      · rw [Function.update_of_ne hi, hτ i]
        have hne : i.val ≠ t - (r + 1) := fun h => hi (Fin.ext h)
        by_cases hlt : i.val < t - (r + 1)
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]

/-- Running `requestAll sel cont` against a permissive base scheme returns the honest replies
    and records the exact complete request table `fun i => some (sel i, sch.sign H k i (sel i))`. -/
theorem requestAll_run
    (sch : Malleable.Scheme X V K P N S_sig t) (hallow : ∀ τ i n, sch.allowed τ i n = true)
    (H : X → V) (k : K) (sel : Fin t → N) (cont : (Fin t → S_sig) → α) :
    (requestAll sel cont).run sch H k Requests.empty =
      some (cont (fun i => sch.sign H k i (sel i)),
            fun i => some (sel i, sch.sign H k i (sel i))) :=
  requestAllAux_run sch hallow H k sel cont t le_rfl _ Requests.empty
    (fun i => Fin.elim0 ⟨i.val, by omega⟩)
    (fun i => by simp [Requests.empty])

end RequestAll

/-! ## 6. Explicit Inverse of `PQSB.diffs` and ECDSA Key-Retry Non-Degeneracy -/

section DiffsAndKeyRetries

variable [Fact PQSB.secpQ.Prime]

/-- Cumulative difference offset `2⁻¹ * ∑_{j < k} d_j` for reconstructing `z_k = z_0 + offset`. -/
def diffOffset {h : ℕ} (d : Fin h → ZMod PQSB.secpQ) (k : Fin (h + 1)) : ZMod PQSB.secpQ :=
  (2 : ZMod PQSB.secpQ)⁻¹ * ∑ j : Fin h, if j.val < k.val then d j else 0

/-- Explicit inverse of `PQSB.diffs : (Fin (h + 1) → ZMod q) → ZMod q × (Fin h → ZMod q)`. -/
def diffsInv {h : ℕ} (p : ZMod PQSB.secpQ × (Fin h → ZMod PQSB.secpQ)) :
    Fin (h + 1) → ZMod PQSB.secpQ :=
  fun k => p.1 + diffOffset p.2 k

theorem diffOffset_zero {h : ℕ} (d : Fin h → ZMod PQSB.secpQ) :
    diffOffset d 0 = 0 := by
  simp [diffOffset]

theorem diffOffset_succ {h : ℕ} (d : Fin h → ZMod PQSB.secpQ) (i : Fin h) :
    diffOffset d i.succ - diffOffset d i.castSucc = (2 : ZMod PQSB.secpQ)⁻¹ * d i := by
  unfold diffOffset
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : j.val ≠ i.val := fun e => hji (Fin.ext e)
    by_cases hlt : j.val < i.val
    · have hlt' : j.val < i.val + 1 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ j.val < i.val + 1 := by omega
      simp [hlt, hlt']
  · intro hi; exact absurd (mem_univ i) hi

theorem diffs_diffsInv {h : ℕ} (p : ZMod PQSB.secpQ × (Fin h → ZMod PQSB.secpQ)) :
    PQSB.diffs (diffsInv p) = p := by
  have h2 : (2 : ZMod PQSB.secpQ) ≠ 0 := PQSB.two_ne_zero_zmod PQSB.secpQ_ne_two
  rcases p with ⟨z0, d⟩
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [PQSB.diffs, diffsInv, diffOffset_zero]
  · simp only [PQSB.diffs, PQSB.dAt, diffsInv]
    have hsub : z0 + diffOffset d i.succ - (z0 + diffOffset d i.castSucc) =
        diffOffset d i.succ - diffOffset d i.castSucc := by ring
    rw [hsub, diffOffset_succ, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]

theorem diffsInv_diffs {h : ℕ} (z : Fin (h + 1) → ZMod PQSB.secpQ) :
    diffsInv (PQSB.diffs z) = z :=
  PQSB.diffs_injective PQSB.secpQ_ne_two (diffs_diffsInv (PQSB.diffs z))

/-- `PQSB.diffs` as an explicit equivalence. -/
def diffsEquiv (h : ℕ) :
    (Fin (h + 1) → ZMod PQSB.secpQ) ≃ ZMod PQSB.secpQ × (Fin h → ZMod PQSB.secpQ) where
  toFun := PQSB.diffs
  invFun := diffsInv
  left_inv := diffsInv_diffs
  right_inv := diffs_diffsInv

/-- Sign choice `e ∈ {-1, 1}` matching `PQSB.ECDSA.signer_correct`: `-1` when
    `d - s ∈ W_{L_max}` and `+1` otherwise. Depends only on `(d, s)`. -/
def signerSign (d s : ZMod PQSB.secpQ) : ZMod PQSB.secpQ :=
  if d - s ∈ PQSB.window PQSB.secpQ segwitLMax then -1 else 1

/-- Non-degeneracy predicate for ECDSA key retries (`A_i ≠ 0 ∧ B_i ≠ 0` at every position `i`,
    Section 5.2.3): rules out the two forbidden values of `z_i, z_{i+1}` where
    `A_i = r⁻¹((e_i s_{es i}) R - z_i G) = 0` or `B_i = r⁻¹((-e_i s_{es i}) R - z_{i+1} G) = 0`. -/
def keysNonDegen {N h : ℕ} (z : Fin (h + 1) → ZMod PQSB.secpQ)
    (s : Fin N → ZMod PQSB.secpQ) (es : Fin h → Fin N) : Prop :=
  ∀ i : Fin h,
    let e := signerSign (PQSB.dAt z i) (s (es i))
    z i.castSucc ≠ e * s (es i) * (2 : ZMod PQSB.secpQ)⁻¹ ∧
    z i.succ ≠ -(e * s (es i) * (2 : ZMod PQSB.secpQ)⁻¹)

instance {N h : ℕ} (z : Fin (h + 1) → ZMod PQSB.secpQ)
    (s : Fin N → ZMod PQSB.secpQ) (es : Fin h → Fin N) :
    Decidable (keysNonDegen z s es) := by
  unfold keysNonDegen; infer_instance

/-- For any fixed difference vector `d` and assignment `es`, at most `2 * h` choices of the base
    digest `z₀ : ZMod secpQ` fail `keysNonDegen`, so at least `secpQ - 2 * h` choices succeed. -/
theorem card_keysNonDegen_z0_ge {N h : ℕ} (s : Fin N → ZMod PQSB.secpQ)
    (es : Fin h → Fin N) (d : Fin h → ZMod PQSB.secpQ) :
    PQSB.secpQ - 2 * h ≤
      (univ.filter fun z0 : ZMod PQSB.secpQ => keysNonDegen (diffsInv (z0, d)) s es).card := by
  let badA (i : Fin h) : ZMod PQSB.secpQ :=
    signerSign (d i) (s (es i)) * s (es i) * (2 : ZMod PQSB.secpQ)⁻¹ - diffOffset d i.castSucc
  let badB (i : Fin h) : ZMod PQSB.secpQ :=
    -(signerSign (d i) (s (es i)) * s (es i) * (2 : ZMod PQSB.secpQ)⁻¹) - diffOffset d i.succ
  let badSet : Finset (ZMod PQSB.secpQ) := univ.image badA ∪ univ.image badB
  have hbadCard : badSet.card ≤ 2 * h := by
    calc badSet.card
        ≤ (univ.image badA).card + (univ.image badB).card := card_union_le _ _
      _ ≤ (univ : Finset (Fin h)).card + (univ : Finset (Fin h)).card :=
          Nat.add_le_add card_image_le card_image_le
      _ = 2 * h := by simp; omega
  have hsub : univ \ badSet ⊆
      univ.filter fun z0 : ZMod PQSB.secpQ => keysNonDegen (diffsInv (z0, d)) s es := by
    intro z0 hz0
    rw [mem_sdiff] at hz0
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    have hdAt : PQSB.dAt (diffsInv (z0, d)) i = d i := by
      have := congrFun (congrArg Prod.snd (diffs_diffsInv (z0, d))) i
      exact this
    simp only [hdAt, diffsInv]
    refine ⟨fun hA => hz0.2 (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, ?_⟩)),
            fun hB => hz0.2 (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, ?_⟩))⟩
    · simp only [badA]; linear_combination -hA
    · simp only [badB]; linear_combination -hB
  have hcardSdiff : (univ \ badSet).card = PQSB.secpQ - badSet.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
  have hle := card_le_card hsub
  rw [hcardSdiff] at hle
  omega

/-- Key-retry simulation factor `Γ = secpQ / (secpQ - 2h)` (for `2h < secpQ`). -/
noncomputable def keyRetryGamma (h : ℕ) : ℝ≥0∞ :=
  (PQSB.secpQ : ℝ≥0∞) / ((PQSB.secpQ - 2 * h : ℕ) : ℝ≥0∞)

/-! ## 7. Generic Unconditional `successProb` Upper Bound and `SimulatableOnKeygen` Engine -/

/-- Exact-length per-position acceptance count `4 * (L_i - L'_i)`. -/
def exactPosCount {h : ℕ} (D : Fin h → ℕ) (i : Fin h) : ℕ :=
  4 * (PQSB.Lmax (D i - 28) - PQSB.Lmax (D i - 29))

/-- **Generic unconditional `successProb` upper bound:** if every succeeding digest vector `z`
    admits some `es ∈ candSet` passing `DistPredExact` at every position `i : Fin h` (with
    `D i ≤ 59`), then for **every** scalar table `s` (no separation hypothesis needed!),
    `Pr[P z] ≤ (|candSet| * ∏_i 4 (L_i - L'_i)) / secpQ^h`. -/
theorem prEvent_success_le_of_candSet {N h : ℕ} (D : Fin h → ℕ)
    (hD : ∀ i, D i ≤ 59) (hDlo : ∀ i, 29 ≤ D i)
    (candSet : Finset (Fin h → Fin N))
    (s : Fin N → ZMod PQSB.secpQ)
    (P : (Fin (h + 1) → ZMod PQSB.secpQ) → Prop) [DecidablePred P]
    (hP : ∀ z, P z → ∃ es ∈ candSet,
      ∀ i : Fin h, PQSB.DistPredExact (PQSB.Lmax (D i - 29)) (PQSB.Lmax (D i - 28))
        (PQSB.dAt z i) (s (es i))) :
    Pr{let z ← $ᵗ (Fin (h + 1) → ZMod PQSB.secpQ)}[P z] ≤
      ((candSet.card * ∏ i : Fin h, exactPosCount D i : ℕ) : ℝ≥0∞) /
        ((PQSB.secpQ ^ h : ℕ) : ℝ≥0∞) := by
  have hL : ∀ i, 2 * PQSB.Lmax (D i - 28) < PQSB.secpQ := fun i => PQSB.two_Lmax_lt_secpQ (hD i)
  have hle : ∀ i, PQSB.Lmax (D i - 29) ≤ PQSB.Lmax (D i - 28) := fun i =>
    PQSB.Lmax_mono (by have := hDlo i; omega)
  let diffSet : Finset (Fin h → ZMod PQSB.secpQ) :=
    candSet.biUnion fun es => Fintype.piFinset fun i =>
      exactAccSet PQSB.secpQ (PQSB.Lmax (D i - 29)) (PQSB.Lmax (D i - 28)) (s (es i))
  have hdiffCard : diffSet.card ≤ candSet.card * ∏ i : Fin h, exactPosCount D i := by
    calc diffSet.card
        ≤ ∑ es ∈ candSet, (Fintype.piFinset fun i =>
            exactAccSet PQSB.secpQ (PQSB.Lmax (D i - 29)) (PQSB.Lmax (D i - 28)) (s (es i))).card :=
          card_biUnion_le
      _ ≤ ∑ _es ∈ candSet, ∏ i : Fin h, exactPosCount D i := by
          refine sum_le_sum fun es _ => ?_
          rw [Fintype.card_piFinset]
          exact prod_le_prod fun i _ => card_exactAccSet_le (hL i) (hle i) (s (es i))
      _ = candSet.card * ∏ i : Fin h, exactPosCount D i := by
          rw [sum_const, smul_eq_mul]
  have hsub : univ.filter P ⊆ univ.filter (fun z : Fin (h + 1) → ZMod PQSB.secpQ =>
      PQSB.dAt z ∈ diffSet) := by
    intro z hz
    obtain ⟨es, hes, hdist⟩ := hP z (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨es, hes, ?_⟩⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mp (hdist i)
  have hcard : (univ.filter P).card ≤ PQSB.secpQ * (candSet.card * ∏ i, exactPosCount D i) := by
    calc (univ.filter P).card
        ≤ (univ.filter fun z : Fin (h + 1) → ZMod PQSB.secpQ => PQSB.dAt z ∈ diffSet).card :=
          card_le_card hsub
      _ = PQSB.secpQ * diffSet.card := PQSB.card_dAt_mem PQSB.secpQ_ne_two diffSet
      _ ≤ PQSB.secpQ * (candSet.card * ∏ i, exactPosCount D i) := Nat.mul_le_mul_left _ hdiffCard
  rw [SampleableType.prEvent_uniformSample]
  have hcardDom : Fintype.card (Fin (h + 1) → ZMod PQSB.secpQ) = PQSB.secpQ * PQSB.secpQ ^ h := by
    simp [pow_succ, mul_comm]
  rw [hcardDom]
  have hq0 : (PQSB.secpQ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr PQSB.secpQ_pos.ne'
  have hqtop : (PQSB.secpQ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ((univ.filter P).card : ℝ≥0∞) / ((PQSB.secpQ * PQSB.secpQ ^ h : ℕ) : ℝ≥0∞)
      ≤ ((PQSB.secpQ * (candSet.card * ∏ i, exactPosCount D i) : ℕ) : ℝ≥0∞) /
          ((PQSB.secpQ * PQSB.secpQ ^ h : ℕ) : ℝ≥0∞) := by
        gcongr
    _ = ((candSet.card * ∏ i, exactPosCount D i : ℕ) : ℝ≥0∞) / ((PQSB.secpQ ^ h : ℕ) : ℝ≥0∞) := by
        push_cast
        rw [ENNReal.mul_div_mul_left _ _ hq0 hqtop]

/-- **Generic `SimOne` + key-retry simulation domination lemma:**
    On any separated scalar pool `s` (`IsSeparated N s`), let `Rel ⊆ Fin h → Fin N` be a nonempty
    public released set and let `gOf : (Fin h → Fin N) → G` map each assignment to its payload.
    Let `realAccepts` be the event that `z` matches some `es ∈ Rel` (via `DistPredExact`) and
    passes `keysNonDegen z s es`, outputting `gOf es`.
    Let `simDraw` sample `es ← uniform(Rel)`, `z₀ ← $ᵗ ZMod secpQ`, and for each `i`,
    `p_i ← uniform(Bool × annulus i)`, outputting `(gOf es, diffsInv (z₀, exactAccParam (s (es i)) (p_i)))`.
    Then for every event `E : Set (G × (Fin (h + 1) → ZMod secpQ))`:
    `Pr_real[(g, z) ∈ E] ≤ (secpQ / (secpQ - 2h)) * Pr_real[succeeds] * Pr_sim[(g, z) ∈ E]`. -/
theorem simOne_keyRetry_dominates
    {N h : ℕ} {G : Type} (D : Fin h → ℕ)
    (hD : ∀ i, D i ≤ 59) (hDlo : ∀ i, 29 ≤ D i)
    (h2h : 2 * h < PQSB.secpQ)
    (Rel : Finset (Fin h → Fin N))
    [SampleableType {es // es ∈ Rel}]
    [∀ i : Fin h, SampleableType {w : ZMod PQSB.secpQ //
      w ∈ annulus PQSB.secpQ (PQSB.Lmax (D i - 29)) (PQSB.Lmax (D i - 28))}]
    (s : Fin N → ZMod PQSB.secpQ) (hsep : IsSeparated N s)
    (gOf : (Fin h → Fin N) → G)
    (E : Set (G × (Fin (h + 1) → ZMod PQSB.secpQ))) :
    let A : Fin h → Fin N → Finset (ZMod PQSB.secpQ) := fun i j =>
      exactAccSet PQSB.secpQ (PQSB.Lmax (D i - 29)) (PQSB.Lmax (D i - 28)) (s j)
    let Ann (i : Fin h) := {w : ZMod PQSB.secpQ //
      w ∈ annulus PQSB.secpQ (PQSB.Lmax (D i - 29)) (PQSB.Lmax (D i - 28))}
    Pr{let z ← $ᵗ (Fin (h + 1) → ZMod PQSB.secpQ)}[
      ∃ es ∈ Rel, (∀ i, PQSB.dAt z i ∈ A i (es i)) ∧ keysNonDegen z s es ∧ (gOf es, z) ∈ E] ≤
      keyRetryGamma h *
        Pr{let z ← $ᵗ (Fin (h + 1) → ZMod PQSB.secpQ)}[
          ∃ es ∈ Rel, (∀ i, PQSB.dAt z i ∈ A i (es i)) ∧ keysNonDegen z s es] *
        Pr{let es ← $ᵗ {es // es ∈ Rel}
           let z0 ← $ᵗ (ZMod PQSB.secpQ)
           let ps ← $ᵗ (∀ i : Fin h, Bool × Ann i)}[
          (gOf es.1, diffsInv (z0, fun i => exactAccParam (s (es.1 i)) (ps i))) ∈ E] := by
  classical
  intro A Ann
  have hL : ∀ i, 2 * PQSB.Lmax (D i - 28) < PQSB.secpQ := fun i => PQSB.two_Lmax_lt_secpQ (hD i)
  have hle : ∀ i, PQSB.Lmax (D i - 29) ≤ PQSB.Lmax (D i - 28) := fun i =>
    PQSB.Lmax_mono (by have := hDlo i; omega)
  have hLleMax : ∀ i, PQSB.Lmax (D i - 28) ≤ segwitLMax := fun i =>
    PQSB.Lmax_mono (by have := hD i; omega)
  have hself : ∀ i j, Disjoint
      ((PQSB.window PQSB.secpQ (PQSB.Lmax (D i - 28))).image (fun w => w - s j))
      ((PQSB.window PQSB.secpQ (PQSB.Lmax (D i - 28))).image (fun w => w + s j)) :=
    fun i j => hsep.selfDisj_of_le (hLleMax i) j
  have hpair : ∀ i j j', j ≠ j' → Disjoint (A i j) (A i j') :=
    fun i j j' hne => hsep.exactPairDisj (hLleMax i) hne
  have hAcard : ∀ i j, (A i j).card = exactPosCount D i := fun i j => by
    show (exactAccSet PQSB.secpQ (PQSB.Lmax (D i - 29)) (PQSB.Lmax (D i - 28)) (s j)).card = _
    rw [exactAccSet_eq_sdiff (hL i) (hle i) (s j) (hself i j),
      PQSB.card_accSet_sdiff (hL i) (hle i) (s j) (hself i j)]
    rfl
  -- Define the simulator's sample space `Ω_sim` and map `Φ : Ω_sim → Fin (h + 1) → ZMod secpQ`.
  let Ω_sim := {es // es ∈ Rel} × ZMod PQSB.secpQ × (∀ i : Fin h, Bool × Ann i)
  let Φ (ω : Ω_sim) : Fin (h + 1) → ZMod PQSB.secpQ :=
    diffsInv (ω.2.1, fun i => exactAccParam (s (ω.1.1 i)) (ω.2.2 i))
  -- Key bijection: `Φ` maps `Ω_sim` bijectively onto `S_raw = {z | ∃ es ∈ Rel, ∀ i, dAt z i ∈ A i (es i)}`.
  let S_raw : Finset (Fin (h + 1) → ZMod PQSB.secpQ) :=
    univ.filter fun z => ∃ es ∈ Rel, ∀ i, PQSB.dAt z i ∈ A i (es i)
  have hΦ_maps : ∀ ω : Ω_sim, Φ ω ∈ S_raw := by
    intro ⟨⟨es, hes⟩, z0, ps⟩
    refine mem_filter.mpr ⟨mem_univ _, es, hes, fun i => ?_⟩
    have hd : PQSB.dAt (Φ (⟨es, hes⟩, z0, ps)) i = exactAccParam (s (es i)) (ps i) :=
      congrFun (congrArg Prod.snd (diffs_diffsInv _)) i
    rw [hd]
    exact exactAccParam_mem (s (es i)) (ps i)
  have hΦ_inj : Function.Injective Φ := by
    intro ⟨⟨es₁, hes₁⟩, z0₁, ps₁⟩ ⟨⟨es₂, hes₂⟩, z0₂, ps₂⟩ hΦ
    have hdEq := congrArg PQSB.diffs hΦ
    simp only [Φ, diffs_diffsInv, Prod.mk.injEq] at hdEq
    obtain ⟨rfl, hdFun⟩ := hdEq
    have hesEq : es₁ = es₂ := funext fun i => by
      by_contra hne
      have h1 : exactAccParam (s (es₁ i)) (ps₁ i) ∈ A i (es₁ i) :=
        exactAccParam_mem (s (es₁ i)) (ps₁ i)
      have h2 : exactAccParam (s (es₂ i)) (ps₂ i) ∈ A i (es₂ i) :=
        exactAccParam_mem (s (es₂ i)) (ps₂ i)
      rw [congrFun hdFun i] at h1
      exact disjoint_left.mp (hpair i _ _ hne) h1 h2
    subst hesEq
    have hpsEq : ps₁ = ps₂ := funext fun i =>
      (exactAccParam_bijOn (s (es₁ i)) (hself i (es₁ i))).injOn
        (Set.mem_univ _) (Set.mem_univ _) (congrFun hdFun i)
    subst hpsEq
    rfl
  have hΦ_surj : ∀ z ∈ S_raw, ∃ ω : Ω_sim, Φ ω = z := by
    intro z hz
    obtain ⟨es, hes, hda⟩ := (mem_filter.mp hz).2
    have hps : ∀ i : Fin h, ∃ p : Bool × Ann i, exactAccParam (s (es i)) p = PQSB.dAt z i := by
      intro i
      obtain ⟨p, -, hp⟩ := (exactAccParam_bijOn (s (es i)) (hself i (es i))).surjOn
        (mem_coe.mpr (hda i))
      exact ⟨p, hp⟩
    refine ⟨(⟨es, hes⟩, z 0, fun i => (hps i).choose), ?_⟩
    simp only [Φ]
    have hd : (fun i => exactAccParam (s (es i)) (hps i).choose) = PQSB.dAt z :=
      funext fun i => (hps i).choose_spec
    rw [hd]
    exact diffsInv_diffs z
  -- Uniqueness of `es` matching `z`
  have hes_uniq : ∀ z (es₁ es₂ : Fin h → Fin N),
      (∀ i, PQSB.dAt z i ∈ A i (es₁ i)) → (∀ i, PQSB.dAt z i ∈ A i (es₂ i)) → es₁ = es₂ := by
    intro z es₁ es₂ h1 h2
    funext i
    by_contra hne
    exact disjoint_left.mp (hpair i _ _ hne) (h1 i) (h2 i)
  -- Express `S_raw.card = Fintype.card Ω_sim`.
  have hSraw_card : S_raw.card = Fintype.card Ω_sim := by
    symm
    rw [← card_univ]
    refine card_nbij Φ (fun ω _ => mem_coe.mpr (hΦ_maps ω))
      (fun a _ b _ h => hΦ_inj h) (fun z hz => ?_)
    obtain ⟨ω, rfl⟩ := hΦ_surj z (mem_coe.mp hz)
    exact ⟨ω, mem_coe.mpr (mem_univ _), rfl⟩
  -- Count `S_good = {z | ∃ es ∈ Rel, (∀ i, dAt z i ∈ A i (es i)) ∧ keysNonDegen z s es}`.
  let S_good : Finset (Fin (h + 1) → ZMod PQSB.secpQ) :=
    univ.filter fun z => ∃ es ∈ Rel, (∀ i, PQSB.dAt z i ∈ A i (es i)) ∧ keysNonDegen z s es
  -- Lower bound `(secpQ - 2*h) * S_raw.card ≤ secpQ * S_good.card` via `diffsEquiv`!
  have hSgood_lb : (PQSB.secpQ - 2 * h) * S_raw.card ≤ PQSB.secpQ * S_good.card := by
    let D_raw : Finset (Fin h → ZMod PQSB.secpQ) :=
      univ.filter fun d => ∃ es ∈ Rel, ∀ i, d i ∈ A i (es i)
    have hSraw_eq : S_raw.card = PQSB.secpQ * D_raw.card := by
      have : S_raw = univ.filter fun z => PQSB.dAt z ∈ D_raw := by
        ext z; simp [S_raw, D_raw]
      rw [this, PQSB.card_dAt_mem PQSB.secpQ_ne_two]
    have hSgood_eq : S_good.card =
        ∑ d ∈ D_raw, (univ.filter fun z0 : ZMod PQSB.secpQ =>
          ∃ es ∈ Rel, (∀ i, d i ∈ A i (es i)) ∧ keysNonDegen (diffsInv (z0, d)) s es).card := by
      have hbij : S_good.card =
          (univ.filter fun p : ZMod PQSB.secpQ × (Fin h → ZMod PQSB.secpQ) =>
            p.2 ∈ D_raw ∧
            ∃ es ∈ Rel, (∀ i, p.2 i ∈ A i (es i)) ∧ keysNonDegen (diffsInv p) s es).card := by
        refine card_bijective (diffsEquiv h) (diffsEquiv h).bijective fun z => ?_
        simp only [S_good, D_raw, diffsEquiv, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and,
          diffsInv_diffs]
        constructor
        · rintro ⟨es, hes, hda, hnd⟩
          exact ⟨⟨es, hes, hda⟩, es, hes, hda, hnd⟩
        · rintro ⟨-, es, hes, hda, hnd⟩
          exact ⟨es, hes, hda, hnd⟩
      rw [hbij, card_filter]
      rw [Fintype.sum_prod_type_right]
      have hsum_filt : ∀ d : Fin h → ZMod PQSB.secpQ,
          (∑ z0 : ZMod PQSB.secpQ,
            if d ∈ D_raw ∧ ∃ es ∈ Rel, (∀ i, d i ∈ A i (es i)) ∧
                keysNonDegen (diffsInv (z0, d)) s es then 1 else 0) =
          if d ∈ D_raw then
            (univ.filter fun z0 : ZMod PQSB.secpQ =>
              ∃ es ∈ Rel, (∀ i, d i ∈ A i (es i)) ∧ keysNonDegen (diffsInv (z0, d)) s es).card
          else 0 := by
        intro d
        split_ifs with hd
        · simp only [hd, true_and, card_filter]
        · simp only [hd, false_and, ↓reduceIte, sum_const_zero]
      simp_rw [hsum_filt, sum_ite_mem, univ_inter]
    have hD_lb : (PQSB.secpQ - 2 * h) * D_raw.card ≤ S_good.card := by
      rw [hSgood_eq]
      calc (PQSB.secpQ - 2 * h) * D_raw.card
          = ∑ _d ∈ D_raw, (PQSB.secpQ - 2 * h) := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ d ∈ D_raw, (univ.filter fun z0 : ZMod PQSB.secpQ =>
              ∃ es ∈ Rel, (∀ i, d i ∈ A i (es i)) ∧ keysNonDegen (diffsInv (z0, d)) s es).card := by
            refine sum_le_sum fun d hd => ?_
            obtain ⟨es, hes, hda⟩ := (mem_filter.mp hd).2
            refine (card_keysNonDegen_z0_ge s es d).trans (card_le_card fun z0 hz0 => ?_)
            exact mem_filter.mpr ⟨mem_univ _, es, hes, hda, (mem_filter.mp hz0).2⟩
    rw [hSraw_eq]
    calc (PQSB.secpQ - 2 * h) * (PQSB.secpQ * D_raw.card)
        = PQSB.secpQ * ((PQSB.secpQ - 2 * h) * D_raw.card) := by ring
      _ ≤ PQSB.secpQ * S_good.card := Nat.mul_le_mul_left _ hD_lb
  -- Count `S_E` (real event) ≤ `S_simE` (simulator event on `Ω_sim`).
  let S_E : Finset (Fin (h + 1) → ZMod PQSB.secpQ) :=
    univ.filter fun z =>
      ∃ es ∈ Rel, (∀ i, PQSB.dAt z i ∈ A i (es i)) ∧ keysNonDegen z s es ∧ (gOf es, z) ∈ E
  let S_simE : Finset Ω_sim :=
    univ.filter fun ω => (gOf ω.1.1, Φ ω) ∈ E
  have hSE_le : S_E.card ≤ S_simE.card := by
    have hSE_eq : (S_simE.image Φ).card = S_simE.card := card_image_of_injective _ hΦ_inj
    rw [← hSE_eq]
    refine card_le_card fun z hz => ?_
    obtain ⟨es, hes, hda, -, hE⟩ := (mem_filter.mp hz).2
    have hzRaw : z ∈ S_raw := mem_filter.mpr ⟨mem_univ _, es, hes, hda⟩
    obtain ⟨ω, hω⟩ := hΦ_surj z hzRaw
    refine mem_image.mpr ⟨ω, mem_filter.mpr ⟨mem_univ _, ?_⟩, hω⟩
    have hωRaw : Φ ω ∈ S_raw := hΦ_maps ω
    have hωda : ∀ i, PQSB.dAt z i ∈ A i (ω.1.1 i) := by
      intro i
      rw [← hω]
      have hd : PQSB.dAt (Φ ω) i = exactAccParam (s (ω.1.1 i)) (ω.2.2 i) :=
        congrFun (congrArg Prod.snd (diffs_diffsInv _)) i
      rw [hd]
      exact exactAccParam_mem _ _
    have heq : ω.1.1 = es := hes_uniq z ω.1.1 es hωda hda
    rw [heq, hω]
    exact hE
  -- Evaluate the three `Pr{...}` terms in `ℝ≥0∞`.
  have hprSim :
      Pr{let es ← $ᵗ {es // es ∈ Rel}
         let z0 ← $ᵗ (ZMod PQSB.secpQ)
         let ps ← $ᵗ (∀ i : Fin h, Bool × Ann i)}[
        (gOf es.1, diffsInv (z0, fun i => exactAccParam (s (es.1 i)) (ps i))) ∈ E] =
      (S_simE.card : ℝ≥0∞) / (Fintype.card Ω_sim : ℝ≥0∞) := by
    have hprod :
        Pr{let ω ← $ᵗ Ω_sim}[(gOf ω.1.1, Φ ω) ∈ E] =
        Pr{let es ← $ᵗ {es // es ∈ Rel}
           let z0 ← $ᵗ (ZMod PQSB.secpQ)
           let ps ← $ᵗ (∀ i : Fin h, Bool × Ann i)}[
          (gOf es.1, diffsInv (z0, fun i => exactAccParam (s (es.1 i)) (ps i))) ∈ E] := by
      simp only [Ω_sim, Φ, SampleableType.uniformSample_prod_eq_bind, bind_assoc, prEvent_norm]
    rw [← hprod, SampleableType.prEvent_uniformSample]
  rw [hprSim, SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
  -- Combine the exact integer inequalities in `ℝ≥0∞`.
  set Ndom : ℕ := Fintype.card (Fin (h + 1) → ZMod PQSB.secpQ)
  have hNdom_pos : 0 < Ndom := Fintype.card_pos
  have hΩ_pos : 0 < Fintype.card Ω_sim := Fintype.card_pos
  have hsub_pos : 0 < PQSB.secpQ - 2 * h := by omega
  have hSraw_pos : (0 : ℝ≥0∞) < (S_raw.card : ℝ≥0∞) := by
    rw [hSraw_card]; exact Nat.cast_pos.mpr hΩ_pos
  have hSraw_ne0 : (S_raw.card : ℝ≥0∞) ≠ 0 := hSraw_pos.ne'
  have hSraw_top : (S_raw.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hq_ne0 : (PQSB.secpQ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr PQSB.secpQ_pos.ne'
  have hq_top : (PQSB.secpQ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsub_ne0 : ((PQSB.secpQ - 2 * h : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hsub_pos.ne'
  have hsub_top : ((PQSB.secpQ - 2 * h : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hratio : (S_raw.card : ℝ≥0∞) ≤ keyRetryGamma h * (S_good.card : ℝ≥0∞) := by
    unfold keyRetryGamma
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl hsub_ne0) (Or.inl hsub_top)]
    have hcast : (((PQSB.secpQ - 2 * h) * S_raw.card : ℕ) : ℝ≥0∞) ≤
        ((PQSB.secpQ * S_good.card : ℕ) : ℝ≥0∞) := by exact_mod_cast hSgood_lb
    simpa [mul_comm] using hcast
  calc (S_E.card : ℝ≥0∞) / (Ndom : ℝ≥0∞)
      ≤ (S_simE.card : ℝ≥0∞) / (Ndom : ℝ≥0∞) := by gcongr
    _ = ((S_raw.card : ℝ≥0∞) / (Ndom : ℝ≥0∞)) *
          ((S_simE.card : ℝ≥0∞) / (Fintype.card Ω_sim : ℝ≥0∞)) := by
        rw [← hSraw_card, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        rw [mul_comm (S_raw.card : ℝ≥0∞) (Ndom : ℝ≥0∞)⁻¹, mul_assoc,
          ← mul_assoc (S_raw.card : ℝ≥0∞) (S_simE.card : ℝ≥0∞),
          mul_comm (S_raw.card : ℝ≥0∞) (S_simE.card : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel hSraw_ne0 hSraw_top, mul_one, mul_comm]
    _ ≤ (keyRetryGamma h * ((S_good.card : ℝ≥0∞) / (Ndom : ℝ≥0∞))) *
          ((S_simE.card : ℝ≥0∞) / (Fintype.card Ω_sim : ℝ≥0∞)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv (S_good.card : ℝ≥0∞), ← mul_assoc]
        gcongr

end DiffsAndKeyRetries

/-! ## 8. `HashChain` Malleability Extraction Under Injective Commitments -/

section MallExtraction

variable {N t : ℕ}

/-- Under injective commitments `Function.Injective (HashChain.commit H x)`, any depth-0 opening
    in `HashChain.mall H (commit H x) τ` (where `τ` answers only honest requests at entries in
    `G₀` for depth 0 and `Tg₀` for depth 1) must select an entry `e ∈ G₀` and carry its exact
    honest scalar `Val.inl (x e)`. -/
theorem mall_extract_depth0
    (H : HashChain.In (ZMod PQSB.secpQ) (BitVec 160) 1 → BitVec 160)
    (x : Fin N → ZMod PQSB.secpQ)
    (hinj : Function.Injective (HashChain.commit H x))
    (τ : Requests (HashChain.Sel N 1) (HashChain.Val (ZMod PQSB.secpQ) (BitVec 160)) t)
    (G₀ : Finset (Fin N))
    (hτ0 : ∀ j e v, τ j = some ((e, 0), v) → e ∈ G₀ ∧ v = HashChain.honestVal H x e 0)
    {e : Fin N} {s : HashChain.Val (ZMod PQSB.secpQ) (BitVec 160)}
    (hchk : HashChain.checkOpening H (HashChain.commit H x) (e, 0) s = true)
    (hder : HashChain.Derivable' H τ 0 s) :
    e ∈ G₀ ∧ s = .inl (x e) := by
  obtain ⟨j, m, v, hj, q', q, hle, hq', hq, hwalk⟩ := hder
  have hq'0 : q'.level = 0 := Fin.le_zero_iff.mp hle
  have hm2 : m.2 = 0 := by
    have := (HashChain.Val.toIn_eq_some_iff.mp hq').1
    rw [hq'0] at this; exact this.symm
  have hj' : τ j = some ((m.1, 0), v) := by
    cases m with | mk m1 m2 => simp only at hm2; subst hm2; exact hj
  obtain ⟨hmG, rfl⟩ := hτ0 j m.1 v hj'
  have hq'_eq : q' = HashChain.honestIn H x m.1 0 := by
    have h1 := HashChain.toIn_honestVal H x m.1 0
    rw [hm2] at hq'
    exact Option.some.inj (hq'.symm.trans h1)
  have hq_eq : q = HashChain.honestIn H x m.1 0 := by
    rw [← hwalk]
    exact (HashChain.walkIn_congr_arg H hq'_eq 0 hle).trans
      (HashChain.walkIn_honestIn H x m.1 0 0 le_rfl)
  have hs_eq : s = .inl (x m.1) := by
    have h2 := (HashChain.Val.toIn_eq_some_iff.mp hq).2
    rw [hq_eq] at h2
    exact h2.symm
  have heq : m.1 = e := by
    unfold HashChain.checkOpening at hchk
    rw [hq] at hchk
    simp only [decide_eq_true_eq] at hchk
    rw [hq_eq, HashChain.evalIn_honestIn] at hchk
    exact hinj hchk
  subst heq
  exact ⟨hmG, hs_eq⟩

/-- Under injective commitments `Function.Injective (HashChain.commit H x)`, any depth-1 tag
    opening in `HashChain.mall H (commit H x) τ` (where `τ` answers only honest requests at
    entries in `G₀ ∪ Tg₀`) must select an entry `e ∈ G₀ ∪ Tg₀`. -/
theorem mall_extract_depth1
    (H : HashChain.In (ZMod PQSB.secpQ) (BitVec 160) 1 → BitVec 160)
    (x : Fin N → ZMod PQSB.secpQ)
    (hinj : Function.Injective (HashChain.commit H x))
    (τ : Requests (HashChain.Sel N 1) (HashChain.Val (ZMod PQSB.secpQ) (BitVec 160)) t)
    (G₀ Tg₀ : Finset (Fin N))
    (hτ : ∀ j m v, τ j = some (m, v) → m.1 ∈ G₀ ∪ Tg₀ ∧ v = HashChain.honestVal H x m.1 m.2)
    {e : Fin N} {s : HashChain.Val (ZMod PQSB.secpQ) (BitVec 160)}
    (hchk : HashChain.checkOpening H (HashChain.commit H x) (e, 1) s = true)
    (hder : HashChain.Derivable' H τ 1 s) :
    e ∈ G₀ ∪ Tg₀ := by
  obtain ⟨j, m, v, hj, q', q, hle, hq', hq, hwalk⟩ := hder
  obtain ⟨hmMem, rfl⟩ := hτ j m v hj
  have hq'_eq : q' = HashChain.honestIn H x m.1 m.2 := by
    have h1 := HashChain.toIn_honestVal H x m.1 m.2
    exact Option.some.inj (hq'.symm.trans h1)
  have hle' : m.2 ≤ 1 := by
    have := (HashChain.Val.toIn_eq_some_iff.mp hq').1
    rw [hq'_eq, HashChain.honestIn_level] at this
    rwa [hq'_eq, HashChain.honestIn_level] at hle
  have hq_eq : q = HashChain.honestIn H x m.1 1 := by
    rw [← hwalk]
    exact (HashChain.walkIn_congr_arg H hq'_eq 1 hle).trans
      (HashChain.walkIn_honestIn H x m.1 m.2 1 hle')
  have heq : m.1 = e := by
    unfold HashChain.checkOpening at hchk
    rw [hq] at hchk
    simp only [decide_eq_true_eq] at hchk
    rw [hq_eq, HashChain.evalIn_honestIn] at hchk
    exact hinj hchk
  exact heq ▸ hmMem

end MallExtraction

/-! ## 9. Single-RO BIP-143 Helpers & External Refinement Boundary -/

section SingleROHelpers

/-- Exact `secp256k1` modular reduction `Fin (2 ^ 256) → ZMod PQSB.secpQ`, transporting
    `secp256k1Reduction` along `finEquivZModSecpQ` with identical proved single-query bias
    `(2 ^ 256 - PQSB.secpQ) / 2 ^ 256`. -/
noncomputable def secp256k1ZModReduction :
    DigestReduction (Fin (2 ^ 256)) (ZMod PQSB.secpQ) :=
  secp256k1Reduction.mapEquiv finEquivZModSecpQ

theorem secp256k1ZModReduction_bias :
    secp256k1ZModReduction.bias =
      ((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  secp256k1Reduction_bias

/-- Injective embedding `Fin n ↪ UInt64` (`i ↦ UInt64.ofNat i.val`) for any epoch/try count
    `n ≤ 2 ^ 64`, matching `k.to_le_bytes()` in `crates/lygos-qsb/src/spend.rs`. -/
def kdfIdxUInt64 {n : Nat} (hn : n ≤ 2 ^ 64) : Fin n ↪ UInt64 where
  toFun i := UInt64.ofNat i.val
  inj' a b h := by
    have hv := congrArg UInt64.toNat h
    have ha : a.val < 2 ^ 64 := lt_of_lt_of_le a.isLt hn
    have hb : b.val < 2 ^ 64 := lt_of_lt_of_le b.isLt hn
    simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
    exact Fin.ext hv

/-- Label embedding `BitVec 256 ↪ BitVec 256 × BitVec 32` fixing the transaction `nLockTime`
    to `lt₀` for Normal (`fresh`) signing (where `nLockTime` is constant across tries). -/
def freshLabelAt (lt₀ : BitVec 32) : BitVec 256 ↪ BitVec 256 × BitVec 32 where
  toFun s := (s, lt₀)
  inj' _ _ h := (Prod.mk.inj h).1

/-- Literal BIP-143 non-`SIGHASH_ALL` digest reduced modulo `PQSB.secpQ`, evaluated directly
    from the single public random oracle `RO`. -/
noncomputable def bip143NonAllZModDigest {d maxLen : Nat} (ctx : Bip143VaultContext d)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxLen)
    (RO : BoundedBytes maxLen → Bytes32)
    (m : Bip143BoundedMsg maxLen) (s : BitVec 256) (lt : BitVec 32)
    (i : Fin d) (v : Fin 256) : ZMod PQSB.secpQ :=
  secp256k1ZModReduction.reduce (bip143NonAllRawDigest ctx hSigBound RO m s lt i v)

/-- Under two-level `glueRO`, `bip143NonAllZModDigest` for every `v ≠ 1` depends only on
    `(Hout, Haux)` whenever every payment output has `scriptPubKey.length ≤ 147` (covering
    all standard Bitcoin output types: P2PKH 25B, P2SH 23B, P2WPKH 22B, P2WSH/P2TR 34B, and
    `OP_RETURN` up to 83B). -/
theorem bip143NonAllZModDigest_glueRO_indep {d maxLen : Nat} (ctx : Bip143VaultContext d)
    (hKdfBound : 59 ≤ maxLen)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxLen)
    (hseq : (ctx.sequence.toNat / 256) % 256 ≠ 0)
    (hht : ctx.hashType = 1)
    (m : Bip143BoundedMsg maxLen)
    (hmSpk : ∀ o ∈ m.1, o.scriptPubKey.length ≤ 147)
    (s : BitVec 256) (lt : BitVec 32) (i : Fin d) (v : Fin 256) (hv : v ≠ 1)
    (HkdfSalt₁ HkdfSalt₂ : Bytes32 × UInt64 → BitVec 256)
    (HkdfMask₁ HkdfMask₂ : Bytes32 × UInt64 → BitVec 32)
    (HmaskTail₁ HmaskTail₂ : Bytes32 × UInt64 → Fin 28 → UInt8)
    (Hout : BoundedBytes maxLen → Bytes32)
    (Hsig₁ Hsig₂ : BoundedBytes maxLen → Fin (2 ^ 256))
    (Haux : BoundedBytes maxLen → Bytes32) :
    let dom := bip143TwoLevelDomain ctx hKdfBound hSigBound
    bip143NonAllZModDigest ctx hSigBound
      (glueRO dom HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux) m s lt i v =
    bip143NonAllZModDigest ctx hSigBound
      (glueRO dom HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux) m s lt i v :=
  congrArg secp256k1ZModReduction.reduce
    (bip143NonAllRawDigest_glueRO_indep ctx hKdfBound hSigBound hseq hht m
      (fun o ho x => serializeTxOut_ne_bip143EncodeSig_of_spk_le ctx o (hmSpk o ho) x)
      s lt i v hv HkdfSalt₁ HkdfSalt₂ HkdfMask₁ HkdfMask₂ HmaskTail₁ HmaskTail₂ Hout Hsig₁ Hsig₂ Haux)

/-- Under Normal (`fresh`) `glueROFresh`, `bip143NonAllZModDigest` for every `v ≠ 1` depends
    only on `(Hout, Haux)` whenever every payment output satisfies
    `o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31` (covering all standard Bitcoin
    payment outputs; length 31 is excluded because untagged `fresh` KDF preimages are 40B). -/
theorem bip143NonAllZModDigest_glueROFresh_indep {d maxLen : Nat} (ctx : Bip143VaultContext d)
    (hKdfBound : 40 ≤ maxLen)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxLen)
    (hseq : (ctx.sequence.toNat / 256) % 256 ≠ 0)
    (hht : ctx.hashType = 1)
    (m : Bip143BoundedMsg maxLen)
    (hmSpk : ∀ o ∈ m.1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (s : BitVec 256) (lt : BitVec 32) (i : Fin d) (v : Fin 256) (hv : v ≠ 1)
    (Hkdf₁ Hkdf₂ : Bytes32 × UInt64 → BitVec 256)
    (Hout : BoundedBytes maxLen → Bytes32)
    (Hsig₁ Hsig₂ : BoundedBytes maxLen → Fin (2 ^ 256))
    (Haux : BoundedBytes maxLen → Bytes32) :
    let dom := bip143FreshDomain ctx hKdfBound hSigBound
    bip143NonAllZModDigest ctx hSigBound
      (glueROFresh dom Hkdf₁ Hout Hsig₁ Haux) m s lt i v =
    bip143NonAllZModDigest ctx hSigBound
      (glueROFresh dom Hkdf₂ Hout Hsig₂ Haux) m s lt i v :=
  congrArg secp256k1ZModReduction.reduce
    (bip143NonAllRawDigest_glueROFresh_indep ctx hKdfBound hSigBound hseq hht m
      (fun o ho x => serializeTxOut_ne_bip143EncodeSig_of_spk_le ctx o (hmSpk o ho).1 x)
      (fun o ho x => serializeTxOut_ne_kdfFreshPreimage_of_spk_ne o (hmSpk o ho).2 x)
      s lt i v hv Hkdf₁ Hkdf₂ Hout Hsig₁ Hsig₂ Haux)

/-- `PQSB.RelaxedAccepts` depends on `y0, y1` only at non-`SIGHASH_ALL` bytes `v ≠ 1`. -/
theorem relaxedAccepts_congr_nonAll {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod q) E]
    (C : PQSB.CurveData q E) (D : ℕ) (s : ZMod q)
    (y0 y0' y1 y1' : Fin 256 → ZMod q) (z0 z1 : ZMod q)
    (h0 : ∀ v ≠ 1, y0 v = y0' v) (h1 : ∀ v ≠ 1, y1 v = y1' v) :
    PQSB.RelaxedAccepts C D s y0 y1 z0 z1 ↔ PQSB.RelaxedAccepts C D s y0' y1' z0 z1 := by
  have hd0 : ∀ v, PQSB.dig y0 v z0 = PQSB.dig y0' v z0 := fun v => by
    unfold PQSB.dig; split_ifs with hv
    · rfl
    · exact h0 v hv
  have hd1 : ∀ v, PQSB.dig y1 v z1 = PQSB.dig y1' v z1 := fun v => by
    unfold PQSB.dig; split_ifs with hv
    · rfl
    · exact h1 v hv
  unfold PQSB.RelaxedAccepts
  simp only [hd0, hd1]

/-- `Fintype.card Bytes32 = 2 ^ 256` re-exported for lock corollaries. -/
theorem card_bytes32_eq : Fintype.card Bytes32 = 2 ^ 256 := card_bytes32

/-- Under two-level `glueRO` on a restricted message domain `(bip143TwoLevelDomain ...).comapMsg toMsg`,
    `bip143NonAllZModDigest` for every `v ≠ 1` depends only on `(Hout, Haux)` whenever every
    payment output of `toMsg m` has `scriptPubKey.length ≤ 147`. -/
theorem bip143NonAllZModDigest_glueRO_comap_indep {M : Type} {d maxLen : Nat}
    (ctx : Bip143VaultContext d)
    (hKdfBound : 59 ≤ maxLen)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxLen)
    (hseq : (ctx.sequence.toNat / 256) % 256 ≠ 0)
    (hht : ctx.hashType = 1)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M)
    (hmSpk : ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (s : BitVec 256) (lt : BitVec 32) (i : Fin d) (v : Fin 256) (hv : v ≠ 1)
    (HkdfSalt₁ HkdfSalt₂ : Bytes32 × UInt64 → BitVec 256)
    (HkdfMask₁ HkdfMask₂ : Bytes32 × UInt64 → BitVec 32)
    (HmaskTail₁ HmaskTail₂ : Bytes32 × UInt64 → Fin 28 → UInt8)
    (Hout : BoundedBytes maxLen → Bytes32)
    (Hsig₁ Hsig₂ : BoundedBytes maxLen → Fin (2 ^ 256))
    (Haux : BoundedBytes maxLen → Bytes32) :
    let dom := (bip143TwoLevelDomain ctx hKdfBound hSigBound).comapMsg toMsg
    bip143NonAllZModDigest ctx hSigBound
      (glueRO dom HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux) (toMsg m) s lt i v =
    bip143NonAllZModDigest ctx hSigBound
      (glueRO dom HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux) (toMsg m) s lt i v := by
  intro dom
  apply congrArg secp256k1ZModReduction.reduce
  have hdBase : (bip143TwoLevelDomain ctx hKdfBound hSigBound).RoleDisjoint :=
    bip143TwoLevelDomain_roleDisjoint ctx hKdfBound hSigBound hseq
  have hd : dom.RoleDisjoint :=
    SingleRODomain.comapMsg_roleDisjoint _ toMsg hdBase
  have hvne : UInt32.ofNat v.val ≠ ctx.hashType := by
    rw [hht]; intro h
    have hnat := congrArg UInt32.toNat h
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : v.val < 2 ^ 32)] at hnat
    have h1 : (1 : UInt32).toNat = 1 := rfl
    exact hv (Fin.ext (by omega))
  have hglueOut : ∀ (sb : Bytes32)
      (hb₁ hb₂ : (bip143EncodeOut ((toMsg m).1, sb)).length ≤ maxLen),
      glueRO dom HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux
        (toBoundedBytes (bip143EncodeOut ((toMsg m).1, sb)) hb₁) =
      glueRO dom HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux
        (toBoundedBytes (bip143EncodeOut ((toMsg m).1, sb)) hb₂) := by
    intro sb hb₁ hb₂
    rw [toBoundedBytes_proof_irrel _ hb₁ hb₂]
    have hEq : toBoundedBytes (bip143EncodeOut ((toMsg m).1, sb)) hb₂ =
        dom.encOut (m, bytes32EquivBitVec256 sb) := by
      unfold dom SingleRODomain.comapMsg bip143TwoLevelDomain
      dsimp only
      have hsb : sb = bytes32EquivBitVec256.symm (bytes32EquivBitVec256 sb) :=
        (bytes32EquivBitVec256.left_inv sb).symm
      generalize_proofs hpf
      revert hpf
      rw [← hsb]
      intro hpf
      exact toBoundedBytes_proof_irrel _ hb₂ hpf
    rw [hEq]
    exact (glueRO_encOut dom hd HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux _).trans
      (glueRO_encOut dom hd HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux _).symm
  have houtEqBytes : ∀ (sb : Bytes32),
      bip143GeneralOutputsHashBytes (glueRO dom HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux) (toMsg m) sb v =
      bip143GeneralOutputsHashBytes (glueRO dom HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux) (toMsg m) sb v := by
    intro sb
    generalize hmEq : toMsg m = mB
    rcases mB with ⟨ms, hms⟩
    unfold bip143GeneralOutputsHashBytes
    dsimp only
    split_ifs with hb1 hb2
    · have hmsEq : ms = (toMsg m).1 := by rw [hmEq]
      generalize_proofs hp1
      revert hp1
      rw [hmsEq]
      intro hp1
      exact hglueOut sb hp1 hp1
    · cases ms with
      | nil =>
        dsimp only
        have hlist : (toMsg m).1 = [] := by rw [hmEq]
        have hEq : ∀ (hb : (bip143EncodeOut ([], sb)).length ≤ maxLen),
            toBoundedBytes (bip143EncodeOut ([], sb)) hb =
              dom.encOut (m, bytes32EquivBitVec256 sb) := by
          intro hb
          unfold dom SingleRODomain.comapMsg bip143TwoLevelDomain
          dsimp only
          have hsb : sb = bytes32EquivBitVec256.symm (bytes32EquivBitVec256 sb) :=
            (bytes32EquivBitVec256.left_inv sb).symm
          generalize_proofs hpf
          revert hpf
          rw [hlist, ← hsb]
          intro hpf
          exact toBoundedBytes_proof_irrel _ hb hpf
        rw [hEq _]
        exact (glueRO_encOut dom hd HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux _).trans
          (glueRO_encOut dom hd HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux _).symm
      | cons o₀ rest =>
        dsimp only
        have hlist : (toMsg m).1 = o₀ :: rest := by rw [hmEq]
        have hlen_o₀ : (serializeTxOut o₀).length ≤ maxLen := by
          simp only [serializeOutputs, List.flatMap_cons, List.length_append] at hms; omega
        let p0 : BoundedBytes maxLen := toBoundedBytes (serializeTxOut o₀) hlen_o₀
        have hn1 : ¬ dom.isKdfSalt p0 := by
          rintro ⟨x, hx⟩; dsimp only [dom, SingleRODomain.comapMsg, bip143TwoLevelDomain, p0] at hx
          exact serializeTxOut_ne_kdfSaltPreimage o₀ x (toBoundedBytes_injective _ _ hx).symm
        have hn2 : ¬ dom.isKdfMask p0 := by
          rintro ⟨x, hx⟩; dsimp only [dom, SingleRODomain.comapMsg, bip143TwoLevelDomain, p0] at hx
          exact serializeTxOut_ne_kdfMaskPreimage o₀ x (toBoundedBytes_injective _ _ hx).symm
        have hn4 : ¬ dom.isSig p0 := by
          rintro ⟨x, hx⟩; dsimp only [dom, SingleRODomain.comapMsg, bip143TwoLevelDomain, p0] at hx
          exact serializeTxOut_ne_bip143EncodeSig_of_spk_le ctx o₀
            (hmSpk o₀ (by rw [hlist]; simp)) _ (toBoundedBytes_injective _ _ hx).symm
        by_cases h3 : dom.isOut p0
        · obtain ⟨x, hx⟩ := h3
          exact (hx ▸ glueRO_encOut dom hd HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux x).trans
            (hx ▸ glueRO_encOut dom hd HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux x).symm
        · exact (glueRO_other dom HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux p0 hn1 hn2 h3 hn4).trans
            (glueRO_other dom HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux p0 hn1 hn2 h3 hn4).symm
    · rfl
  have houtEq :
      bip143GeneralOutputsHash (glueRO dom HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux) (toMsg m) s v =
      bip143GeneralOutputsHash (glueRO dom HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux) (toMsg m) s v :=
    houtEqBytes (bytes32EquivBitVec256.symm s)
  have hpreEq : ∀ (oh : Bytes32) (lt32 : UInt32)
      (hpl₁ hpl₂ : (bip143GeneralPreimage ctx i oh lt32 v).length ≤ maxLen),
      glueRO dom HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux (toBoundedBytes (bip143GeneralPreimage ctx i oh lt32 v) hpl₁) =
      glueRO dom HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux (toBoundedBytes (bip143GeneralPreimage ctx i oh lt32 v) hpl₂) := by
    intro oh lt32 hpl₁ hpl₂
    rw [toBoundedBytes_proof_irrel _ hpl₁ hpl₂]
    let pPre : BoundedBytes maxLen := toBoundedBytes (bip143GeneralPreimage ctx i oh lt32 v) hpl₂
    have hdisj := bip143GeneralPreimage_nonAll_disjoint ctx hseq i oh lt32 v hvne
    have hn1 : ¬ dom.isKdfSalt pPre := by
      rintro ⟨x, hx⟩; dsimp only [dom, SingleRODomain.comapMsg, bip143TwoLevelDomain, pPre] at hx
      exact hdisj.1 x (toBoundedBytes_injective _ _ hx).symm
    have hn2 : ¬ dom.isKdfMask pPre := by
      rintro ⟨x, hx⟩; dsimp only [dom, SingleRODomain.comapMsg, bip143TwoLevelDomain, pPre] at hx
      exact hdisj.2.1 x (toBoundedBytes_injective _ _ hx).symm
    have hn3 : ¬ dom.isOut pPre := by
      rintro ⟨x, hx⟩; dsimp only [dom, SingleRODomain.comapMsg, bip143TwoLevelDomain, pPre] at hx
      exact hdisj.2.2.2.1 _ (toBoundedBytes_injective _ _ hx).symm
    have hn4 : ¬ dom.isSig pPre := by
      rintro ⟨x, hx⟩; dsimp only [dom, SingleRODomain.comapMsg, bip143TwoLevelDomain, pPre] at hx
      exact hdisj.2.2.2.2 _ (toBoundedBytes_injective _ _ hx).symm
    exact (glueRO_other dom HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux pPre hn1 hn2 hn3 hn4).trans
      (glueRO_other dom HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux pPre hn1 hn2 hn3 hn4).symm
  unfold bip143NonAllRawDigest
  dsimp only
  generalize_proofs hpf1 hpf2
  revert hpf1
  rw [houtEq]
  intro hpf1
  exact congrArg bytes32EquivFin256 (hpreEq _ _ hpf1 hpf2)

/-- Parallel `comapMsg` independence lemma for Normal (`fresh`) mode under `glueROFresh`. -/
theorem bip143NonAllZModDigest_glueROFresh_comap_indep {M : Type} {d maxLen : Nat}
    (ctx : Bip143VaultContext d)
    (hKdfBound : 40 ≤ maxLen)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxLen)
    (hseq : (ctx.sequence.toNat / 256) % 256 ≠ 0)
    (hht : ctx.hashType = 1)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M)
    (hmSpk : ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (s : BitVec 256) (lt : BitVec 32) (i : Fin d) (v : Fin 256) (hv : v ≠ 1)
    (Hkdf₁ Hkdf₂ : Bytes32 × UInt64 → BitVec 256)
    (Hout : BoundedBytes maxLen → Bytes32)
    (Hsig₁ Hsig₂ : BoundedBytes maxLen → Fin (2 ^ 256))
    (Haux : BoundedBytes maxLen → Bytes32) :
    let dom := (bip143FreshDomain ctx hKdfBound hSigBound).comapMsg toMsg
    bip143NonAllZModDigest ctx hSigBound
      (glueROFresh dom Hkdf₁ Hout Hsig₁ Haux) (toMsg m) s lt i v =
    bip143NonAllZModDigest ctx hSigBound
      (glueROFresh dom Hkdf₂ Hout Hsig₂ Haux) (toMsg m) s lt i v := by
  intro dom
  apply congrArg secp256k1ZModReduction.reduce
  have hdBase : (bip143FreshDomain ctx hKdfBound hSigBound).RoleDisjoint :=
    bip143FreshDomain_roleDisjoint ctx hKdfBound hSigBound hseq
  have hd : dom.RoleDisjoint :=
    SingleROFreshDomain.comapMsg_roleDisjoint _ toMsg hdBase
  have hvne : UInt32.ofNat v.val ≠ ctx.hashType := by
    rw [hht]; intro h
    have hnat := congrArg UInt32.toNat h
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : v.val < 2 ^ 32)] at hnat
    have h1 : (1 : UInt32).toNat = 1 := rfl
    exact hv (Fin.ext (by omega))
  have hglueOut : ∀ (sb : Bytes32)
      (hb₁ hb₂ : (bip143EncodeOut ((toMsg m).1, sb)).length ≤ maxLen),
      glueROFresh dom Hkdf₁ Hout Hsig₁ Haux
        (toBoundedBytes (bip143EncodeOut ((toMsg m).1, sb)) hb₁) =
      glueROFresh dom Hkdf₂ Hout Hsig₂ Haux
        (toBoundedBytes (bip143EncodeOut ((toMsg m).1, sb)) hb₂) := by
    intro sb hb₁ hb₂
    rw [toBoundedBytes_proof_irrel _ hb₁ hb₂]
    have hEq : toBoundedBytes (bip143EncodeOut ((toMsg m).1, sb)) hb₂ =
        dom.encOut (m, bytes32EquivBitVec256 sb) := by
      unfold dom SingleROFreshDomain.comapMsg bip143FreshDomain
      dsimp only
      have hsb : sb = bytes32EquivBitVec256.symm (bytes32EquivBitVec256 sb) :=
        (bytes32EquivBitVec256.left_inv sb).symm
      generalize_proofs hpf
      revert hpf
      rw [← hsb]
      intro hpf
      exact toBoundedBytes_proof_irrel _ hb₂ hpf
    rw [hEq]
    exact (glueROFresh_encOut dom hd Hkdf₁ Hout Hsig₁ Haux _).trans
      (glueROFresh_encOut dom hd Hkdf₂ Hout Hsig₂ Haux _).symm
  have houtEqBytes : ∀ (sb : Bytes32),
      bip143GeneralOutputsHashBytes (glueROFresh dom Hkdf₁ Hout Hsig₁ Haux) (toMsg m) sb v =
      bip143GeneralOutputsHashBytes (glueROFresh dom Hkdf₂ Hout Hsig₂ Haux) (toMsg m) sb v := by
    intro sb
    generalize hmEq : toMsg m = mB
    rcases mB with ⟨ms, hms⟩
    unfold bip143GeneralOutputsHashBytes
    dsimp only
    split_ifs with hb1 hb2
    · have hmsEq : ms = (toMsg m).1 := by rw [hmEq]
      generalize_proofs hp1
      revert hp1
      rw [hmsEq]
      intro hp1
      exact hglueOut sb hp1 hp1
    · cases ms with
      | nil =>
        dsimp only
        have hlist : (toMsg m).1 = [] := by rw [hmEq]
        have hEq : ∀ (hb : (bip143EncodeOut ([], sb)).length ≤ maxLen),
            toBoundedBytes (bip143EncodeOut ([], sb)) hb =
              dom.encOut (m, bytes32EquivBitVec256 sb) := by
          intro hb
          unfold dom SingleROFreshDomain.comapMsg bip143FreshDomain
          dsimp only
          have hsb : sb = bytes32EquivBitVec256.symm (bytes32EquivBitVec256 sb) :=
            (bytes32EquivBitVec256.left_inv sb).symm
          generalize_proofs hpf
          revert hpf
          rw [hlist, ← hsb]
          intro hpf
          exact toBoundedBytes_proof_irrel _ hb hpf
        rw [hEq _]
        exact (glueROFresh_encOut dom hd Hkdf₁ Hout Hsig₁ Haux _).trans
          (glueROFresh_encOut dom hd Hkdf₂ Hout Hsig₂ Haux _).symm
      | cons o₀ rest =>
        dsimp only
        have hlist : (toMsg m).1 = o₀ :: rest := by rw [hmEq]
        have hlen_o₀ : (serializeTxOut o₀).length ≤ maxLen := by
          simp only [serializeOutputs, List.flatMap_cons, List.length_append] at hms; omega
        let p0 : BoundedBytes maxLen := toBoundedBytes (serializeTxOut o₀) hlen_o₀
        have hn1 : ¬ dom.isKdf p0 := by
          rintro ⟨x, hx⟩; dsimp only [dom, SingleROFreshDomain.comapMsg, bip143FreshDomain, p0] at hx
          exact serializeTxOut_ne_kdfFreshPreimage_of_spk_ne o₀
            (hmSpk o₀ (by rw [hlist]; simp)).2 x (toBoundedBytes_injective _ _ hx).symm
        have hn3 : ¬ dom.isSig p0 := by
          rintro ⟨x, hx⟩; dsimp only [dom, SingleROFreshDomain.comapMsg, bip143FreshDomain, p0] at hx
          exact serializeTxOut_ne_bip143EncodeSig_of_spk_le ctx o₀
            (hmSpk o₀ (by rw [hlist]; simp)).1 _ (toBoundedBytes_injective _ _ hx).symm
        by_cases h2 : dom.isOut p0
        · obtain ⟨x, hx⟩ := h2
          exact (hx ▸ glueROFresh_encOut dom hd Hkdf₁ Hout Hsig₁ Haux x).trans
            (hx ▸ glueROFresh_encOut dom hd Hkdf₂ Hout Hsig₂ Haux x).symm
        · exact (glueROFresh_other dom Hkdf₁ Hout Hsig₁ Haux p0 hn1 h2 hn3).trans
            (glueROFresh_other dom Hkdf₂ Hout Hsig₂ Haux p0 hn1 h2 hn3).symm
    · rfl
  have houtEq :
      bip143GeneralOutputsHash (glueROFresh dom Hkdf₁ Hout Hsig₁ Haux) (toMsg m) s v =
      bip143GeneralOutputsHash (glueROFresh dom Hkdf₂ Hout Hsig₂ Haux) (toMsg m) s v :=
    houtEqBytes (bytes32EquivBitVec256.symm s)
  have hpreEq : ∀ (oh : Bytes32) (lt32 : UInt32)
      (hpl₁ hpl₂ : (bip143GeneralPreimage ctx i oh lt32 v).length ≤ maxLen),
      glueROFresh dom Hkdf₁ Hout Hsig₁ Haux (toBoundedBytes (bip143GeneralPreimage ctx i oh lt32 v) hpl₁) =
      glueROFresh dom Hkdf₂ Hout Hsig₂ Haux (toBoundedBytes (bip143GeneralPreimage ctx i oh lt32 v) hpl₂) := by
    intro oh lt32 hpl₁ hpl₂
    rw [toBoundedBytes_proof_irrel _ hpl₁ hpl₂]
    let pPre : BoundedBytes maxLen := toBoundedBytes (bip143GeneralPreimage ctx i oh lt32 v) hpl₂
    have hdisj := bip143GeneralPreimage_nonAll_disjoint ctx hseq i oh lt32 v hvne
    have hn1 : ¬ dom.isKdf pPre := by
      rintro ⟨x, hx⟩; dsimp only [dom, SingleROFreshDomain.comapMsg, bip143FreshDomain, pPre] at hx
      exact hdisj.2.2.1 x (toBoundedBytes_injective _ _ hx).symm
    have hn2 : ¬ dom.isOut pPre := by
      rintro ⟨x, hx⟩; dsimp only [dom, SingleROFreshDomain.comapMsg, bip143FreshDomain, pPre] at hx
      exact hdisj.2.2.2.1 _ (toBoundedBytes_injective _ _ hx).symm
    have hn3 : ¬ dom.isSig pPre := by
      rintro ⟨x, hx⟩; dsimp only [dom, SingleROFreshDomain.comapMsg, bip143FreshDomain, pPre] at hx
      exact hdisj.2.2.2.2 _ (toBoundedBytes_injective _ _ hx).symm
    exact (glueROFresh_other dom Hkdf₁ Hout Hsig₁ Haux pPre hn1 hn2 hn3).trans
      (glueROFresh_other dom Hkdf₂ Hout Hsig₂ Haux pPre hn1 hn2 hn3).symm
  unfold bip143NonAllRawDigest
  dsimp only
  generalize_proofs hpf1 hpf2
  revert hpf1
  rw [houtEq]
  intro hpf1
  exact congrArg bytes32EquivFin256 (hpreEq _ _ hpf1 hpf2)

/-- If every public key's two-level domain is `RoleDisjoint`, `prRoleOverlap = 0`. -/
theorem prRoleOverlap_eq_zero_of_forall {X V K P N S_sig M S L G Seed KdfIdx RawPreimage Scalar : Type}
    {t d : Nat} [Fintype X] [DecidableEq X] [SampleableType V]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (dom : P → SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (hdisj : ∀ pk, (dom pk).RoleDisjoint) :
    prRoleOverlap c dom = 0 := by
  unfold prRoleOverlap
  have h0 : ∀ H : X → V,
      Pr{let k ← c.base.keygen H}[¬ (dom (c.base.pk k)).RoleDisjoint] = 0 := fun H =>
    prEvent_eq_zero_of_forall_not _ _ fun k h => h (hdisj (c.base.pk k))
  have h1 : Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[¬ (dom (c.base.pk k)).RoleDisjoint] =
      prEvent (do let _ ← $ᵗ (X → V); pure False) :=
    prEvent_bind_congr' ($ᵗ (X → V)) _ _ fun H => by
      rw [h0 H]; simp
  rw [h1, OracleComp.prEvent_bind_const]; simp

/-- If every public key's fresh domain is `RoleDisjoint`, `prFreshRoleOverlap = 0`. -/
theorem prFreshRoleOverlap_eq_zero_of_forall {X V K P N S_sig M S L G Seed KdfIdx RawPreimage Scalar : Type}
    {t d : Nat} [Fintype X] [DecidableEq X] [SampleableType V]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (dom : P → SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (hdisj : ∀ pk, (dom pk).RoleDisjoint) :
    prFreshRoleOverlap c dom = 0 := by
  unfold prFreshRoleOverlap
  have h0 : ∀ H : X → V,
      Pr{let k ← c.base.keygen H}[¬ (dom (c.base.pk k)).RoleDisjoint] = 0 := fun H =>
    prEvent_eq_zero_of_forall_not _ _ fun k h => h (hdisj (c.base.pk k))
  have h1 : Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[¬ (dom (c.base.pk k)).RoleDisjoint] =
      prEvent (do let _ ← $ᵗ (X → V); pure False) :=
    prEvent_bind_congr' ($ᵗ (X → V)) _ _ fun H => by
      rw [h0 H]; simp
  rw [h1, OracleComp.prEvent_bind_const]; simp

end SingleROHelpers

/-- External Bitcoin-to-model refinement boundary remaining outside the proved single-RO
    random-oracle security theorems (`unforgeable_twoLevel_singleRO` and
    `unforgeable_fresh_singleRO`).

    Notice what is **NOT** in this structure (because it is **proved** inside the Lean kernel):
    * No `epsROM` or `εMidstate` slack: SHA-256d (and the KDF's SHA-256) is modelled as one
      public random oracle `RO : BoundedBytes maxLen → Bytes32` shared across all roles, with
      proved zero cross-role overlap (`bip143TwoLevelDomain_roleDisjoint` /
      `bip143FreshDomain_roleDisjoint`), proved KDF seed-hit and output-hash collision bounds,
      and proved mod-`secpQ` scalar-reduction bias (`secp256k1ZModReduction`).

    What remains here is solely the non-cryptographic software/consensus refinement boundary,
    identical for Normal (`fresh`) and Two-Level (`2×`) modes:
    1. **`epsCore` (Bitcoin Core P2WSH consensus refinement)**: every Bitcoin Core-accepted
       changed-payment spend of the funded witness script refines to `evalSegwitV0` under
       `CryptoSpec` with `secp256k1` parameters (`C.r.val = secpR`, `C.c = secpP - secpQ`),
       producing a valid payload passing `checkRO RO` and `HashChain` verification.
    2. **`epsImpl` (Rust signer & keygen implementation refinement)**: the concrete Rust signer
       and key generator (`crates/lygos-qsb`) execute the modelled bucketed keygen, key-retry
       checks, literal BIP-143 preimage serialization, KDF calls, and complete ordered scan. -/
structure BitcoinRefinementAssumptions (realForgeProb singleROAdv : ℝ≥0∞) where
  /-- Additive slack for Bitcoin Core P2WSH consensus refinement (0 under exact refinement). -/
  epsCore : ℝ≥0∞
  /-- Additive slack for Rust signer & keygen implementation refinement (0 under exact refinement). -/
  epsImpl : ℝ≥0∞
  /-- Refinement inequality from the real Bitcoin Core / Rust experiment to the single-RO game. -/
  refines : realForgeProb ≤ singleROAdv + epsCore + epsImpl

/-! ## 10. Generic RO-Averaging Lift (`W` → `W × Y`) for `Construction` and `Simulator` -/

section ROLift

variable {X V K P N S_sig W Y G : Type} {t : Nat}

/-- Map the leaf output of a `SimTree` without touching its query or request structure. -/
def simTreeMap {α β : Type} (f : α → β) :
    SimTree X V N S_sig t α → SimTree X V N S_sig t β
  | .done out => .done (f out)
  | .query x next => .query x fun v => simTreeMap f (next v)
  | .request i n next => .request i n fun s => simTreeMap f (next s)

theorem simTreeMap_run {α β : Type} (sch : Scheme X V K P N S_sig t) (H : X → V) (k : K)
    (f : α → β) (s : SimTree X V N S_sig t α) (τ : Requests N S_sig t) :
    (simTreeMap f s).run sch H k τ = (s.run sch H k τ).map (fun p => (f p.1, p.2)) := by
  induction s generalizing τ with
  | done out => rfl
  | query x next ih => exact ih (H x) τ
  | request i n next ih =>
    simp only [simTreeMap, SimTree.run]
    split_ifs
    · exact ih _ _
    · rfl

theorem simTreeMap_within {α β : Type} {f : α → β} {s : SimTree X V N S_sig t α} {q : Nat}
    (hw : s.Within q) : (simTreeMap f s).Within q := by
  induction hw with
  | done out q => exact .done _ _
  | query x next q _ ih => exact .query _ _ _ ih
  | request i n next q _ ih => exact .request _ _ _ _ ih

/-- Lift a `Construction` on challenge space `W` to `W × Y` where `search` ignores the auxiliary
    random-oracle component `y : Y` and `check` uses `checkY y`. -/
def roLiftConstruction (c : Construction X V K P N S_sig t W G)
    (checkY : Y → P → W → G → Bool) :
    Construction X V K P N S_sig t (W × Y) G where
  base := c.base
  search H k p := c.search H k p.1
  baseOf := c.baseOf
  check pk p g := checkY p.2 pk p.1 g
  search_sign H k p g hg := c.search_sign H k p.1 g hg

/-- Lift a simulator on `W` to `W × Y` by drawing `y ← $ᵗ Y` independently of the simulator tree
    and pairing `y` onto the leaf challenge. -/
noncomputable def roLiftSim (Y : Type) [SampleableType Y]
    (sim : Simulator X V P N S_sig t G W) :
    Simulator X V P N S_sig t G (W × Y) :=
  fun pk => do
    let y ← $ᵗ Y
    let s ← sim pk
    pure (simTreeMap (fun o => (o.1, (o.2, y))) s)

theorem roLift_simBudget (Y : Type) [SampleableType Y]
    {sim : Simulator X V P N S_sig t G W} {Qs : Nat} (hB : SimBudget sim Qs) :
    SimBudget (roLiftSim Y sim) Qs := by
  intro pk s hs
  simp only [roLiftSim, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
  obtain ⟨y, -, s0, hs0, rfl⟩ := hs
  exact simTreeMap_within (hB pk s0 hs0)

theorem roLift_successProb [SampleableType W] [SampleableType Y]
    (c : Construction X V K P N S_sig t W G) (checkY : Y → P → W → G → Bool)
    (H : X → V) (k : K) :
    successProb (roLiftConstruction c checkY) H k = successProb c H k := by
  unfold successProb roLiftConstruction
  simp only [SampleableType.uniformSample_prod_eq_bind, prEvent_norm]
  have h := prEvent_bind_bind_and ($ᵗ W) ($ᵗ Y)
    (fun w => (c.search H k w).isSome = true) (fun _ => True)
  have h1 : Pr{let _ ← $ᵗ Y}[True] = 1 := by simp
  simpa only [and_true, h1, mul_one] using h

theorem roLift_epochRatioBound [SampleableType W] [SampleableType Y]
    (c : Construction X V K P N S_sig t W G) (checkY : Y → P → W → G → Bool)
    {B : Nat} {CK : ℝ≥0∞} (h : EpochRatioBound c B CK) :
    EpochRatioBound (roLiftConstruction c checkY) B CK := by
  intro H k hk
  rw [roLift_successProb]
  exact h H k hk

theorem roLift_simulatable [SampleableType W] [SampleableType Y]
    (c : Construction X V K P N S_sig t W G) (checkY : Y → P → W → G → Bool)
    {sim : Simulator X V P N S_sig t G W} {Γ : ℝ≥0∞}
    (hsim : SimulatableOnKeygen c sim Γ) :
    SimulatableOnKeygen (roLiftConstruction c checkY) (roLiftSim Y sim) Γ := by
  refine ⟨?_, ?_⟩
  · intro H k hk s hs
    simp only [roLiftSim, roLiftConstruction, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨y, -, s0, hs0, rfl⟩ := hs
    obtain ⟨g, w, hrun⟩ := hsim.1 H k hk s0 hs0
    refine ⟨g, (w, y), ?_⟩
    dsimp only [roLiftConstruction, Construction.full]
    rw [simTreeMap_run, hrun]
    rfl
  · intro H k hk E
    rw [roLift_successProb]
    have hL :
        Pr{let p ← $ᵗ (W × Y)}[
            ∃ g, (roLiftConstruction c checkY).search H k p = some g ∧ (g, p) ∈ E] =
        Pr{let y ← $ᵗ Y; let w ← $ᵗ W}[
            ∃ g, c.search H k w = some g ∧ (g, (w, y)) ∈ E] := by
      simp only [roLiftConstruction, SampleableType.uniformSample_prod_eq_bind, prEvent_norm]
      exact pr_swap ($ᵗ W) ($ᵗ Y) (fun w y => ∃ g, c.search H k w = some g ∧ (g, (w, y)) ∈ E)
    have hR :
        Pr{let s ← roLiftSim Y sim ((roLiftConstruction c checkY).base.pk k)}[
            ∃ o ∈ (roLiftConstruction c checkY).simOut H k s, o ∈ E] =
        Pr{let y ← $ᵗ Y; let s0 ← sim (c.base.pk k)}[
            ∃ o ∈ c.simOut H k s0, (o.1, (o.2, y)) ∈ E] := by
      simp only [roLiftSim, roLiftConstruction, Construction.simOut, prEvent_norm]
      refine prEvent_bind_congr' ($ᵗ Y) _ _ fun y => ?_
      have hiff : ∀ s0 : SimTree X V N S_sig t (G × W),
          (∃ o ∈ ((simTreeMap (fun o : G × W => (o.1, (o.2, y))) s0).run c.base H k
              Requests.empty).map Prod.fst, o ∈ E) ↔
          (∃ o ∈ (s0.run c.base H k Requests.empty).map Prod.fst, (o.1, (o.2, y)) ∈ E) := by
        intro s0
        rw [simTreeMap_run]
        cases h : s0.run c.base H k Requests.empty <;> simp
      simp only [hiff]
    rw [hL, hR]
    simpa only [prEvent_norm] using prEvent_bind_le_const_mul ($ᵗ Y)
      (fun y => do let w ← $ᵗ W; pure (∃ g, c.search H k w = some g ∧ (g, (w, y)) ∈ E))
      (fun y => do let s0 ← sim (c.base.pk k); pure (∃ o ∈ c.simOut H k s0, (o.1, (o.2, y)) ∈ E))
      (Γ * successProb c H k)
      (fun y _ => by
        simpa only [prEvent_norm, Set.mem_ofPred_eq] using
          hsim.2 H k hk {o : G × W | (o.1, (o.2, y)) ∈ E})

end ROLift

end Introspection.Script.TwoLevel.Locks
