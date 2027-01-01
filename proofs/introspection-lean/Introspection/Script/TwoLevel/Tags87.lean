import Introspection.Script.TwoLevel.LockCommon
import Introspection.Script.TwoLevel.Sha256RO
import Introspection.Script.TwoLevel.ConcreteRefinement
import PQSB.MultiPins84
import PQSB.Script.Tag87Main

/-! Concrete specialization of the generic two-level signing theorem
    (`Introspection.Script.TwoLevel.Main`), the public SHA-256 ROM reduction (`Sha256RO`), and
    the zero-free-epsilon concrete refinement framework (`ConcreteRefinement`) to High-Security
    Lock (`tags-87`, `opt-87-1b-n84-d6d0`):
    - Single-bank pool of `N = 84` commitments;
    - `h = 9` star-topology gates `(D_i, D_9)` (`d = 10` BIP-143 sighash suffixes);
    - `c = 5` deferred post-tags (`[P2(0,1), F3sf(2,3,4), F21(5,6,7), F1(8)]`), `t = 14`
      base-signature components (`9` depth-0 gate openings + `5` depth-1 `SHA256` tag inputs
      under `HASH160`);
    - Window profile `D = tag87D87 = tags87D87 = [58, 59, 59, 59, 59, 59, 57, 59, 59]` and
      arrangement cutoff `μ = 1`.

    ## Security Bounds Proved Unconditionally (zero `sorry`, zero `native_decide`, zero axioms)
    1. **Bucketed keygen (`bucketSpan 84 > 2^247`):** independent uniform bucketed key generation
       (`bucketedSecrets 84`) guaranteeing full `IsSeparated 84` (hence distinct low-S scalars
       `s a ≠ ± s b`) and `HashChain` base advantage `hashChainBaseBound 84 q`.
    2. **Unconditional per-key success bound (`tags87_successProb_le_pMax`):** for *every* oracle
       `H` and *every* key `k`, `successProb ≤ tags87RawP < tags87PMax`
       (`3579517 / (10^6 · 2^32) < 2^(-30.160)`).
    3. **Tight `EpochRatioBound` directly from `PQSB.TwoLevelParams` certificates:**
       - at shipping width `B = 2^28`: `C = 10772 / 10000` (`< 0.108` bits, via
         `PQSB.tags87_twoLevel_ratio_valid_B28_le`),
       - at comparison width `B = 2^24`: `C = 10048 / 10000` (`< 0.007` bits, via
         `PQSB.tags87_twoLevel_ratio_valid_B24_le`).
    4. **Forger bound (`tags87_forgerBound`):** `ForgerBoundOnKeygen` instantiating the
       **unconditional all-18-key** `OP_SIZE OP_PICK` star-topology bound
       `tags87Alpha = tag87AllKeysNum / secpQ^10 < 2^(-82.183)` (via `tag87AllKeys_target_82`
       and `star9_allkeys_tags87_secp`, eliminating forward-hashed openings via
       `PQSB.isTag87Arrangement_iff_union`). The tighter matched-key reference constant
       `tags87MatchedAlpha = arrNum 1 tags87D87Sorted / secpQ^10 < 2^(-86.994)` (when every gate
       hits its matched key `B_i`) is also certified (`tags87MatchedAlpha_bits`); all
       unconditional script-sound headline theorems instantiate the honest all-18-key bound
       `tags87Alpha < 2^(-82.183)`.
    5. **Single-bank search simulator (`tags87_simulatable`, `tags87_simBudget`):**
       `SimulatableOnKeygen` with exact `Γ = secpQ / (secpQ - 18)` (`keyRetryGamma 9`, exact
       single-bank bijection with no factor of `2`) and `Qs = 0`.
    6. **Script soundness bridges (`tags87_script_soundness_bridge`,
       `tags87_evalSegwit_to_verifyWith`):** connect `evalSegwitV0` on `PQSB.Script.tag87Script`
       (with zero `[64..=73]` DER dead-zone hits) directly to `PQSB.IsTag87Arrangement 84` and
       full `verifyWith`.
    7. **Headline corollaries:** Layer-1 `unforgeable_twoLevel_tags87_B28` / `_B24` (plus
       capped-try and strong changed-label versions), public SHA-256 ROM
       `unforgeable_twoLevel_tags87_sha256RO_B28` / `_B24`,
       `unforgeable_twoLevel_tags87_bitcoin_B28` / `_B24`,
       `unforgeable_fresh_tags87_sha256RO` / `_bitcoin`, and zero-free-epsilon concrete
       refinement `unforgeable_twoLevel_tags87_concrete_B28` / `_B24` and
       `unforgeable_fresh_tags87_concrete` (with explicit `Sha256OutTree` non-ALL hub/gate
       mod-`secpQ` collision term `(2 * nColl.choose 2) / 2^256`). -/

namespace Introspection.Script.TwoLevel.Tags87
open OracleComp OracleSpec Malleable Introspection.Script Introspection.Script.TwoLevel
open Introspection.Script.TwoLevel.Locks
open Introspection.Script.TwoLevel.ConcreteRefinement
open Finset
open scoped ENNReal

set_option linter.concreteInstances false
set_option linter.constructorNameAsVariable false

/-! ## 1. Lock Constants, Bucket Span, and Annulus Nonemptiness -/

/-- Kernel-checked bucket span positivity and bit bound (`bucketSpan 84 > 2^247`). -/
theorem tags87_bucketSpan_pos : 0 < bucketSpan 84 := by decide +kernel
theorem tags87_bucketSpan_gt_pow2 : 2 ^ 247 < bucketSpan 84 := by decide +kernel

instance instNeZeroTags87BucketSpan : NeZero (bucketSpan 84) := ⟨tags87_bucketSpan_pos.ne'⟩

theorem tag87D87_eq_tags87D87 : PQSB.Script.tag87D87 = PQSB.tags87D87 :=
  funext fun i => by fin_cases i <;> rfl

theorem tags87_D_le_59 (i : Fin 9) : PQSB.tags87D87 i ≤ 59 := by
  fin_cases i <;> decide

theorem tags87_D_ge_29 (i : Fin 9) : 29 ≤ PQSB.tags87D87 i := by
  fin_cases i <;> decide

theorem tags87_2h_lt_secpQ : 2 * 9 < PQSB.secpQ := by decide +kernel

/-- Reduced 24-bit locktime index embedding `Fin (2^24) ↪ BitVec 32` (`j ↦ BitVec.ofNat 32 j`)
    for the `B = 2^24` comparison epoch of `tags-87`. -/
def locktimeIdx24 : Fin (2 ^ 24) ↪ BitVec 32 where
  toFun j := BitVec.ofNat 32 j.val
  inj' i j h := by
    have hv := congrArg BitVec.toNat h
    have hi : i.val < 2 ^ 32 := lt_trans i.isLt (by norm_num)
    have hj : j.val < 2 ^ 32 := lt_trans j.isLt (by norm_num)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
    exact Fin.ext hv

/-- Exact unconditional all-18-key forgery bound for `tags-87`:
    `α = tag87AllKeysNum / secpQ^10 < 2^(-82.183)` (covering all 18 pubkeys `{A_0..8, B_0..8}`
    at every gate and all 256 sighash types). Instantiated in all script-sound headline
    theorems below. -/
noncomputable def tags87Alpha : ℝ≥0∞ :=
  (PQSB.Script.tag87AllKeysNum : ℝ≥0∞) / ((PQSB.secpQ ^ 10 : ℕ) : ℝ≥0∞)

/-- Kernel-checked bit-security certificate for `tags87Alpha`: `α_ℚ^1000 * 2^82183 < 1`. -/
theorem tags87Alpha_bits :
    ((PQSB.Script.tag87AllKeysNum : ℚ) / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 82183 < 1 := by
  rw [← Nat.cast_pow]
  exact PQSB.ratio_pow_lt_one (pow_pos PQSB.secpQ_pos 10) PQSB.Script.tag87AllKeys_target_82

/-- Matched-key star-topology reference constant for `tags-87` (when every gate hits `B_i`):
    `α_matched = arrNum 1 tags87D87Sorted / secpQ^10 < 2^(-86.994)`.
    Certified for reference; all unconditional script-sound headline theorems below instantiate
    the honest all-18-key bound `tags87Alpha` (`< 2^(-82.183)`). -/
noncomputable def tags87MatchedAlpha : ℝ≥0∞ :=
  (PQSB.arrNum 1 PQSB.tags87D87Sorted : ℝ≥0∞) / ((PQSB.secpQ ^ 10 : ℕ) : ℝ≥0∞)

/-- Kernel-checked bit-security certificate for `tags87MatchedAlpha`: `α_ℚ^1000 * 2^86994 < 1`. -/
theorem tags87MatchedAlpha_bits :
    ((PQSB.arrNum 1 PQSB.tags87D87Sorted : ℚ) / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86994 < 1 := by
  rw [← Nat.cast_pow]
  exact PQSB.ratio_pow_lt_one (pow_pos PQSB.secpQ_pos 10) PQSB.tags87_target_87.1

/-- Exact RO-averaged unconditional all-18-key forgery bound for `tags-87` (ZERO `hdiff`):
    `α_RO = tag87AllKeysRONum / secpQ^19 < 2^(-86.8543)` (`+4.671` b free over `2^(-82.183)`!). -/
noncomputable def tags87AlphaRO : ℝ≥0∞ :=
  (PQSB.Script.tag87AllKeysRONum : ℝ≥0∞) / ((PQSB.secpQ ^ 19 : ℕ) : ℝ≥0∞)

/-- Kernel-checked bit-security certificates for `tags87AlphaRO`:
    `< 2^(-86.854)` (`1000`-th power) and `< 2^(-86.8543)` (`10000`-th power). -/
theorem tags87AlphaRO_bits :
    ((PQSB.Script.tag87AllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ 1000 * 2 ^ 86854 < 1 ∧
    ((PQSB.Script.tag87AllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ 10000 * 2 ^ 868543 < 1 :=
  PQSB.Script.tag87AllKeysRO_ratio_lt

private theorem tags87PMax_nonneg : (0 : ℚ) ≤ PQSB.tags87PMax := by
  unfold PQSB.tags87PMax; norm_num

private theorem tags87PMax_lt_one : PQSB.tags87PMax < 1 := by
  unfold PQSB.tags87PMax; norm_num

private theorem tags87ValidPMax_nonneg : (0 : ℚ) ≤ PQSB.tags87ValidPMax := by
  unfold PQSB.tags87ValidPMax; norm_num

private theorem tags87ValidPMax_lt_one : PQSB.tags87ValidPMax < 1 := by
  unfold PQSB.tags87ValidPMax; norm_num

/-- Each position's exact-length annulus `W_{L_i} \ W_{L'_i}` for `tags-87` is nonempty. -/
theorem tags87_annulus_nonempty (i : Fin 9) :
    (annulus PQSB.secpQ (PQSB.Lmax (PQSB.tags87D87 i - 29))
      (PQSB.Lmax (PQSB.tags87D87 i - 28))).Nonempty := by
  rw [← card_pos]
  rw [card_annulus (PQSB.two_Lmax_lt_secpQ (tags87_D_le_59 i))
    (PQSB.Lmax_mono (by have := tags87_D_ge_29 i; omega))]
  fin_cases i <;> decide +kernel

/-- Annulus subtype at position `i : Fin 9` for `tags-87`. -/
abbrev Tags87Ann (i : Fin 9) : Type :=
  {w : ZMod PQSB.secpQ //
    w ∈ annulus PQSB.secpQ (PQSB.Lmax (PQSB.tags87D87 i - 29))
          (PQSB.Lmax (PQSB.tags87D87 i - 28))}

noncomputable instance instSampleableTags87Ann (i : Fin 9) : SampleableType (Tags87Ann i) :=
  letI : Nonempty (Tags87Ann i) :=
    ⟨⟨(tags87_annulus_nonempty i).choose, (tags87_annulus_nonempty i).choose_spec⟩⟩
  SampleableType.ofFintype (Tags87Ann i)

/-- Any `IsSeparated N` scalar pool has pairwise distinct low-S scalars (`s a ≠ s b ∧ s a ≠ -s b`). -/
theorem isSeparated_distinct {N : ℕ} {s : Fin N → ZMod PQSB.secpQ}
    (hsep : IsSeparated N s) : ∀ a b : Fin N, a ≠ b → s a ≠ s b ∧ s a ≠ -s b := by
  have h1w : (1 : ZMod PQSB.secpQ) ∈ PQSB.window PQSB.secpQ segwitLMax := by
    rw [PQSB.mem_window]
    exact ⟨1, le_rfl, segwitLMax_pos, Or.inl (by simp)⟩
  intro a b hab
  have hdisj := hsep.2.2 a b hab
  refine ⟨fun hEq => ?_, fun hNeg => ?_⟩
  · have ha : (1 : ZMod PQSB.secpQ) + s a ∈ PQSB.accSet PQSB.secpQ segwitLMax (s a) :=
      mem_union_right _ (mem_image.mpr ⟨1, h1w, rfl⟩)
    have hb : (1 : ZMod PQSB.secpQ) + s a ∈ PQSB.accSet PQSB.secpQ segwitLMax (s b) := by
      rw [hEq]; exact mem_union_right _ (mem_image.mpr ⟨1, h1w, rfl⟩)
    exact disjoint_left.mp hdisj ha hb
  · have ha : (1 : ZMod PQSB.secpQ) + s a ∈ PQSB.accSet PQSB.secpQ segwitLMax (s a) :=
      mem_union_right _ (mem_image.mpr ⟨1, h1w, rfl⟩)
    have hb : (1 : ZMod PQSB.secpQ) + s a ∈ PQSB.accSet PQSB.secpQ segwitLMax (s b) := by
      rw [hNeg, ← sub_eq_add_neg]
      exact mem_union_left _ (mem_image.mpr ⟨1, h1w, rfl⟩)
    exact disjoint_left.mp hdisj ha hb

/-! ## 2. Star-Topology Difference Geometry (`(z_i, z_9)`) and Pool Rule (`μ = 1`) -/

section StarDiffs9

variable [Fact PQSB.secpQ.Prime]

/-- Star-topology gate difference `2 * (z_9 - z_i)` for `i : Fin 9`. -/
def starDAt9 (z : Fin 10 → ZMod PQSB.secpQ) (i : Fin 9) : ZMod PQSB.secpQ :=
  2 * (z (Fin.last 9) - z i.castSucc)

/-- Split `z : Fin 10 → ZMod secpQ` into `(z_9, starDAt9 z)`. -/
def starDiffs9 (z : Fin 10 → ZMod PQSB.secpQ) : ZMod PQSB.secpQ × (Fin 9 → ZMod PQSB.secpQ) :=
  (z (Fin.last 9), starDAt9 z)

/-- Explicit inverse of `starDiffs9`: reconstructs `z_i = z_9 - 2⁻¹ * d_i` and `z_9 = zHub`. -/
def starDiffsInv9 (p : ZMod PQSB.secpQ × (Fin 9 → ZMod PQSB.secpQ)) : Fin 10 → ZMod PQSB.secpQ :=
  Fin.snoc (fun i : Fin 9 => p.1 - (2 : ZMod PQSB.secpQ)⁻¹ * p.2 i) p.1

theorem starDiffs9_starDiffsInv9 (p : ZMod PQSB.secpQ × (Fin 9 → ZMod PQSB.secpQ)) :
    starDiffs9 (starDiffsInv9 p) = p := by
  have h2 : (2 : ZMod PQSB.secpQ) ≠ 0 := PQSB.two_ne_zero_zmod PQSB.secpQ_ne_two
  rcases p with ⟨zHub, d⟩
  unfold starDiffs9 starDiffsInv9
  dsimp only
  refine Prod.ext ?_ (funext fun i => ?_)
  · dsimp only; exact Fin.snoc_last _ _
  · dsimp only [starDAt9]
    rw [Fin.snoc_last, Fin.snoc_castSucc]
    have hsub : zHub - (zHub - (2 : ZMod PQSB.secpQ)⁻¹ * d i) = (2 : ZMod PQSB.secpQ)⁻¹ * d i := by ring
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]

theorem starDiffsInv9_starDiffs9 (z : Fin 10 → ZMod PQSB.secpQ) :
    starDiffsInv9 (starDiffs9 z) = z := by
  have h2 : (2 : ZMod PQSB.secpQ) ≠ 0 := PQSB.two_ne_zero_zmod PQSB.secpQ_ne_two
  funext k
  refine Fin.lastCases ?_ ?_ k
  · exact Fin.snoc_last _ _
  · intro i
    unfold starDiffsInv9 starDiffs9 starDAt9
    rw [Fin.snoc_castSucc]
    rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    ring

/-- Explicit equivalence `(Fin 10 → ZMod secpQ) ≃ ZMod secpQ × (Fin 9 → ZMod secpQ)`. -/
def starDiffsEquiv9 :
    (Fin 10 → ZMod PQSB.secpQ) ≃ ZMod PQSB.secpQ × (Fin 9 → ZMod PQSB.secpQ) where
  toFun := starDiffs9
  invFun := starDiffsInv9
  left_inv := starDiffsInv9_starDiffs9
  right_inv := starDiffs9_starDiffsInv9

open scoped Classical in
theorem card_starDAt9_mem (S : Finset (Fin 9 → ZMod PQSB.secpQ)) :
    (univ.filter fun z : Fin 10 → ZMod PQSB.secpQ => starDAt9 z ∈ S).card =
      PQSB.secpQ * S.card := by
  have hbij : (univ.filter fun z : Fin 10 → ZMod PQSB.secpQ => starDAt9 z ∈ S).card =
      (univ.filter fun p : ZMod PQSB.secpQ × (Fin 9 → ZMod PQSB.secpQ) => p.2 ∈ S).card :=
    card_bijective starDiffsEquiv9 starDiffsEquiv9.bijective fun z => by
      simp [starDiffsEquiv9, starDiffs9]
  rw [hbij]
  have heq : (univ.filter fun p : ZMod PQSB.secpQ × (Fin 9 → ZMod PQSB.secpQ) => p.2 ∈ S) =
      (univ : Finset (ZMod PQSB.secpQ)) ×ˢ S := by
    ext ⟨a, b⟩; simp
  rw [heq, card_product, card_univ, ZMod.card]

/-- Star-topology ECDSA key-retry non-degeneracy (`A_i ≠ 0 ∧ B_i ≠ 0` at every gate `i : Fin 9`):
    rules out the two forbidden values of `(z_i, z_9)` where `A_i = 0` or `B_i = 0`. -/
def starKeysNonDegen9 {N : ℕ} (z : Fin 10 → ZMod PQSB.secpQ)
    (s : Fin N → ZMod PQSB.secpQ) (es : Fin 9 → Fin N) : Prop :=
  ∀ i : Fin 9,
    let e := signerSign (starDAt9 z i) (s (es i))
    z i.castSucc ≠ e * s (es i) * (2 : ZMod PQSB.secpQ)⁻¹ ∧
    z (Fin.last 9) ≠ -(e * s (es i) * (2 : ZMod PQSB.secpQ)⁻¹)

instance {N : ℕ} (z : Fin 10 → ZMod PQSB.secpQ)
    (s : Fin N → ZMod PQSB.secpQ) (es : Fin 9 → Fin N) :
    Decidable (starKeysNonDegen9 z s es) := by
  unfold starKeysNonDegen9; infer_instance

/-- For any fixed star difference vector `d : Fin 9 → ZMod secpQ` and assignment `es`, at most
    `18` choices of the hub digest `zHub` fail `starKeysNonDegen9`, so at least `secpQ - 18`
    choices succeed. -/
theorem card_starKeysNonDegen9_zHub_ge {N : ℕ} (s : Fin N → ZMod PQSB.secpQ)
    (es : Fin 9 → Fin N) (d : Fin 9 → ZMod PQSB.secpQ) :
    PQSB.secpQ - 2 * 9 ≤
      (univ.filter fun zHub : ZMod PQSB.secpQ =>
        starKeysNonDegen9 (starDiffsInv9 (zHub, d)) s es).card := by
  let badA (i : Fin 9) : ZMod PQSB.secpQ :=
    signerSign (d i) (s (es i)) * s (es i) * (2 : ZMod PQSB.secpQ)⁻¹ +
      (2 : ZMod PQSB.secpQ)⁻¹ * d i
  let badB (i : Fin 9) : ZMod PQSB.secpQ :=
    -(signerSign (d i) (s (es i)) * s (es i) * (2 : ZMod PQSB.secpQ)⁻¹)
  let badSet : Finset (ZMod PQSB.secpQ) := univ.image badA ∪ univ.image badB
  have hbadCard : badSet.card ≤ 2 * 9 := by
    calc badSet.card
        ≤ (univ.image badA).card + (univ.image badB).card := card_union_le _ _
      _ ≤ (univ : Finset (Fin 9)).card + (univ : Finset (Fin 9)).card :=
          Nat.add_le_add card_image_le card_image_le
      _ = 2 * 9 := by simp
  have hsub : univ \ badSet ⊆
      univ.filter fun zHub : ZMod PQSB.secpQ =>
        starKeysNonDegen9 (starDiffsInv9 (zHub, d)) s es := by
    intro zHub hz
    rw [mem_sdiff] at hz
    rw [mem_filter]
    refine ⟨mem_univ _, fun i => ?_⟩
    have hdAt : starDAt9 (starDiffsInv9 (zHub, d)) i = d i :=
      congrFun (congrArg Prod.snd (starDiffs9_starDiffsInv9 (zHub, d))) i
    dsimp only [starKeysNonDegen9]
    rw [hdAt]
    simp only [starDiffsInv9, Fin.snoc_castSucc, Fin.snoc_last]
    refine ⟨fun hA => hz.2 (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, ?_⟩)),
            fun hB => hz.2 (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, ?_⟩))⟩
    · simp only [badA]; linear_combination -hA
    · simp only [badB]; exact hB.symm
  have hcardSdiff : (univ \ badSet).card = PQSB.secpQ - badSet.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
  have hle := card_le_card hsub
  rw [hcardSdiff] at hle
  omega

/-- Generic unconditional star-topology `successProb` upper bound over any candidate set
    `candSet ⊆ Fin 9 → Fin N` (requiring zero separation assumptions on `s`). -/
theorem prEvent_star9_success_le_of_candSet {N : ℕ} (D : Fin 9 → ℕ)
    (hD : ∀ i, D i ≤ 59) (hDlo : ∀ i, 29 ≤ D i)
    (candSet : Finset (Fin 9 → Fin N))
    (s : Fin N → ZMod PQSB.secpQ)
    (P : (Fin 10 → ZMod PQSB.secpQ) → Prop) [DecidablePred P]
    (hP : ∀ z, P z → ∃ es ∈ candSet,
      ∀ i : Fin 9, PQSB.DistPredExact (PQSB.Lmax (D i - 29)) (PQSB.Lmax (D i - 28))
        (starDAt9 z i) (s (es i))) :
    Pr{let z ← $ᵗ (Fin 10 → ZMod PQSB.secpQ)}[P z] ≤
      ((candSet.card * ∏ i : Fin 9, exactPosCount D i : ℕ) : ℝ≥0∞) /
        ((PQSB.secpQ ^ 9 : ℕ) : ℝ≥0∞) := by
  have hL : ∀ i, 2 * PQSB.Lmax (D i - 28) < PQSB.secpQ := fun i => PQSB.two_Lmax_lt_secpQ (hD i)
  have hle : ∀ i, PQSB.Lmax (D i - 29) ≤ PQSB.Lmax (D i - 28) := fun i =>
    PQSB.Lmax_mono (by have := hDlo i; omega)
  let diffSet : Finset (Fin 9 → ZMod PQSB.secpQ) :=
    candSet.biUnion fun es => Fintype.piFinset fun i =>
      exactAccSet PQSB.secpQ (PQSB.Lmax (D i - 29)) (PQSB.Lmax (D i - 28)) (s (es i))
  have hdiffCard : diffSet.card ≤ candSet.card * ∏ i : Fin 9, exactPosCount D i := by
    calc diffSet.card
        ≤ ∑ es ∈ candSet, (Fintype.piFinset fun i =>
            exactAccSet PQSB.secpQ (PQSB.Lmax (D i - 29)) (PQSB.Lmax (D i - 28)) (s (es i))).card :=
          card_biUnion_le
      _ ≤ ∑ _es ∈ candSet, ∏ i : Fin 9, exactPosCount D i := by
          refine sum_le_sum fun es _ => ?_
          rw [Fintype.card_piFinset]
          exact prod_le_prod fun i _ => card_exactAccSet_le (hL i) (hle i) (s (es i))
      _ = candSet.card * ∏ i : Fin 9, exactPosCount D i := by
          rw [sum_const, smul_eq_mul]
  have hsub : univ.filter P ⊆ univ.filter (fun z : Fin 10 → ZMod PQSB.secpQ =>
      starDAt9 z ∈ diffSet) := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    obtain ⟨es, hes, hdist⟩ := hP z hz
    refine mem_biUnion.mpr ⟨es, hes, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mp (hdist i)
  have hcard : (univ.filter P).card ≤ PQSB.secpQ * (candSet.card * ∏ i, exactPosCount D i) := by
    calc (univ.filter P).card
        ≤ (univ.filter fun z : Fin 10 → ZMod PQSB.secpQ => starDAt9 z ∈ diffSet).card :=
          card_le_card hsub
      _ = PQSB.secpQ * diffSet.card := card_starDAt9_mem diffSet
      _ ≤ PQSB.secpQ * (candSet.card * ∏ i, exactPosCount D i) := Nat.mul_le_mul_left _ hdiffCard
  rw [SampleableType.prEvent_uniformSample]
  have hcardDom : Fintype.card (Fin 10 → ZMod PQSB.secpQ) = PQSB.secpQ * PQSB.secpQ ^ 9 := by
    simp [pow_succ, mul_comm]
  rw [hcardDom]
  have hq0 : (PQSB.secpQ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr PQSB.secpQ_pos.ne'
  have hqtop : (PQSB.secpQ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ((univ.filter P).card : ℝ≥0∞) / ((PQSB.secpQ * PQSB.secpQ ^ 9 : ℕ) : ℝ≥0∞)
      ≤ ((PQSB.secpQ * (candSet.card * ∏ i, exactPosCount D i) : ℕ) : ℝ≥0∞) /
          ((PQSB.secpQ * PQSB.secpQ ^ 9 : ℕ) : ℝ≥0∞) := by gcongr
    _ = ((candSet.card * ∏ i, exactPosCount D i : ℕ) : ℝ≥0∞) / ((PQSB.secpQ ^ 9 : ℕ) : ℝ≥0∞) := by
        push_cast
        rw [ENNReal.mul_div_mul_left _ _ hq0 hqtop]

end StarDiffs9

/-- Public released assignment predicate for `tags-87`: sequences `es : Fin 9 → Fin 84` admitting
    `5` post-tags `ts : Fin 5 → Fin 84` with `PQSB.Tag87Accepts 84 es ts` and arrangement cutoff
    `PQSB.tag87ArrangementCount 84 (univ.image es) (univ.image ts) ≤ 1`. -/
def Tags87RelPred (es : Fin 9 → Fin 84) : Prop :=
  ∃ ts : Fin 5 → Fin 84,
    PQSB.Tag87Accepts 84 es ts ∧
    PQSB.tag87ArrangementCount 84 (univ.image es) (univ.image ts) ≤ 1

open scoped Classical in
/-- Deterministic tag selector matching `tags_87.rs::eval_schedule` + `μ = 1` cutoff. -/
noncomputable def tags87TagsOf (es : Fin 9 → Fin 84) : Fin 5 → Fin 84 :=
  if h : Tags87RelPred es then h.choose else fun _ => 0

theorem tags87TagsOf_spec {es : Fin 9 → Fin 84} (h : Tags87RelPred es) :
    PQSB.Tag87Accepts 84 es (tags87TagsOf es) ∧
    PQSB.tag87ArrangementCount 84 (univ.image es) (univ.image (tags87TagsOf es)) ≤ 1 := by
  unfold tags87TagsOf
  split_ifs
  exact h.choose_spec

open scoped Classical in
/-- Public released assignment set for `tags-87` (irreducible to prevent kernel unfolding of
    `Fin 9 → Fin 84`). -/
noncomputable irreducible_def tags87Rel : Finset (Fin 9 → Fin 84) :=
  univ.filter Tags87RelPred

theorem mem_tags87Rel {es : Fin 9 → Fin 84} :
    es ∈ tags87Rel ↔ Tags87RelPred es := by
  classical
  rw [tags87Rel_def]
  simp

/-- `tags87Rel` is nonempty, witnessed by `PQSB.tag87Vec02` and `PQSB.tag87Vec02Tags`
    (`tag87ArrangementCount = 1`). -/
theorem tags87Rel_nonempty : tags87Rel.Nonempty := by
  refine ⟨PQSB.tag87Vec02, mem_tags87Rel.mpr ⟨PQSB.tag87Vec02Tags, PQSB.tag87Vec02_accepts, ?_⟩⟩
  rw [PQSB.tag87Vec02_count]

noncomputable instance instSampleableTags87Rel : SampleableType {es // es ∈ tags87Rel} :=
  letI : Nonempty {es // es ∈ tags87Rel} :=
    ⟨⟨tags87Rel_nonempty.choose, tags87Rel_nonempty.choose_spec⟩⟩
  SampleableType.ofFintype _

open scoped Classical in
/-- Candidate set of all injective 9-tuples in `Fin 84` (irreducible). -/
noncomputable irreducible_def tags87CandSet : Finset (Fin 9 → Fin 84) :=
  univ.filter Function.Injective

theorem mem_tags87CandSet {es : Fin 9 → Fin 84} :
    es ∈ tags87CandSet ↔ Function.Injective es := by
  classical
  rw [tags87CandSet_def]
  simp

theorem card_tags87CandSet : tags87CandSet.card = PQSB.multiPins84Tuples := by
  classical
  have h1 : tags87CandSet.card = Fintype.card {es : Fin 9 → Fin 84 // es ∈ tags87CandSet} :=
    (Fintype.card_coe tags87CandSet).symm
  let e : {es : Fin 9 → Fin 84 // es ∈ tags87CandSet} ≃ (Fin 9 ↪ Fin 84) :=
    { toFun := fun x => ⟨x.1, mem_tags87CandSet.mp x.2⟩
      invFun := fun f => ⟨f.toFun, mem_tags87CandSet.mpr f.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [h1, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rfl

/-! ## 3. Base Scheme (`HashChain`, `d = 1`, `N = 84`, `t = 14`) and Concrete Construction -/

abbrev Tags87In := HashChain.In (ZMod PQSB.secpQ) (BitVec 160) 1
abbrev Tags87Val := HashChain.Val (ZMod PQSB.secpQ) (BitVec 160)
abbrev Tags87Sel := HashChain.Sel 84 1
abbrev Tags87Key := (Fin 84 → ZMod PQSB.secpQ) × (Fin 84 → BitVec 160)
abbrev Tags87Pk := Fin 84 → BitVec 160
abbrev Tags87Chal := Fin 10 → ZMod PQSB.secpQ

/-- Pack 9 gate selections (depth 0) and 5 post-tag selections (depth 1) into `Fin 14 → Sel 84 1`. -/
def tags87SelOf (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) : Fin 14 → Tags87Sel := fun i =>
  if hi : i.val < 9 then (es ⟨i.val, hi⟩, 0)
  else (ts ⟨i.val - 9, by omega⟩, 1)

/-- Admissibility predicate on `Fin 14 → Sel 84 1`: positions `0..8` open at depth 0, positions
    `9..13` open at depth 1, and `PQSB.Tag87Accepts 84 es ts`. -/
def tags87Adm (n : Fin 14 → Tags87Sel) : Bool :=
  decide ((∀ i : Fin 9, (n ⟨i.val, by omega⟩).2 = 0) ∧
          (∀ k : Fin 5, (n ⟨9 + k.val, by omega⟩).2 = 1) ∧
          PQSB.Tag87Accepts 84 (fun i : Fin 9 => (n ⟨i.val, by omega⟩).1)
            (fun k : Fin 5 => (n ⟨9 + k.val, by omega⟩).1))

/-- Base malleable `14`-time signature scheme for `tags-87`: `84` two-link (`HASH160`) chains
    with independent bucketed key generation (`bucketedSecrets 84`). -/
noncomputable def tags87Base :
    Malleable.Scheme Tags87In (BitVec 160) Tags87Key Tags87Pk Tags87Sel Tags87Val 14 :=
  HashChain.scheme (V := BitVec 160) (d := 1) (bucketedSecrets 84)
    (fun _ _ _ => true) tags87Adm (by decide)

/-- Signature payload for `tags-87`: gate indices `es`, post-tag indices `ts`, the 9 opened
    scalars `sVals`, and the 5 revealed tags `tVals`. -/
structure Tags87Payload where
  es : Fin 9 → Fin 84
  ts : Fin 5 → Fin 84
  sVals : Fin 9 → ZMod PQSB.secpQ
  tVals : Fin 5 → BitVec 160
deriving DecidableEq

/-- Honest payload assembled from `(H, k, es, ts)`. -/
def mkTags87Payload (H : Tags87In → BitVec 160) (k : Tags87Key)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) : Tags87Payload where
  es := es
  ts := ts
  sVals := fun i => k.1 (es i)
  tVals := fun j => HashChain.chainOut H k.1 (ts j) 0

/-- Extract the 14-component `HashChain` base signature from a `Tags87Payload`. -/
def tags87BaseOf (g : Tags87Payload) : (Fin 14 → Tags87Sel) × (Fin 14 → Tags87Val) :=
  (tags87SelOf g.es g.ts, fun i =>
    if hi : i.val < 9 then .inl (g.sVals ⟨i.val, hi⟩)
    else .inr (g.tVals ⟨i.val - 9, by omega⟩))

theorem tags87BaseOf_mkPayload (H : Tags87In → BitVec 160) (k : Tags87Key)
    (es : Fin 9 → Fin 84) (ts : Fin 5 → Fin 84) :
    ∀ i : Fin 14, (tags87BaseOf (mkTags87Payload H k es ts)).2 i =
      tags87Base.sign H k i ((tags87BaseOf (mkTags87Payload H k es ts)).1 i) := by
  intro i
  simp only [tags87BaseOf, mkTags87Payload, tags87SelOf, tags87Base, HashChain.sign_eq]
  split_ifs with hi <;> rfl

section ConcreteLock

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)
variable (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)

/-- Per-try signer search predicate for `tags-87`: checks that all `84` commitments are distinct,
    finds a released assignment `es ∈ tags87Rel` (satisfying `Tag87Accepts 84` and `μ ≤ 1`) whose
    9 star differences `starDAt9 z i` land in the exact-length annuli at `tags87D87` and whose
    ECDSA keys satisfy `starKeysNonDegen9`, and emits the honest payload. -/
noncomputable def tags87Search (H : Tags87In → BitVec 160) (k : Tags87Key)
    (z : Tags87Chal) : Option Tags87Payload := by
  classical
  exact if h : Function.Injective k.2 ∧
      ∃ es ∈ tags87Rel,
        (∀ i : Fin 9,
          PQSB.DistPredExact (PQSB.Lmax (PQSB.tags87D87 i - 29))
            (PQSB.Lmax (PQSB.tags87D87 i - 28)) (starDAt9 z i) (k.1 (es i))) ∧
        starKeysNonDegen9 z k.1 es then
    let es := h.2.choose
    some (mkTags87Payload H k es (tags87TagsOf es))
  else none

/-- Verifier's all-18-key star-topology ECDSA gate predicate for `tags-87`: checks
    `PQSB.Script.Star87AllKeysForF` at `tag87D87` (covering every `OP_SIZE OP_PICK` pubkey slot
    `A_0..8, B_0..8` and all `256` sighash types). -/
noncomputable def tags87Check (_ : Tags87Pk) (z : Tags87Chal) (g : Tags87Payload) : Bool :=
  @decide (PQSB.Script.Star87AllKeysForF C PQSB.Script.tag87D87 g.sVals yHub yGate id z)
    (Classical.propDecidable _)

/-- Concrete `TwoLevel.Construction` for High-Security Lock (`tags-87`). -/
noncomputable def tags87Construction :
    Construction Tags87In (BitVec 160) Tags87Key Tags87Pk Tags87Sel Tags87Val 14
      Tags87Chal Tags87Payload where
  base := tags87Base
  search := tags87Search
  baseOf := tags87BaseOf
  check := tags87Check C yHub yGate
  search_sign := by
    classical
    intro H k z g hg
    unfold tags87Search at hg
    split_ifs at hg with hok
    cases Option.some.inj hg
    funext i
    exact tags87BaseOf_mkPayload H k _ _ i

/-! ## 4. Unconditional Per-Key `successProb ≤ tags87RawP < tags87PMax` and `EpochRatioBound` -/

/-- Unconditional upper bound `successProb ≤ tags87RawP` for **every** `(H, k)`
    (no separation or exceptional-key exclusions required). -/
theorem tags87_successProb_le_raw (H : Tags87In → BitVec 160) (k : Tags87Key) :
    successProb (tags87Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags87RawP : ℝ) := by
  have hsub : ∀ z : Tags87Chal,
      ((tags87Construction C yHub yGate).search H k z).isSome = true →
      ∃ es ∈ tags87CandSet, ∀ i : Fin 9,
        PQSB.DistPredExact (PQSB.Lmax (PQSB.tags87D87 i - 29))
          (PQSB.Lmax (PQSB.tags87D87 i - 28)) (starDAt9 z i) (k.1 (es i)) := by
    intro z hz
    simp only [tags87Construction, tags87Search] at hz
    split_ifs at hz with hok
    · obtain ⟨es, hes, hdist, -⟩ := hok.2
      obtain ⟨ts, hacc, -⟩ := mem_tags87Rel.mp hes
      exact ⟨es, mem_tags87CandSet.mpr (PQSB.injective_of_tag87Accepts hacc), hdist⟩
    · simp at hz
  have hpr := prEvent_star9_success_le_of_candSet PQSB.tags87D87 tags87_D_le_59 tags87_D_ge_29
    tags87CandSet k.1
    (fun z => ((tags87Construction C yHub yGate).search H k z).isSome = true) hsub
  refine hpr.trans (le_of_eq ?_)
  rw [card_tags87CandSet]
  have htheta : PQSB.multiPins84Tuples * ∏ i : Fin 9, exactPosCount PQSB.tags87D87 i =
      PQSB.multiPins84RawThetaNum PQSB.tags87D87 := rfl
  rw [htheta]
  unfold PQSB.tags87RawP
  rw [← Nat.cast_pow, ofReal_rat_div _ _ (pow_pos PQSB.secpQ_pos 9)]

/-- Unconditional upper bound `successProb ≤ tags87PMax` for **every** `(H, k)`. -/
theorem tags87_successProb_le_pMax (H : Tags87In → BitVec 160) (k : Tags87Key) :
    successProb (tags87Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags87PMax : ℝ) :=
  (tags87_successProb_le_raw C yHub yGate H k).trans
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast PQSB.tags87RawP_lt_pMax.le))

/-- Exact combinatorial valid-tuple upper bound `successProb ≤ tags87ValidP` (`67.3193%` of
    raw `(84)_9`) for **every** `(H, k)`. -/
theorem tags87_successProb_le_valid (H : Tags87In → BitVec 160) (k : Tags87Key) :
    successProb (tags87Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags87ValidP : ℝ) := by
  have hsub : ∀ z : Tags87Chal,
      ((tags87Construction C yHub yGate).search H k z).isSome = true →
      ∃ es ∈ PQSB.tag87ValidSet, ∀ i : Fin 9,
        PQSB.DistPredExact (PQSB.Lmax (PQSB.tags87D87 i - 29))
          (PQSB.Lmax (PQSB.tags87D87 i - 28)) (starDAt9 z i) (k.1 (es i)) := by
    intro z hz
    simp only [tags87Construction, tags87Search] at hz
    split_ifs at hz with hok
    · obtain ⟨es, hes, hdist, -⟩ := hok.2
      obtain ⟨ts, hacc, -⟩ := mem_tags87Rel.mp hes
      exact ⟨es, PQSB.mem_tag87ValidSet.mpr ⟨ts, hacc⟩, hdist⟩
    · simp at hz
  have hpr := prEvent_star9_success_le_of_candSet PQSB.tags87D87 tags87_D_le_59 tags87_D_ge_29
    PQSB.tag87ValidSet k.1
    (fun z => ((tags87Construction C yHub yGate).search H k z).isSome = true) hsub
  have hcard : PQSB.tag87ValidSet.card * ∏ i : Fin 9, exactPosCount PQSB.tags87D87 i ≤
      PQSB.multiPins84ValidThetaNum PQSB.tags87D87 := by
    unfold PQSB.multiPins84ValidThetaNum
    exact Nat.mul_le_mul_right _ PQSB.card_tag87ValidSet_le
  have hdiv :
      ((PQSB.tag87ValidSet.card * ∏ i : Fin 9, exactPosCount PQSB.tags87D87 i : ℕ) : ℝ≥0∞) /
        ((PQSB.secpQ ^ 9 : ℕ) : ℝ≥0∞) ≤
      ((PQSB.multiPins84ValidThetaNum PQSB.tags87D87 : ℕ) : ℝ≥0∞) /
        ((PQSB.secpQ ^ 9 : ℕ) : ℝ≥0∞) :=
    ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _
  have heq :
      ((PQSB.multiPins84ValidThetaNum PQSB.tags87D87 : ℕ) : ℝ≥0∞) /
        ((PQSB.secpQ ^ 9 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (PQSB.tags87ValidP : ℝ) := by
    unfold PQSB.tags87ValidP
    rw [← Nat.cast_pow, ofReal_rat_div _ _ (pow_pos PQSB.secpQ_pos 9)]
  exact hpr.trans (hdiv.trans (le_of_eq heq))

/-- Exact combinatorial upper bound `successProb ≤ tags87ValidPMax` for **every** `(H, k)`. -/
theorem tags87_successProb_le_validPMax (H : Tags87In → BitVec 160) (k : Tags87Key) :
    successProb (tags87Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags87ValidPMax : ℝ) :=
  (tags87_successProb_le_valid C yHub yGate H k).trans
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast PQSB.tags87ValidP_lt_pMax.le))

/-- **Tight `EpochRatioBound` for `tags-87` at shipping width `B = 2^28`:**
    `C = 10772 / 10000` (`< 0.108` bits), transported from
    `PQSB.tags87_twoLevel_ratio_valid_B28_le`. -/
theorem tags87_epochRatioBound_B28 :
    EpochRatioBound (tags87Construction C yHub yGate) (2 ^ 28) ((10772 : ℝ≥0∞) / 10000) :=
  epochRatioBound_of_rat_cert (tags87Construction C yHub yGate) (by decide)
    tags87ValidPMax_nonneg tags87ValidPMax_lt_one.le
    (PQSB.tags87_twoLevel_ratio_valid_B28_le tags87ValidPMax_nonneg le_rfl)
    (fun H k _ => tags87_successProb_le_validPMax C yHub yGate H k)

/-- **Tight `EpochRatioBound` for `tags-87` at comparison width `B = 2^24`:**
    `C = 10048 / 10000` (`< 0.007` bits), transported from
    `PQSB.tags87_twoLevel_ratio_valid_B24_le`. -/
theorem tags87_epochRatioBound_B24 :
    EpochRatioBound (tags87Construction C yHub yGate) (2 ^ 24) ((10048 : ℝ≥0∞) / 10000) :=
  epochRatioBound_of_rat_cert (tags87Construction C yHub yGate) (by decide)
    tags87ValidPMax_nonneg tags87ValidPMax_lt_one.le
    (PQSB.tags87_twoLevel_ratio_valid_B24_le tags87ValidPMax_nonneg le_rfl)
    (fun H k _ => tags87_successProb_le_validPMax C yHub yGate H k)

/-! ## 5. Forger Bound (`α < 2^(-82.183)`, Unconditional All 18 Pubkeys) -/

private theorem star87AllKeysForF_comp {N : ℕ}
    (limits : Fin 9 → ℕ) (sPool : Fin N → ZMod PQSB.secpQ) (f : Fin 9 → Fin N)
    (sVals : Fin 9 → ZMod PQSB.secpQ) (hs : ∀ i, sVals i = sPool (f i))
    (z : Tags87Chal) :
    PQSB.Script.Star87AllKeysForF C limits sVals yHub yGate id z ↔
    PQSB.Script.Star87AllKeysForF C limits sPool yHub yGate f z := by
  have hsEq : sVals = fun i => sPool (f i) := funext hs
  subst hsEq
  unfold PQSB.Script.Star87AllKeysForF PQSB.Script.Star87GateAllKeysAccepts
  rfl

/-- **`ForgerBoundOnKeygen` for `tags-87` (unconditional all 18 pubkeys `{A_0..8, B_0..8}`):**
    proved unconditionally from `PQSB.isTag87Arrangement_iff_union`,
    `PQSB.Script.star9_allkeys_tags87_secp`, and `mall_extract_depth0` / `mall_extract_depth1`,
    under `hdiff : ∀ i v ≠ 1, yHub v ≠ yGate i v`.
    Instantiates `tags87Alpha = tag87AllKeysNum / secpQ^10 < 2^(-82.183)`. -/
theorem tags87_forgerBound
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    ForgerBoundOnKeygen (tags87Construction C yHub yGate) tags87Alpha := by
  classical
  intro H k hk g₀ ⟨w₀, hw₀⟩
  simp only [tags87Construction, tags87Search] at hw₀
  split_ifs at hw₀ with hok
  cases Option.some.inj hw₀
  obtain ⟨hinjPk, hExists⟩ := hok
  set es₀ : Fin 9 → Fin 84 := hExists.choose
  have hes₀ : es₀ ∈ tags87Rel := hExists.choose_spec.1
  obtain ⟨hacc₀, hA₀⟩ := tags87TagsOf_spec (mem_tags87Rel.mp hes₀)
  set ts₀ : Fin 5 → Fin 84 := tags87TagsOf es₀
  set G₀ : Finset (Fin 84) := univ.image es₀
  set Tg₀ : Finset (Fin 84) := univ.image ts₀
  have hG₀_card : G₀.card = 9 := PQSB.card_gates_of_tag87Accepts hacc₀
  have hk_parts : k.1 ∈ support (bucketedSecrets 84) ∧ k.2 = HashChain.commit H k.1 := by
    simp only [GeneratedKey, tags87Construction, tags87Base, HashChain.keygen_eq,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    exact ⟨hx, rfl⟩
  have hinjCom : Function.Injective (HashChain.commit H k.1) := hk_parts.2 ▸ hinjPk
  have hsSep : IsSeparated 84 k.1 :=
    mem_support_bucketedSecrets_isSeparated tags87_bucketSpan_pos hk_parts.1
  have hsDist := isSeparated_distinct hsSep
  set τ₀ := (tags87Construction C yHub yGate).full (mkTags87Payload H k es₀ ts₀)
  have hτ0 : ∀ j e v, τ₀ j = some ((e, 0), v) →
      e ∈ G₀ ∧ v = HashChain.honestVal H k.1 e 0 := by
    intro j e v hj
    simp only [τ₀, Construction.full, tags87Construction, tags87BaseOf, tags87SelOf,
      mkTags87Payload, Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨⟨rfl, -⟩, rfl⟩ := hj
      exact ⟨mem_image_of_mem es₀ (mem_univ _), rfl⟩
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      exact absurd (congrArg Prod.snd hj.1) hne
  have hτAll : ∀ j m v, τ₀ j = some (m, v) →
      m.1 ∈ G₀ ∪ Tg₀ ∧ v = HashChain.honestVal H k.1 m.1 m.2 := by
    intro j m v hj
    simp only [τ₀, Construction.full, tags87Construction, tags87BaseOf, tags87SelOf,
      mkTags87Payload, Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_left _ (mem_image_of_mem es₀ (mem_univ _)), rfl⟩
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_right _ (mem_image_of_mem ts₀ (mem_univ _)), rfl⟩
  have hsub : ∀ z : Tags87Chal,
      (∃ g : Tags87Payload,
        (tags87Construction C yHub yGate).check ((tags87Construction C yHub yGate).base.pk k) z g = true ∧
        (tags87Construction C yHub yGate).base.verify H ((tags87Construction C yHub yGate).base.pk k)
          ((tags87Construction C yHub yGate).baseOf g).1
          ((tags87Construction C yHub yGate).baseOf g).2 = true ∧
        (tags87Construction C yHub yGate).baseOf g ∈
          (tags87Construction C yHub yGate).base.mall H
            ((tags87Construction C yHub yGate).base.pk k) τ₀) →
      PQSB.Script.Star87AllKeysEvent C PQSB.Script.tag87D87 k.1 yHub yGate G₀ Tg₀ z := by
    rintro z ⟨g, hchk, hver, hmall⟩
    have hchkP : PQSB.Script.Star87AllKeysForF C PQSB.Script.tag87D87 g.sVals yHub yGate id z :=
      (Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))).mp hchk
    have hder : ∀ i : Fin 14,
        HashChain.Derivable' H τ₀ ((tags87BaseOf g).1 i).2 ((tags87BaseOf g).2 i) := hmall.2
    have hvf : tags87Base.verify H (HashChain.commit H k.1)
        (tags87BaseOf g).1 (tags87BaseOf g).2 = true := by
      have hpk_eq : (tags87Construction C yHub yGate).base.pk k = HashChain.commit H k.1 :=
        hk_parts.2
      rw [← hpk_eq]; exact hver
    obtain ⟨hadm, hopen⟩ := (HashChain.verify_iff (secrets := bucketedSecrets 84)
      (allowed := fun _ _ _ => true) (adm := tags87Adm) (ht := by decide)
      H (HashChain.commit H k.1) (tags87BaseOf g).1 (tags87BaseOf g).2).mp hvf
    simp only [tags87Adm, decide_eq_true_eq] at hadm
    have hacc : PQSB.Tag87Accepts 84 g.es g.ts := by
      have h1 : (fun i : Fin 9 => ((tags87BaseOf g).1 ⟨i.val, by omega⟩).1) = g.es := by
        funext i; simp [tags87BaseOf, tags87SelOf, i.isLt]
      have h2 : (fun k : Fin 5 => ((tags87BaseOf g).1 ⟨9 + k.val, by omega⟩).1) = g.ts := by
        funext k
        have hnk : ¬ 9 + k.val < 9 := by omega
        simp [tags87BaseOf, tags87SelOf, hnk]
      rw [h1, h2] at hadm
      exact hadm.2.2
    have hgate : ∀ i : Fin 9, g.es i ∈ G₀ ∧ g.sVals i = k.1 (g.es i) := by
      intro i
      let idx : Fin 14 := ⟨i.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hsel : (tags87BaseOf g).1 idx = (g.es i, 0) := by
        simp [tags87BaseOf, tags87SelOf, idx, i.isLt]
      have hval : (tags87BaseOf g).2 idx = .inl (g.sVals i) := by
        simp [tags87BaseOf, idx, i.isLt]
      rw [hsel, hval] at ho hd
      obtain ⟨heG, hsEq⟩ := mall_extract_depth0 H k.1 hinjCom τ₀ G₀ hτ0 ho hd
      exact ⟨heG, Sum.inl.inj hsEq⟩
    have htags : ∀ j : Fin 5, g.ts j ∈ G₀ ∪ Tg₀ := by
      intro j
      let idx : Fin 14 := ⟨9 + j.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hnlt : ¬ 9 + j.val < 9 := by omega
      have hsel : (tags87BaseOf g).1 idx = (g.ts j, 1) := by
        simp [tags87BaseOf, tags87SelOf, idx, hnlt]
      have hval : (tags87BaseOf g).2 idx = .inr (g.tVals j) := by
        simp [tags87BaseOf, idx, hnlt]
      rw [hsel, hval] at ho hd
      exact mall_extract_depth1 H k.1 hinjCom τ₀ G₀ Tg₀ hτAll ho hd
    have hinj_es : Function.Injective g.es := PQSB.injective_of_tag87Accepts hacc
    have hinj_ts : Function.Injective g.ts := PQSB.injective_tags_of_tag87Accepts hacc
    have himg_es : univ.image g.es = G₀ := by
      apply eq_of_subset_of_card_le
      · intro a ha; obtain ⟨i, -, rfl⟩ := mem_image.mp ha; exact (hgate i).1
      · rw [card_image_of_injective _ hinj_es, card_univ, Fintype.card_fin, hG₀_card]
    have harr : PQSB.IsTag87Arrangement 84 G₀ Tg₀ g.es g.ts :=
      (PQSB.isTag87Arrangement_iff_union g.es g.ts).mpr
        ⟨hinj_es, himg_es, hinj_ts, htags, hacc⟩
    exact ⟨g.es, g.ts, harr,
      (star87AllKeysForF_comp C yHub yGate _ _ g.es g.sVals (fun i => (hgate i).2) z).mp hchkP⟩
  refine (prEvent_mono _ _ _ hsub).trans ?_
  rw [SampleableType.prEvent_uniformSample]
  have hden : Fintype.card Tags87Chal = PQSB.secpQ ^ 10 := by simp [Tags87Chal]
  rw [hden]
  unfold tags87Alpha
  have hcnt := PQSB.Script.star9_allkeys_tags87_secp C hr hc k.1 hsDist yHub yGate hdiff G₀ Tg₀ hA₀
  have hcnt' : (univ.filter (PQSB.Script.Star87AllKeysEvent C PQSB.Script.tag87D87
      k.1 yHub yGate G₀ Tg₀)).card ≤ PQSB.Script.tag87AllKeysNum := by
    convert hcnt using 2
  have hle : ((univ.filter (PQSB.Script.Star87AllKeysEvent C PQSB.Script.tag87D87
      k.1 yHub yGate G₀ Tg₀)).card : ℝ≥0∞) ≤ (PQSB.Script.tag87AllKeysNum : ℝ≥0∞) := by
    exact_mod_cast hcnt'
  exact ENNReal.div_le_div_right hle _

/-! ## 6. Single-Bank Search Simulator (`Qs = 0`, `Γ = secpQ / (secpQ - 18)`) -/

/-- Extract scalar from a depth-0 `Val`. -/
def valToScalar (v : Tags87Val) : ZMod PQSB.secpQ :=
  match v with
  | .inl s => s
  | .inr _ => 0

/-- Extract tag from a depth-1 `Val`. -/
def valToTag (v : Tags87Val) : BitVec 160 :=
  match v with
  | .inl _ => 0
  | .inr t => t

/-- Exact single-bank search simulator for `tags-87`: draws `es ← tags87Rel`, hub digest
    `zHub ← ZMod secpQ`, and secret-independent annulus offsets `ps ← ∀ i, Bool × Tags87Ann i`;
    requests all `14` openings via `requestAll` (`Qs = 0`) and reconstructs
    `z = starDiffsInv9 (zHub, fun i => exactAccParam s_i (ps i))`. -/
noncomputable def tags87Sim :
    Simulator Tags87In (BitVec 160) Tags87Pk Tags87Sel Tags87Val 14
      Tags87Payload Tags87Chal :=
  fun _pk => do
    let es ← $ᵗ {es // es ∈ tags87Rel}
    let zHub ← $ᵗ (ZMod PQSB.secpQ)
    let ps ← $ᵗ (∀ i : Fin 9, Bool × Tags87Ann i)
    let ts := tags87TagsOf es.1
    pure <| requestAll (tags87SelOf es.1 ts) fun resp =>
      let sVals : Fin 9 → ZMod PQSB.secpQ := fun i => valToScalar (resp ⟨i.val, by omega⟩)
      let tVals : Fin 5 → BitVec 160 := fun j => valToTag (resp ⟨9 + j.val, by omega⟩)
      let g : Tags87Payload :=
        { es := es.1, ts := ts, sVals := sVals, tVals := tVals }
      let z : Tags87Chal := starDiffsInv9 (zHub, fun i => exactAccParam (sVals i) (ps i))
      (g, z)

/-- `tags87Sim` makes zero base-hash queries (`Qs = 0`). -/
theorem tags87_simBudget : SimBudget tags87Sim 0 := by
  intro pk s hs
  simp only [tags87Sim, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hs
  exact requestAll_within _ _

/-- Single-bank simulation loss for `tags-87`: `Γ = secpQ / (secpQ - 18)` (exact key-retry
    factor `1 / (1 - 18/q)`, no dual-bank factor of `2`). -/
noncomputable def tags87Gamma : ℝ≥0∞ := keyRetryGamma 9

open scoped Classical in
omit [Fact PQSB.secpQ.Prime] in
private theorem card_le_of_surj_map {α β : Type*}
    (sA : Finset α) (sB : Finset β) (Φ : β → α)
    (h : ∀ z ∈ sA, ∃ ω ∈ sB, Φ ω = z) :
    sA.card ≤ sB.card := by
  have hsub : sA ⊆ sB.image Φ := by
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := h z hz
    exact mem_image_of_mem Φ hω
  exact (card_le_card hsub).trans card_image_le

open scoped Classical in
/-- **`SimulatableOnKeygen` for `tags-87`:** proved unconditionally for
    `Γ = secpQ / (secpQ - 18)` using `IsSeparated 84` on `bucketedSecrets 84`. -/
theorem tags87_simulatable :
    SimulatableOnKeygen (tags87Construction C yHub yGate) tags87Sim tags87Gamma := by
  have hrun_req : ∀ (H : Tags87In → BitVec 160) (k : Tags87Key)
      (es : Fin 9 → Fin 84) (zHub : ZMod PQSB.secpQ)
      (ps : ∀ i : Fin 9, Bool × Tags87Ann i),
      let ts := tags87TagsOf es
      let tree : SimTree Tags87In (BitVec 160) Tags87Sel Tags87Val 14
          (Tags87Payload × Tags87Chal) :=
        requestAll (tags87SelOf es ts) fun resp =>
          let sVals : Fin 9 → ZMod PQSB.secpQ := fun i => valToScalar (resp ⟨i.val, by omega⟩)
          let tVals : Fin 5 → BitVec 160 := fun j => valToTag (resp ⟨9 + j.val, by omega⟩)
          ({ es := es, ts := ts, sVals := sVals, tVals := tVals },
           starDiffsInv9 (zHub, fun i => exactAccParam (sVals i) (ps i)))
      tree.run tags87Base H k Requests.empty =
        some ((mkTags87Payload H k es ts,
               starDiffsInv9 (zHub, fun i => exactAccParam (k.1 (es i)) (ps i))),
              (tags87Construction C yHub yGate).full (mkTags87Payload H k es ts)) := by
    intro H k es zHub ps
    dsimp only
    rw [requestAll_run tags87Base (fun _ _ _ => rfl) H k]
    have hrespS : (fun i : Fin 9 =>
        valToScalar (tags87Base.sign H k ⟨i.val, by omega⟩
          (tags87SelOf es (tags87TagsOf es) ⟨i.val, by omega⟩))) =
        fun i => k.1 (es i) := by
      funext i
      simp [tags87Base, tags87SelOf, i.isLt, HashChain.sign_eq, HashChain.honestVal,
        HashChain.honestIn, HashChain.In.toVal, valToScalar]
    have hrespT : (fun j : Fin 5 =>
        valToTag (tags87Base.sign H k ⟨9 + j.val, by omega⟩
          (tags87SelOf es (tags87TagsOf es) ⟨9 + j.val, by omega⟩))) =
        fun j => HashChain.chainOut H k.1 (tags87TagsOf es j) 0 := by
      funext j
      have hnlt : ¬ 9 + j.val < 9 := by omega
      simp [tags87Base, tags87SelOf, hnlt, HashChain.sign_eq, HashChain.honestVal,
        HashChain.honestIn, HashChain.In.toVal, valToTag]
    refine congrArg some (Prod.ext (Prod.ext ?_ ?_) ?_)
    · simp only [mkTags87Payload, hrespS, hrespT]
    · exact congrArg starDiffsInv9
        (Prod.ext rfl (funext fun i => by dsimp only; rw [congrFun hrespS i]))
    · funext i
      simp only [Construction.full, tags87Construction, tags87BaseOf, tags87SelOf,
        mkTags87Payload, tags87Base, HashChain.sign_eq]
      split_ifs with hi <;> rfl
  refine ⟨?_, ?_⟩
  · intro H k _ s hs
    simp only [tags87Sim, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨es, -, zHub, -, ps, -, rfl⟩ := hs
    exact ⟨mkTags87Payload H k es.1 (tags87TagsOf es.1),
      starDiffsInv9 (zHub, fun i => exactAccParam (k.1 (es.1 i)) (ps i)),
      hrun_req H k es.1 zHub ps⟩
  · intro H k hk E
    by_cases hinjPk : Function.Injective k.2
    · have hk1 : k.1 ∈ support (bucketedSecrets 84) := by
        simp only [GeneratedKey, tags87Construction, tags87Base, HashChain.keygen_eq,
          support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hk
        obtain ⟨x, hx, rfl⟩ := hk
        exact hx
      have hsep : IsSeparated 84 k.1 :=
        mem_support_bucketedSecrets_isSeparated tags87_bucketSpan_pos hk1
      have hL : ∀ i : Fin 9, 2 * PQSB.Lmax (PQSB.tags87D87 i - 28) < PQSB.secpQ :=
        fun i => PQSB.two_Lmax_lt_secpQ (tags87_D_le_59 i)
      have hle : ∀ i : Fin 9, PQSB.Lmax (PQSB.tags87D87 i - 29) ≤
          PQSB.Lmax (PQSB.tags87D87 i - 28) :=
        fun i => PQSB.Lmax_mono (by have := tags87_D_ge_29 i; omega)
      have hLleMax : ∀ i : Fin 9, PQSB.Lmax (PQSB.tags87D87 i - 28) ≤ segwitLMax :=
        fun i => PQSB.Lmax_mono (by have := tags87_D_le_59 i; omega)
      let A (i : Fin 9) (j : Fin 84) : Finset (ZMod PQSB.secpQ) :=
        exactAccSet PQSB.secpQ (PQSB.Lmax (PQSB.tags87D87 i - 29))
          (PQSB.Lmax (PQSB.tags87D87 i - 28)) (k.1 j)
      let gOf (es : Fin 9 → Fin 84) : Tags87Payload :=
        mkTags87Payload H k es (tags87TagsOf es)
      let Ω_sim := {es // es ∈ tags87Rel} × ZMod PQSB.secpQ × (∀ i : Fin 9, Bool × Tags87Ann i)
      let Φ (ω : Ω_sim) : Tags87Chal :=
        starDiffsInv9 (ω.2.1, fun i => exactAccParam (k.1 (ω.1.1 i)) (ω.2.2 i))
      let S_raw : Finset Tags87Chal :=
        univ.filter fun z => ∃ es ∈ tags87Rel, ∀ i, starDAt9 z i ∈ A i (es i)
      let S_good : Finset Tags87Chal :=
        univ.filter fun z => ((tags87Construction C yHub yGate).search H k z).isSome = true
      let S_E : Finset Tags87Chal :=
        univ.filter fun z => ∃ g, (tags87Construction C yHub yGate).search H k z = some g ∧
          (g, z) ∈ E
      let S_simE : Finset Ω_sim := univ.filter fun ω => (gOf ω.1.1, Φ ω) ∈ E
      -- 1. `S_E.card ≤ S_simE.card` via polymorphic `card_le_of_surj_map`
      have hSE_le : S_E.card ≤ S_simE.card := by
        refine card_le_of_surj_map S_E S_simE Φ fun z hz => ?_
        simp only [S_E, mem_filter, mem_univ, true_and] at hz
        obtain ⟨g, hg, hE⟩ := hz
        simp only [tags87Construction, tags87Search, hinjPk, true_and] at hg
        split_ifs at hg with hex
        cases Option.some.inj hg
        set es := hex.choose
        have hes : es ∈ tags87Rel := hex.choose_spec.1
        have hdist := hex.choose_spec.2.1
        have hps : ∀ i : Fin 9, ∃ x : Bool × Tags87Ann i,
            exactAccParam (k.1 (es i)) x = starDAt9 z i := by
          intro i
          have hm : starDAt9 z i ∈ A i (es i) :=
            (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mp (hdist i)
          obtain ⟨x, -, hx⟩ :=
            (exactAccParam_bijOn (k.1 (es i))
              (hsep.selfDisj_of_le (hLleMax i) (es i))).surjOn (mem_coe.mpr hm)
          exact ⟨x, hx⟩
        let ω : Ω_sim := (⟨es, hes⟩, z (Fin.last 9), fun i => (hps i).choose)
        have hΦω : Φ ω = z := by
          simp only [Φ, ω]
          have hd : (fun i => exactAccParam (k.1 (es i)) (hps i).choose) = starDAt9 z :=
            funext fun i => (hps i).choose_spec
          rw [hd]
          exact starDiffsInv9_starDiffs9 z
        refine ⟨ω, ?_, hΦω⟩
        simp only [S_simE, mem_filter, mem_univ, true_and]
        rw [hΦω]
        exact hE
      -- 2. Exact single-bank bijection `Fintype.card Ω_sim = S_raw.card`
      have hΩ_card : Fintype.card Ω_sim = S_raw.card := by
        rw [← card_univ]
        refine card_nbij Φ ?_ ?_ ?_
        · intro ω _
          simp only [S_raw, mem_coe, mem_filter, mem_univ, true_and]
          refine ⟨ω.1.1, ω.1.2, fun i => ?_⟩
          have hd : starDAt9 (Φ ω) i = exactAccParam (k.1 (ω.1.1 i)) (ω.2.2 i) :=
            congrFun (congrArg Prod.snd (starDiffs9_starDiffsInv9 _)) i
          rw [hd]
          exact exactAccParam_mem _ _
        · intro ω₁ _ ω₂ _ hΦeq
          rcases ω₁ with ⟨⟨es₁, hes₁⟩, zH₁, ps₁⟩
          rcases ω₂ with ⟨⟨es₂, hes₂⟩, zH₂, ps₂⟩
          have hdEq := congrArg starDiffs9 hΦeq
          simp only [Φ, starDiffs9_starDiffsInv9, Prod.mk.injEq] at hdEq
          obtain ⟨rfl, hdFun⟩ := hdEq
          have hesEq : es₁ = es₂ := funext fun i => by
            by_contra hne
            have h1 : exactAccParam (k.1 (es₁ i)) (ps₁ i) ∈ A i (es₁ i) :=
              exactAccParam_mem _ _
            have h2 : exactAccParam (k.1 (es₂ i)) (ps₂ i) ∈ A i (es₂ i) :=
              exactAccParam_mem _ _
            rw [congrFun hdFun i] at h1
            exact disjoint_left.mp (hsep.exactPairDisj (hLleMax i) hne) h1 h2
          subst hesEq
          have hpsEq : ps₁ = ps₂ := funext fun i =>
            (exactAccParam_bijOn (k.1 (es₁ i))
              (hsep.selfDisj_of_le (hLleMax i) (es₁ i))).injOn
              (Set.mem_univ _) (Set.mem_univ _) (congrFun hdFun i)
          subst hpsEq
          rfl
        · intro z hz
          rw [mem_coe, mem_filter] at hz
          obtain ⟨es, hes, hda⟩ := hz.2
          have hps : ∀ i : Fin 9, ∃ x : Bool × Tags87Ann i,
              exactAccParam (k.1 (es i)) x = starDAt9 z i := by
            intro i
            obtain ⟨x, -, hx⟩ :=
              (exactAccParam_bijOn (k.1 (es i))
                (hsep.selfDisj_of_le (hLleMax i) (es i))).surjOn (mem_coe.mpr (hda i))
            exact ⟨x, hx⟩
          refine ⟨(⟨es, hes⟩, z (Fin.last 9), fun i => (hps i).choose), mem_coe.mpr (mem_univ _), ?_⟩
          simp only [Φ]
          have hd : (fun i => exactAccParam (k.1 (es i)) (hps i).choose) = starDAt9 z :=
            funext fun i => (hps i).choose_spec
          rw [hd]
          exact starDiffsInv9_starDiffs9 z
      -- 3. Exact single-bank key-retry bound `(secpQ - 18) * S_raw.card ≤ secpQ * S_good.card`
      have hΩ_lb : (PQSB.secpQ - 2 * 9) * Fintype.card Ω_sim ≤ PQSB.secpQ * S_good.card := by
        rw [hΩ_card]
        let D_raw : Finset (Fin 9 → ZMod PQSB.secpQ) :=
          univ.filter fun d => ∃ es ∈ tags87Rel, ∀ i, d i ∈ A i (es i)
        have hSraw_eq : S_raw.card = PQSB.secpQ * D_raw.card := by
          have : S_raw = univ.filter fun z => starDAt9 z ∈ D_raw := by
            ext z; simp [S_raw, D_raw]
          rw [this, card_starDAt9_mem]
        let S_good_inner : Finset Tags87Chal :=
          univ.filter fun z => ∃ es ∈ tags87Rel, (∀ i, starDAt9 z i ∈ A i (es i)) ∧
            starKeysNonDegen9 z k.1 es
        have hSgood_eq : S_good_inner.card =
            ∑ d ∈ D_raw, (univ.filter fun zHub : ZMod PQSB.secpQ =>
              ∃ es ∈ tags87Rel, (∀ i, d i ∈ A i (es i)) ∧
                starKeysNonDegen9 (starDiffsInv9 (zHub, d)) k.1 es).card := by
          have hbij : S_good_inner.card =
              (univ.filter fun p : ZMod PQSB.secpQ × (Fin 9 → ZMod PQSB.secpQ) =>
                p.2 ∈ D_raw ∧ ∃ es ∈ tags87Rel, (∀ i, p.2 i ∈ A i (es i)) ∧
                  starKeysNonDegen9 (starDiffsInv9 p) k.1 es).card := by
            refine card_bijective starDiffsEquiv9 starDiffsEquiv9.bijective fun z => ?_
            simp only [S_good_inner, D_raw, starDiffsEquiv9, Equiv.coe_fn_mk, mem_filter,
              mem_univ, true_and, starDiffs9]
            have hinv : starDiffsInv9 (z (Fin.last 9), starDAt9 z) = z := starDiffsInv9_starDiffs9 z
            rw [hinv]
            constructor
            · rintro ⟨es, hes, hda, hnd⟩; exact ⟨⟨es, hes, hda⟩, es, hes, hda, hnd⟩
            · rintro ⟨-, es, hes, hda, hnd⟩; exact ⟨es, hes, hda, hnd⟩
          rw [hbij, card_filter, Fintype.sum_prod_type_right]
          have hsum_filt : ∀ d : Fin 9 → ZMod PQSB.secpQ,
              (∑ zHub : ZMod PQSB.secpQ,
                if d ∈ D_raw ∧ ∃ es ∈ tags87Rel, (∀ i, d i ∈ A i (es i)) ∧
                    starKeysNonDegen9 (starDiffsInv9 (zHub, d)) k.1 es then 1 else 0) =
              if d ∈ D_raw then
                (univ.filter fun zHub : ZMod PQSB.secpQ =>
                  ∃ es ∈ tags87Rel, (∀ i, d i ∈ A i (es i)) ∧
                    starKeysNonDegen9 (starDiffsInv9 (zHub, d)) k.1 es).card
              else 0 := by
            intro d
            split_ifs with hd
            · simp only [hd, true_and, card_filter]
            · simp only [hd, false_and, ↓reduceIte, sum_const_zero]
          simp_rw [hsum_filt, sum_ite_mem, univ_inter]
        have hD_lb : (PQSB.secpQ - 2 * 9) * D_raw.card ≤ S_good_inner.card := by
          rw [hSgood_eq]
          calc (PQSB.secpQ - 2 * 9) * D_raw.card
              = ∑ _d ∈ D_raw, (PQSB.secpQ - 2 * 9) := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ d ∈ D_raw, (univ.filter fun zHub : ZMod PQSB.secpQ =>
                  ∃ es ∈ tags87Rel, (∀ i, d i ∈ A i (es i)) ∧
                    starKeysNonDegen9 (starDiffsInv9 (zHub, d)) k.1 es).card := by
                refine sum_le_sum fun d hd => ?_
                rw [mem_filter] at hd
                obtain ⟨es, hes, hda⟩ := hd.2
                refine (card_starKeysNonDegen9_zHub_ge k.1 es d).trans
                  (card_le_card fun zHub hz => ?_)
                rw [mem_filter] at hz ⊢
                exact ⟨mem_univ _, es, hes, hda, hz.2⟩
        have hsub_good : S_good_inner ⊆ S_good := by
          intro z hz
          simp only [S_good_inner, S_good, mem_filter, mem_univ, true_and] at hz ⊢
          obtain ⟨es, hes, hda, hnd⟩ := hz
          simp only [tags87Construction, tags87Search, hinjPk, true_and]
          have hex : ∃ es' ∈ tags87Rel,
              (∀ i, PQSB.DistPredExact (PQSB.Lmax (PQSB.tags87D87 i - 29))
                (PQSB.Lmax (PQSB.tags87D87 i - 28)) (starDAt9 z i) (k.1 (es' i))) ∧
              starKeysNonDegen9 z k.1 es' :=
            ⟨es, hes,
              fun i => (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mpr (hda i), hnd⟩
          simp [hex]
        rw [hSraw_eq]
        calc (PQSB.secpQ - 2 * 9) * (PQSB.secpQ * D_raw.card)
            = PQSB.secpQ * ((PQSB.secpQ - 2 * 9) * D_raw.card) := by ring
          _ ≤ PQSB.secpQ * S_good_inner.card := Nat.mul_le_mul_left _ hD_lb
          _ ≤ PQSB.secpQ * S_good.card := Nat.mul_le_mul_left _ (card_le_card hsub_good)
      -- 4. Rewrite simulator probability and conclude in `ℝ≥0∞`
      have hsim :
          Pr{let s ← tags87Sim ((tags87Construction C yHub yGate).base.pk k)}[
              ∃ o ∈ (tags87Construction C yHub yGate).simOut H k s, o ∈ E] =
          (S_simE.card : ℝ≥0∞) / (Fintype.card Ω_sim : ℝ≥0∞) := by
        have hsim1 :
            Pr{let s ← tags87Sim ((tags87Construction C yHub yGate).base.pk k)}[
                ∃ o ∈ (tags87Construction C yHub yGate).simOut H k s, o ∈ E] =
            Pr{let es ← $ᵗ {es // es ∈ tags87Rel}
               let zHub ← $ᵗ (ZMod PQSB.secpQ)
               let ps ← $ᵗ (∀ i : Fin 9, Bool × Tags87Ann i)}[
                (gOf es.1, starDiffsInv9 (zHub, fun i => exactAccParam (k.1 (es.1 i)) (ps i))) ∈ E] := by
          simp only [tags87Sim, Construction.simOut, prEvent_norm]
          refine prEvent_bind_congr' _ _ _ fun es =>
            prEvent_bind_congr' _ _ _ fun zHub => ?_
          have hps : ∀ ps : ∀ i : Fin 9, Bool × Tags87Ann i,
              (∃ o ∈ ((requestAll (tags87SelOf es.1 (tags87TagsOf es.1)) fun resp =>
                ({ es := es.1, ts := tags87TagsOf es.1,
                   sVals := fun i : Fin 9 => valToScalar (resp ⟨i.val, by omega⟩),
                   tVals := fun j : Fin 5 => valToTag (resp ⟨9 + j.val, by omega⟩) },
                 starDiffsInv9 (zHub, fun i => exactAccParam (valToScalar (resp ⟨i.val, by omega⟩)) (ps i)))).run
                tags87Base H k Requests.empty).map Prod.fst, o ∈ E) ↔
              (gOf es.1, starDiffsInv9 (zHub, fun i => exactAccParam (k.1 (es.1 i)) (ps i))) ∈ E := by
            intro ps
            have hr := hrun_req H k es.1 zHub ps
            dsimp only at hr
            rw [hr]
            simp [gOf]
          exact le_antisymm
            (prEvent_mono _ _ _ fun ps h => (hps ps).mp h)
            (prEvent_mono _ _ _ fun ps h => (hps ps).mpr h)
        have hprod :
            Pr{let ω ← $ᵗ Ω_sim}[(gOf ω.1.1, Φ ω) ∈ E] =
            Pr{let es ← $ᵗ {es // es ∈ tags87Rel}
               let zHub ← $ᵗ (ZMod PQSB.secpQ)
               let ps ← $ᵗ (∀ i : Fin 9, Bool × Tags87Ann i)}[
              (gOf es.1, starDiffsInv9 (zHub, fun i => exactAccParam (k.1 (es.1 i)) (ps i))) ∈ E] := by
          simp only [Ω_sim, Φ, SampleableType.uniformSample_prod_eq_bind, bind_assoc, prEvent_norm]
        rw [hsim1, ← hprod, SampleableType.prEvent_uniformSample]
      unfold successProb
      rw [hsim, SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
      set Ndom : ℕ := Fintype.card Tags87Chal
      have hΩ_pos : 0 < Fintype.card Ω_sim := Fintype.card_pos
      have hΩ_ne0 : (Fintype.card Ω_sim : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hΩ_pos.ne'
      have hΩ_top : (Fintype.card Ω_sim : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hsub_pos : 0 < PQSB.secpQ - 2 * 9 := by have := tags87_2h_lt_secpQ; omega
      have hsub_ne0 : ((PQSB.secpQ - 2 * 9 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hsub_pos.ne'
      have hsub_top : ((PQSB.secpQ - 2 * 9 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hratio : (Fintype.card Ω_sim : ℝ≥0∞) ≤ tags87Gamma * (S_good.card : ℝ≥0∞) := by
        unfold tags87Gamma keyRetryGamma
        rw [div_eq_mul_inv, mul_right_comm (PQSB.secpQ : ℝ≥0∞),
          ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hsub_ne0) (Or.inl hsub_top)]
        have hcast : (((PQSB.secpQ - 2 * 9) * Fintype.card Ω_sim : ℕ) : ℝ≥0∞) ≤
            ((PQSB.secpQ * S_good.card : ℕ) : ℝ≥0∞) := by exact_mod_cast hΩ_lb
        simp only [Nat.cast_mul] at hcast
        rw [mul_comm (Fintype.card Ω_sim : ℝ≥0∞)]
        exact hcast
      calc (S_E.card : ℝ≥0∞) / (Ndom : ℝ≥0∞)
          ≤ (S_simE.card : ℝ≥0∞) / (Ndom : ℝ≥0∞) := by gcongr
        _ = ((Fintype.card Ω_sim : ℝ≥0∞) / (Ndom : ℝ≥0∞)) *
              ((S_simE.card : ℝ≥0∞) / (Fintype.card Ω_sim : ℝ≥0∞)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
            rw [mul_comm (Fintype.card Ω_sim : ℝ≥0∞) (Ndom : ℝ≥0∞)⁻¹, mul_assoc,
              ← mul_assoc (Fintype.card Ω_sim : ℝ≥0∞) (S_simE.card : ℝ≥0∞),
              mul_comm (Fintype.card Ω_sim : ℝ≥0∞) (S_simE.card : ℝ≥0∞), mul_assoc,
              ENNReal.mul_inv_cancel hΩ_ne0 hΩ_top, mul_one, mul_comm]
        _ ≤ (tags87Gamma * ((S_good.card : ℝ≥0∞) / (Ndom : ℝ≥0∞))) *
              ((S_simE.card : ℝ≥0∞) / (Fintype.card Ω_sim : ℝ≥0∞)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv (S_good.card : ℝ≥0∞), ← mul_assoc]
            gcongr
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun z hz => ?_) zero_le
      obtain ⟨g, hg, -⟩ := hz
      simp only [tags87Construction, tags87Search, hinjPk, false_and, ↓reduceDIte] at hg
      cases hg

/-! ## 7. Witness Extraction, Concrete Lock Script, and Script Soundness Bridge -/

/-- Default dummy payload used only when concrete witness extraction returns `none`. -/
def tags87DefaultPayload : Tags87Payload where
  es := fun _ => 0
  ts := fun _ => 0
  sVals := fun _ => 0
  tVals := fun _ => 0

/-- Deterministic, zero-oracle-query witness-to-payload extractor for `tags-87`.
    Decodes the 9 witness pool numbers `tag87WitIdx w i`, replays `PQSB.tag87PoolRunDepth` on
    `List.finRange 84`, parses each gate opening's DER scalar from `tag87WitSigma w i`, and
    decodes each 20-byte tag `tag87WitTag w k`. -/
def tags87ExtractPayload (w : List ByteArray) : Option Tags87Payload :=
  let numOpt : Fin 9 → Option Nat := fun i =>
    match PQSB.Script.decodeNum (PQSB.Script.tag87WitIdx w i) with
    | some z => if 0 ≤ z then some z.toNat else none
    | none => none
  if hnum : ∀ i : Fin 9, (numOpt i).isSome then
    let nums : Fin 9 → Nat := fun i => (numOpt i).get (hnum i)
    match PQSB.tag87PoolRunDepth (List.finRange 84) nums with
    | none => none
    | some (es, ts, _) =>
      let sOpt : Fin 9 → Option (ZMod PQSB.secpQ) := fun i =>
        match PQSB.Script.parseStrictDER (PQSB.Script.tag87WitSigma w i) with
        | some (_, sS, _) => some (sS : ZMod PQSB.secpQ)
        | none => none
      if hs : ∀ i : Fin 9, (sOpt i).isSome then
        some
          { es := es
            ts := ts
            sVals := fun i => (sOpt i).get (hs i)
            tVals := fun k => byteArrayToBitVec160 (PQSB.Script.tag87WitTag w k) }
      else none
  else none

/-- Witness-level `HASH160`/`RIPEMD160` consistency predicate for `tags-87` linking Bitcoin
    Script hash ops on the concrete witness openings to the two-link `HashChain` oracle `H`.
    Does **not** assume `Tag87OpeningBound`: preimage/collision resistance is proved by
    `hashChainBaseBound 84`. -/
def Tags87WitnessHashChainOK (ops : PQSB.Script.CryptoOps)
    (H : Tags87In → BitVec 160) (_pk : Tags87Pk) (w : List ByteArray) : Prop :=
  (∀ i : Fin 9, ∃ rS sS,
    PQSB.Script.parseStrictDER (PQSB.Script.tag87WitSigma w i) = some (rS, sS, 1) ∧
    (rS : ZMod PQSB.secpQ) = C.r ∧
    ops.hash160 (PQSB.Script.tag87WitSigma w i) =
      bitVec160ToByteArray (H (.inr (0, H (.inl (sS : ZMod PQSB.secpQ)))))) ∧
  (∀ k : Fin 5,
    ops.ripemd160 (PQSB.Script.tag87WitTag w k) =
      bitVec160ToByteArray (H (.inr (0, byteArrayToBitVec160 (PQSB.Script.tag87WitTag w k)))))

/-- Concrete P2WSH witness script for `tags-87` generated from `pk`, `pubOfPk pk`, and `padOfPk pk`. -/
def tags87LockScript (pubOfPk padOfPk : Tags87Pk → ByteArray) (pk : Tags87Pk) : ByteArray :=
  PQSB.Script.tag87Script (fun e => bitVec160ToByteArray (pk e))
    (pubOfPk pk) (padOfPk pk) PQSB.Script.tag87D87

/-- Concrete `OP_CODESEPARATOR` suffixes of `tags87LockScript` (`d = 10`). -/
def tags87CodeAfterSep (pubOfPk padOfPk : Tags87Pk → ByteArray) (pk : Tags87Pk)
    (k : Fin 10) : ByteArray :=
  PQSB.Script.tag87CodeAfterSep (fun e => bitVec160ToByteArray (pk e))
    (pubOfPk pk) (padOfPk pk) PQSB.Script.tag87D87 k

/-- Core extraction lemma: any `evalSegwitV0`-accepted witness on `tags87LockScript` under
    `CryptoSpec` and `Tags87WitnessHashChainOK` produces an extracted `Tag87Cert`, a matching
    payload `g` with `tags87ExtractPayload w = some g`, `tags87Base.verify = true`, and
    `tags87Check = true` (without assuming `Tag87OpeningBound` or `hdiff`). -/
private theorem tags87_evalSegwit_extract_core
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (pubOfPk padOfPk : Tags87Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : Tags87In → BitVec 160) (pk : Tags87Pk) (z : Tags87Chal)
    (hz : ∀ k : Fin 10, dig .witnessV0 (tags87CodeAfterSep pubOfPk padOfPk pk k) 1 = z k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tags87CodeAfterSep pubOfPk padOfPk pk (Fin.last 9)) v = yHub v)
    (hyGate : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tags87CodeAfterSep pubOfPk padOfPk pk i.castSucc) v = yGate i v)
    (w : List ByteArray)
    (hacc : PQSB.Script.evalSegwitV0 ops (tags87LockScript pubOfPk padOfPk pk) w = true)
    (hhc : Tags87WitnessHashChainOK C ops H pk w) :
    ∃ (cert : PQSB.Script.Tag87Cert) (g : Tags87Payload),
      PQSB.Script.Tag87Extracted ops C dig decodePt
        (fun e => bitVec160ToByteArray (pk e)) (pubOfPk pk) (padOfPk pk)
        PQSB.Script.tag87D87 w cert ∧
      g.es = cert.es ∧ g.ts = cert.tags ∧
      tags87ExtractPayload w = some g ∧
      tags87Base.verify H pk (tags87BaseOf g).1 (tags87BaseOf g).2 = true ∧
      (tags87Construction C yHub yGate).check pk z g = true := by
  have hcoms : ∀ j : Fin 84, (bitVec160ToByteArray (pk j)).size = 20 :=
    fun j => bitVec160ToByteArray_size (pk j)
  obtain ⟨cert, hext⟩ := PQSB.Script.tags87_accept_extract ops C dig decodePt hspec
    (fun e => bitVec160ToByteArray (pk e)) (pubOfPk pk) (padOfPk pk) PQSB.Script.tag87D87
    hcoms (hpub pk) (hpad pk) PQSB.Script.tag87D87_limitsValid
    PQSB.Script.Tag87Certificates.tag87D87_deadZone_zero_hits w hacc
  obtain ⟨nums, rest, hpool, hnums⟩ := hext.picks_from_witness
  have hdepth := PQSB.tag87PoolRunDepth_of_tag87PoolRun hpool
  obtain ⟨hhcS, hhcT⟩ := hhc
  have hsVal : ∀ i : Fin 9, ∃ rS sS,
      PQSB.Script.parseStrictDER (PQSB.Script.tag87WitSigma w i) = some (rS, sS, 1) ∧
      (rS : ZMod PQSB.secpQ) = C.r ∧
      H (.inr (0, H (.inl (sS : ZMod PQSB.secpQ)))) = pk (cert.es i) := by
    intro i
    obtain ⟨rS, sS, hder, hrS, hhash⟩ := hhcS i
    have hcom := hext.sigma_commit i
    rw [hhash] at hcom
    exact ⟨rS, sS, hder, hrS, bitVec160ToByteArray_injective hcom⟩
  have htVal : ∀ k : Fin 5,
      H (.inr (0, byteArrayToBitVec160 (PQSB.Script.tag87WitTag w k))) = pk (cert.tags k) := by
    intro k
    have hcom := hext.tag_commit k
    rw [hhcT k] at hcom
    exact bitVec160ToByteArray_injective hcom
  let g : Tags87Payload :=
    { es := cert.es
      ts := cert.tags
      sVals := fun i => ((hsVal i).choose_spec.choose : ZMod PQSB.secpQ)
      tVals := fun k => byteArrayToBitVec160 (PQSB.Script.tag87WitTag w k) }
  have hextract : tags87ExtractPayload w = some g := by
    unfold tags87ExtractPayload
    have hnumSome : ∀ i : Fin 9,
        (match PQSB.Script.decodeNum (PQSB.Script.tag87WitIdx w i) with
          | some z => if 0 ≤ z then some z.toNat else none
          | none => none).isSome = true := by
      intro i; rw [hnums i]; simp
    rw [dite_eq_left hnumSome]
    dsimp only
    have hnumsEq : (fun i : Fin 9 =>
        (match PQSB.Script.decodeNum (PQSB.Script.tag87WitIdx w i) with
          | some z => if 0 ≤ z then some z.toNat else none
          | none => none).get (hnumSome i)) = nums := by
      funext i
      have hni := hnums i
      simp only [hni, Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte, Option.get_some,
        Int.toNat_natCast]
    rw [hnumsEq, hdepth]
    dsimp only
    have hsSome : ∀ i : Fin 9,
        (match PQSB.Script.parseStrictDER (PQSB.Script.tag87WitSigma w i) with
          | some (_, sS, _) => some (sS : ZMod PQSB.secpQ)
          | none => none).isSome = true := by
      intro i; rw [(hsVal i).choose_spec.choose_spec.1]; rfl
    rw [dite_eq_left hsSome]
    dsimp only [g]
    rw [Option.some.injEq, Tags87Payload.mk.injEq]
    refine ⟨rfl, rfl, ?_, rfl⟩
    funext i
    have hspeci := (hsVal i).choose_spec.choose_spec.1
    apply Option.some.inj
    rw [Option.some_get]
    conv_lhs => rw [hspeci]
  have hbase : tags87Base.verify H pk (tags87BaseOf g).1 (tags87BaseOf g).2 = true := by
    unfold tags87Base HashChain.scheme
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · unfold tags87Adm tags87BaseOf tags87SelOf
      simp only [decide_eq_true_eq]
      refine ⟨fun i => by simp [i.isLt], fun k => by simp, ?_⟩
      have h1 : (fun i : Fin 9 =>
          (if hi : i.val < 9 then (g.es ⟨i.val, hi⟩, (0 : Fin 2))
           else (g.ts ⟨i.val - 9, by omega⟩, 1)).1) = cert.es := by
        funext i; simp [i.isLt, g]
      have h2 : (fun k : Fin 5 =>
          (if hi : 9 + k.val < 9 then (g.es ⟨9 + k.val, hi⟩, (0 : Fin 2))
           else (g.ts ⟨9 + k.val - 9, by omega⟩, 1)).1) = cert.tags := by
        funext k
        have hnk : ¬ 9 + k.val < 9 := by omega
        simp [hnk, g]
      rw [h1, h2]
      exact hext.accepts
    · intro idx
      unfold tags87BaseOf tags87SelOf HashChain.checkOpening
      by_cases hi : idx.val < 9
      · simp only [hi, ↓reduceDIte, HashChain.Val.toIn, HashChain.evalIn, HashChain.In.level,
          HashChain.hashTo, decide_eq_true_eq]
        exact (hsVal ⟨idx.val, hi⟩).choose_spec.choose_spec.2.2
      · simp only [hi, ↓reduceDIte, HashChain.Val.toIn, HashChain.evalIn, HashChain.In.level,
          HashChain.hashTo, decide_eq_true_eq]
        exact htVal ⟨idx.val - 9, by omega⟩
  have hchk : (tags87Construction C yHub yGate).check pk z g = true := by
    dsimp only [tags87Construction, tags87Check]
    rw [Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))]
    refine ⟨cert.pkSlot, ?_⟩
    obtain ⟨A, B, rS, sS, vS, xT, tT, vT, hAll⟩ := hext.star_ecv
    have hOpen : ∀ j : Fin 9,
        PQSB.ECV C.G C.xc (A j) (z j.castSucc) C.r (g.sVals j) ∧
        PQSB.ECV C.G C.xc (B j) (z (Fin.last 9)) C.r (g.sVals j) := by
      intro j
      obtain ⟨-, -, hpS, -, -, -, -, -, -, -, -, -, -, eSA, eSB, -, -⟩ := hAll j
      obtain ⟨hder_j, hr_j, -⟩ := (hsVal j).choose_spec.choose_spec
      have hEq := hpS.symm.trans hder_j
      obtain ⟨hrEq, hsEq, hvEq⟩ : rS j = (hsVal j).choose ∧
          sS j = (hsVal j).choose_spec.choose ∧ vS j = 1 := by simpa using hEq
      have hcode_eq : ∀ k : Fin 10,
          PQSB.Script.tag87CodeAfterSep (fun e => bitVec160ToByteArray (pk e))
            (pubOfPk pk) (padOfPk pk) PQSB.Script.tag87D87 k =
          tags87CodeAfterSep pubOfPk padOfPk pk k := fun _ => rfl
      rw [hcode_eq, hvEq, hz, hrEq, hr_j, hsEq] at eSA eSB
      exact ⟨eSA, eSB⟩
    have hdigHub : ∀ (v : Fin 256),
        dig .witnessV0 (PQSB.Script.tag87CodeAfterSep (fun e => bitVec160ToByteArray (pk e))
          (pubOfPk pk) (padOfPk pk) PQSB.Script.tag87D87 (Fin.last 9)) v =
        PQSB.dig yHub v (z (Fin.last 9)) := fun v => by
      by_cases hv : v = 1
      · subst hv; rw [PQSB.dig, ite_eq_left rfl]; exact hz (Fin.last 9)
      · rw [PQSB.dig, ite_eq_right hv]; exact hyHub v hv
    have hdigGate : ∀ (i : Fin 9) (v : Fin 256),
        dig .witnessV0 (PQSB.Script.tag87CodeAfterSep (fun e => bitVec160ToByteArray (pk e))
          (pubOfPk pk) (padOfPk pk) PQSB.Script.tag87D87 i.castSucc) v =
        PQSB.dig (yGate i) v (z i.castSucc) := fun i v => by
      by_cases hv : v = 1
      · subst hv; rw [PQSB.dig, ite_eq_left rfl]; exact hz i.castSucc
      · rw [PQSB.dig, ite_eq_right hv]; exact hyGate i v hv
    intro i
    obtain ⟨-, -, -, -, -, -, -, -, hx0, hxq, ht0, htq, hlen, -, -, eTA, eTPk⟩ := hAll i
    obtain ⟨_, _, _, -, -, -, -, -, -, h63, -, hdep, -⟩ := hext.T_sig i
    have hdep63 : PQSB.Script.tag87SlotDepth PQSB.Script.tag87D87 i (cert.pkSlot i) ≤ 63 := by omega
    rw [hdigHub] at eTA
    rw [hdigGate] at eTPk
    refine ⟨hdep63, ?_⟩
    cases hslot : cert.pkSlot i with
    | b j =>
      rw [hslot] at hlen eTPk
      dsimp only
      by_cases hji : j = i
      · subst j
        rw [ite_eq_left rfl]
        rw [PQSB.Script.tag87SlotDepth_self] at hlen
        exact ⟨A i, B i, xT i, tT i, vT i, hx0, hxq, ht0, htq, hlen,
          (hOpen i).1, (hOpen i).2, eTPk, eTA⟩
      · rw [ite_eq_right hji]
        exact ⟨A i, B j, xT i, tT i, vT i, hx0, hxq, ht0, htq, hlen,
          (hOpen i).1, (hOpen j).2, eTPk, eTA⟩
    | a j =>
      rw [hslot] at hlen eTPk
      dsimp only
      by_cases hji : j = i
      · subst j
        rw [ite_eq_left rfl]
        exact ⟨A i, xT i, tT i, vT i, hx0, hxq, ht0, htq, hlen, (hOpen i).1, eTPk, eTA⟩
      · rw [ite_eq_right hji]
        exact ⟨A i, A j, xT i, tT i, vT i, hx0, hxq, ht0, htq, hlen,
          (hOpen i).1, (hOpen j).1, eTPk, eTA⟩
  exact ⟨cert, g, hext, rfl, rfl, hextract, hbase, hchk⟩

/-- **Script Soundness Bridge for `tags-87`:**
    Any `evalSegwitV0`-accepted witness on `PQSB.Script.tag87Script` at `tag87D87` under
    `CryptoSpec` and `Tags87WitnessHashChainOK` whose extracted certificate satisfies
    `Tag87OpeningBound` against a disclosed `(G, Tg)` with `G.card = 9` yields `cert` and
    `g = tags87ExtractPayload w` satisfying:
    1. `PQSB.IsTag87Arrangement 84 G Tg cert.es cert.tags`,
    2. full `verifyWith (tags87Construction C yHub yGate)` acceptance (`tags87Base.verify = true`
       and `tags87Check = true`). -/
theorem tags87_script_soundness_bridge {M : Type}
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (pubOfPk padOfPk : Tags87Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : Tags87In → BitVec 160) (pk : Tags87Pk)
    (chal : M × (BitVec 256 × BitVec 32) → Tags87Chal) (m : M) (ρ : BitVec 256 × BitVec 32)
    (hz : ∀ k : Fin 10,
      dig .witnessV0 (tags87CodeAfterSep pubOfPk padOfPk pk k) 1 = chal (m, ρ) k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tags87CodeAfterSep pubOfPk padOfPk pk (Fin.last 9)) v = yHub v)
    (hyGate : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tags87CodeAfterSep pubOfPk padOfPk pk i.castSucc) v = yGate i v)
    (G Tg : Finset (Fin 84)) (hGcard : G.card = 9)
    (sPool : Fin 84 → ZMod PQSB.secpQ)
    (w : List ByteArray)
    (hacc : PQSB.Script.evalSegwitV0 ops (tags87LockScript pubOfPk padOfPk pk) w = true)
    (hhc : Tags87WitnessHashChainOK C ops H pk w)
    (hbind : ∀ cert, PQSB.Script.Tag87Extracted ops C dig decodePt
        (fun e => bitVec160ToByteArray (pk e)) (pubOfPk pk) (padOfPk pk)
        PQSB.Script.tag87D87 w cert →
      PQSB.Script.Tag87OpeningBound C G Tg sPool w cert) :
    ∃ (cert : PQSB.Script.Tag87Cert) (g : Tags87Payload),
      PQSB.IsTag87Arrangement 84 G Tg cert.es cert.tags ∧
      tags87ExtractPayload w = some g ∧
      verifyWith (tags87Construction C yHub yGate)
        (fun pk' _ z g' => (tags87Construction C yHub yGate).check pk' z g')
        H chal pk m ρ g = true := by
  obtain ⟨cert, g, hext, -, -, hextr, hbase, hchk⟩ :=
    tags87_evalSegwit_extract_core C yHub yGate ops dig decodePt hspec pubOfPk padOfPk hpub hpad
      H pk (chal (m, ρ)) hz hyHub hyGate w hacc hhc
  have hbd := hbind cert hext
  have hinj : Function.Injective cert.es := PQSB.injective_of_tag87Accepts hext.accepts
  have htinj : Function.Injective cert.tags := PQSB.injective_tags_of_tag87Accepts hext.accepts
  have himg : univ.image cert.es = G := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro e hm; obtain ⟨i, -, rfl⟩ := mem_image.mp hm; exact hbd.1 i
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hGcard]
  have harr : PQSB.IsTag87Arrangement 84 G Tg cert.es cert.tags :=
    (PQSB.isTag87Arrangement_iff_union cert.es cert.tags).mpr
      ⟨hinj, himg, htinj, hbd.2.1, hext.accepts⟩
  refine ⟨cert, g, harr, hextr, ?_⟩
  unfold verifyWith
  simp only [Bool.and_eq_true]
  exact ⟨hbase, hchk⟩

/-! ## 8. Headline Layer-1 Corollaries (`B = 2^28` Shipping, `B = 2^24` Comparison, Capped, Strong) -/

/-- **Headline Corollary — `tags-87` at shipping epoch `B = 2^28` (Changed-Message One-Time
    Unforgeability):**
    For High-Security Lock (`N = 84`, `h = 9` star gates, `c = 5` deferred tags, `D = tag87D87`,
    `μ = 1`), 32-bit XOR-masked locktimes, 256-bit salts, and any epoch schedule of width
    `≤ 2^28` over `E_ep` epochs, every classical adversary with budgets `(Qc, Qh)` satisfies:
    `adv ≤ (10772/10000) · (q/(q - 18)) · baseBound(84, Qh) + baseBound(84, Qh) + saltError(Qc, E_ep, 2^256) + (Qc + 1) · α`,
    where `10772/10000 < 2^0.108` (`PQSB.tags87_twoLevel_C_valid_B28_bits`) and
    `α = tags87Alpha < 2^(-82.183)` (unconditional all 18 pubkeys, `tags87Alpha_bits`). -/
theorem unforgeable_twoLevel_tags87_B28
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (Qc Qh : Nat)
    (adv : Adversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256 × BitVec 32)
      Tags87Chal Tags87Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags87Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((10772 : ℝ≥0∞) / 10000) * tags87Gamma * hashChainBaseBound 84 Qh +
      hashChainBaseBound 84 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags87Alpha := by
  have h := unforgeable_twoLevel_resources (tags87Construction C yHub yGate) BitVec.xor sched
    (2 ^ 28) tags87Sim tags87Alpha tags87Gamma ((10772 : ℝ≥0∞) / 10000)
    (hashChainBaseBound 84) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags87_forgerBound C yHub yGate hr hc hdiff)
    (tags87_simulatable C yHub yGate)
    (tags87_epochRatioBound_B28 C yHub yGate)
    (fun q B_adv hB => hashChain_baseBound_le tags87_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh tags87_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

/-- **Capped-Try Corollary — `tags-87` at `B = 2^28` for arbitrary try cap `T`.** -/
theorem unforgeable_twoLevel_tags87_B28_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (T Qc Qh : Nat)
    (adv : Adversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256 × BitVec 32)
      Tags87Chal Tags87Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags87Construction C yHub yGate) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)) adv ≤
      ((10772 : ℝ≥0∞) / 10000) * tags87Gamma * hashChainBaseBound 84 Qh +
      hashChainBaseBound 84 Qh +
      saltError Qc ((T + 2 ^ 28 - 1) / 2 ^ 28) (2 ^ 256) + (Qc + 1) * tags87Alpha :=
  unforgeable_twoLevel_tags87_B28 C yHub yGate hr hc hdiff
    (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

/-- **Comparison Corollary — `tags-87` at `B = 2^24`:**
    replaces `10772/10000` (`< 0.108` bits) with `10048/10000` (`< 0.007` bits, via
    `PQSB.tags87_twoLevel_ratio_valid_B24_le`). -/
theorem unforgeable_twoLevel_tags87_B24
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (Qc Qh : Nat)
    (adv : Adversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256 × BitVec 32)
      Tags87Chal Tags87Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags87Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((10048 : ℝ≥0∞) / 10000) * tags87Gamma * hashChainBaseBound 84 Qh +
      hashChainBaseBound 84 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags87Alpha := by
  have h := unforgeable_twoLevel_resources (tags87Construction C yHub yGate) BitVec.xor sched
    (2 ^ 24) tags87Sim tags87Alpha tags87Gamma ((10048 : ℝ≥0∞) / 10000)
    (hashChainBaseBound 84) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags87_forgerBound C yHub yGate hr hc hdiff)
    (tags87_simulatable C yHub yGate)
    (tags87_epochRatioBound_B24 C yHub yGate)
    (fun q B_adv hB => hashChain_baseBound_le tags87_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh tags87_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

/-- **Capped-Try Corollary — `tags-87` at `B = 2^24` for arbitrary try cap `T`.** -/
theorem unforgeable_twoLevel_tags87_B24_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (T Qc Qh : Nat)
    (adv : Adversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256 × BitVec 32)
      Tags87Chal Tags87Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags87Construction C yHub yGate) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 24) locktimeIdx24 T)) adv ≤
      ((10048 : ℝ≥0∞) / 10000) * tags87Gamma * hashChainBaseBound 84 Qh +
      hashChainBaseBound 84 Qh +
      saltError Qc ((T + 2 ^ 24 - 1) / 2 ^ 24) (2 ^ 256) + (Qc + 1) * tags87Alpha :=
  unforgeable_twoLevel_tags87_B24 C yHub yGate hr hc hdiff
    (EpochSchedule.capped (by decide : 0 < 2 ^ 24) locktimeIdx24 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

/-- **Strong (Changed-Label) Corollary — `tags-87` at `B = 2^28` (Theorem C).** -/
theorem strong_unforgeable_twoLevel_tags87_B28
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (Qc Qh : Nat)
    (adv : Adversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256 × BitVec 32)
      Tags87Chal Tags87Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87Construction C yHub yGate) changedLabelRule
        (twoLevelSigner (tags87Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((10772 : ℝ≥0∞) / 10000) * tags87Gamma * hashChainBaseBound 84 Qh +
      hashChainBaseBound 84 Qh +
      saltError (Qc + 1) E_ep (2 ^ 256) +
      (Qc + 1) * (tags87Alpha / (1 - ENNReal.ofReal (PQSB.tags87ValidPMax : ℝ))) := by
  have hpMaxLt : ENNReal.ofReal (PQSB.tags87ValidPMax : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by exact_mod_cast tags87ValidPMax_lt_one)
  have hC := strong_unforgeable_twoLevel (tags87Construction C yHub yGate) BitVec.xor sched
    (2 ^ 28) tags87Sim tags87Alpha tags87Gamma ((10772 : ℝ≥0∞) / 10000)
    (ENNReal.ofReal (PQSB.tags87ValidPMax : ℝ)) Qc adv
    bitVecXor_isMaskAction hsched
    (tags87_forgerBound C yHub yGate hr hc hdiff)
    (tags87_simulatable C yHub yGate)
    (tags87_epochRatioBound_B28 C yHub yGate)
    (fun H k _ => tags87_successProb_le_validPMax C yHub yGate H k)
    hpMaxLt hQc
  have hB1 : Malleable.advantage (tags87Construction C yHub yGate).base
      ((tags87Construction C yHub yGate).simReduction tags87Sim adv) ≤
      hashChainBaseBound 84 Qh := by
    have hW := (tags87Construction C yHub yGate).simReduction_within tags87Sim adv Qh 0
      hQh tags87_simBudget
    have hle := hashChain_baseBound_le tags87_bucketSpan_pos (fun _ _ _ => true) tags87Adm
      (by decide) (Qh + 0) _ hW
    rw [Nat.add_zero] at hle
    exact hle
  have hB2 : Malleable.advantage (tags87Construction C yHub yGate).base
      ((tags87Construction C yHub yGate).botReduction adv) ≤ hashChainBaseBound 84 Qh := by
    change Malleable.advantage tags87Base _ ≤ _
    exact hashChain_baseBound_le tags87_bucketSpan_pos _ _ (by decide) Qh _
      ((tags87Construction C yHub yGate).botReduction_within adv Qh hQh)
  rw [card_bitVec256] at hC
  exact hC.trans (by gcongr)

/-- **Strong (Changed-Label) Corollary — `tags-87` at `B = 2^24` (Theorem C).** -/
theorem strong_unforgeable_twoLevel_tags87_B24
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (Qc Qh : Nat)
    (adv : Adversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256 × BitVec 32)
      Tags87Chal Tags87Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87Construction C yHub yGate) changedLabelRule
        (twoLevelSigner (tags87Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((10048 : ℝ≥0∞) / 10000) * tags87Gamma * hashChainBaseBound 84 Qh +
      hashChainBaseBound 84 Qh +
      saltError (Qc + 1) E_ep (2 ^ 256) +
      (Qc + 1) * (tags87Alpha / (1 - ENNReal.ofReal (PQSB.tags87ValidPMax : ℝ))) := by
  have hpMaxLt : ENNReal.ofReal (PQSB.tags87ValidPMax : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by exact_mod_cast tags87ValidPMax_lt_one)
  have hC := strong_unforgeable_twoLevel (tags87Construction C yHub yGate) BitVec.xor sched
    (2 ^ 24) tags87Sim tags87Alpha tags87Gamma ((10048 : ℝ≥0∞) / 10000)
    (ENNReal.ofReal (PQSB.tags87ValidPMax : ℝ)) Qc adv
    bitVecXor_isMaskAction hsched
    (tags87_forgerBound C yHub yGate hr hc hdiff)
    (tags87_simulatable C yHub yGate)
    (tags87_epochRatioBound_B24 C yHub yGate)
    (fun H k _ => tags87_successProb_le_validPMax C yHub yGate H k)
    hpMaxLt hQc
  have hB1 : Malleable.advantage (tags87Construction C yHub yGate).base
      ((tags87Construction C yHub yGate).simReduction tags87Sim adv) ≤
      hashChainBaseBound 84 Qh := by
    have hW := (tags87Construction C yHub yGate).simReduction_within tags87Sim adv Qh 0
      hQh tags87_simBudget
    have hle := hashChain_baseBound_le tags87_bucketSpan_pos (fun _ _ _ => true) tags87Adm
      (by decide) (Qh + 0) _ hW
    rw [Nat.add_zero] at hle
    exact hle
  have hB2 : Malleable.advantage (tags87Construction C yHub yGate).base
      ((tags87Construction C yHub yGate).botReduction adv) ≤ hashChainBaseBound 84 Qh := by
    change Malleable.advantage tags87Base _ ≤ _
    exact hashChain_baseBound_le tags87_bucketSpan_pos _ _ (by decide) Qh _
      ((tags87Construction C yHub yGate).botReduction_within adv Qh hQh)
  rw [card_bitVec256] at hC
  exact hC.trans (by gcongr)

end ConcreteLock

/-! ## 9. Public SHA-256 ROM + End-to-End Bitcoin Corollaries for `tags-87` (`2×` and Normal) -/

/-- Non-`SIGHASH_ALL` hub/gate distinctness predicate modulo `secpQ`: checks that for every gate
    `i : Fin 9` and non-`0x01` sighash byte `v ≠ 1`, the reduced hub digest differs from the
    reduced gate digest. Depends only on `v ≠ 1`. -/
noncomputable def nonAllHubGateDistinct9 (f : Fin 10 → Fin 256 → Fin (2 ^ 256)) : Bool :=
  @decide (∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
    secp256k1ZModReduction.reduce (f (Fin.last 9) v) ≠
    secp256k1ZModReduction.reduce (f i.castSucc v)) (Classical.propDecidable _)

private theorem nonAllHubGateDistinct9_eq_true_iff (f : Fin 10 → Fin 256 → Fin (2 ^ 256)) :
    nonAllHubGateDistinct9 f = true ↔
    ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      secp256k1ZModReduction.reduce (f (Fin.last 9) v) ≠
      secp256k1ZModReduction.reduce (f i.castSucc v) := by
  unfold nonAllHubGateDistinct9
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

section Sha256ROBitcoin

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)

/-- Key-independent base construction for `tags-87` used with `verifyWith` and `RO`-derived
    non-`SIGHASH_ALL` checks. -/
noncomputable def tags87BaseConstruction :
    Construction Tags87In (BitVec 160) Tags87Key Tags87Pk Tags87Sel Tags87Val 14
      Tags87Chal Tags87Payload :=
  tags87Construction C (fun _ => 0) (fun _ _ => 0)

/-- Non-`SIGHASH_ALL` verifier check for `tags-87` parameterized by a raw 256-bit digest table
    `f : Fin 10 → Fin 256 → Fin (2 ^ 256)`, guarding with `nonAllHubGateDistinct9 f` so the
    unconditional all-18-key `ForgerBoundLOnKeygen` holds for every `f`. In the concrete
    changed-payment theorems (Section 10), failure of `nonAllHubGateDistinct9` is bounded
    explicitly as a mod-`secpQ` SHA-256d collision (`(2 * nColl.choose 2) / 2^256`). -/
noncomputable def tags87CheckOfNonAll (f : Fin 10 → Fin 256 → Fin (2 ^ 256))
    (pk : Tags87Pk) (z : Tags87Chal) (g : Tags87Payload) : Bool :=
  nonAllHubGateDistinct9 f &&
    tags87Check C
      (fun v => secp256k1ZModReduction.reduce (f (Fin.last 9) v))
      (fun i v => secp256k1ZModReduction.reduce (f i.castSucc v))
      pk z g

private theorem star87AllKeysForF_congr_nonAll
    (yHub yHub' : Fin 256 → ZMod PQSB.secpQ)
    (yGate yGate' : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hHub : ∀ v ≠ 1, yHub v = yHub' v)
    (hGate : ∀ i, ∀ v ≠ 1, yGate i v = yGate' i v)
    (sVals : Fin 9 → ZMod PQSB.secpQ) (z : Tags87Chal) :
    PQSB.Script.Star87AllKeysForF C PQSB.Script.tag87D87 sVals yHub yGate id z ↔
    PQSB.Script.Star87AllKeysForF C PQSB.Script.tag87D87 sVals yHub' yGate' id z := by
  have hdigH : ∀ v, PQSB.dig yHub v (z (Fin.last 9)) = PQSB.dig yHub' v (z (Fin.last 9)) := by
    intro v
    unfold PQSB.dig
    split_ifs with hv
    · rfl
    · exact hHub v hv
  have hdigG : ∀ i v, PQSB.dig (yGate i) v (z i.castSucc) = PQSB.dig (yGate' i) v (z i.castSucc) := by
    intro i v
    unfold PQSB.dig
    split_ifs with hv
    · rfl
    · exact hGate i v hv
  unfold PQSB.Script.Star87AllKeysForF PQSB.Script.Star87GateAllKeysAccepts
  refine exists_congr fun pkSlot => forall_congr' fun i => and_congr_right fun _ => ?_
  cases pkSlot i with
  | b j =>
    dsimp only
    split_ifs
    · exact relaxedAccepts_congr_nonAll C _ _ yHub yHub' (yGate i) (yGate' i) _ _ hHub (hGate i)
    · unfold PQSB.Script.CrossKeyBAccepts; simp only [hdigH, hdigG]
  | a j =>
    dsimp only
    split_ifs
    · unfold PQSB.Script.CrossKeyAiAccepts; simp only [hdigH, hdigG]
    · unfold PQSB.Script.CrossKeyAjAccepts; simp only [hdigH, hdigG]

private theorem tags87CheckOfNonAll_nonAllOnly
    (f₁ f₂ : Fin 10 → Fin 256 → Fin (2 ^ 256)) (pk : Tags87Pk)
    (z : Tags87Chal) (g : Tags87Payload)
    (h : ∀ i v, v ≠ 1 → f₁ i v = f₂ i v) :
    tags87CheckOfNonAll C f₁ pk z g = tags87CheckOfNonAll C f₂ pk z g := by
  have h1 : nonAllHubGateDistinct9 f₁ = nonAllHubGateDistinct9 f₂ := by
    rw [Bool.eq_iff_iff, nonAllHubGateDistinct9_eq_true_iff, nonAllHubGateDistinct9_eq_true_iff]
    refine forall_congr' fun i => forall_congr' fun v => imp_congr_right fun hv => ?_
    rw [h (Fin.last 9) v hv, h i.castSucc v hv]
  have h2 :
      tags87Check C (fun v => secp256k1ZModReduction.reduce (f₁ (Fin.last 9) v))
        (fun i v => secp256k1ZModReduction.reduce (f₁ i.castSucc v)) pk z g =
      tags87Check C (fun v => secp256k1ZModReduction.reduce (f₂ (Fin.last 9) v))
        (fun i v => secp256k1ZModReduction.reduce (f₂ i.castSucc v)) pk z g := by
    rw [Bool.eq_iff_iff]
    unfold tags87Check
    rw [Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _)),
      Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))]
    exact star87AllKeysForF_congr_nonAll C _ _ _ _
      (fun v hv => congrArg secp256k1ZModReduction.reduce (h (Fin.last 9) v hv))
      (fun i v hv => congrArg secp256k1ZModReduction.reduce (h i.castSucc v hv)) g.sVals z
  unfold tags87CheckOfNonAll
  rw [h1, h2]

private theorem tags87CheckOfNonAll_forgerBound {M : Type}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (f : Fin 10 → Fin 256 → Fin (2 ^ 256)) :
    ForgerBoundLOnKeygen (tags87BaseConstruction C)
      (fun pk (_ : M × (BitVec 256 × BitVec 32)) z g => tags87CheckOfNonAll C f pk z g)
      tags87Alpha := by
  intro H k hk _ g₀ hg₀
  by_cases hd : nonAllHubGateDistinct9 f = true
  · have hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
        secp256k1ZModReduction.reduce (f (Fin.last 9) v) ≠
        secp256k1ZModReduction.reduce (f i.castSucc v) :=
      (nonAllHubGateDistinct9_eq_true_iff f).mp hd
    let yHub : Fin 256 → ZMod PQSB.secpQ := fun v =>
      secp256k1ZModReduction.reduce (f (Fin.last 9) v)
    let yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ := fun i v =>
      secp256k1ZModReduction.reduce (f i.castSucc v)
    have hk' : GeneratedKey (tags87Construction C yHub yGate) H k := hk
    have hg₀' : ∃ w, (tags87Construction C yHub yGate).search H k w = some g₀ := hg₀
    have hfb := tags87_forgerBound C yHub yGate hr hc hdiff H k hk' g₀ hg₀'
    refine (le_of_eq ?_).trans hfb
    exact prEvent_iff _ _ _ fun z => exists_congr fun g => by
      have hfull : (tags87BaseConstruction C).full g₀ =
          (tags87Construction C yHub yGate).full g₀ := rfl
      rw [hfull]
      simp only [tags87CheckOfNonAll, hd, Bool.true_and, tags87BaseConstruction,
        tags87Construction, yHub, yGate]
  · have hfalse : nonAllHubGateDistinct9 f = false := Bool.eq_false_iff.mpr hd
    have hzero :
        Pr{let z ← $ᵗ Tags87Chal}[
          ∃ g, tags87CheckOfNonAll C f ((tags87BaseConstruction C).base.pk k) z g = true ∧
            (tags87BaseConstruction C).base.verify H ((tags87BaseConstruction C).base.pk k)
              ((tags87BaseConstruction C).baseOf g).1 ((tags87BaseConstruction C).baseOf g).2 = true ∧
            (tags87BaseConstruction C).baseOf g ∈
              (tags87BaseConstruction C).base.mall H ((tags87BaseConstruction C).base.pk k)
                ((tags87BaseConstruction C).full g₀)] = 0 :=
      prEvent_eq_zero_of_forall_not _ _ fun z ⟨g, hchk, _⟩ => by
        simp [tags87CheckOfNonAll, hfalse] at hchk
    dsimp only
    rw [hzero]
    exact zero_le

/-- Generic public SHA-256 ROM two-level bound for `tags-87` at any epoch-width certificate
    `(B, CK)`. -/
private theorem unforgeable_twoLevel_tags87_sha256RO_of_ratio
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags87Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (B : Nat) (CK : ℝ≥0∞)
    (hsched : ∀ e, sched.size e ≤ B)
    (hratio : EpochRatioBound (tags87BaseConstruction C) B CK)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256) (BitVec 32)
      Tags87Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    advSha256TwoLevel (tags87BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      CK * tags87Gamma * hashChainBaseBound 84 qH +
      hashChainBaseBound 84 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  have hmain := unforgeable_twoLevel_sha256RO (tags87BaseConstruction C) hKdfBound specOfPk
    hht hseq hSigBound toMsg hmSpk secp256k1ZModReduction (tags87CheckOfNonAll C)
    (tags87CheckOfNonAll_nonAllOnly C) BitVec.xor sched B (kdfIdxUInt64 hE)
    tags87Sim tags87Alpha tags87Gamma CK (hashChainBaseBound 84) 0 qH qR adv
    bitVecXor_isMaskAction hsched (tags87CheckOfNonAll_forgerBound C hr hc)
    (tags87_simulatable C (fun _ => 0) (fun _ _ => 0)) hratio
    (fun q B_adv hB => hashChain_baseBound_le tags87_bucketSpan_pos _ _ (by decide) q B_adv hB)
    tags87_simBudget hb
  simpa only [Nat.add_zero, secp256k1ZModReduction_bias] using hmain

/-- **Public SHA-256 ROM Theorem for `tags-87` Two-Level (`2×`) at shipping width `B = 2^28`:**
    Models public SHA-256 as a single random oracle `R` (`single R` for KDF, `double R(R(·))`
    for `hashPrevouts`, `hashSequence`, `hashOutputs`, and all ALL/non-ALL BIP-143 sighashes). -/
theorem unforgeable_twoLevel_tags87_sha256RO_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags87Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256) (BitVec 32)
      Tags87Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    advSha256TwoLevel (tags87BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((10772 : ℝ≥0∞) / 10000) * tags87Gamma * hashChainBaseBound 84 qH +
      hashChainBaseBound 84 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags87_sha256RO_of_ratio C hr hc hKdfBound specOfPk hht hseq hSigBound
    toMsg hmSpk hE sched (2 ^ 28) ((10772 : ℝ≥0∞) / 10000) hsched
    (tags87_epochRatioBound_B28 C (fun _ => 0) (fun _ _ => 0)) qH qR adv hb

/-- **Public SHA-256 ROM Theorem for `tags-87` Two-Level (`2×`) at comparison width `B = 2^24`.** -/
theorem unforgeable_twoLevel_tags87_sha256RO_B24
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags87Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256) (BitVec 32)
      Tags87Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    advSha256TwoLevel (tags87BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((10048 : ℝ≥0∞) / 10000) * tags87Gamma * hashChainBaseBound 84 qH +
      hashChainBaseBound 84 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags87_sha256RO_of_ratio C hr hc hKdfBound specOfPk hht hseq hSigBound
    toMsg hmSpk hE sched (2 ^ 24) ((10048 : ℝ≥0∞) / 10000) hsched
    (tags87_epochRatioBound_B24 C (fun _ => 0) (fun _ _ => 0)) qH qR adv hb

/-- **Headline End-to-End Bitcoin Corollary for `tags-87` Two-Level (`2×`) at `B = 2^28`:**
    Public SHA-256 ROM + Layer-2 BIP-143 composed with `BitcoinRefinementAssumptions`. -/
theorem unforgeable_twoLevel_tags87_bitcoin_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags87Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256) (BitVec 32)
      Tags87Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (tags87BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    realForgeProb ≤
      ((10772 : ℝ≥0∞) / 10000) * tags87Gamma * hashChainBaseBound 84 qH +
      hashChainBaseBound 84 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags87_sha256RO_B28 C hr hc hKdfBound specOfPk hht hseq
      hSigBound toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

/-- **End-to-End Bitcoin Corollary for `tags-87` Two-Level (`2×`) at comparison width `B = 2^24`.** -/
theorem unforgeable_twoLevel_tags87_bitcoin_B24
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags87Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256) (BitVec 32)
      Tags87Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (tags87BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    realForgeProb ≤
      ((10048 : ℝ≥0∞) / 10000) * tags87Gamma * hashChainBaseBound 84 qH +
      hashChainBaseBound 84 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags87_sha256RO_B24 C hr hc hKdfBound specOfPk hht hseq
      hSigBound toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

/-- **Public SHA-256 ROM Theorem for `tags-87` Normal (`fresh`) Mode:**
    `C = 1` (no epoch-ratio factor), `T` tries at fixed `nLockTime = lt₀`. -/
theorem unforgeable_fresh_tags87_sha256RO
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : Tags87Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256) (BitVec 32)
      Tags87Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    advSha256Fresh (tags87BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87CheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv ≤
      tags87Gamma * hashChainBaseBound 84 qH +
      hashChainBaseBound 84 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags87Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  have hmain := unforgeable_fresh_sha256RO (tags87BaseConstruction C) hKdfBound specOfPk
    hht hseq hSigBound toMsg hmSpk secp256k1ZModReduction (tags87CheckOfNonAll C)
    (tags87CheckOfNonAll_nonAllOnly C) (freshLabelAt lt₀) (kdfIdxUInt64 hT)
    tags87Sim tags87Alpha tags87Gamma (hashChainBaseBound 84) 0 qH qR adv
    (tags87CheckOfNonAll_forgerBound C hr hc)
    (tags87_simulatable C (fun _ => 0) (fun _ _ => 0))
    (fun q B_adv hB => hashChain_baseBound_le tags87_bucketSpan_pos _ _ (by decide) q B_adv hB)
    tags87_simBudget hb
  simpa only [Nat.add_zero, secp256k1ZModReduction_bias] using hmain

/-- **Headline End-to-End Bitcoin Corollary for `tags-87` Normal (`fresh`) Mode.** -/
theorem unforgeable_fresh_tags87_bitcoin
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : Tags87Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256) (BitVec 32)
      Tags87Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256Fresh (tags87BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87CheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv)) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    realForgeProb ≤
      tags87Gamma * hashChainBaseBound 84 qH +
      hashChainBaseBound 84 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags87Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_fresh_tags87_sha256RO C hr hc hKdfBound specOfPk hht hseq hSigBound
      toMsg hmSpk lt₀ hT qH qR adv hb
    gcongr)

end Sha256ROBitcoin

/-! ## 10. Concrete Changed-Payment Refinement & Explicit Non-ALL Collision Bound (`tags-87`) -/

section ConcreteBitcoin

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)

/-- **Concrete Script-to-`verifyWith` Soundness Bridge for `tags-87`:**
    Given `evalSegwitV0 = true` on `tags87LockScript`, `CryptoSpec`, BIP-143 digest agreement
    with `R`, `Tags87WitnessHashChainOK`, and `nonAllHubGateDistinct9 = true` on `(m, s, lt)`,
    derives `tags87ExtractPayload w = some g` and full `verifyWith ... (checkOfNonAllSha256 ...)`
    without taking `Tag87Extracted` or `Tag87OpeningBound` as inputs. -/
theorem tags87_evalSegwit_to_verifyWith {M : Type} {maxLen : Nat}
    (h36 : 36 ≤ maxLen)
    (specOfPk : Tags87Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (pubOfPk padOfPk : Tags87Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : Tags87In → BitVec 160) (R : BoundedBytes maxLen → Bytes32)
    (pk : Tags87Pk) (m : M) (s : BitVec 256) (lt : BitVec 32) (w : List ByteArray)
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (hacc : PQSB.Script.evalSegwitV0 ops (tags87LockScript pubOfPk padOfPk pk) w = true)
    (hdig : ∀ (k : Fin 10) (v : Fin 256),
      dig .witnessV0 (tags87CodeAfterSep pubOfPk padOfPk pk k) v =
        secp256k1ZModReduction.reduce
          (bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
            (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
            R (toMsg m) s lt k v))
    (hhc : Tags87WitnessHashChainOK C ops H pk w)
    (hdist : nonAllHubGateDistinct9
      (fun k v => bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
        (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
        R (toMsg m) s lt k v) = true) :
    ∃ g, tags87ExtractPayload w = some g ∧
      verifyWith (tags87BaseConstruction C)
        (checkOfNonAllSha256 h36 specOfPk hSigBound toMsg (tags87CheckOfNonAll C) R)
        H (sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R)
        pk m (s, lt) g = true := by
  let fR : Fin 10 → Fin 256 → Fin (2 ^ 256) := fun k v =>
    bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
      (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _) R (toMsg m) s lt k v
  let yHub : Fin 256 → ZMod PQSB.secpQ := fun v => secp256k1ZModReduction.reduce (fR (Fin.last 9) v)
  let yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ := fun i v =>
    secp256k1ZModReduction.reduce (fR i.castSucc v)
  have hz : ∀ k : Fin 10, dig .witnessV0 (tags87CodeAfterSep pubOfPk padOfPk pk k) 1 =
      sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R (m, s, lt) k :=
    fun k => by
      rw [hdig k 1]
      exact bip143NonAllSha256dDigest_one_eq_sha256dChal h36 (specOfPk pk) (hht pk) (hSigBound pk)
        toMsg secp256k1ZModReduction R m s lt k
  obtain ⟨_, g, -, -, -, hextr, hbase, hchk⟩ :=
    tags87_evalSegwit_extract_core C yHub yGate ops dig decodePt hspec pubOfPk padOfPk hpub hpad
      H pk _ hz (fun v _ => hdig (Fin.last 9) v) (fun i v _ => hdig i.castSucc v) w hacc hhc
  refine ⟨g, hextr, ?_⟩
  unfold verifyWith checkOfNonAllSha256 tags87CheckOfNonAll tags87BaseConstruction
  simp only [Bool.and_eq_true]
  exact ⟨hbase, hdist, hchk⟩

/-! ### Explicit `Sha256OutTree` Bound on Non-ALL Hub/Gate Mod-`secpQ` Collisions -/

end ConcreteBitcoin

private theorem two_mul_secpQ_gt_pow256 : 2 ^ 256 < 2 * PQSB.secpQ := by decide +kernel

private theorem secpQ_lt_pow256 : PQSB.secpQ < 2 ^ 256 := by decide +kernel

/-- All `Bytes32` values (at most `2`) reducing to the same residue modulo `PQSB.secpQ` as `d`. -/
private def modSecpQFiber (d : Bytes32) : List Bytes32 :=
  let r := (bytes32EquivFin256 d).val % PQSB.secpQ
  have hr : r < 2 ^ 256 := lt_trans (Nat.mod_lt _ PQSB.secpQ_pos) secpQ_lt_pow256
  let b0 := bytes32EquivFin256.symm ⟨r, hr⟩
  if h2 : r + PQSB.secpQ < 2 ^ 256 then
    [b0, bytes32EquivFin256.symm ⟨r + PQSB.secpQ, h2⟩]
  else [b0]

private theorem modSecpQFiber_length_le (d : Bytes32) : (modSecpQFiber d).length ≤ 2 := by
  unfold modSecpQFiber
  dsimp only
  split_ifs <;> simp

private theorem mem_modSecpQFiber_of_reduce_eq {d₁ d₂ : Bytes32}
    (h : secp256k1ZModReduction.reduce (bytes32EquivFin256 d₁) =
         secp256k1ZModReduction.reduce (bytes32EquivFin256 d₂)) :
    d₁ ∈ modSecpQFiber d₂ := by
  have hfin : secp256k1Reduction.reduce (bytes32EquivFin256 d₁) =
      secp256k1Reduction.reduce (bytes32EquivFin256 d₂) :=
    finEquivZModSecpQ.injective h
  have hmod : (bytes32EquivFin256 d₁).val % PQSB.secpQ =
      (bytes32EquivFin256 d₂).val % PQSB.secpQ := by
    have h1 := congrArg Fin.val hfin
    dsimp only [secp256k1Reduction, modReduction, reduceMod] at h1
    exact h1
  set n := (bytes32EquivFin256 d₁).val
  set r := (bytes32EquivFin256 d₂).val % PQSB.secpQ
  have hnlt : n < 2 ^ 256 := (bytes32EquivFin256 d₁).isLt
  have hq := two_mul_secpQ_gt_pow256
  have hdiv : n = PQSB.secpQ * (n / PQSB.secpQ) + r := by
    rw [← hmod]; exact (Nat.div_add_mod n PQSB.secpQ).symm
  have hqlt : n / PQSB.secpQ < 2 := by
    have h1 : PQSB.secpQ * (n / PQSB.secpQ) < PQSB.secpQ * 2 := by
      calc PQSB.secpQ * (n / PQSB.secpQ)
          ≤ PQSB.secpQ * (n / PQSB.secpQ) + r := Nat.le_add_right _ _
        _ = n := hdiv.symm
        _ < 2 ^ 256 := hnlt
        _ < 2 * PQSB.secpQ := hq
        _ = PQSB.secpQ * 2 := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left h1
  unfold modSecpQFiber
  dsimp only
  have hq01 : n / PQSB.secpQ = 0 ∨ n / PQSB.secpQ = 1 := by
    cases hqval : n / PQSB.secpQ with
    | zero => exact Or.inl rfl
    | succ k =>
      rw [hqval] at hqlt
      have hk0 : k = 0 := by omega
      exact Or.inr (by rw [hk0])
  rcases hq01 with h0 | h1
  · have hnr : n = r := by rw [h0, mul_zero, zero_add] at hdiv; exact hdiv
    have hd : d₁ = bytes32EquivFin256.symm ⟨r, lt_trans (Nat.mod_lt _ PQSB.secpQ_pos) secpQ_lt_pow256⟩ := by
      apply bytes32EquivFin256.injective
      rw [bytes32EquivFin256.apply_symm_apply]
      exact Fin.ext hnr
    split_ifs <;> simp [hd, r]
  · have hnr : n = r + PQSB.secpQ := by rw [h1, mul_one, add_comm] at hdiv; exact hdiv
    have hrq : r + PQSB.secpQ < 2 ^ 256 := hnr ▸ hnlt
    have hd : d₁ = bytes32EquivFin256.symm ⟨r + PQSB.secpQ, hrq⟩ := by
      apply bytes32EquivFin256.injective
      rw [bytes32EquivFin256.apply_symm_apply]
      exact Fin.ext hnr
    rw [dite_eq_left hrq]
    simp [hd, r]

private def BoundedDouble {D A : Type} : Nat → Nat → Sha256OutTree D A → Prop
  | _, _, .done => True
  | prev, rem, .query _ badSet next =>
    0 < rem ∧ badSet.length ≤ 2 * prev ∧ ∀ u, BoundedDouble (prev + 1) (rem - 1) (next u)

private theorem boundedDouble_mono {D A : Type} {t : Sha256OutTree D A} {prev rem₁ rem₂ : Nat}
    (hle : rem₁ ≤ rem₂) (hb : BoundedDouble prev rem₁ t) : BoundedDouble prev rem₂ t := by
  induction t generalizing prev rem₁ rem₂ with
  | done => trivial
  | query p badSet next ih =>
    obtain ⟨hpos, hlen, hnext⟩ := hb
    exact ⟨by omega, hlen, fun u => ih u (by omega) (hnext u)⟩

private theorem sha256OutTree_hits_le_double {D A : Type}
    [Finite D] [DecidableEq D] [Fintype A] [SampleableType A] [SampleableType (D → A)]
    (t : Sha256OutTree D A) (avoid : List D) (prev rem : Nat)
    (hfresh : t.Fresh avoid) (hb : BoundedDouble prev rem t) :
    Pr{let R ← $ᵗ (D → A)}[t.hits R] ≤
      ((∑ k ∈ Finset.range rem, (2 * (prev + k)) : ℕ) : ℝ≥0∞) / Fintype.card A := by
  induction t generalizing avoid prev rem with
  | done => simp [Sha256OutTree.hits]
  | query p badSet next ih =>
    obtain ⟨hp_not, hfresh_next⟩ := hfresh
    obtain ⟨hpos, hlen, hb_next⟩ := hb
    obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
    rw [prEvent_uniformTable_update (R := fun _ => A) p]
    have hiff : ∀ (u : A) (R : D → A),
        (Sha256OutTree.query p badSet next).hits (Function.update R p u) ↔
          u ∈ badSet ∨ (next u).hits R := by
      intro u R
      simp only [Sha256OutTree.hits, Function.update_self]
      exact or_congr_right (Sha256OutTree.hits_update_of_fresh (next u) (p :: avoid)
        (hfresh_next u) R p List.mem_cons_self u)
    have heq :
        Pr{let u ← $ᵗ A; let R ← $ᵗ (D → A)}[
          (Sha256OutTree.query p badSet next).hits (Function.update R p u)] =
        Pr{let u ← $ᵗ A; let R ← $ᵗ (D → A)}[u ∈ badSet ∨ (next u).hits R] :=
      prEvent_bind_congr' ($ᵗ A) _ _ fun u => prEvent_iff _ _ _ (hiff u)
    rw [heq]
    have hor :
        Pr{let u ← $ᵗ A; let R ← $ᵗ (D → A)}[u ∈ badSet ∨ (next u).hits R] ≤
        Pr{let u ← $ᵗ A}[u ∈ badSet] +
        Pr{let u ← $ᵗ A; let R ← $ᵗ (D → A)}[(next u).hits R] := by
      have h := prEvent_or_le (do let u ← $ᵗ A; let R ← $ᵗ (D → A); pure (u, R) : ProbComp _)
        (fun z => z.1 ∈ badSet) (fun z => (next z.1).hits z.2)
      simpa only [prEvent_norm, pr_add_unused] using h
    have h1 : Pr{let u ← $ᵗ A}[u ∈ badSet] ≤ ((2 * prev : ℕ) : ℝ≥0∞) / Fintype.card A :=
      (SampleableType.prEvent_uniformSample_mem_le badSet).trans (by gcongr)
    have h2 : Pr{let u ← $ᵗ A; let R ← $ᵗ (D → A)}[(next u).hits R] ≤
        ((∑ k ∈ Finset.range r, (2 * (prev + 1 + k)) : ℕ) : ℝ≥0∞) / Fintype.card A :=
      prEvent_bind_le' ($ᵗ A) _ _ fun u _ => ih u (p :: avoid) (prev + 1) r (hfresh_next u) (hb_next u)
    refine hor.trans ((add_le_add h1 h2).trans ?_)
    rw [← ENNReal.add_div]
    have hsum : 2 * prev + ∑ k ∈ Finset.range r, (2 * (prev + 1 + k)) =
        ∑ k ∈ Finset.range (r + 1), (2 * (prev + k)) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by omega
    exact le_of_eq (by rw [← Nat.cast_add, hsum])

private theorem sum_range_two_mul_eq (n : Nat) :
    ∑ k ∈ Finset.range n, (2 * (0 + k)) = 2 * n.choose 2 := by
  have h := Sha256OutTree.sum_range_add_eq n 0
  simp only [Nat.add_zero, zero_mul] at h
  calc ∑ k ∈ Finset.range n, (2 * (0 + k))
      = 2 * ∑ k ∈ Finset.range n, (0 + k) := by rw [Finset.mul_sum]
    _ = 2 * n.choose 2 := by rw [h]

private theorem bip143GeneralPreimage_inj_idx {d : Nat} (ctx : Bip143VaultContext d)
    (oh : Bytes32) (lt : UInt32) (v : Fin 256) {i₁ i₂ : Fin d}
    (h : bip143GeneralPreimage ctx i₁ oh lt v = bip143GeneralPreimage ctx i₂ oh lt v) :
    i₁ = i₂ := by
  let base := v.val % 32
  let acp := (v.val / 128) % 2 = 1
  let ctx' : Bip143VaultContext d :=
    { ctx with
      hashPrevouts := if acp then zeroBytes32 else ctx.hashPrevouts
      hashSequence := if acp ∨ base = 2 ∨ base = 3 then zeroBytes32 else ctx.hashSequence
      hashType := UInt32.ofNat v.val }
  have h' : bip143EncodeSig ctx' (i₁, oh, lt) = bip143EncodeSig ctx' (i₂, oh, lt) := h
  exact (Prod.mk.inj (bip143EncodeSig_injective ctx' h')).1

section CollTree

variable {maxLen : Nat}

private abbrev CollCache (maxLen : Nat) := List (BoundedBytes maxLen × Bytes32)

private def cacheLookup (c : CollCache maxLen) (p : BoundedBytes maxLen) : Option Bytes32 :=
  (c.find? fun kv => kv.1 == p).map Prod.snd

private def cacheGet (c : CollCache maxLen) (p : BoundedBytes maxLen) : Bytes32 :=
  (cacheLookup c p).getD zeroBytes32

private def collBadSet (c : CollCache maxLen) : List Bytes32 :=
  c.flatMap fun kv => modSecpQFiber kv.2

private theorem collBadSet_length_le (c : CollCache maxLen) :
    (collBadSet c).length ≤ 2 * c.length := by
  induction c with
  | nil => simp [collBadSet]
  | cons kv rest ih =>
    simp only [collBadSet, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have h1 := modSecpQFiber_length_le kv.2
    omega

private def CacheConsistent (R : BoundedBytes maxLen → Bytes32) (c : CollCache maxLen) : Prop :=
  ∀ kv ∈ c, R kv.1 = kv.2

private def CacheNoModColl (c : CollCache maxLen) : Prop :=
  ∀ kv₁ ∈ c, ∀ kv₂ ∈ c, kv₁.1 ≠ kv₂.1 →
    secp256k1ZModReduction.reduce (bytes32EquivFin256 kv₁.2) ≠
    secp256k1ZModReduction.reduce (bytes32EquivFin256 kv₂.2)

private theorem cacheLookup_some_of_mem {R : BoundedBytes maxLen → Bytes32} {c : CollCache maxLen}
    (hc : CacheConsistent R c) {p : BoundedBytes maxLen} {d : Bytes32}
    (hl : cacheLookup c p = some d) : R p = d := by
  unfold cacheLookup at hl
  obtain ⟨kv, hfind, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hmem := List.mem_of_find?_eq_some hfind
  have heq : kv.1 = p := by simpa using List.find?_some hfind
  rw [← heq]
  exact hc kv hmem

private theorem cacheGet_eq_of_mem {R : BoundedBytes maxLen → Bytes32} {c : CollCache maxLen}
    (hc : CacheConsistent R c) {p : BoundedBytes maxLen} (hm : p ∈ c.map Prod.fst) :
    cacheGet c p = R p := by
  have hex : ∃ kv ∈ c, (kv.1 == p) = true := by
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hm
    exact ⟨kv, hkv, by simp⟩
  have hsome : (c.find? fun kv => kv.1 == p).isSome = true := List.find?_isSome.mpr hex
  obtain ⟨kv, hfind⟩ := Option.isSome_iff_exists.mp hsome
  have hlu : cacheLookup c p = some kv.2 := by simp [cacheLookup, hfind]
  unfold cacheGet
  rw [hlu, Option.getD_some]
  exact (cacheLookup_some_of_mem hc hlu).symm

private def collQueryOne (p : BoundedBytes maxLen) (c : CollCache maxLen)
    (cont : Bytes32 → CollCache maxLen → Sha256OutTree (BoundedBytes maxLen) Bytes32) :
    Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
  match cacheLookup c p with
  | some d => cont d c
  | none => .query p (collBadSet c) fun d => cont d ((p, d) :: c)

private theorem collQueryOne_fresh (p : BoundedBytes maxLen) (c : CollCache maxLen) (cont)
    (hcont : ∀ d c', (∀ x ∈ c.map Prod.fst, x ∈ c'.map Prod.fst) → p ∈ c'.map Prod.fst →
      (cont d c').Fresh (c'.map Prod.fst)) :
    (collQueryOne p c cont).Fresh (c.map Prod.fst) := by
  unfold collQueryOne
  cases hlu : cacheLookup c p with
  | some d =>
    unfold cacheLookup at hlu
    obtain ⟨kv, hfind, rfl⟩ := Option.map_eq_some_iff.mp hlu
    have hp : p ∈ c.map Prod.fst := by
      have heq : kv.1 = p := by simpa using List.find?_some hfind
      exact List.mem_map.mpr ⟨kv, List.mem_of_find?_eq_some hfind, heq⟩
    exact hcont kv.2 c (fun _ h => h) hp
  | none =>
    have hnot : p ∉ c.map Prod.fst := by
      intro hm
      obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hm
      have hsome : (c.find? fun x => x.1 == kv.1).isSome = true :=
        List.find?_isSome.mpr ⟨kv, hkv, by simp⟩
      unfold cacheLookup at hlu
      rw [Option.map_eq_none_iff] at hlu
      rw [hlu] at hsome
      simp at hsome
    refine ⟨hnot, fun u => ?_⟩
    exact hcont u ((p, u) :: c) (fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self

private theorem collQueryOne_bounded (p : BoundedBytes maxLen) (c : CollCache maxLen)
    (prev rem : Nat) (hcp : c.length ≤ prev) (hrem : 0 < rem) (cont)
    (hcont : ∀ d c', c'.length ≤ prev + 1 → BoundedDouble (prev + 1) (rem - 1) (cont d c'))
    (hcont0 : ∀ d, BoundedDouble prev rem (cont d c)) :
    BoundedDouble prev rem (collQueryOne p c cont) := by
  unfold collQueryOne
  cases cacheLookup c p with
  | some d => exact hcont0 d
  | none =>
    refine ⟨hrem, (collBadSet_length_le c).trans (by omega), fun u =>
      hcont u ((p, u) :: c) (by simp; omega)⟩

private theorem collQueryOne_not_hits {R : BoundedBytes maxLen → Bytes32}
    (p : BoundedBytes maxLen) (c : CollCache maxLen) (cont)
    (hcons : CacheConsistent R c) (hnoc : CacheNoModColl c)
    (hnot : ¬ (collQueryOne p c cont).hits R) :
    ∃ c', CacheConsistent R c' ∧ CacheNoModColl c' ∧
      (∀ kv ∈ c, kv ∈ c') ∧ (p, R p) ∈ c' ∧ ¬ (cont (R p) c').hits R := by
  unfold collQueryOne at hnot
  cases hlu : cacheLookup c p with
  | some d =>
    rw [hlu] at hnot
    have hRd : R p = d := cacheLookup_some_of_mem hcons hlu
    unfold cacheLookup at hlu
    obtain ⟨kv, hfind, rfl⟩ := Option.map_eq_some_iff.mp hlu
    have heq : kv.1 = p := by simpa using List.find?_some hfind
    have hmem : (p, R p) ∈ c := by
      have hm := List.mem_of_find?_eq_some hfind
      rcases kv with ⟨k1, k2⟩
      dsimp only at heq hRd
      subst heq; rw [hRd]; exact hm
    exact ⟨c, hcons, hnoc, fun _ h => h, hmem, hRd ▸ hnot⟩
  | none =>
    rw [hlu] at hnot
    simp only [Sha256OutTree.hits, not_or] at hnot
    obtain ⟨hnbad, hncont⟩ := hnot
    refine ⟨(p, R p) :: c, ?_, ?_, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self, hncont⟩
    · intro kv hkv
      rcases List.mem_cons.mp hkv with rfl | hkv'
      · rfl
      · exact hcons kv hkv'
    · intro kv₁ h1 kv₂ h2 hne hred
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · exact hne rfl
      · exact hnbad (List.mem_flatMap.mpr ⟨kv₂, h2', mem_modSecpQFiber_of_reduce_eq hred⟩)
      · exact hnbad (List.mem_flatMap.mpr ⟨kv₁, h1', mem_modSecpQFiber_of_reduce_eq hred.symm⟩)
      · exact hnoc kv₁ h1' kv₂ h2' hne hred

private def collQueryDouble (h32 : 32 ≤ maxLen) (p : BoundedBytes maxLen) (c : CollCache maxLen)
    (cont : Bytes32 → CollCache maxLen → Sha256OutTree (BoundedBytes maxLen) Bytes32) :
    Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
  collQueryOne p c fun d1 c1 => collQueryOne (embed32 h32 d1) c1 cont

private theorem collQueryDouble_fresh (h32 : 32 ≤ maxLen) (p : BoundedBytes maxLen)
    (c : CollCache maxLen) (cont)
    (hcont : ∀ d c', (∀ x ∈ c.map Prod.fst, x ∈ c'.map Prod.fst) →
      (cont d c').Fresh (c'.map Prod.fst)) :
    (collQueryDouble h32 p c cont).Fresh (c.map Prod.fst) :=
  collQueryOne_fresh p c _ fun d1 c1 hsub1 _ =>
    collQueryOne_fresh (embed32 h32 d1) c1 cont fun d2 c2 hsub2 _ =>
      hcont d2 c2 fun x hx => hsub2 x (hsub1 x hx)

private theorem collQueryDouble_bounded (h32 : 32 ≤ maxLen) (p : BoundedBytes maxLen)
    (c : CollCache maxLen) (prev rem : Nat) (hcp : c.length ≤ prev) (hrem : 2 ≤ rem) (cont)
    (hcont : ∀ k ≤ 2, ∀ d c', c'.length ≤ prev + k → BoundedDouble (prev + k) (rem - k) (cont d c')) :
    BoundedDouble prev rem (collQueryDouble h32 p c cont) :=
  collQueryOne_bounded p c prev rem hcp (by omega) _
    (fun d1 c1 hc1 => collQueryOne_bounded (embed32 h32 d1) c1 (prev + 1) (rem - 1) hc1 (by omega) cont
      (fun d2 c2 hc2 => by
        have h := hcont 2 (le_refl 2) d2 c2 (by omega)
        simpa [Nat.add_assoc, Nat.sub_sub] using h)
      (fun d2 => hcont 1 (by omega) d2 c1 hc1))
    (fun d1 => collQueryOne_bounded (embed32 h32 d1) c prev rem hcp (by omega) cont
      (fun d2 c2 hc2 => hcont 1 (by omega) d2 c2 hc2)
      (fun d2 => hcont 0 (by omega) d2 c (by simpa using hcp)))

private theorem collQueryDouble_not_hits {R : BoundedBytes maxLen → Bytes32}
    (h32 : 32 ≤ maxLen) (p : BoundedBytes maxLen) (c : CollCache maxLen) (cont)
    (hcons : CacheConsistent R c) (hnoc : CacheNoModColl c)
    (hnot : ¬ (collQueryDouble h32 p c cont).hits R) :
    ∃ c', CacheConsistent R c' ∧ CacheNoModColl c' ∧
      (∀ kv ∈ c, kv ∈ c') ∧ (p, R p) ∈ c' ∧ (embed32 h32 (R p), sha256d h32 R p) ∈ c' ∧
      ¬ (cont (sha256d h32 R p) c').hits R := by
  obtain ⟨c1, hc1, hnoc1, hsub1, hp1, hnot1⟩ := collQueryOne_not_hits p c _ hcons hnoc hnot
  obtain ⟨c2, hc2, hnoc2, hsub2, hp2, hnot2⟩ :=
    collQueryOne_not_hits (embed32 h32 (R p)) c1 cont hc1 hnoc1 hnot1
  exact ⟨c2, hc2, hnoc2, fun kv hkv => hsub2 kv (hsub1 kv hkv), hsub2 _ hp1, hp2, hnot2⟩

private def collQueryList (ps : List (BoundedBytes maxLen)) (c : CollCache maxLen)
    (cont : CollCache maxLen → Sha256OutTree (BoundedBytes maxLen) Bytes32) :
    Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
  match ps with
  | [] => cont c
  | p :: rest => collQueryOne p c fun _ c' => collQueryList rest c' cont

private theorem collQueryList_fresh (ps : List (BoundedBytes maxLen)) (c : CollCache maxLen) (cont)
    (hcont : ∀ c', (∀ x ∈ c.map Prod.fst, x ∈ c'.map Prod.fst) → (cont c').Fresh (c'.map Prod.fst)) :
    (collQueryList ps c cont).Fresh (c.map Prod.fst) := by
  induction ps generalizing c with
  | nil => exact hcont c (fun _ h => h)
  | cons p rest ih =>
    exact collQueryOne_fresh p c _ fun _ c1 hsub1 _ =>
      ih c1 fun c2 hsub2 => hcont c2 fun x hx => hsub2 x (hsub1 x hx)

private theorem collQueryList_bounded (ps : List (BoundedBytes maxLen)) (c : CollCache maxLen)
    (prev rem : Nat) (hcp : c.length ≤ prev) (hrem : ps.length ≤ rem) (cont)
    (hcont : ∀ k ≤ ps.length, ∀ c', c'.length ≤ prev + k →
      BoundedDouble (prev + k) (rem - k) (cont c')) :
    BoundedDouble prev rem (collQueryList ps c cont) := by
  induction ps generalizing c prev rem with
  | nil =>
    simp only [collQueryList]
    simpa using hcont 0 (le_refl 0) c (by simpa using hcp)
  | cons p rest ih =>
    simp only [List.length_cons] at hrem
    exact collQueryOne_bounded p c prev rem hcp (by omega) _
      (fun _ c1 hc1 => ih c1 (prev + 1) (rem - 1) hc1 (by omega) fun k hk c2 hc2 => by
        have h := hcont (k + 1) (by simp; omega) c2 (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.sub_sub] using h)
      (fun _ => ih c prev rem hcp (by omega) fun k hk c2 hc2 =>
        hcont k (by simp; omega) c2 hc2)

private theorem collQueryList_not_hits {R : BoundedBytes maxLen → Bytes32}
    (ps : List (BoundedBytes maxLen)) (c : CollCache maxLen) (cont)
    (hcons : CacheConsistent R c) (hnoc : CacheNoModColl c)
    (hnot : ¬ (collQueryList ps c cont).hits R) :
    ∃ c', CacheConsistent R c' ∧ CacheNoModColl c' ∧
      (∀ kv ∈ c, kv ∈ c') ∧ (∀ p ∈ ps, (p, R p) ∈ c') ∧ ¬ (cont c').hits R := by
  induction ps generalizing c with
  | nil => exact ⟨c, hcons, hnoc, fun _ h => h, (fun _ h => by cases h), hnot⟩
  | cons p rest ih =>
    obtain ⟨c1, hc1, hnoc1, hsub1, hp1, hnot1⟩ := collQueryOne_not_hits p c _ hcons hnoc hnot
    obtain ⟨c2, hc2, hnoc2, hsub2, hps2, hnot2⟩ := ih c1 hc1 hnoc1 hnot1
    refine ⟨c2, hc2, hnoc2, fun kv hkv => hsub2 kv (hsub1 kv hkv), fun q hq => ?_, hnot2⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hsub2 _ hp1
    · exact hps2 q hq'

private def collQueryDoubleList (h32 : 32 ≤ maxLen) (ps : List (BoundedBytes maxLen))
    (c : CollCache maxLen)
    (cont : CollCache maxLen → Sha256OutTree (BoundedBytes maxLen) Bytes32) :
    Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
  match ps with
  | [] => cont c
  | p :: rest => collQueryDouble h32 p c fun _ c' => collQueryDoubleList h32 rest c' cont

private theorem collQueryDoubleList_fresh (h32 : 32 ≤ maxLen)
    (ps : List (BoundedBytes maxLen)) (c : CollCache maxLen) (cont)
    (hcont : ∀ c', (∀ x ∈ c.map Prod.fst, x ∈ c'.map Prod.fst) → (cont c').Fresh (c'.map Prod.fst)) :
    (collQueryDoubleList h32 ps c cont).Fresh (c.map Prod.fst) := by
  induction ps generalizing c with
  | nil => exact hcont c (fun _ h => h)
  | cons p rest ih =>
    exact collQueryDouble_fresh h32 p c _ fun _ c1 hsub1 =>
      ih c1 fun c2 hsub2 => hcont c2 fun x hx => hsub2 x (hsub1 x hx)

private theorem collQueryDoubleList_bounded (h32 : 32 ≤ maxLen)
    (ps : List (BoundedBytes maxLen)) (c : CollCache maxLen)
    (prev rem : Nat) (hcp : c.length ≤ prev) (hrem : 2 * ps.length ≤ rem) (cont)
    (hcont : ∀ k ≤ 2 * ps.length, ∀ c', c'.length ≤ prev + k →
      BoundedDouble (prev + k) (rem - k) (cont c')) :
    BoundedDouble prev rem (collQueryDoubleList h32 ps c cont) := by
  induction ps generalizing c prev rem with
  | nil =>
    simp only [collQueryDoubleList]
    simpa using hcont 0 (le_refl 0) c (by simpa using hcp)
  | cons p rest ih =>
    simp only [List.length_cons] at hrem
    exact collQueryDouble_bounded h32 p c prev rem hcp (by omega) _
      fun j hj _ c1 hc1 =>
        ih c1 (prev + j) (rem - j) hc1 (by omega) fun k hk c2 hc2 => by
          have h := hcont (j + k) (by simp; omega) c2 (by omega)
          simpa [Nat.add_assoc, Nat.sub_sub] using h

private theorem collQueryDoubleList_not_hits {R : BoundedBytes maxLen → Bytes32}
    (h32 : 32 ≤ maxLen) (ps : List (BoundedBytes maxLen)) (c : CollCache maxLen) (cont)
    (hcons : CacheConsistent R c) (hnoc : CacheNoModColl c)
    (hnot : ¬ (collQueryDoubleList h32 ps c cont).hits R) :
    ∃ c', CacheConsistent R c' ∧ CacheNoModColl c' ∧
      (∀ kv ∈ c, kv ∈ c') ∧
      (∀ p ∈ ps, (p, R p) ∈ c' ∧ (embed32 h32 (R p), sha256d h32 R p) ∈ c') ∧
      ¬ (cont c').hits R := by
  induction ps generalizing c with
  | nil => exact ⟨c, hcons, hnoc, fun _ h => h, (fun _ h => by cases h), hnot⟩
  | cons p rest ih =>
    obtain ⟨c1, hc1, hnoc1, hsub1, hp1, hpe1, hnot1⟩ :=
      collQueryDouble_not_hits h32 p c _ hcons hnoc hnot
    obtain ⟨c2, hc2, hnoc2, hsub2, hps2, hnot2⟩ := ih c1 hc1 hnoc1 hnot1
    refine ⟨c2, hc2, hnoc2, fun kv hkv => hsub2 kv (hsub1 kv hkv), fun q hq => ?_, hnot2⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨hsub2 _ hp1, hsub2 _ hpe1⟩
    · exact hps2 q hq'

private def collWalkStrat {X V α : Type} (H : X → V) :
    SingleROStrategy X V (BoundedBytes maxLen) α → CollCache maxLen →
    (α → CollCache maxLen → Sha256OutTree (BoundedBytes maxLen) Bytes32) →
    Sha256OutTree (BoundedBytes maxLen) Bytes32
  | .done a, c, cont => cont a c
  | .hash x next, c, cont => collWalkStrat H (next (H x)) c cont
  | .ro p next, c, cont => collQueryOne p c fun d c' => collWalkStrat H (next d) c' cont

private theorem collWalkStrat_fresh {X V α : Type} (H : X → V)
    (st : SingleROStrategy X V (BoundedBytes maxLen) α) (c : CollCache maxLen) (cont)
    (hcont : ∀ a c', (∀ x ∈ c.map Prod.fst, x ∈ c'.map Prod.fst) →
      (cont a c').Fresh (c'.map Prod.fst)) :
    (collWalkStrat H st c cont).Fresh (c.map Prod.fst) := by
  induction st generalizing c with
  | done a => exact hcont a c (fun _ h => h)
  | hash x next ih => exact ih (H x) c hcont
  | ro p next ih =>
    exact collQueryOne_fresh p c _ fun d c1 hsub1 _ =>
      ih d c1 fun a c2 hsub2 => hcont a c2 fun x hx => hsub2 x (hsub1 x hx)

private theorem collWalkStrat_bounded {X V α : Type} (H : X → V)
    (st : SingleROStrategy X V (BoundedBytes maxLen) α)
    {P : α → Nat → Prop} {q : Nat}
    (hb : st.PredROWithin (fun _ => True) P q)
    (c : CollCache maxLen) (prev extra : Nat) (hcp : c.length ≤ prev) (cont)
    (hcont : ∀ a q' k, q' + k ≤ q → P a q' → ∀ c', c'.length ≤ prev + k →
      BoundedDouble (prev + k) (q' + extra) (cont a c')) :
    BoundedDouble prev (q + extra) (collWalkStrat H st c cont) := by
  induction hb generalizing c prev with
  | done a q' hp =>
    exact hcont a q' 0 (by omega) hp c (by simpa using hcp)
  | hash x next q' _ ih =>
    exact ih (H x) c prev hcp hcont
  | roHit p next q' _ _ ih =>
    exact collQueryOne_bounded p c prev (q' + 1 + extra) hcp (by omega) _
      (fun d c1 hc1 =>
        have h1 : BoundedDouble (prev + 1) (q' + extra) (collWalkStrat H (next d) c1 cont) :=
          ih d c1 (prev + 1) hc1 fun a q'' k hk hpa c2 hc2 => by
            have h := hcont a q'' (k + 1) (by omega) hpa c2 (by omega)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
        have hremEq : q' + 1 + extra - 1 = q' + extra := by omega
        hremEq ▸ h1)
      (fun d =>
        boundedDouble_mono (by omega : q' + extra ≤ q' + 1 + extra)
          (ih d c prev hcp fun a q'' k hk hpa c2 hc2 =>
            hcont a q'' k (by omega) hpa c2 hc2))
  | roMiss p next q' hnp _ _ => exact absurd trivial hnp

private theorem collWalkStrat_not_hits {X V α : Type} (H : X → V)
    {R : BoundedBytes maxLen → Bytes32}
    (st : SingleROStrategy X V (BoundedBytes maxLen) α) (c : CollCache maxLen) (cont)
    (hcons : CacheConsistent R c) (hnoc : CacheNoModColl c)
    (hnot : ¬ (collWalkStrat H st c cont).hits R) :
    ∃ c', CacheConsistent R c' ∧ CacheNoModColl c' ∧
      (∀ kv ∈ c, kv ∈ c') ∧ ¬ (cont (st.run H R) c').hits R := by
  induction st generalizing c with
  | done a => exact ⟨c, hcons, hnoc, fun _ h => h, hnot⟩
  | hash x next ih => exact ih (H x) c hcons hnoc hnot
  | ro p next ih =>
    obtain ⟨c1, hc1, hnoc1, hsub1, -, hnot1⟩ := collQueryOne_not_hits p c _ hcons hnoc hnot
    obtain ⟨c2, hc2, hnoc2, hsub2, hnot2⟩ := ih (R p) c1 hc1 hnoc1 hnot1
    exact ⟨c2, hc2, hnoc2, fun kv hkv => hsub2 kv (hsub1 kv hkv), hnot2⟩

private def singleOutPreList (msg : Bip143BoundedMsg maxLen) (sBytes : Bytes32) :
    List (BoundedBytes maxLen) :=
  match hlist : msg.1 with
  | [] => [toBoundedBytes (bip143EncodeOut ([], sBytes)) (by
      have h := msg.2; rw [hlist] at h
      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length,
        serializeOutputs, List.flatMap_nil, List.length_nil, zero_add] at h ⊢; omega)]
  | o₀ :: _ => [toBoundedBytes (serializeTxOut o₀) (by
      have h := msg.2; rw [hlist] at h
      simp only [serializeOutputs, List.flatMap_cons, List.length_append] at h; omega)]

private theorem singleOutPreList_length (msg : Bip143BoundedMsg maxLen) (sBytes : Bytes32) :
    (singleOutPreList msg sBytes).length = 1 := by
  rcases msg with ⟨xs, hxs⟩
  cases xs <;> rfl

private theorem bip143GeneralOutputsSha256d_congr_cache (h32 : 32 ≤ maxLen)
    {R : BoundedBytes maxLen → Bytes32} {c : CollCache maxLen}
    (hc : CacheConsistent R c) (msg : Bip143BoundedMsg maxLen) (sBytes : Bytes32)
    (hpOut :
      let pOut := toBoundedBytes (bip143EncodeOut (msg.1, sBytes)) (by
        have h := msg.2
        simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)
      (pOut, R pOut) ∈ c ∧ (embed32 h32 (R pOut), sha256d h32 R pOut) ∈ c)
    (hpSing : ∀ p ∈ singleOutPreList msg sBytes,
      (p, R p) ∈ c ∧ (embed32 h32 (R p), sha256d h32 R p) ∈ c)
    (v : Fin 256) :
    bip143GeneralOutputsSha256d h32 (cacheGet c) msg sBytes v =
    bip143GeneralOutputsSha256d h32 R msg sBytes v := by
  have hsha_eq : ∀ p : BoundedBytes maxLen,
      (p, R p) ∈ c → (embed32 h32 (R p), sha256d h32 R p) ∈ c →
      sha256d h32 (cacheGet c) p = sha256d h32 R p := by
    intro p hp1 hp2
    unfold sha256d
    rw [cacheGet_eq_of_mem hc (List.mem_map.mpr ⟨(p, R p), hp1, rfl⟩)]
    exact cacheGet_eq_of_mem hc
      (List.mem_map.mpr ⟨(embed32 h32 (R p), sha256d h32 R p), hp2, rfl⟩)
  rcases msg with ⟨xs, hxs⟩
  unfold bip143GeneralOutputsSha256d
  dsimp only
  split_ifs with h1 h2
  · exact hsha_eq _ hpOut.1 hpOut.2
  · cases xs with
    | nil =>
      have hmem := hpSing (toBoundedBytes (bip143EncodeOut ([], sBytes)) (by
          simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length,
            serializeOutputs, List.flatMap_nil, List.length_nil, zero_add] at hxs ⊢; omega))
        (by simp only [singleOutPreList, List.mem_singleton])
      exact hsha_eq _ hmem.1 hmem.2
    | cons o₀ rest =>
      have hmem := hpSing (toBoundedBytes (serializeTxOut o₀) (by
          simp only [serializeOutputs, List.flatMap_cons, List.length_append] at hxs; omega))
        (by simp only [singleOutPreList, List.mem_singleton])
      exact hsha_eq _ hmem.1 hmem.2
  · rfl

private theorem toBoundedBytes_eq_of_eq {xs ys : List UInt8}
    (hx : xs.length ≤ maxLen) (hy : ys.length ≤ maxLen) (h : xs = ys) :
    toBoundedBytes xs hx = toBoundedBytes ys hy := by
  subst h; exact toBoundedBytes_proof_irrel xs hx hy

/-- Terminal collision-tree suffix querying all SHA-256d inputs needed to evaluate
    `nonAllHubGateDistinct9` on the adversary's output `(m, s, lt)` (at most `512 * 10 + 8` queries). -/
private def collCheckNonAll9 {M : Type} (h36 : 36 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M) (s : BitVec 256) (lt : BitVec 32) (c : CollCache maxLen) :
    Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
  let sBytes := bytes32EquivBitVec256.symm s
  let pOut := toBoundedBytes (bip143EncodeOut ((toMsg m).1, sBytes)) (by
    have h := (toMsg m).2
    simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)
  collQueryDouble (by omega) (prevoutsPre spec h36) c fun hPrev c1 =>
  collQueryDouble (by omega) (sequencePre spec (by omega)) c1 fun hSeq c2 =>
  collQueryDouble (by omega) pOut c2 fun _ c3 =>
  collQueryDoubleList (by omega) (singleOutPreList (toMsg m) sBytes) c3 fun c4 =>
  let ctx := spec.toContext hPrev hSeq
  let preList : List (BoundedBytes maxLen) :=
    (List.finRange 256).flatMap fun v =>
      let oh := bip143GeneralOutputsSha256d (by omega) (cacheGet c4) (toMsg m) sBytes v
      (List.finRange 10).map fun k =>
        toBoundedBytes (bip143GeneralPreimage ctx k oh (uint32EquivBitVec32.symm lt) v) (by
          rw [bip143GeneralPreimage_length]
          exact bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)
  collQueryDoubleList (by omega) preList c4 fun _ => .done

private theorem collCheckNonAll9_fresh {M : Type} (h36 : 36 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M) (s : BitVec 256) (lt : BitVec 32) (c : CollCache maxLen) :
    (collCheckNonAll9 h36 spec hSigBound toMsg m s lt c).Fresh (c.map Prod.fst) :=
  collQueryDouble_fresh _ _ _ _ fun _ _ _ =>
  collQueryDouble_fresh _ _ _ _ fun _ _ _ =>
  collQueryDouble_fresh _ _ _ _ fun _ _ _ =>
  collQueryDoubleList_fresh _ _ _ _ fun _ _ =>
  collQueryDoubleList_fresh _ _ _ _ fun _ _ => trivial

private theorem collCheckNonAll9_bounded {M : Type} (h36 : 36 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M) (s : BitVec 256) (lt : BitVec 32) (c : CollCache maxLen)
    (prev rem : Nat) (hcp : c.length ≤ prev) (hrem : 512 * 10 + 8 ≤ rem) :
    BoundedDouble prev rem (collCheckNonAll9 h36 spec hSigBound toMsg m s lt c) := by
  unfold collCheckNonAll9
  refine collQueryDouble_bounded _ _ c prev rem hcp (by omega) _ fun k1 hk1 hPrev c1 hc1 =>
    collQueryDouble_bounded _ _ c1 _ _ hc1 (by omega) _ fun k2 hk2 hSeq c2 hc2 =>
    collQueryDouble_bounded _ _ c2 _ _ hc2 (by omega) _ fun k3 hk3 _ c3 hc3 => ?_
  refine collQueryDoubleList_bounded _ _ c3 _ _ hc3 (by rw [singleOutPreList_length]; omega) _
    fun k4 hk4 c4 hc4 => ?_
  rw [singleOutPreList_length] at hk4
  have hpreLen : ((List.finRange 256).flatMap fun v =>
      let oh := bip143GeneralOutputsSha256d (by omega) (cacheGet c4) (toMsg m)
        (bytes32EquivBitVec256.symm s) v
      (List.finRange 10).map fun k =>
        toBoundedBytes (bip143GeneralPreimage (spec.toContext hPrev hSeq) k oh
          (uint32EquivBitVec32.symm lt) v) (by
            rw [bip143GeneralPreimage_length]
            exact bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)).length = 256 * 10 := by
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
      smul_eq_mul]
  exact collQueryDoubleList_bounded _ _ c4 _ _ hc4 (by rw [hpreLen]; omega) _
    fun _ _ _ _ => trivial

private theorem collCheckNonAll9_distinct_of_not_hits {M : Type} (h36 : 36 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    {R : BoundedBytes maxLen → Bytes32}
    (m : M) (s : BitVec 256) (lt : BitVec 32) (c : CollCache maxLen)
    (hcons : CacheConsistent R c) (hnoc : CacheNoModColl c)
    (hnot : ¬ (collCheckNonAll9 h36 spec hSigBound toMsg m s lt c).hits R) :
    nonAllHubGateDistinct9
      (fun k v => bip143NonAllSha256dDigest (by omega) (spec.toContextWithR h36 R)
        (bip143EncodeSig_toContext_le spec hSigBound _ _) R (toMsg m) s lt k v) = true := by
  have h32 : 32 ≤ maxLen := by omega
  unfold collCheckNonAll9 at hnot
  obtain ⟨c1, hc1, hnoc1, hsub1, -, -, hnot1⟩ :=
    collQueryDouble_not_hits h32 _ c _ hcons hnoc hnot
  obtain ⟨c2, hc2, hnoc2, hsub2, -, -, hnot2⟩ :=
    collQueryDouble_not_hits h32 _ c1 _ hc1 hnoc1 hnot1
  obtain ⟨c3, hc3, hnoc3, hsub3, hpOut, hpOut2, hnot3⟩ :=
    collQueryDouble_not_hits h32 _ c2 _ hc2 hnoc2 hnot2
  obtain ⟨c4, hc4, hnoc4, hsub4, hpSing, hnot4⟩ :=
    collQueryDoubleList_not_hits h32 _ c3 _ hc3 hnoc3 hnot3
  have hoh_eq : ∀ v : Fin 256,
      bip143GeneralOutputsSha256d h32 (cacheGet c4) (toMsg m) (bytes32EquivBitVec256.symm s) v =
      bip143GeneralOutputsSha256d h32 R (toMsg m) (bytes32EquivBitVec256.symm s) v :=
    bip143GeneralOutputsSha256d_congr_cache h32 hc4 (toMsg m) (bytes32EquivBitVec256.symm s)
      ⟨hsub4 _ hpOut, hsub4 _ hpOut2⟩ hpSing
  obtain ⟨c5, hc5, hnoc5, -, hpre, -⟩ :=
    collQueryDoubleList_not_hits h32 _ c4 _ hc4 hnoc4 hnot4
  rw [nonAllHubGateDistinct9_eq_true_iff]
  intro i v hv
  set ctx := spec.toContextWithR h36 R
  set oh := bip143GeneralOutputsSha256d h32 R (toMsg m) (bytes32EquivBitVec256.symm s) v
  let pOf (k : Fin 10) : BoundedBytes maxLen :=
    toBoundedBytes (bip143GeneralPreimage ctx k oh (uint32EquivBitVec32.symm lt) v) (by
      rw [bip143GeneralPreimage_length]
      exact bip143EncodeSig_toContext_le spec hSigBound _ _ _)
  have hmemP : ∀ k : Fin 10, (pOf k, R (pOf k)) ∈ c5 ∧
      (embed32 h32 (R (pOf k)), sha256d h32 R (pOf k)) ∈ c5 := by
    intro k
    have hm : pOf k ∈ ((List.finRange 256).flatMap fun v' =>
        let oh' := bip143GeneralOutputsSha256d h32 (cacheGet c4) (toMsg m)
          (bytes32EquivBitVec256.symm s) v'
        (List.finRange 10).map fun k' =>
          toBoundedBytes (bip143GeneralPreimage (spec.toContext
              (sha256d h32 R (prevoutsPre spec h36))
              (sha256d h32 R (sequencePre spec (by omega)))) k' oh'
            (uint32EquivBitVec32.symm lt) v') (by
              rw [bip143GeneralPreimage_length]
              exact bip143EncodeSig_toContext_le spec hSigBound _ _ _)) := by
      rw [List.mem_flatMap]
      refine ⟨v, List.mem_finRange v, List.mem_map.mpr ⟨k, List.mem_finRange k, ?_⟩⟩
      exact toBoundedBytes_eq_of_eq _ _
        (congrArg (fun oh' => bip143GeneralPreimage ctx k oh' (uint32EquivBitVec32.symm lt) v) (hoh_eq v))
    exact hpre (pOf k) hm
  have hpNe : pOf (Fin.last 9) ≠ pOf i.castSucc := by
    intro hEq
    have hidx := bip143GeneralPreimage_inj_idx ctx oh (uint32EquivBitVec32.symm lt) v
      (toBoundedBytes_injective _ _ hEq)
    exact Fin.castSucc_ne_last i hidx.symm
  have hInnerNe : R (pOf (Fin.last 9)) ≠ R (pOf i.castSucc) := by
    intro hEq
    have hred : secp256k1ZModReduction.reduce (bytes32EquivFin256 (R (pOf (Fin.last 9)))) =
        secp256k1ZModReduction.reduce (bytes32EquivFin256 (R (pOf i.castSucc))) :=
      congrArg (fun d => secp256k1ZModReduction.reduce (bytes32EquivFin256 d)) hEq
    exact hnoc5 _ (hmemP (Fin.last 9)).1 _ (hmemP i.castSucc).1 hpNe hred
  have hEmbNe : embed32 h32 (R (pOf (Fin.last 9))) ≠
      embed32 h32 (R (pOf i.castSucc)) :=
    fun hEq => hInnerNe (embed32_injective h32 hEq)
  have hne := hnoc5 _ (hmemP (Fin.last 9)).2 _ (hmemP i.castSucc).2 hEmbNe
  have hdigEq : ∀ k : Fin 10,
      bip143NonAllSha256dDigest (by omega) ctx
        (bip143EncodeSig_toContext_le spec hSigBound _ _) R (toMsg m) s lt k v =
      bytes32EquivFin256 (sha256d h32 R (pOf k)) := fun k => by
    unfold bip143NonAllSha256dDigest
    exact congrArg (fun p => bytes32EquivFin256 (sha256d h32 R p))
      (toBoundedBytes_proof_irrel _ _ _)
  rw [hdigEq (Fin.last 9), hdigEq i.castSucc]
  exact hne

private def twoLevelKdfPreList {E_ep : Nat} (hKdfBound : 59 ≤ maxLen) (hE : E_ep ≤ 2 ^ 64)
    (seed : Bytes32) : List (BoundedBytes maxLen) :=
  (List.finRange E_ep).flatMap fun e =>
    [toBoundedBytes (kdfSaltPreimage (seed, kdfIdxUInt64 hE e))
      (by rw [kdfSaltPreimage_length]; exact hKdfBound),
     toBoundedBytes (kdfMaskPreimage (seed, kdfIdxUInt64 hE e))
      (by rw [kdfMaskPreimage_length]; exact hKdfBound)]

private theorem twoLevelKdfPreList_length {E_ep : Nat} (hKdfBound : 59 ≤ maxLen)
    (hE : E_ep ≤ 2 ^ 64) (seed : Bytes32) :
    (twoLevelKdfPreList hKdfBound hE seed).length = 2 * E_ep := by
  unfold twoLevelKdfPreList
  rw [List.length_flatMap]
  simp [mul_comm]

private def twoLevelOutPreList {M : Type} {E_ep : Nat} (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M) (ss : Fin E_ep → BitVec 256) : List (BoundedBytes maxLen) :=
  (List.finRange E_ep).map fun e =>
    toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm (ss e))) (by
      have h := (toMsg m).2
      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)

private theorem twoLevelOutPreList_length {M : Type} {E_ep : Nat}
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (m : M) (ss : Fin E_ep → BitVec 256) :
    (twoLevelOutPreList toMsg m ss).length = E_ep := by
  simp [twoLevelOutPreList]

private def twoLevelSigPreList {M : Type} {E_ep : Nat} (h32 : 32 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (sched : EpochSchedule (BitVec 32) E_ep)
    (hPrev hSeq : Bytes32) (m : M) (ss : Fin E_ep → BitVec 256) (μs : Fin E_ep → BitVec 32)
    (c5 : CollCache maxLen) : List (BoundedBytes maxLen) :=
  let ctx := spec.toContext hPrev hSeq
  (List.finRange E_ep).flatMap fun e =>
    let hOut := sha256d h32 (cacheGet c5)
      (toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm (ss e))) (by
        have h := (toMsg m).2
        simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h))
    (List.finRange (sched.size e)).flatMap fun j =>
      let lt := BitVec.xor (sched.index e j) (μs e)
      (List.finRange 10).map fun i =>
        toBoundedBytes (bip143EncodeSig ctx (i, hOut, uint32EquivBitVec32.symm lt))
          (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)

private theorem twoLevelSigPreList_length {M : Type} {E_ep : Nat} (h32 : 32 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (sched : EpochSchedule (BitVec 32) E_ep)
    (hPrev hSeq : Bytes32) (m : M) (ss : Fin E_ep → BitVec 256) (μs : Fin E_ep → BitVec 32)
    (c5 : CollCache maxLen) :
    (twoLevelSigPreList h32 spec hSigBound toMsg sched hPrev hSeq m ss μs c5).length =
      10 * sched.totalTries := by
  unfold twoLevelSigPreList
  rw [List.length_flatMap]
  have hmap : ((List.finRange E_ep).map fun e =>
      ((List.finRange (sched.size e)).flatMap fun j =>
        let hOut := sha256d h32 (cacheGet c5)
          (toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm (ss e))) (by
            have h := (toMsg m).2
            simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h))
        let lt := BitVec.xor (sched.index e j) (μs e)
        (List.finRange 10).map fun i =>
          toBoundedBytes (bip143EncodeSig (spec.toContext hPrev hSeq)
              (i, hOut, uint32EquivBitVec32.symm lt))
            (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)).length) =
      (List.finRange E_ep).map fun e => 10 * sched.size e := by
    apply List.map_congr_left
    intro e _
    rw [List.length_flatMap]
    simp [mul_comm]
  rw [hmap, ← Fin.sum_univ_def, ← Finset.mul_sum]
  rfl

private def freshKdfPreList {T : Nat} (hKdfBound : 40 ≤ maxLen) (hT : T ≤ 2 ^ 64)
    (seed : Bytes32) : List (BoundedBytes maxLen) :=
  (List.finRange T).map fun j =>
    toBoundedBytes (kdfFreshPreimage (seed, kdfIdxUInt64 hT j))
      (by rw [kdfFreshPreimage_length]; exact hKdfBound)

private theorem freshKdfPreList_length {T : Nat} (hKdfBound : 40 ≤ maxLen) (hT : T ≤ 2 ^ 64)
    (seed : Bytes32) :
    (freshKdfPreList hKdfBound hT seed).length = T := by
  simp [freshKdfPreList]

private def freshSigPreList {M : Type} {T : Nat} (h32 : 32 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (lt₀ : BitVec 32)
    (hPrev hSeq : Bytes32) (m : M) (ss : Fin T → BitVec 256)
    (c5 : CollCache maxLen) : List (BoundedBytes maxLen) :=
  let ctx := spec.toContext hPrev hSeq
  (List.finRange T).flatMap fun j =>
    let hOut := sha256d h32 (cacheGet c5)
      (toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm (ss j))) (by
        have h := (toMsg m).2
        simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h))
    (List.finRange 10).map fun i =>
      toBoundedBytes (bip143EncodeSig ctx (i, hOut, uint32EquivBitVec32.symm lt₀))
        (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)

private theorem freshSigPreList_length {M : Type} {T : Nat} (h32 : 32 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (lt₀ : BitVec 32)
    (hPrev hSeq : Bytes32) (m : M) (ss : Fin T → BitVec 256)
    (c5 : CollCache maxLen) :
    (freshSigPreList h32 spec hSigBound toMsg lt₀ hPrev hSeq m ss c5).length = 10 * T := by
  unfold freshSigPreList
  rw [List.length_flatMap]
  simp [mul_comm]

end CollTree

private theorem prEvent_uniformSample_bind_inst_irrel {α : Type}
    (s₁ s₂ : SampleableType α) (P : α → ProbComp Prop) :
    prEvent (@uniformSample α s₁ >>= P) = prEvent (@uniformSample α s₂ >>= P) := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    SampleableType.evalDist_uniformSample_inst_irrel s₁ s₂]

private theorem pr_swap_uniform {α β : Type}
    (sα₁ sα₂ : SampleableType α) (sβ₁ sβ₂ : SampleableType β) (P : α → β → Prop) :
    Pr{let a ← @uniformSample α sα₁; let b ← @uniformSample β sβ₁}[P a b] =
    Pr{let b ← @uniformSample β sβ₂; let a ← @uniformSample α sα₂}[P a b] := by
  refine (prEvent_uniformSample_bind_inst_irrel sα₁ sα₂ _).trans ?_
  refine (prEvent_bind_congr' (@uniformSample α sα₂) _ _ fun a =>
    SampleableType.prEvent_uniformSample_inst_irrel sβ₁ sβ₂ (P a)).trans ?_
  exact pr_swap (@uniformSample α sα₂) (@uniformSample β sβ₂) P

private theorem prEvent_map_bind {α β : Type} (mx : ProbComp α) (f : α → β)
    (g : β → ProbComp Prop) :
    prEvent ((f <$> mx) >>= g) = prEvent (mx >>= fun a => g (f a)) := by
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]

private theorem prEvent_uniform_le_add_of_imp {α : Type}
    (s₁ s₂ s₃ : SampleableType α) (P Q R : α → Prop) {e : ℝ≥0∞}
    (himp : ∀ x, P x → Q x ∨ R x)
    (hR : Pr{let x ← @uniformSample α s₃}[R x] ≤ e) :
    Pr{let x ← @uniformSample α s₁}[P x] ≤
      Pr{let x ← @uniformSample α s₂}[Q x] + e := by
  refine (le_of_eq (SampleableType.prEvent_uniformSample_inst_irrel s₁ s₃ P)).trans ?_
  refine (prEvent_mono (@uniformSample α s₃) P (fun x => Q x ∨ R x) himp).trans ?_
  refine (prEvent_or_le (@uniformSample α s₃) Q R).trans ?_
  exact add_le_add (le_of_eq (SampleableType.prEvent_uniformSample_inst_irrel s₃ s₂ Q)) hR

private theorem realChangedPaymentAdv_reorder {X V K P M : Type} {maxLen : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    (cKeygen : (X → V) → ProbComp K) (cPk : K → P)
    (realKeygen : (X → V) → ProbComp K) (realPk : K → P)
    (hkg : ∀ H, realKeygen H = cKeygen H) (hpk : realPk = cPk)
    (realSign : (X → V) → (BoundedBytes maxLen → Bytes32) → K → Bytes32 → M →
      Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (X → V) → (BoundedBytes maxLen → Bytes32) → P →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (adv : ConcreteSpendAdversary X V P M (BoundedBytes maxLen)) :
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv =
    Pr{let H ← $ᵗ (X → V)
       let k ← cKeygen H
       let a ← adv (cPk k)
       let seed ← $ᵗ Bytes32
       let R ← $ᵗ (BoundedBytes maxLen → Bytes32)}[
      match a.run H R with
      | .output m ρ w => coreAccepts H R (cPk k) m ρ.1 ρ.2 w = true
      | .request m next =>
        ((next (realSign H R k seed m)).run H R).1 ≠ m ∧
        coreAccepts H R (cPk k)
          ((next (realSign H R k seed m)).run H R).1
          ((next (realSign H R k seed m)).run H R).2.1.1
          ((next (realSign H R k seed m)).run H R).2.1.2
          ((next (realSign H R k seed m)).run H R).2.2 = true] := by
  unfold realChangedPaymentAdv
  refine (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
    prEvent_bind_congr' _ _ _ fun H => ?_
  rw [hkg H, hpk]
  refine prEvent_bind_congr' (cKeygen H) _ _ fun k => ?_
  refine (prEvent_uniformSample_bind_inst_irrel _
    (inferInstance : SampleableType (BoundedBytes maxLen → Bytes32)) _).trans ?_
  rw [prEvent_swap ($ᵗ (BoundedBytes maxLen → Bytes32)) (adv (cPk k))]
  refine prEvent_bind_congr' (adv (cPk k)) _ _ fun a => ?_
  exact pr_swap_uniform _ _ _ _ _

private theorem advSha256TwoLevel_reorder {X V K P N S_sig M G Scalar : Type} {t d E_ep maxLen : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V] [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → Scalar) → G → Bool)
    (act : BitVec 32 → BitVec 32 → BitVec 32)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (embedIdx : Fin E_ep ↪ UInt64)
    (assembleWitness : P → M → (BitVec 256 × BitVec 32) → G → List ByteArray)
    (extractPayload : List ByteArray → Option G) (defaultG : G)
    (adv : ConcreteSpendAdversary X V P M (BoundedBytes maxLen)) :
    advSha256TwoLevel c hKdfBound specOfPk hSigBound toMsg red checkOfNonAll
      changedMessageRule act sched embedIdx
      (translateConcreteAdv assembleWitness extractPayload defaultG adv) =
    Pr{let H ← $ᵗ (X → V)
       let k ← c.base.keygen H
       let a ← adv (c.base.pk k)
       let seed ← $ᵗ Bytes32
       let R ← $ᵗ (BoundedBytes maxLen → Bytes32)}[
      match (translateConcreteTree (assembleWitness (c.base.pk k)) extractPayload defaultG a).run H R with
      | .output m ρ g =>
        verifyWith c (checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R) H
          (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
          (c.base.pk k) m ρ g = true
      | .request m next =>
        changedMessageRule m
          (signTwoLevel c act sched H
            (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
            k m
            (fun e => bytes32EquivBitVec256 (R (toBoundedBytes (kdfSaltPreimage (seed, embedIdx e))
              (by rw [kdfSaltPreimage_length]; exact hKdfBound))))
            (fun e => (bytes32MaskEquiv (R (toBoundedBytes (kdfMaskPreimage (seed, embedIdx e))
              (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1))
          ((next (signTwoLevel c act sched H
            (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
            k m
            (fun e => bytes32EquivBitVec256 (R (toBoundedBytes (kdfSaltPreimage (seed, embedIdx e))
              (by rw [kdfSaltPreimage_length]; exact hKdfBound))))
            (fun e => (bytes32MaskEquiv (R (toBoundedBytes (kdfMaskPreimage (seed, embedIdx e))
              (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1))).run H R) ∧
        verifyWith c (checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R) H
          (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
          (c.base.pk k)
          ((next (signTwoLevel c act sched H
            (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
            k m
            (fun e => bytes32EquivBitVec256 (R (toBoundedBytes (kdfSaltPreimage (seed, embedIdx e))
              (by rw [kdfSaltPreimage_length]; exact hKdfBound))))
            (fun e => (bytes32MaskEquiv (R (toBoundedBytes (kdfMaskPreimage (seed, embedIdx e))
              (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1))).run H R).1
          ((next (signTwoLevel c act sched H
            (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
            k m
            (fun e => bytes32EquivBitVec256 (R (toBoundedBytes (kdfSaltPreimage (seed, embedIdx e))
              (by rw [kdfSaltPreimage_length]; exact hKdfBound))))
            (fun e => (bytes32MaskEquiv (R (toBoundedBytes (kdfMaskPreimage (seed, embedIdx e))
              (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1))).run H R).2.1
          ((next (signTwoLevel c act sched H
            (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
            k m
            (fun e => bytes32EquivBitVec256 (R (toBoundedBytes (kdfSaltPreimage (seed, embedIdx e))
              (by rw [kdfSaltPreimage_length]; exact hKdfBound))))
            (fun e => (bytes32MaskEquiv (R (toBoundedBytes (kdfMaskPreimage (seed, embedIdx e))
              (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1))).run H R).2.2 = true] := by
  unfold advSha256TwoLevel translateConcreteAdv
  refine (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
    prEvent_bind_congr' _ _ _ fun H =>
    prEvent_bind_congr' (c.base.keygen H) _ _ fun k => ?_
  refine (prEvent_uniformSample_bind_inst_irrel _
    (inferInstance : SampleableType (BoundedBytes maxLen → Bytes32)) _).trans ?_
  rw [prEvent_swap ($ᵗ (BoundedBytes maxLen → Bytes32))
    (translateConcreteTree (assembleWitness (c.base.pk k)) extractPayload defaultG <$> adv (c.base.pk k)),
    prEvent_map_bind]
  refine prEvent_bind_congr' (adv (c.base.pk k)) _ _ fun a => ?_
  exact pr_swap_uniform _ _ _ _ _

private theorem advSha256Fresh_reorder {X V K P N S_sig M G Scalar : Type} {t d T maxLen : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V] [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → Scalar) → G → Bool)
    (ι : BitVec 256 ↪ BitVec 256 × BitVec 32)
    (embedIdx : Fin T ↪ UInt64)
    (assembleWitness : P → M → (BitVec 256 × BitVec 32) → G → List ByteArray)
    (extractPayload : List ByteArray → Option G) (defaultG : G)
    (adv : ConcreteSpendAdversary X V P M (BoundedBytes maxLen)) :
    advSha256Fresh c hKdfBound specOfPk hSigBound toMsg red checkOfNonAll
      changedMessageRule ι embedIdx
      (translateConcreteAdv assembleWitness extractPayload defaultG adv) =
    Pr{let H ← $ᵗ (X → V)
       let k ← c.base.keygen H
       let a ← adv (c.base.pk k)
       let seed ← $ᵗ Bytes32
       let R ← $ᵗ (BoundedBytes maxLen → Bytes32)}[
      match (translateConcreteTree (assembleWitness (c.base.pk k)) extractPayload defaultG a).run H R with
      | .output m ρ g =>
        verifyWith c (checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R) H
          (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
          (c.base.pk k) m ρ g = true
      | .request m next =>
        changedMessageRule m
          (c.sign H
            (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
            k m
            (fun j => ι (bytes32EquivBitVec256 (R (toBoundedBytes (kdfFreshPreimage (seed, embedIdx j))
              (by rw [kdfFreshPreimage_length]; exact hKdfBound))))))
          ((next (c.sign H
            (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
            k m
            (fun j => ι (bytes32EquivBitVec256 (R (toBoundedBytes (kdfFreshPreimage (seed, embedIdx j))
              (by rw [kdfFreshPreimage_length]; exact hKdfBound))))))).run H R) ∧
        verifyWith c (checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R) H
          (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
          (c.base.pk k)
          ((next (c.sign H
            (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
            k m
            (fun j => ι (bytes32EquivBitVec256 (R (toBoundedBytes (kdfFreshPreimage (seed, embedIdx j))
              (by rw [kdfFreshPreimage_length]; exact hKdfBound))))))).run H R).1
          ((next (c.sign H
            (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
            k m
            (fun j => ι (bytes32EquivBitVec256 (R (toBoundedBytes (kdfFreshPreimage (seed, embedIdx j))
              (by rw [kdfFreshPreimage_length]; exact hKdfBound))))))).run H R).2.1
          ((next (c.sign H
            (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
            k m
            (fun j => ι (bytes32EquivBitVec256 (R (toBoundedBytes (kdfFreshPreimage (seed, embedIdx j))
              (by rw [kdfFreshPreimage_length]; exact hKdfBound))))))).run H R).2.2 = true] := by
  unfold advSha256Fresh translateConcreteAdv
  refine (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
    prEvent_bind_congr' _ _ _ fun H =>
    prEvent_bind_congr' (c.base.keygen H) _ _ fun k => ?_
  refine (prEvent_uniformSample_bind_inst_irrel _
    (inferInstance : SampleableType (BoundedBytes maxLen → Bytes32)) _).trans ?_
  rw [prEvent_swap ($ᵗ (BoundedBytes maxLen → Bytes32))
    (translateConcreteTree (assembleWitness (c.base.pk k)) extractPayload defaultG <$> adv (c.base.pk k)),
    prEvent_map_bind]
  refine prEvent_bind_congr' (adv (c.base.pk k)) _ _ fun a => ?_
  exact pr_swap_uniform _ _ _ _ _

section ConcreteBitcoin

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)

/-- **Concrete End-to-End Changed-Payment Bitcoin Theorem for `tags-87` Two-Level (`2×`) at
    any epoch-width certificate `(B, CK)`:**
    No free `realForgeProb`, `epsCore`, or `epsImpl`. Bounds `realChangedPaymentAdv` directly under
    `BitcoinCoreConsensusObligation` and `RustSignerKeygenObligation`, instantiating the honest
    unconditional all-18-key bound `tags87Alpha < 2^(-82.183)` plus the explicit negligible
    non-ALL hub/gate mod-`secpQ` collision term `(2 * nColl.choose 2) / 2^256`. -/
theorem unforgeable_twoLevel_tags87_concrete_of_ratio
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags87Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : Tags87Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (B : Nat) (CK : ℝ≥0∞)
    (hsched : ∀ e, sched.size e ≤ B)
    (hratio : EpochRatioBound (tags87BaseConstruction C) B CK)
    (realKeygen : (Tags87In → BitVec 160) → ProbComp Tags87Key)
    (realPk : Tags87Key → Tags87Pk)
    (realSign : (Tags87In → BitVec 160) → (BoundedBytes maxLen → Bytes32) →
      Tags87Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (Tags87In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Tags87Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : Tags87Pk → M → (BitVec 256 × BitVec 32) → Tags87Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags87LockScript pubOfPk padOfPk) (tags87CodeAfterSep pubOfPk padOfPk)
      (Tags87WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation tags87Base.keygen tags87Base.pk
      (sha256TwoLevelModelSign (tags87BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary Tags87In (BitVec 160) Tags87Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    let nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      CK * tags87Gamma * hashChainBaseBound 84 qH +
      hashChainBaseBound 84 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  dsimp only
  have h36 : 36 ≤ maxLen := by omega
  have h32 : 32 ≤ maxLen := by omega
  set nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
  let tAdv := translateConcreteAdv assembleWitness tags87ExtractPayload tags87DefaultPayload adv
  have hmodel := unforgeable_twoLevel_tags87_sha256RO_of_ratio C hr hc hKdfBound specOfPk hht
    hseq hSigBound toMsg hmSpk hE sched B CK hsched hratio qH qR tAdv
    (translateConcreteAdv_budget assembleWitness tags87ExtractPayload tags87DefaultPayload adv qH qR hb)
  have hsplit : realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      advSha256TwoLevel (tags87BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) tAdv +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
    let eColl : ℝ≥0∞ := ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)
    have hreordL := realChangedPaymentAdv_reorder tags87Base.keygen tags87Base.pk
      realKeygen realPk himpl.keygen_eq himpl.pk_eq realSign coreAccepts adv
    have hreordR := advSha256TwoLevel_reorder (tags87BaseConstruction C) hKdfBound specOfPk
      hSigBound toMsg secp256k1ZModReduction (tags87CheckOfNonAll C) BitVec.xor sched
      (kdfIdxUInt64 hE) assembleWitness tags87ExtractPayload tags87DefaultPayload adv
    rw [hreordL, hreordR]
    refine (le_of_eq (prEvent_uniformSample_bind_inst_irrel _ _ _)).trans <|
      prEvent_bind_le_add _ _ _ eColl fun H _ =>
      prEvent_bind_le_add _ _ _ eColl fun k hk =>
      prEvent_bind_le_add _ _ _ eColl fun a ha =>
      (le_of_eq (prEvent_uniformSample_bind_inst_irrel _ _ _)).trans <|
      prEvent_bind_le_add _ _ _ eColl fun seed _ => ?_
    let pk := tags87Base.pk k
    let spec := specOfPk pk
    obtain ⟨-, hRbud⟩ := hb pk a ha
    let ssOf (f : BoundedBytes maxLen → Bytes32) : Fin E_ep → BitVec 256 := fun e =>
      bytes32EquivBitVec256 (f (toBoundedBytes (kdfSaltPreimage (seed, kdfIdxUInt64 hE e))
        (by rw [kdfSaltPreimage_length]; exact hKdfBound)))
    let μsOf (f : BoundedBytes maxLen → Bytes32) : Fin E_ep → BitVec 32 := fun e =>
      (bytes32MaskEquiv (f (toBoundedBytes (kdfMaskPreimage (seed, kdfIdxUInt64 hE e))
        (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1
    let tree : Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
      collWalkStrat H a [] fun mv c1 =>
        match mv with
        | .output m ρ _ => collCheckNonAll9 h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1
        | .request m next =>
          collQueryDouble h32 (prevoutsPre spec h36) c1 fun hPrev c2 =>
          collQueryDouble h32 (sequencePre spec (by omega)) c2 fun hSeq c3 =>
          collQueryList (twoLevelKdfPreList hKdfBound hE seed) c3 fun c4 =>
          collQueryDoubleList h32 (twoLevelOutPreList toMsg m (ssOf (cacheGet c4))) c4 fun c5 =>
          collQueryDoubleList h32 (twoLevelSigPreList h32 spec (hSigBound pk) toMsg sched hPrev hSeq m
            (ssOf (cacheGet c4)) (μsOf (cacheGet c4)) c5) c5 fun c6 =>
          let chalC := sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6)
          let repC := (signTwoLevel (tags87BaseConstruction C) BitVec.xor sched H chalC k m
            (ssOf (cacheGet c4)) (μsOf (cacheGet c4))).map
            fun x => (x.1, assembleWitness pk m x.1 x.2)
          collWalkStrat H (next repC) c6 fun out c7 =>
            collCheckNonAll9 h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7
    have htreeFresh : tree.Fresh [] := by
      refine collWalkStrat_fresh H a [] _ fun mv c1 _ => ?_
      cases mv with
      | output m ρ w => exact collCheckNonAll9_fresh h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1
      | request m next =>
        refine collQueryDouble_fresh h32 _ _ _ fun _ _ _ =>
          collQueryDouble_fresh h32 _ _ _ fun _ _ _ =>
          collQueryList_fresh _ _ _ fun _ _ =>
          collQueryDoubleList_fresh h32 _ _ _ fun _ _ =>
          collQueryDoubleList_fresh h32 _ _ _ fun _ _ =>
          collWalkStrat_fresh H _ _ _ fun _ _ _ =>
          collCheckNonAll9_fresh h36 spec (hSigBound pk) toMsg _ _ _ _
    have htreeBounded : BoundedDouble 0 nColl tree := by
      have hnColl_eq : nColl = qR + (4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12) := by
        dsimp only [nColl]; omega
      rw [hnColl_eq]
      refine collWalkStrat_bounded H a hRbud [] 0 _ (by simp) _ fun mv q' k0 _ hmv c1 hc1 => ?_
      cases mv with
      | output m ρ w =>
        exact collCheckNonAll9_bounded h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1 _ _ hc1 (by omega)
      | request m next =>
        refine collQueryDouble_bounded h32 _ c1 _ _ hc1 (by omega) _ fun j1 hj1 hPrev c2 hc2 =>
          collQueryDouble_bounded h32 _ c2 _ _ hc2 (by omega) _ fun j2 hj2 hSeq c3 hc3 => ?_
        refine collQueryList_bounded _ c3 _ _ hc3 (by rw [twoLevelKdfPreList_length]; omega) _
          fun j3 hj3 c4 hc4 => ?_
        rw [twoLevelKdfPreList_length] at hj3
        refine collQueryDoubleList_bounded h32 _ c4 _ _ hc4 (by rw [twoLevelOutPreList_length]; omega) _
          fun j4 hj4 c5 hc5 => ?_
        rw [twoLevelOutPreList_length] at hj4
        refine collQueryDoubleList_bounded h32 _ c5 _ _ hc5 (by rw [twoLevelSigPreList_length]; omega) _
          fun j5 hj5 c6 hc6 => ?_
        rw [twoLevelSigPreList_length] at hj5
        refine boundedDouble_mono (by omega : q' + (512 * 10 + 8) ≤ _) ?_
        exact collWalkStrat_bounded H _ (hmv _) c6 _ (512 * 10 + 8) hc6 _
          fun out _ _ _ _ c7 hc7 =>
            collCheckNonAll9_bounded h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7 _ _ hc7 (by omega)
    have htreeProb : Pr{let R ← $ᵗ (BoundedBytes maxLen → Bytes32)}[tree.hits R] ≤ eColl := by
      have h := sha256OutTree_hits_le_double tree [] 0 nColl htreeFresh htreeBounded
      rwa [sum_range_two_mul_eq, card_bytes32_eq] at h
    refine prEvent_uniform_le_add_of_imp _ _ _ _ _ (fun R => tree.hits R) ?_ htreeProb
    intro R hwin
    by_cases hhit : tree.hits R
    · exact Or.inr hhit
    · left
      obtain ⟨c1, hc1, hnoc1, -, hnot1⟩ :=
        collWalkStrat_not_hits H a [] _ (fun _ h => by cases h) (fun _ h => by cases h) hhit
      dsimp only [translateConcreteTree]
      rw [mapSingleROStrategy_run]
      cases hmv : a.run H R with
        | output m ρ w =>
          rw [hmv] at hwin hnot1
          have hdist := collCheckNonAll9_distinct_of_not_hits h36 spec (hSigBound pk)
            toMsg m ρ.1 ρ.2 c1 hc1 hnoc1 hnot1
          obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ :=
            hcore.accepts_refines H R pk m ρ.1 ρ.2 w hwin
          obtain ⟨g, hg, hver⟩ := tags87_evalSegwit_to_verifyWith C h36 specOfPk hht
            hSigBound toMsg pubOfPk padOfPk hpub hpad H R pk m ρ.1 ρ.2 w ops dig decodePt
            hspec hacc hdig hhc hdist
          dsimp only [translateConcreteMove]
          rw [hg, Option.getD_some]
          exact hver
        | request m next =>
          rw [hmv] at hwin hnot1
          obtain ⟨c2, hc2, hnoc2, hsub2, hpPrev, hpPrev2, hnot2⟩ :=
            collQueryDouble_not_hits h32 _ c1 _ hc1 hnoc1 hnot1
          obtain ⟨c3, hc3, hnoc3, hsub3, hpSeq, hpSeq2, hnot3⟩ :=
            collQueryDouble_not_hits h32 _ c2 _ hc2 hnoc2 hnot2
          obtain ⟨c4, hc4, hnoc4, hsub4, hkdfM, hnot4⟩ :=
            collQueryList_not_hits _ c3 _ hc3 hnoc3 hnot3
          have hss_eq : ssOf (cacheGet c4) = ssOf R := funext fun e => by
            have hm := hkdfM _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, List.mem_cons_self⟩)
            exact congrArg bytes32EquivBitVec256
              (cacheGet_eq_of_mem hc4 (List.mem_map.mpr ⟨_, hm, rfl⟩))
          have hμs_eq : μsOf (cacheGet c4) = μsOf R := funext fun e => by
            have hm := hkdfM _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e,
              List.mem_cons_of_mem _ List.mem_cons_self⟩)
            exact congrArg (fun d => (bytes32MaskEquiv d).1)
              (cacheGet_eq_of_mem hc4 (List.mem_map.mpr ⟨_, hm, rfl⟩))
          obtain ⟨c5, hc5, hnoc5, hsub5, houtM, hnot5⟩ :=
            collQueryDoubleList_not_hits h32 _ c4 _ hc4 hnoc4 hnot4
          obtain ⟨c6, hc6, hnoc6, hsub6, hsigM, hnot6⟩ :=
            collQueryDoubleList_not_hits h32 _ c5 _ hc5 hnoc5 hnot5
          have hsha6 : ∀ p : BoundedBytes maxLen,
              (p, R p) ∈ c6 → (embed32 h32 (R p), sha256d h32 R p) ∈ c6 →
              sha256d h32 (cacheGet c6) p = sha256d h32 R p := by
            intro p h1 h2
            unfold sha256d
            rw [cacheGet_eq_of_mem hc6 (List.mem_map.mpr ⟨_, h1, rfl⟩)]
            exact cacheGet_eq_of_mem hc6 (List.mem_map.mpr ⟨_, h2, rfl⟩)
          have hctx6 : spec.toContextWithR h36 (cacheGet c6) = spec.toContextWithR h36 R := by
            have h1 := hsha6 _ (hsub6 _ (hsub5 _ (hsub4 _ (hsub3 _ hpPrev))))
              (hsub6 _ (hsub5 _ (hsub4 _ (hsub3 _ hpPrev2))))
            have h2 := hsha6 _ (hsub6 _ (hsub5 _ (hsub4 _ hpSeq)))
              (hsub6 _ (hsub5 _ (hsub4 _ hpSeq2)))
            unfold Bip143VaultSpec.toContextWithR
            rw [h1, h2]
          have hchal_agree : ∀ ρ ∈ scheduleLabels BitVec.xor sched (ssOf R) (μsOf R),
              sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6) (m, ρ) =
              sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R (m, ρ) := by
            intro ρ hρ
            unfold scheduleLabels at hρ
            rw [List.mem_flatMap] at hρ
            obtain ⟨e, -, hρe⟩ := hρ
            rw [List.mem_map] at hρe
            obtain ⟨j, -, rfl⟩ := hρe
            funext i
            unfold sha256dChal
            dsimp only
            have hout_e := houtM _ (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩)
            have hss_e : ssOf (cacheGet c4) e = ssOf R e := congrFun hss_eq e
            have hμs_e : μsOf (cacheGet c4) e = μsOf R e := congrFun hμs_eq e
            let pOut_e : BoundedBytes maxLen :=
              toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm (ssOf R e))) (by
                have h := (toMsg m).2
                simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)
            have hout_eR : (pOut_e, R pOut_e) ∈ c5 ∧ (embed32 h32 (R pOut_e), sha256d h32 R pOut_e) ∈ c5 := by
              simpa only [pOut_e, hss_e] using hout_e
            have hout5 : sha256d h32 (cacheGet c5) pOut_e = sha256d h32 R pOut_e := by
              unfold sha256d
              rw [cacheGet_eq_of_mem hc5 (List.mem_map.mpr ⟨_, hout_eR.1, rfl⟩)]
              exact cacheGet_eq_of_mem hc5 (List.mem_map.mpr ⟨_, hout_eR.2, rfl⟩)
            have hout6 : sha256d h32 (cacheGet c6) pOut_e = sha256d h32 R pOut_e :=
              hsha6 _ (hsub6 _ hout_eR.1) (hsub6 _ hout_eR.2)
            let pSigR : BoundedBytes maxLen :=
              toBoundedBytes (bip143EncodeSig (spec.toContextWithR h36 R)
                (i, sha256d h32 R pOut_e, uint32EquivBitVec32.symm (BitVec.xor (sched.index e j) (μsOf R e))))
                (bip143EncodeSig_toContext_le spec (hSigBound pk) _ _ _)
            have hsig_m : (pSigR, R pSigR) ∈ c6 ∧ (embed32 h32 (R pSigR), sha256d h32 R pSigR) ∈ c6 := by
              refine hsigM pSigR ?_
              unfold twoLevelSigPreList
              rw [List.mem_flatMap]
              refine ⟨e, List.mem_finRange e, List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
                List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩⟩⟩
              have hEqL : bip143EncodeSig (spec.toContext
                  (sha256d h32 R (prevoutsPre spec h36))
                  (sha256d h32 R (sequencePre spec (by omega))))
                  (i, sha256d h32 (cacheGet c5) (toBoundedBytes (bip143EncodeOut ((toMsg m).1,
                    bytes32EquivBitVec256.symm (ssOf (cacheGet c4) e))) (by
                      have h := (toMsg m).2
                      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)),
                    uint32EquivBitVec32.symm (BitVec.xor (sched.index e j) (μsOf (cacheGet c4) e))) =
                bip143EncodeSig (spec.toContextWithR h36 R)
                  (i, sha256d h32 R pOut_e,
                    uint32EquivBitVec32.symm (BitVec.xor (sched.index e j) (μsOf R e))) := by
                simp only [hss_e, hμs_e, pOut_e, hout5, Bip143VaultSpec.toContextWithR]
              exact toBoundedBytes_eq_of_eq _ _ hEqL
            have hPreEq :
                toBoundedBytes (bip143EncodeSig (spec.toContextWithR h36 (cacheGet c6))
                  (i, sha256d h32 (cacheGet c6) pOut_e,
                    uint32EquivBitVec32.symm (BitVec.xor (sched.index e j) (μsOf R e))))
                  (bip143EncodeSig_toContext_le spec (hSigBound pk) _ _ _) = pSigR := by
              dsimp only [pSigR]
              generalize_proofs pf1 pf2
              revert pf1
              rw [hctx6, hout6]
              intro pf1
              exact toBoundedBytes_proof_irrel _ pf1 pf2
            exact congrArg (fun d => secp256k1ZModReduction.reduce (bytes32EquivFin256 d))
              (by rw [hPreEq]; exact hsha6 _ hsig_m.1 hsig_m.2)
          have hsignEq :
              signTwoLevel (tags87BaseConstruction C) BitVec.xor sched H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6))
                k m (ssOf (cacheGet c4)) (μsOf (cacheGet c4)) =
              signTwoLevel (tags87BaseConstruction C) BitVec.xor sched H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R)
                k m (ssOf R) (μsOf R) := by
            rw [hss_eq, hμs_eq]
            exact (twoLevelSpec (tags87BaseConstruction C) BitVec.xor sched).congr_labels
              H _ _ k m (ssOf R) (μsOf R) hchal_agree
          have hrealEq := himpl.sign_eq H k hk R seed m
          dsimp only [sha256TwoLevelModelSign] at hrealEq
          have hrepC_eq :
              (signTwoLevel (tags87BaseConstruction C) BitVec.xor sched H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6))
                k m (ssOf (cacheGet c4)) (μsOf (cacheGet c4))).map
                (fun x => (x.1, assembleWitness pk m x.1 x.2)) =
              realSign H R k seed m := by
            rw [hsignEq]
            exact hrealEq.symm
          have hnot6' : ¬ (collWalkStrat H (next (realSign H R k seed m)) c6 fun out c7 =>
              collCheckNonAll9 h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7).hits R := by
            rwa [← hrepC_eq]
          obtain ⟨c7, hc7, hnoc7, -, hnot7⟩ := collWalkStrat_not_hits H (next (realSign H R k seed m))
            c6 _ hc6 hnoc6 hnot6'
          set out := (next (realSign H R k seed m)).run H R
          have hdist := collCheckNonAll9_distinct_of_not_hits h36 spec (hSigBound pk)
            toMsg out.1 out.2.1.1 out.2.1.2 c7 hc7 hnoc7 hnot7
          dsimp only [translateConcreteMove, changedMessageRule]
          rw [mapSingleROStrategy_run]
          have hpkBase : (tags87BaseConstruction C).base.pk k = pk := rfl
          rw [hpkBase]
          have hrepEq : (signTwoLevel (tags87BaseConstruction C) BitVec.xor sched H
              (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R)
              k m (ssOf R) (μsOf R)).map (fun x => (x.1, assembleWitness pk m x.1 x.2)) =
              realSign H R k seed m := hrealEq.symm
          dsimp only [ssOf, μsOf, spec] at hrepEq
          rw [hrepEq]
          refine ⟨hwin.1, ?_⟩
          obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ :=
            hcore.accepts_refines H R pk out.1 out.2.1.1 out.2.1.2 out.2.2 hwin.2
          obtain ⟨g, hg, hver⟩ := tags87_evalSegwit_to_verifyWith C h36 specOfPk hht
            hSigBound toMsg pubOfPk padOfPk hpub hpad H R pk out.1 out.2.1.1 out.2.1.2 out.2.2
            ops dig decodePt hspec hacc hdig hhc hdist
          rw [hg, Option.getD_some]
          exact hver
  exact hsplit.trans (add_le_add hmodel le_rfl)

/-- **Concrete End-to-End Changed-Payment Bitcoin Theorem for `tags-87` Two-Level (`2×`) at
    shipping width `B = 2^28`:** zero free epsilons, unconditional all 18 pubkeys
    (`α < 2^(-82.183)`), epoch loss `10772 / 10000 < 2^0.108`. -/
theorem unforgeable_twoLevel_tags87_concrete_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags87Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : Tags87Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (realKeygen : (Tags87In → BitVec 160) → ProbComp Tags87Key)
    (realPk : Tags87Key → Tags87Pk)
    (realSign : (Tags87In → BitVec 160) → (BoundedBytes maxLen → Bytes32) →
      Tags87Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (Tags87In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Tags87Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : Tags87Pk → M → (BitVec 256 × BitVec 32) → Tags87Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags87LockScript pubOfPk padOfPk) (tags87CodeAfterSep pubOfPk padOfPk)
      (Tags87WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation tags87Base.keygen tags87Base.pk
      (sha256TwoLevelModelSign (tags87BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary Tags87In (BitVec 160) Tags87Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    let nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((10772 : ℝ≥0∞) / 10000) * tags87Gamma * hashChainBaseBound 84 qH +
      hashChainBaseBound 84 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags87_concrete_of_ratio C hr hc hKdfBound specOfPk hht hseq hSigBound
    toMsg hmSpk pubOfPk padOfPk hpub hpad hE sched (2 ^ 28) ((10772 : ℝ≥0∞) / 10000) hsched
    (tags87_epochRatioBound_B28 C (fun _ => 0) (fun _ _ => 0))
    realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

/-- **Concrete End-to-End Changed-Payment Bitcoin Theorem for `tags-87` Two-Level (`2×`) at
    comparison width `B = 2^24`:** zero free epsilons, unconditional all 18 pubkeys
    (`α < 2^(-82.183)`), epoch loss `10048 / 10000 < 2^0.007`. -/
theorem unforgeable_twoLevel_tags87_concrete_B24
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags87Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : Tags87Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (realKeygen : (Tags87In → BitVec 160) → ProbComp Tags87Key)
    (realPk : Tags87Key → Tags87Pk)
    (realSign : (Tags87In → BitVec 160) → (BoundedBytes maxLen → Bytes32) →
      Tags87Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (Tags87In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Tags87Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : Tags87Pk → M → (BitVec 256 × BitVec 32) → Tags87Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags87LockScript pubOfPk padOfPk) (tags87CodeAfterSep pubOfPk padOfPk)
      (Tags87WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation tags87Base.keygen tags87Base.pk
      (sha256TwoLevelModelSign (tags87BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary Tags87In (BitVec 160) Tags87Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    let nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((10048 : ℝ≥0∞) / 10000) * tags87Gamma * hashChainBaseBound 84 qH +
      hashChainBaseBound 84 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags87_concrete_of_ratio C hr hc hKdfBound specOfPk hht hseq hSigBound
    toMsg hmSpk pubOfPk padOfPk hpub hpad hE sched (2 ^ 24) ((10048 : ℝ≥0∞) / 10000) hsched
    (tags87_epochRatioBound_B24 C (fun _ => 0) (fun _ _ => 0))
    realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

/-- **Concrete End-to-End Changed-Payment Bitcoin Theorem for `tags-87` Normal (`fresh`) Mode:**
    Zero free epsilons, unconditional all 18 pubkeys (`α < 2^(-82.183)`), `C = 1`, explicit
    non-ALL hub/gate mod-`secpQ` collision term `(2 * nColl.choose 2) / 2^256`. -/
theorem unforgeable_fresh_tags87_concrete
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : Tags87Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (pubOfPk padOfPk : Tags87Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (realKeygen : (Tags87In → BitVec 160) → ProbComp Tags87Key)
    (realPk : Tags87Key → Tags87Pk)
    (realSign : (Tags87In → BitVec 160) → (BoundedBytes maxLen → Bytes32) →
      Tags87Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (Tags87In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Tags87Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : Tags87Pk → M → (BitVec 256 × BitVec 32) → Tags87Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags87LockScript pubOfPk padOfPk) (tags87CodeAfterSep pubOfPk padOfPk)
      (Tags87WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation tags87Base.keygen tags87Base.pk
      (sha256FreshModelSign (tags87BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (freshLabelAt lt₀) (kdfIdxUInt64 hT))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary Tags87In (BitVec 160) Tags87Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    let nColl := qR + 3 * T + 2 * 10 * T + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      tags87Gamma * hashChainBaseBound 84 qH +
      hashChainBaseBound 84 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags87Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  dsimp only
  have h36 : 36 ≤ maxLen := by omega
  have h32 : 32 ≤ maxLen := by omega
  set nColl := qR + 3 * T + 2 * 10 * T + 512 * 10 + 12
  let tAdv := translateConcreteAdv assembleWitness tags87ExtractPayload tags87DefaultPayload adv
  have hmodel := unforgeable_fresh_tags87_sha256RO C hr hc hKdfBound specOfPk hht hseq hSigBound
    toMsg hmSpk lt₀ hT qH qR tAdv
    (translateConcreteAdv_budget assembleWitness tags87ExtractPayload tags87DefaultPayload adv qH qR hb)
  have hsplit : realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      advSha256Fresh (tags87BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87CheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) tAdv +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
    let eColl : ℝ≥0∞ := ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)
    have hreordL := realChangedPaymentAdv_reorder tags87Base.keygen tags87Base.pk
      realKeygen realPk himpl.keygen_eq himpl.pk_eq realSign coreAccepts adv
    have hreordR := advSha256Fresh_reorder (tags87BaseConstruction C) hKdfBound specOfPk
      hSigBound toMsg secp256k1ZModReduction (tags87CheckOfNonAll C) (freshLabelAt lt₀)
      (kdfIdxUInt64 hT) assembleWitness tags87ExtractPayload tags87DefaultPayload adv
    rw [hreordL, hreordR]
    refine (le_of_eq (prEvent_uniformSample_bind_inst_irrel _ _ _)).trans <|
      prEvent_bind_le_add _ _ _ eColl fun H _ =>
      prEvent_bind_le_add _ _ _ eColl fun k hk =>
      prEvent_bind_le_add _ _ _ eColl fun a ha =>
      (le_of_eq (prEvent_uniformSample_bind_inst_irrel _ _ _)).trans <|
      prEvent_bind_le_add _ _ _ eColl fun seed _ => ?_
    let pk := tags87Base.pk k
    let spec := specOfPk pk
    obtain ⟨-, hRbud⟩ := hb pk a ha
    let ssOf (f : BoundedBytes maxLen → Bytes32) : Fin T → BitVec 256 := fun j =>
      bytes32EquivBitVec256 (f (toBoundedBytes (kdfFreshPreimage (seed, kdfIdxUInt64 hT j))
        (by rw [kdfFreshPreimage_length]; exact hKdfBound)))
    let tree : Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
      collWalkStrat H a [] fun mv c1 =>
        match mv with
        | .output m ρ _ => collCheckNonAll9 h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1
        | .request m next =>
          collQueryDouble h32 (prevoutsPre spec h36) c1 fun hPrev c2 =>
          collQueryDouble h32 (sequencePre spec (by omega)) c2 fun hSeq c3 =>
          collQueryList (freshKdfPreList hKdfBound hT seed) c3 fun c4 =>
          collQueryDoubleList h32 (twoLevelOutPreList toMsg m (ssOf (cacheGet c4))) c4 fun c5 =>
          collQueryDoubleList h32 (freshSigPreList h32 spec (hSigBound pk) toMsg lt₀ hPrev hSeq m
            (ssOf (cacheGet c4)) c5) c5 fun c6 =>
          let chalC := sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6)
          let repC := ((tags87BaseConstruction C).sign H chalC k m
            (fun j => freshLabelAt lt₀ (ssOf (cacheGet c4) j))).map
            fun x => (x.1, assembleWitness pk m x.1 x.2)
          collWalkStrat H (next repC) c6 fun out c7 =>
            collCheckNonAll9 h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7
    have htreeFresh : tree.Fresh [] := by
      refine collWalkStrat_fresh H a [] _ fun mv c1 _ => ?_
      cases mv with
      | output m ρ w => exact collCheckNonAll9_fresh h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1
      | request m next =>
        refine collQueryDouble_fresh h32 _ _ _ fun _ _ _ =>
          collQueryDouble_fresh h32 _ _ _ fun _ _ _ =>
          collQueryList_fresh _ _ _ fun _ _ =>
          collQueryDoubleList_fresh h32 _ _ _ fun _ _ =>
          collQueryDoubleList_fresh h32 _ _ _ fun _ _ =>
          collWalkStrat_fresh H _ _ _ fun _ _ _ =>
          collCheckNonAll9_fresh h36 spec (hSigBound pk) toMsg _ _ _ _
    have htreeBounded : BoundedDouble 0 nColl tree := by
      have hnColl_eq : nColl = qR + (3 * T + 2 * 10 * T + 512 * 10 + 12) := by
        dsimp only [nColl]; omega
      rw [hnColl_eq]
      refine collWalkStrat_bounded H a hRbud [] 0 _ (by simp) _ fun mv q' k0 _ hmv c1 hc1 => ?_
      cases mv with
      | output m ρ w =>
        exact collCheckNonAll9_bounded h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1 _ _ hc1 (by omega)
      | request m next =>
        refine collQueryDouble_bounded h32 _ c1 _ _ hc1 (by omega) _ fun j1 hj1 hPrev c2 hc2 =>
          collQueryDouble_bounded h32 _ c2 _ _ hc2 (by omega) _ fun j2 hj2 hSeq c3 hc3 => ?_
        refine collQueryList_bounded _ c3 _ _ hc3 (by rw [freshKdfPreList_length]; omega) _
          fun j3 hj3 c4 hc4 => ?_
        rw [freshKdfPreList_length] at hj3
        refine collQueryDoubleList_bounded h32 _ c4 _ _ hc4 (by rw [twoLevelOutPreList_length]; omega) _
          fun j4 hj4 c5 hc5 => ?_
        rw [twoLevelOutPreList_length] at hj4
        refine collQueryDoubleList_bounded h32 _ c5 _ _ hc5 (by rw [freshSigPreList_length]; omega) _
          fun j5 hj5 c6 hc6 => ?_
        rw [freshSigPreList_length] at hj5
        refine boundedDouble_mono (by omega : q' + (512 * 10 + 8) ≤ _) ?_
        exact collWalkStrat_bounded H _ (hmv _) c6 _ (512 * 10 + 8) hc6 _
          fun out _ _ _ _ c7 hc7 =>
            collCheckNonAll9_bounded h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7 _ _ hc7 (by omega)
    have htreeProb : Pr{let R ← $ᵗ (BoundedBytes maxLen → Bytes32)}[tree.hits R] ≤ eColl := by
      have h := sha256OutTree_hits_le_double tree [] 0 nColl htreeFresh htreeBounded
      rwa [sum_range_two_mul_eq, card_bytes32_eq] at h
    refine prEvent_uniform_le_add_of_imp _ _ _ _ _ (fun R => tree.hits R) ?_ htreeProb
    intro R hwin
    by_cases hhit : tree.hits R
    · exact Or.inr hhit
    · left
      obtain ⟨c1, hc1, hnoc1, -, hnot1⟩ :=
        collWalkStrat_not_hits H a [] _ (fun _ h => by cases h) (fun _ h => by cases h) hhit
      dsimp only [translateConcreteTree]
      rw [mapSingleROStrategy_run]
      cases hmv : a.run H R with
        | output m ρ w =>
          rw [hmv] at hwin hnot1
          have hdist := collCheckNonAll9_distinct_of_not_hits h36 spec (hSigBound pk)
            toMsg m ρ.1 ρ.2 c1 hc1 hnoc1 hnot1
          obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ :=
            hcore.accepts_refines H R pk m ρ.1 ρ.2 w hwin
          obtain ⟨g, hg, hver⟩ := tags87_evalSegwit_to_verifyWith C h36 specOfPk hht
            hSigBound toMsg pubOfPk padOfPk hpub hpad H R pk m ρ.1 ρ.2 w ops dig decodePt
            hspec hacc hdig hhc hdist
          dsimp only [translateConcreteMove]
          rw [hg, Option.getD_some]
          exact hver
        | request m next =>
          rw [hmv] at hwin hnot1
          obtain ⟨c2, hc2, hnoc2, hsub2, hpPrev, hpPrev2, hnot2⟩ :=
            collQueryDouble_not_hits h32 _ c1 _ hc1 hnoc1 hnot1
          obtain ⟨c3, hc3, hnoc3, hsub3, hpSeq, hpSeq2, hnot3⟩ :=
            collQueryDouble_not_hits h32 _ c2 _ hc2 hnoc2 hnot2
          obtain ⟨c4, hc4, hnoc4, hsub4, hkdfM, hnot4⟩ :=
            collQueryList_not_hits _ c3 _ hc3 hnoc3 hnot3
          have hss_eq : ssOf (cacheGet c4) = ssOf R := funext fun j => by
            have hm := hkdfM _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
            exact congrArg bytes32EquivBitVec256
              (cacheGet_eq_of_mem hc4 (List.mem_map.mpr ⟨_, hm, rfl⟩))
          obtain ⟨c5, hc5, hnoc5, hsub5, houtM, hnot5⟩ :=
            collQueryDoubleList_not_hits h32 _ c4 _ hc4 hnoc4 hnot4
          obtain ⟨c6, hc6, hnoc6, hsub6, hsigM, hnot6⟩ :=
            collQueryDoubleList_not_hits h32 _ c5 _ hc5 hnoc5 hnot5
          have hsha6 : ∀ p : BoundedBytes maxLen,
              (p, R p) ∈ c6 → (embed32 h32 (R p), sha256d h32 R p) ∈ c6 →
              sha256d h32 (cacheGet c6) p = sha256d h32 R p := by
            intro p h1 h2
            unfold sha256d
            rw [cacheGet_eq_of_mem hc6 (List.mem_map.mpr ⟨_, h1, rfl⟩)]
            exact cacheGet_eq_of_mem hc6 (List.mem_map.mpr ⟨_, h2, rfl⟩)
          have hctx6 : spec.toContextWithR h36 (cacheGet c6) = spec.toContextWithR h36 R := by
            have h1 := hsha6 _ (hsub6 _ (hsub5 _ (hsub4 _ (hsub3 _ hpPrev))))
              (hsub6 _ (hsub5 _ (hsub4 _ (hsub3 _ hpPrev2))))
            have h2 := hsha6 _ (hsub6 _ (hsub5 _ (hsub4 _ hpSeq)))
              (hsub6 _ (hsub5 _ (hsub4 _ hpSeq2)))
            unfold Bip143VaultSpec.toContextWithR
            rw [h1, h2]
          have hchal_agree : ∀ j : Fin T,
              sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6)
                (m, freshLabelAt lt₀ (ssOf R j)) =
              sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R
                (m, freshLabelAt lt₀ (ssOf R j)) := by
            intro j
            funext i
            have hfl : freshLabelAt lt₀ (ssOf R j) = (ssOf R j, lt₀) := rfl
            rw [hfl]
            unfold sha256dChal
            dsimp only
            have hout_j := houtM _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
            have hss_j : ssOf (cacheGet c4) j = ssOf R j := congrFun hss_eq j
            let pOut_j : BoundedBytes maxLen :=
              toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm (ssOf R j))) (by
                have h := (toMsg m).2
                simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)
            have hout_jR : (pOut_j, R pOut_j) ∈ c5 ∧ (embed32 h32 (R pOut_j), sha256d h32 R pOut_j) ∈ c5 := by
              simpa only [pOut_j, hss_j] using hout_j
            have hout5 : sha256d h32 (cacheGet c5) pOut_j = sha256d h32 R pOut_j := by
              unfold sha256d
              rw [cacheGet_eq_of_mem hc5 (List.mem_map.mpr ⟨_, hout_jR.1, rfl⟩)]
              exact cacheGet_eq_of_mem hc5 (List.mem_map.mpr ⟨_, hout_jR.2, rfl⟩)
            have hout6 : sha256d h32 (cacheGet c6) pOut_j = sha256d h32 R pOut_j :=
              hsha6 _ (hsub6 _ hout_jR.1) (hsub6 _ hout_jR.2)
            let pSigR : BoundedBytes maxLen :=
              toBoundedBytes (bip143EncodeSig (spec.toContextWithR h36 R)
                (i, sha256d h32 R pOut_j, uint32EquivBitVec32.symm lt₀))
                (bip143EncodeSig_toContext_le spec (hSigBound pk) _ _ _)
            have hsig_m : (pSigR, R pSigR) ∈ c6 ∧ (embed32 h32 (R pSigR), sha256d h32 R pSigR) ∈ c6 := by
              refine hsigM pSigR ?_
              unfold freshSigPreList
              rw [List.mem_flatMap]
              refine ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩⟩
              have hEqL : bip143EncodeSig (spec.toContext
                  (sha256d h32 R (prevoutsPre spec h36))
                  (sha256d h32 R (sequencePre spec (by omega))))
                  (i, sha256d h32 (cacheGet c5) (toBoundedBytes (bip143EncodeOut ((toMsg m).1,
                    bytes32EquivBitVec256.symm (ssOf (cacheGet c4) j))) (by
                      have h := (toMsg m).2
                      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)),
                    uint32EquivBitVec32.symm lt₀) =
                bip143EncodeSig (spec.toContextWithR h36 R)
                  (i, sha256d h32 R pOut_j, uint32EquivBitVec32.symm lt₀) := by
                simp only [hss_j, pOut_j, hout5, Bip143VaultSpec.toContextWithR]
              exact toBoundedBytes_eq_of_eq _ _ hEqL
            have hPreEq :
                toBoundedBytes (bip143EncodeSig (spec.toContextWithR h36 (cacheGet c6))
                  (i, sha256d h32 (cacheGet c6) pOut_j, uint32EquivBitVec32.symm lt₀))
                  (bip143EncodeSig_toContext_le spec (hSigBound pk) _ _ _) = pSigR := by
              dsimp only [pSigR]
              generalize_proofs pf1 pf2
              revert pf1
              rw [hctx6, hout6]
              intro pf1
              exact toBoundedBytes_proof_irrel _ pf1 pf2
            exact congrArg (fun d => secp256k1ZModReduction.reduce (bytes32EquivFin256 d))
              (by rw [hPreEq]; exact hsha6 _ hsig_m.1 hsig_m.2)
          have hsignEq :
              (tags87BaseConstruction C).sign H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6))
                k m (fun j => freshLabelAt lt₀ (ssOf (cacheGet c4) j)) =
              (tags87BaseConstruction C).sign H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R)
                k m (fun j => freshLabelAt lt₀ (ssOf R j)) := by
            have hlist :
                (List.ofFn fun j : Fin T => (freshLabelAt lt₀ (ssOf R j),
                  sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6)
                    (m, freshLabelAt lt₀ (ssOf R j)))) =
                (List.ofFn fun j : Fin T => (freshLabelAt lt₀ (ssOf R j),
                  sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R
                    (m, freshLabelAt lt₀ (ssOf R j)))) :=
              congrArg List.ofFn (funext fun j => congrArg (Prod.mk _) (hchal_agree j))
            rw [hss_eq]
            unfold Construction.sign
            exact congrArg (fun l => ((tags87BaseConstruction C).rounds H k l).map
              (fun r => (r.1, r.2.1))) hlist
          have hrealEq := himpl.sign_eq H k hk R seed m
          dsimp only [sha256FreshModelSign] at hrealEq
          have hrepC_eq :
              ((tags87BaseConstruction C).sign H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6))
                k m (fun j => freshLabelAt lt₀ (ssOf (cacheGet c4) j))).map
                (fun x => (x.1, assembleWitness pk m x.1 x.2)) =
              realSign H R k seed m := by
            rw [hsignEq]
            exact hrealEq.symm
          have hnot6' : ¬ (collWalkStrat H (next (realSign H R k seed m)) c6 fun out c7 =>
              collCheckNonAll9 h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7).hits R := by
            rwa [← hrepC_eq]
          obtain ⟨c7, hc7, hnoc7, -, hnot7⟩ := collWalkStrat_not_hits H (next (realSign H R k seed m))
            c6 _ hc6 hnoc6 hnot6'
          set out := (next (realSign H R k seed m)).run H R
          have hdist := collCheckNonAll9_distinct_of_not_hits h36 spec (hSigBound pk)
            toMsg out.1 out.2.1.1 out.2.1.2 c7 hc7 hnoc7 hnot7
          dsimp only [translateConcreteMove, changedMessageRule]
          rw [mapSingleROStrategy_run]
          have hpkBase : (tags87BaseConstruction C).base.pk k = pk := rfl
          rw [hpkBase]
          have hrepEq : ((tags87BaseConstruction C).sign H
              (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R)
              k m (fun j => freshLabelAt lt₀ (ssOf R j))).map
              (fun x => (x.1, assembleWitness pk m x.1 x.2)) =
              realSign H R k seed m := hrealEq.symm
          dsimp only [ssOf, spec] at hrepEq
          rw [hrepEq]
          refine ⟨hwin.1, ?_⟩
          obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ :=
            hcore.accepts_refines H R pk out.1 out.2.1.1 out.2.1.2 out.2.2 hwin.2
          obtain ⟨g, hg, hver⟩ := tags87_evalSegwit_to_verifyWith C h36 specOfPk hht
            hSigBound toMsg pubOfPk padOfPk hpub hpad H R pk out.1 out.2.1.1 out.2.1.2 out.2.2
            ops dig decodePt hspec hacc hdig hhc hdist
          rw [hg, Option.getD_some]
          exact hver
  exact hsplit.trans (add_le_add hmodel le_rfl)

end ConcreteBitcoin

/-! ## 12. RO-Averaged Unconditional All-18-Key Bounds (`< 2^(-86.854)`, `+4.671` b Free) -/

abbrev Tags87YGate := Fin 9 → Fin 256 → ZMod PQSB.secpQ
abbrev Tags87ROChal := Tags87Chal × Tags87YGate

section ROAveraged

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)
variable (yHub : Fin 256 → ZMod PQSB.secpQ)

noncomputable def tags87ROConstruction :
    Construction Tags87In (BitVec 160) Tags87Key Tags87Pk Tags87Sel Tags87Val 14
      Tags87ROChal Tags87Payload :=
  roLiftConstruction (tags87Construction C yHub (fun _ _ => 0))
    (fun yGate => tags87Check C yHub yGate)

noncomputable def tags87ROSim :
    Simulator Tags87In (BitVec 160) Tags87Pk Tags87Sel Tags87Val 14
      Tags87Payload Tags87ROChal :=
  roLiftSim Tags87YGate tags87Sim

theorem tags87_ro_simBudget : SimBudget tags87ROSim 0 :=
  roLift_simBudget Tags87YGate tags87_simBudget

theorem tags87_ro_simulatable :
    SimulatableOnKeygen (tags87ROConstruction C yHub) tags87ROSim tags87Gamma :=
  roLift_simulatable _ _ (tags87_simulatable C yHub (fun _ _ => 0))

theorem tags87_ro_epochRatioBound_B28 :
    EpochRatioBound (tags87ROConstruction C yHub) (2 ^ 28) ((10772 : ℝ≥0∞) / 10000) :=
  roLift_epochRatioBound _ _ (tags87_epochRatioBound_B28 C yHub (fun _ _ => 0))

theorem tags87_ro_epochRatioBound_B24 :
    EpochRatioBound (tags87ROConstruction C yHub) (2 ^ 24) ((10048 : ℝ≥0∞) / 10000) :=
  roLift_epochRatioBound _ _ (tags87_epochRatioBound_B24 C yHub (fun _ _ => 0))

/-- **RO-averaged `ForgerBoundOnKeygen` for `tags-87`** (ALL 18 pubkeys, ZERO `hdiff` hypothesis):
    lifts `tags-87` from `< 2^(-82.183)` to `< 2^(-86.8543)` (`+4.671` b free) on the exact
    unchanged shipped script. -/
theorem tags87_ro_forgerBound
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ) :
    ForgerBoundOnKeygen (tags87ROConstruction C yHub) tags87AlphaRO := by
  classical
  intro H k hk g₀ ⟨w₀, hw₀⟩
  simp only [tags87ROConstruction, roLiftConstruction, tags87Construction, tags87Search] at hw₀
  split_ifs at hw₀ with hok
  cases Option.some.inj hw₀
  obtain ⟨hinjPk, hExists⟩ := hok
  set es₀ : Fin 9 → Fin 84 := hExists.choose
  have hes₀ : es₀ ∈ tags87Rel := hExists.choose_spec.1
  obtain ⟨hacc₀, hA₀⟩ := tags87TagsOf_spec (mem_tags87Rel.mp hes₀)
  set ts₀ : Fin 5 → Fin 84 := tags87TagsOf es₀
  set G₀ : Finset (Fin 84) := univ.image es₀
  set Tg₀ : Finset (Fin 84) := univ.image ts₀
  have hG₀_card : G₀.card = 9 := PQSB.card_gates_of_tag87Accepts hacc₀
  have hk_parts : k.1 ∈ support (bucketedSecrets 84) ∧ k.2 = HashChain.commit H k.1 := by
    simp only [GeneratedKey, tags87ROConstruction, roLiftConstruction, tags87Construction,
      tags87Base, HashChain.keygen_eq, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    exact ⟨hx, rfl⟩
  have hinjCom : Function.Injective (HashChain.commit H k.1) := hk_parts.2 ▸ hinjPk
  have hsSep : IsSeparated 84 k.1 :=
    mem_support_bucketedSecrets_isSeparated tags87_bucketSpan_pos hk_parts.1
  have hsDist := isSeparated_distinct hsSep
  set τ₀ := (tags87ROConstruction C yHub).full (mkTags87Payload H k es₀ ts₀)
  have hτ0 : ∀ j e v, τ₀ j = some ((e, 0), v) →
      e ∈ G₀ ∧ v = HashChain.honestVal H k.1 e 0 := by
    intro j e v hj
    simp only [τ₀, Construction.full, tags87ROConstruction, roLiftConstruction,
      tags87Construction, tags87BaseOf, tags87SelOf, mkTags87Payload,
      Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨⟨rfl, -⟩, rfl⟩ := hj
      exact ⟨mem_image_of_mem es₀ (mem_univ _), rfl⟩
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      exact absurd (congrArg Prod.snd hj.1) hne
  have hτAll : ∀ j m v, τ₀ j = some (m, v) →
      m.1 ∈ G₀ ∪ Tg₀ ∧ v = HashChain.honestVal H k.1 m.1 m.2 := by
    intro j m v hj
    simp only [τ₀, Construction.full, tags87ROConstruction, roLiftConstruction,
      tags87Construction, tags87BaseOf, tags87SelOf, mkTags87Payload,
      Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_left _ (mem_image_of_mem es₀ (mem_univ _)), rfl⟩
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_right _ (mem_image_of_mem ts₀ (mem_univ _)), rfl⟩
  have hsub : ∀ p : Tags87ROChal,
      (∃ g : Tags87Payload,
        (tags87ROConstruction C yHub).check ((tags87ROConstruction C yHub).base.pk k) p g = true ∧
        (tags87ROConstruction C yHub).base.verify H ((tags87ROConstruction C yHub).base.pk k)
          ((tags87ROConstruction C yHub).baseOf g).1
          ((tags87ROConstruction C yHub).baseOf g).2 = true ∧
        (tags87ROConstruction C yHub).baseOf g ∈
          (tags87ROConstruction C yHub).base.mall H
            ((tags87ROConstruction C yHub).base.pk k) τ₀) →
      PQSB.Script.Star87AllKeysROEvent C PQSB.Script.tag87D87 k.1 yHub G₀ Tg₀ p := by
    rintro ⟨z, yGate⟩ ⟨g, hchk, hver, hmall⟩
    have hchkP : PQSB.Script.Star87AllKeysForF C PQSB.Script.tag87D87 g.sVals yHub yGate id z :=
      (Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))).mp hchk
    have hder : ∀ i : Fin 14,
        HashChain.Derivable' H τ₀ ((tags87BaseOf g).1 i).2 ((tags87BaseOf g).2 i) := hmall.2
    have hvf : tags87Base.verify H (HashChain.commit H k.1)
        (tags87BaseOf g).1 (tags87BaseOf g).2 = true := by
      have hpk_eq : (tags87ROConstruction C yHub).base.pk k = HashChain.commit H k.1 := hk_parts.2
      rw [← hpk_eq]; exact hver
    obtain ⟨hadm, hopen⟩ := (HashChain.verify_iff (secrets := bucketedSecrets 84)
      (allowed := fun _ _ _ => true) (adm := tags87Adm) (ht := by decide)
      H (HashChain.commit H k.1) (tags87BaseOf g).1 (tags87BaseOf g).2).mp hvf
    simp only [tags87Adm, decide_eq_true_eq] at hadm
    have hacc : PQSB.Tag87Accepts 84 g.es g.ts := by
      have h1 : (fun i : Fin 9 => ((tags87BaseOf g).1 ⟨i.val, by omega⟩).1) = g.es := by
        funext i; simp [tags87BaseOf, tags87SelOf, i.isLt]
      have h2 : (fun k : Fin 5 => ((tags87BaseOf g).1 ⟨9 + k.val, by omega⟩).1) = g.ts := by
        funext k
        have hnk : ¬ 9 + k.val < 9 := by omega
        simp [tags87BaseOf, tags87SelOf, hnk]
      rw [h1, h2] at hadm
      exact hadm.2.2
    have hgate : ∀ i : Fin 9, g.es i ∈ G₀ ∧ g.sVals i = k.1 (g.es i) := by
      intro i
      let idx : Fin 14 := ⟨i.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hsel : (tags87BaseOf g).1 idx = (g.es i, 0) := by
        simp [tags87BaseOf, tags87SelOf, idx, i.isLt]
      have hval : (tags87BaseOf g).2 idx = .inl (g.sVals i) := by
        simp [tags87BaseOf, idx, i.isLt]
      rw [hsel, hval] at ho hd
      obtain ⟨heG, hsEq⟩ := mall_extract_depth0 H k.1 hinjCom τ₀ G₀ hτ0 ho hd
      exact ⟨heG, Sum.inl.inj hsEq⟩
    have htags : ∀ j : Fin 5, g.ts j ∈ G₀ ∪ Tg₀ := by
      intro j
      let idx : Fin 14 := ⟨9 + j.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hnlt : ¬ 9 + j.val < 9 := by omega
      have hsel : (tags87BaseOf g).1 idx = (g.ts j, 1) := by
        simp [tags87BaseOf, tags87SelOf, idx, hnlt]
      have hval : (tags87BaseOf g).2 idx = .inr (g.tVals j) := by
        simp [tags87BaseOf, idx, hnlt]
      rw [hsel, hval] at ho hd
      exact mall_extract_depth1 H k.1 hinjCom τ₀ G₀ Tg₀ hτAll ho hd
    have hinj_es : Function.Injective g.es := PQSB.injective_of_tag87Accepts hacc
    have hinj_ts : Function.Injective g.ts := PQSB.injective_tags_of_tag87Accepts hacc
    have himg_es : univ.image g.es = G₀ := by
      apply eq_of_subset_of_card_le
      · intro a ha; obtain ⟨i, -, rfl⟩ := mem_image.mp ha; exact (hgate i).1
      · rw [card_image_of_injective _ hinj_es, card_univ, Fintype.card_fin, hG₀_card]
    have harr : PQSB.IsTag87Arrangement 84 G₀ Tg₀ g.es g.ts :=
      (PQSB.isTag87Arrangement_iff_union g.es g.ts).mpr
        ⟨hinj_es, himg_es, hinj_ts, htags, hacc⟩
    exact ⟨g.es, g.ts, harr,
      (star87AllKeysForF_comp C yHub yGate _ _ g.es g.sVals (fun i => (hgate i).2) z).mp hchkP⟩
  refine (prEvent_mono _ _ _ hsub).trans ?_
  rw [SampleableType.prEvent_uniformSample]
  have hden : Fintype.card Tags87ROChal = PQSB.secpQ ^ 19 * (PQSB.secpQ ^ 255) ^ 9 := by
    simp only [Tags87ROChal, Tags87Chal, Tags87YGate, Fintype.card_prod,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  rw [hden]
  have hcnt := PQSB.Script.star9_allkeys_tags87_ro_secp C hr hc k.1 hsDist yHub G₀ Tg₀ hA₀
  have hcnt' : (univ.filter (PQSB.Script.Star87AllKeysROEvent C PQSB.Script.tag87D87
      k.1 yHub G₀ Tg₀)).card ≤ PQSB.Script.tag87AllKeysRONum * (PQSB.secpQ ^ 255) ^ 9 := by
    convert hcnt using 2
  have hfac_ne0 : (((PQSB.secpQ ^ 255) ^ 9 : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_pos (pow_pos PQSB.secpQ_pos 255) 9).ne'
  have hfac_top : (((PQSB.secpQ ^ 255) ^ 9 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ((univ.filter (PQSB.Script.Star87AllKeysROEvent C PQSB.Script.tag87D87
          k.1 yHub G₀ Tg₀)).card : ℝ≥0∞) /
        ((PQSB.secpQ ^ 19 * (PQSB.secpQ ^ 255) ^ 9 : ℕ) : ℝ≥0∞)
      ≤ ((PQSB.Script.tag87AllKeysRONum * (PQSB.secpQ ^ 255) ^ 9 : ℕ) : ℝ≥0∞) /
          ((PQSB.secpQ ^ 19 * (PQSB.secpQ ^ 255) ^ 9 : ℕ) : ℝ≥0∞) :=
        ENNReal.div_le_div_right (by exact_mod_cast hcnt') _
    _ = tags87AlphaRO := by
        unfold tags87AlphaRO
        rw [Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_right _ _ hfac_ne0 hfac_top]

/-- **RO-Averaged Headline Layer-1 Corollary — `tags-87` at shipping width `B = 2^28`**
    (ZERO `hdiff`, `< 2^(-86.854)` all-18-key bound — `+4.671` b free!, `C = 10772 / 10000 < 2^0.108`). -/
theorem unforgeable_twoLevel_tags87_ro_B28
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (Qc Qh : Nat)
    (adv : Adversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256 × BitVec 32)
      Tags87ROChal Tags87Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87ROConstruction C yHub) changedMessageRule
        (twoLevelSigner (tags87ROConstruction C yHub) BitVec.xor sched) adv ≤
      ((10772 : ℝ≥0∞) / 10000) * tags87Gamma * hashChainBaseBound 84 Qh +
      hashChainBaseBound 84 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags87AlphaRO := by
  have h := unforgeable_twoLevel_resources (tags87ROConstruction C yHub) BitVec.xor sched
    (2 ^ 28) tags87ROSim tags87AlphaRO tags87Gamma ((10772 : ℝ≥0∞) / 10000)
    (hashChainBaseBound 84) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags87_ro_forgerBound C yHub hr hc)
    (tags87_ro_simulatable C yHub)
    (tags87_ro_epochRatioBound_B28 C yHub)
    (fun q B_adv hB => hashChain_baseBound_le tags87_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh tags87_ro_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

theorem unforgeable_twoLevel_tags87_ro_B28_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (T Qc Qh : Nat)
    (adv : Adversary Tags87In (BitVec 160) Tags87Pk M (BitVec 256 × BitVec 32)
      Tags87ROChal Tags87Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87ROConstruction C yHub) changedMessageRule
        (twoLevelSigner (tags87ROConstruction C yHub) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)) adv ≤
      ((10772 : ℝ≥0∞) / 10000) * tags87Gamma * hashChainBaseBound 84 Qh +
      hashChainBaseBound 84 Qh +
      saltError Qc ((T + 2 ^ 28 - 1) / 2 ^ 28) (2 ^ 256) + (Qc + 1) * tags87AlphaRO :=
  unforgeable_twoLevel_tags87_ro_B28 C yHub hr hc
    (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

end ROAveraged

end Introspection.Script.TwoLevel.Tags87
