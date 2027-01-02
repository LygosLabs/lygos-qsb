import Introspection.Script.TwoLevel.LockCommon
import Introspection.Script.TwoLevel.Sha256RO
import Introspection.Script.TwoLevel.ConcreteRefinement
import PQSB.MultiPins91
import PQSB.Script.TagH256Main

/-! Concrete specialization of the generic two-level signing theorem
    (`Introspection.Script.TwoLevel.Main`), the public SHA-256 ROM reduction (`Sha256RO`), and
    the zero-free-epsilon concrete refinement framework (`ConcreteRefinement`) to Lygos's
    `v0.5.0` pure-SHA-256 (`0` RIPEMD-160 / `0` SHA-1) `N = 91, H = 9, g = 4, m = 5` locks:

    * **`tags-79-h256-turbo`** (`W1a`: `P2ad | F21a | J4i | F1 | POP×2`):
      `D = tag79TurboD = [58, 59×5, 58, 59×2]`, `μ ≤ 1`, `3,345 B ≤ 3,600 B`, `201 ≤ 201` ops.
    * **`tags-85-h256`** (`W2-Opt9`: `F1 | P2ad | F21a | P2ad | F1 | POP×3`):
      `D = tag85H256D = [58, 59×5, 58, 59, 58]`, `μ ≤ 4`, `3,345 B ≤ 3,600 B`, `201 ≤ 201` ops.
    * **`tags-87-h256`** (`W1a`: `P2ad | F21a | J4i | F1 | POP×2`):
      `D = tag87H256D = [58, 59×5, 58, 59, 58]`, `μ ≤ 1`, `3,345 B ≤ 3,600 B`, `201 ≤ 201` ops.

    All three locks instantiate `Malleable.HashChain` with **256-bit `BitVec 256`** commitments
    and tags (`N = 91`, `t = 13` = `9` depth-0 openings + `4` depth-1 tags), yielding the true
    256-bit base hash-chain bound
    `hashChainBaseBound256 91 q = ((q + 1) * 182) * (2 / 2^256 + 1 / bucketSpan 91) + choose(182, 2) / 2^256`
    (zero `2^(-160)` collision terms).

    ## Security Bounds Proved Unconditionally (zero `sorry`, zero `native_decide`, zero axioms)
    1. **`tags-79-h256-turbo`** (`W1a`, `μ ≤ 1`):
       - Matched-key reference: `tags79h256turboMatchedAlpha < 2^(-78.994)`.
       - Unconditional all-18-key: `tags79h256turboAlpha < 2^(-78.854)` (RO-averaged `< 2^(-78.9994)`).
       - Tight `EpochRatioBound` at `B = 2^20` (`C = 11372 / 10000 < 2^0.186`), `B = 2^21`
         (`C = 12858 / 10000 < 2^0.363`), and `B = 2^22` (`C = 16161 / 10000 < 2^0.693`),
         plus `Fresh` (`C = 1`).
    2. **`tags-85-h256`** (`W2-Opt9`, `μ ≤ 4`):
       - Matched-key reference: `tags85h256MatchedAlpha < 2^(-84.850)`.
       - Unconditional all-18-key: `tags85h256Alpha < 2^(-84.843)` (RO-averaged `< 2^(-84.9993)`).
       - Tight `EpochRatioBound` at `B = 2^28` (`C = 12133 / 10000 < 2^0.279`) and `B = 2^24`
         (`C = 10126 / 10000 < 2^0.019`), plus `Fresh` (`C = 1`).
    3. **`tags-87-h256`** (`W1a`, `μ ≤ 1`):
       - Matched-key reference: `tags87h256MatchedAlpha < 2^(-86.850)`.
       - Unconditional all-18-key: `tags87h256Alpha < 2^(-86.843)` (RO-averaged `< 2^(-86.9993)`).
       - Tight `EpochRatioBound` at `B = 2^28` (`C = 11372 / 10000 < 2^0.186`) and `B = 2^24`
         (`C = 10083 / 10000 < 2^0.012`), plus `Fresh` (`C = 1`).
    4. **Headline corollaries** for ALL THREE locks: Layer-1, capped-try, strong (changed-label),
       public SHA-256 ROM, Bitcoin refinement, zero-free-epsilon concrete changed-payment
       theorems, and RO-averaged unconditional all-18-key theorems. -/

namespace Introspection.Script.TwoLevel.TagsH256
open OracleComp OracleSpec Malleable Introspection.Script Introspection.Script.TwoLevel
open Introspection.Script.TwoLevel.Locks
open Introspection.Script.TwoLevel.ConcreteRefinement
open Finset
open scoped ENNReal

set_option linter.concreteInstances false
set_option linter.constructorNameAsVariable false

/-! ## 1. Canonical 32-Byte Commitment Encoding (`BitVec 256 ↪ ByteArray`) and 256-Bit `HashChain` -/

/-- Canonical little-endian 32-byte encoding of a 256-bit `OP_HASH256` / `OP_SHA256` digest. -/
def bitVec256ToByteArray (x : BitVec 256) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin 32 => UInt8.ofNat ((x.toNat / 256 ^ i.val) % 256))

/-- Little-endian 32-byte decoder inverse to `bitVec256ToByteArray`. -/
def byteArrayToBitVec256 (b : ByteArray) : BitVec 256 :=
  BitVec.ofNat 256 (Finset.univ.sum fun i : Fin 32 =>
    (if hi : i.val < b.data.size then b.data[i.val] else 0).toNat * 256 ^ i.val)

theorem bitVec256ToByteArray_size (x : BitVec 256) : (bitVec256ToByteArray x).size = 32 := by
  simp [bitVec256ToByteArray, ByteArray.size]

private theorem sum_base256_digits_256 (n : Nat) :
    ∀ k : Nat, (Finset.range k).sum (fun i => ((n / 256 ^ i) % 256) * 256 ^ i) = n % 256 ^ k
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_base256_digits_256 n k]
    have h1 : n % 256 ^ (k + 1) = n % 256 ^ k + 256 ^ k * ((n / 256 ^ k) % 256) := by
      have hdiv := Nat.div_add_mod n (256 ^ k)
      have hmod := Nat.div_add_mod (n / 256 ^ k) 256
      have hpow : 256 ^ (k + 1) = 256 ^ k * 256 := by ring
      have hlt1 : n % 256 ^ k < 256 ^ k := Nat.mod_lt _ (by positivity)
      have hlt2 : (n / 256 ^ k) % 256 ≤ 255 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have hmul : 256 ^ k * ((n / 256 ^ k) % 256) ≤ 256 ^ k * 255 := Nat.mul_le_mul_left _ hlt2
      have hlt : n % 256 ^ k + 256 ^ k * ((n / 256 ^ k) % 256) < 256 ^ k * 256 := by omega
      have heq : n = (256 ^ k * 256) * ((n / 256 ^ k) / 256) +
          (n % 256 ^ k + 256 ^ k * ((n / 256 ^ k) % 256)) := by
        calc n = 256 ^ k * (n / 256 ^ k) + n % 256 ^ k := hdiv.symm
          _ = 256 ^ k * (256 * (n / 256 ^ k / 256) + n / 256 ^ k % 256) + n % 256 ^ k := by rw [hmod]
          _ = (256 ^ k * 256) * (n / 256 ^ k / 256) + (n % 256 ^ k + 256 ^ k * (n / 256 ^ k % 256)) := by ring
      rw [hpow]
      conv_lhs => rw [heq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    linarith

theorem byteArrayToBitVec256_toByteArray (x : BitVec 256) :
    byteArrayToBitVec256 (bitVec256ToByteArray x) = x := by
  apply BitVec.eq_of_toNat_eq
  have hget : ∀ i : Fin 32,
      (if hi : i.val < (bitVec256ToByteArray x).data.size
        then (bitVec256ToByteArray x).data[i.val]
        else 0).toNat =
        (x.toNat / 256 ^ i.val) % 256 := by
    intro i
    have hi : i.val < (bitVec256ToByteArray x).data.size := by
      simp [bitVec256ToByteArray, i.isLt]
    rw [dite_eq_left hi]
    change ((Array.ofFn fun j : Fin 32 =>
      UInt8.ofNat ((x.toNat / 256 ^ j.val) % 256))[i.val]'(by simp [i.isLt])).toNat = _
    rw [Array.getElem_ofFn, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 256))
  have hsum : (Finset.univ.sum fun i : Fin 32 =>
      (if hi : i.val < (bitVec256ToByteArray x).data.size
        then (bitVec256ToByteArray x).data[i.val] else 0).toNat * 256 ^ i.val) =
      (Finset.univ.sum fun i : Fin 32 => ((x.toNat / 256 ^ i.val) % 256) * 256 ^ i.val) :=
    Finset.sum_congr rfl fun i _ => congrArg (· * 256 ^ i.val) (hget i)
  unfold byteArrayToBitVec256
  rw [hsum, BitVec.toNat_ofNat]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((x.toNat / 256 ^ i) % 256) * 256 ^ i) 32,
    sum_base256_digits_256 x.toNat 32]
  have hpow : (256 : Nat) ^ 32 = 2 ^ 256 := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]; rfl
  rw [hpow, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x.isLt]

theorem bitVec256ToByteArray_injective : Function.Injective bitVec256ToByteArray := by
  intro x y h
  have := congrArg byteArrayToBitVec256 h
  simpa only [byteArrayToBitVec256_toByteArray] using this

/-- Embedding form of `bitVec256ToByteArray`. -/
def bitVec256ToByteArrayEmb : BitVec 256 ↪ ByteArray :=
  ⟨bitVec256ToByteArray, bitVec256ToByteArray_injective⟩

/-- Closed-form Proposition 1 base-scheme advantage bound for a two-link (`d = 1`,
    `OP_HASH256` / `OP_SHA256`) commit-and-reveal pool of `N` entries (`E = 2N` links,
    `|V| = 2^256`, bucket span `|A|`):
    `((q + 1) * 2N) * (2 / 2^256 + 1 / bucketSpan N) + choose(2N, 2) / 2^256`. -/
noncomputable def hashChainBaseBound256 (N q : ℕ) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) + 1) * ((N * 2 : ℕ) : ℝ≥0∞) *
      (2 * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ + (bucketSpan N : ℝ≥0∞)⁻¹) +
    (((N * 2).choose 2 : ℕ) : ℝ≥0∞) * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹

theorem hashChain_baseBound256_le {N t : ℕ} (hspan : 0 < bucketSpan N) [NeZero (bucketSpan N)]
    (allowed : (Fin t → Option (HashChain.Sel N 1)) → Fin t → HashChain.Sel N 1 → Bool)
    (adm : (Fin t → HashChain.Sel N 1) → Bool) (ht : 0 < t)
    (q : ℕ)
    (B_adv : Malleable.Adversary (HashChain.In (ZMod PQSB.secpQ) (BitVec 256) 1) (BitVec 256)
      (Fin N → BitVec 256) (HashChain.Sel N 1) (HashChain.Val (ZMod PQSB.secpQ) (BitVec 256)) t)
    (hQ : ∀ p, ∀ b ∈ support (B_adv p), b.Within q) :
    Malleable.advantage
        (HashChain.scheme (V := BitVec 256) (d := 1) (bucketedSecrets N) allowed adm ht) B_adv ≤
      hashChainBaseBound256 N q := by
  have h := HashChain.advantage_uniform_le_of_disjoint (V := BitVec 256) (d := 1)
    (bucketScalar N) (bucketScalar_injective hspan) (bucketScalar_disjoint hspan)
    allowed adm ht B_adv q hQ
  simpa only [bucketedSecrets, hashChainBaseBound256, Fintype.card_fin, card_bitVec256] using h

/-- Under injective 256-bit commitments `Function.Injective (HashChain.commit H x)`, any depth-0
    opening in `HashChain.mall` must select an entry `e ∈ G₀` with exact scalar `Val.inl (x e)`. -/
theorem mall_extract_depth0_256 {N t : ℕ}
    (H : HashChain.In (ZMod PQSB.secpQ) (BitVec 256) 1 → BitVec 256)
    (x : Fin N → ZMod PQSB.secpQ)
    (hinj : Function.Injective (HashChain.commit H x))
    (τ : Requests (HashChain.Sel N 1) (HashChain.Val (ZMod PQSB.secpQ) (BitVec 256)) t)
    (G₀ : Finset (Fin N))
    (hτ0 : ∀ j e v, τ j = some ((e, 0), v) → e ∈ G₀ ∧ v = HashChain.honestVal H x e 0)
    {e : Fin N} {s : HashChain.Val (ZMod PQSB.secpQ) (BitVec 256)}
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

/-- Under injective 256-bit commitments, any depth-1 tag opening in `HashChain.mall` must select
    an entry `e ∈ G₀ ∪ Tg₀`. -/
theorem mall_extract_depth1_256 {N t : ℕ}
    (H : HashChain.In (ZMod PQSB.secpQ) (BitVec 256) 1 → BitVec 256)
    (x : Fin N → ZMod PQSB.secpQ)
    (hinj : Function.Injective (HashChain.commit H x))
    (τ : Requests (HashChain.Sel N 1) (HashChain.Val (ZMod PQSB.secpQ) (BitVec 256)) t)
    (G₀ Tg₀ : Finset (Fin N))
    (hτ : ∀ j m v, τ j = some (m, v) → m.1 ∈ G₀ ∪ Tg₀ ∧ v = HashChain.honestVal H x m.1 m.2)
    {e : Fin N} {s : HashChain.Val (ZMod PQSB.secpQ) (BitVec 256)}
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

/-! ## 2. Pool Geometry (`N = 91`), Star Difference Map, Locktime Embeddings, and Certified Constants -/

theorem tagsH256_bucketSpan_pos : 0 < bucketSpan 91 := by decide +kernel
instance : NeZero (bucketSpan 91) := ⟨tagsH256_bucketSpan_pos.ne'⟩
theorem tagsH256_bucketSpan_gt_pow2 : 2 ^ 246 < bucketSpan 91 := by decide +kernel
theorem tagsH256_2h_lt_secpQ : 2 * 9 < PQSB.secpQ := by decide +kernel

/-- Exact single-bank ECDSA key-retry factor `secpQ / (secpQ - 18)` for 9-gate Star locks. -/
noncomputable def tagsH256Gamma : ℝ≥0∞ := keyRetryGamma 9

/-- Non-`SIGHASH_ALL` hub/gate distinctness predicate modulo `secpQ`: checks that for every gate
    `i : Fin 9` and non-`0x01` sighash byte `v ≠ 1`, the reduced hub digest differs from the
    reduced gate digest. Depends only on `v ≠ 1`. -/
noncomputable def nonAllHubGateDistinct9 (f : Fin 10 → Fin 256 → Fin (2 ^ 256)) : Bool :=
  @decide (∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
    secp256k1ZModReduction.reduce (f (Fin.last 9) v) ≠
    secp256k1ZModReduction.reduce (f i.castSucc v)) (Classical.propDecidable _)

/-- Reduced 24-bit locktime index embedding `Fin (2^24) ↪ BitVec 32` (`j ↦ BitVec.ofNat 32 j`)
    for the `B = 2^24` comparison epoch. -/
def locktimeIdx24 : Fin (2 ^ 24) ↪ BitVec 32 where
  toFun j := BitVec.ofNat 32 j.val
  inj' i j h := by
    have hv := congrArg BitVec.toNat h
    have hi : i.val < 2 ^ 32 := lt_trans i.isLt (by norm_num)
    have hj : j.val < 2 ^ 32 := lt_trans j.isLt (by norm_num)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
    exact Fin.ext hv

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

/-- Public released assignment predicate for `tagH256` at schedule `tsched` and cap `muCap`:
    sequences `es : Fin 9 → Fin 91` admitting `4` tags `ts : Fin 4 → Fin 91` with
    `PQSB.TagH256Accepts tsched 91 es ts` and arrangement cutoff `≤ muCap`. -/
def TagsH256RelPred (tsched : PQSB.TagH256Schedule) (muCap : ℕ) (es : Fin 9 → Fin 91) : Prop :=
  ∃ ts : Fin 4 → Fin 91,
    PQSB.TagH256Accepts tsched 91 es ts ∧
    PQSB.tagH256ArrangementCount tsched 91 (univ.image es) (univ.image ts) ≤ muCap

open scoped Classical in
/-- Deterministic tag selector matching `tags_h256::eval_schedule` + `mu_cap` cutoff. -/
noncomputable def tagsH256TagsOf (tsched : PQSB.TagH256Schedule) (muCap : ℕ)
    (es : Fin 9 → Fin 91) : Fin 4 → Fin 91 :=
  if h : TagsH256RelPred tsched muCap es then h.choose else fun _ => 0

theorem tagsH256TagsOf_spec {tsched : PQSB.TagH256Schedule} {muCap : ℕ} {es : Fin 9 → Fin 91}
    (h : TagsH256RelPred tsched muCap es) :
    PQSB.TagH256Accepts tsched 91 es (tagsH256TagsOf tsched muCap es) ∧
    PQSB.tagH256ArrangementCount tsched 91 (univ.image es)
      (univ.image (tagsH256TagsOf tsched muCap es)) ≤ muCap := by
  unfold tagsH256TagsOf
  split_ifs
  exact h.choose_spec

open scoped Classical in
/-- Public released assignment set for `(tsched, muCap)` (irreducible to prevent kernel
    unfolding of `Fin 9 → Fin 91`). -/
noncomputable irreducible_def tagsH256Rel (tsched : PQSB.TagH256Schedule) (muCap : ℕ) :
    Finset (Fin 9 → Fin 91) :=
  univ.filter (TagsH256RelPred tsched muCap)

theorem mem_tagsH256Rel {tsched : PQSB.TagH256Schedule} {muCap : ℕ} {es : Fin 9 → Fin 91} :
    es ∈ tagsH256Rel tsched muCap ↔ TagsH256RelPred tsched muCap es := by
  classical
  rw [tagsH256Rel_def]
  simp

/-- `tagsH256Rel tsched muCap` is nonempty for every schedule and every `muCap ≥ 1`, witnessed
    by `PQSB.w1aVec1` (`μ = 1`) and `PQSB.w2Vec1` (`μ = 1`). -/
theorem tagsH256Rel_nonempty (tsched : PQSB.TagH256Schedule) {muCap : ℕ} (hmu : 1 ≤ muCap) :
    (tagsH256Rel tsched muCap).Nonempty := by
  cases tsched with
  | w1a =>
    refine ⟨PQSB.w1aVec1, mem_tagsH256Rel.mpr ⟨PQSB.w1aVec1Tags, PQSB.w1aVec1_accepts, ?_⟩⟩
    rw [PQSB.w1aVec1_count]; exact hmu
  | w2Opt9 =>
    refine ⟨PQSB.w2Vec1, mem_tagsH256Rel.mpr ⟨PQSB.w2Vec1Tags, PQSB.w2Vec1_accepts, ?_⟩⟩
    rw [PQSB.w2Vec1_count]; exact hmu

noncomputable instance instSampleableTagsH256Rel (tsched : PQSB.TagH256Schedule) (muCap : ℕ)
    [NeZero muCap] : SampleableType {es // es ∈ tagsH256Rel tsched muCap} :=
  let hne := tagsH256Rel_nonempty tsched (Nat.pos_of_ne_zero (NeZero.ne muCap))
  letI : Nonempty {es // es ∈ tagsH256Rel tsched muCap} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  SampleableType.ofFintype _

open scoped Classical in
/-- Candidate set of all injective 9-tuples in `Fin 91` (irreducible). -/
noncomputable irreducible_def tagsH256CandSet : Finset (Fin 9 → Fin 91) :=
  univ.filter Function.Injective

theorem mem_tagsH256CandSet {es : Fin 9 → Fin 91} :
    es ∈ tagsH256CandSet ↔ Function.Injective es := by
  classical
  rw [tagsH256CandSet_def]
  simp

theorem card_tagsH256CandSet : tagsH256CandSet.card = PQSB.multiPins91Tuples := by
  classical
  have h1 : tagsH256CandSet.card = Fintype.card {es : Fin 9 → Fin 91 // es ∈ tagsH256CandSet} :=
    (Fintype.card_coe tagsH256CandSet).symm
  let e : {es : Fin 9 → Fin 91 // es ∈ tagsH256CandSet} ≃ (Fin 9 ↪ Fin 91) :=
    { toFun := fun x => ⟨x.1, mem_tagsH256CandSet.mp x.2⟩
      invFun := fun f => ⟨f.toFun, mem_tagsH256CandSet.mpr f.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [h1, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rfl


/-- Reduced 20-bit locktime index embedding `Fin (2^20) ↪ BitVec 32` for `tags-79-h256-turbo`. -/
def locktimeIdx20 : Fin (2 ^ 20) ↪ BitVec 32 where
  toFun j := BitVec.ofNat 32 j.val
  inj' i j h := by
    have hv := congrArg BitVec.toNat h
    have hi : i.val < 2 ^ 32 := lt_trans i.isLt (by norm_num)
    have hj : j.val < 2 ^ 32 := lt_trans j.isLt (by norm_num)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
    exact Fin.ext hv

/-- Reduced 21-bit locktime index embedding `Fin (2^21) ↪ BitVec 32` for `tags-79-h256-turbo`
    (`EpochWidth::Bits21`, halving GPU epoch switches while keeping `C_K < 1.1582 < 2^0.212`). -/
def locktimeIdx21 : Fin (2 ^ 21) ↪ BitVec 32 where
  toFun j := BitVec.ofNat 32 j.val
  inj' i j h := by
    have hv := congrArg BitVec.toNat h
    have hi : i.val < 2 ^ 32 := lt_trans i.isLt (by norm_num)
    have hj : j.val < 2 ^ 32 := lt_trans j.isLt (by norm_num)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
    exact Fin.ext hv

/-- Reduced 22-bit locktime index embedding `Fin (2^22) ↪ BitVec 32` for `tags-79-h256-turbo`. -/
def locktimeIdx22 : Fin (2 ^ 22) ↪ BitVec 32 where
  toFun j := BitVec.ofNat 32 j.val
  inj' i j h := by
    have hv := congrArg BitVec.toNat h
    have hi : i.val < 2 ^ 32 := lt_trans i.isLt (by norm_num)
    have hj : j.val < 2 ^ 32 := lt_trans j.isLt (by norm_num)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
    exact Fin.ext hv

theorem tag79TurboD_eq_tags79TurboD : PQSB.Script.tag79TurboD = PQSB.tags79TurboD :=
  funext fun i => by fin_cases i <;> rfl

theorem tags79Turbo_D_le_59 (i : Fin 9) : PQSB.Script.tag79TurboD i ≤ 59 := by
  fin_cases i <;> decide

theorem tags79Turbo_D_ge_29 (i : Fin 9) : 29 ≤ PQSB.Script.tag79TurboD i := by
  fin_cases i <;> decide

theorem tag87H256D_eq_tags87H256D : PQSB.Script.tag87H256D = PQSB.tags87H256D :=
  funext fun i => by fin_cases i <;> rfl

theorem tags87h256_D_le_59 (i : Fin 9) : PQSB.Script.tag87H256D i ≤ 59 := by
  fin_cases i <;> decide

theorem tags87h256_D_ge_29 (i : Fin 9) : 29 ≤ PQSB.Script.tag87H256D i := by
  fin_cases i <;> decide

/-- Exact unconditional all-18-key forgery bound for `tags-79-h256-turbo`:
    `α = tag79TurboAllKeysNum / secpQ^10 < 2^(-78.854)` (covering all 18 pubkeys and all 256
    sighash types). -/
noncomputable def tags79h256turboAlpha : ℝ≥0∞ :=
  (PQSB.Script.tag79TurboAllKeysNum : ℝ≥0∞) / ((PQSB.secpQ ^ 10 : ℕ) : ℝ≥0∞)

/-- Kernel-checked bit-security certificate for `tags79h256turboAlpha`: `α_ℚ^1000 * 2^78854 < 1`. -/
theorem tags79h256turboAlpha_bits :
    ((PQSB.Script.tag79TurboAllKeysNum : ℚ) / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 78854 < 1 := by
  rw [← Nat.cast_pow]
  exact PQSB.ratio_pow_lt_one (pow_pos PQSB.secpQ_pos 10) PQSB.Script.tag79TurboAllKeys_target_78.1

/-- Matched-key reference constant for `tags-79-h256-turbo`:
    `α_matched = arrNum 1 tags79TurboDSorted / secpQ^10 < 2^(-78.994)`. -/
noncomputable def tags79h256turboMatchedAlpha : ℝ≥0∞ :=
  (PQSB.arrNum 1 PQSB.tags79TurboDSorted : ℝ≥0∞) / ((PQSB.secpQ ^ 10 : ℕ) : ℝ≥0∞)

/-- Kernel-checked bit-security certificate for `tags79h256turboMatchedAlpha`:
    `α_ℚ^1000 * 2^78994 < 1`. -/
theorem tags79h256turboMatchedAlpha_bits :
    ((PQSB.arrNum 1 PQSB.tags79TurboDSorted : ℚ) / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 78994 < 1 := by
  rw [← Nat.cast_pow]
  exact PQSB.ratio_pow_lt_one (pow_pos PQSB.secpQ_pos 10) PQSB.tags79Turbo_target_79.1

/-- Exact unconditional all-18-key forgery bound for `tags-87-h256`:
    `α = tag87H256AllKeysNum / secpQ^10 < 2^(-86.843)` (covering all 18 pubkeys and all 256
    sighash types). -/
noncomputable def tags87h256Alpha : ℝ≥0∞ :=
  (PQSB.Script.tag87H256AllKeysNum : ℝ≥0∞) / ((PQSB.secpQ ^ 10 : ℕ) : ℝ≥0∞)

/-- Kernel-checked bit-security certificate for `tags87h256Alpha`: `α_ℚ^1000 * 2^86843 < 1`. -/
theorem tags87h256Alpha_bits :
    ((PQSB.Script.tag87H256AllKeysNum : ℚ) / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86843 < 1 := by
  rw [← Nat.cast_pow]
  exact PQSB.ratio_pow_lt_one (pow_pos PQSB.secpQ_pos 10) PQSB.Script.tag87H256AllKeys_target_86.1

/-- Matched-key star-topology reference constant for `tags-87-h256`:
    `α_matched = tags87H256MatchedNum / secpQ^10 < 2^(-86.850)`. -/
noncomputable def tags87h256MatchedAlpha : ℝ≥0∞ :=
  (PQSB.tags87H256MatchedNum : ℝ≥0∞) / ((PQSB.secpQ ^ 10 : ℕ) : ℝ≥0∞)

/-- Kernel-checked bit-security certificate for `tags87h256MatchedAlpha`:
    `α_ℚ^1000 * 2^86850 < 1`. -/
theorem tags87h256MatchedAlpha_bits :
    ((PQSB.tags87H256MatchedNum : ℚ) / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 86850 < 1 := by
  rw [← Nat.cast_pow]
  exact PQSB.ratio_pow_lt_one (pow_pos PQSB.secpQ_pos 10) PQSB.tags87H256_target_87.1

/-- Exact RO-averaged unconditional all-18-key forgery bound for `tags-79-h256-turbo` (ZERO `hdiff`):
    `α_RO = tag79TurboAllKeysRONum / secpQ^19 < 2^(-78.9994)`. -/
noncomputable def tags79h256turboAlphaRO : ℝ≥0∞ :=
  (PQSB.Script.tag79TurboAllKeysRONum : ℝ≥0∞) / ((PQSB.secpQ ^ 19 : ℕ) : ℝ≥0∞)

theorem tags79h256turboAlphaRO_bits :
    ((PQSB.Script.tag79TurboAllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ 1000 * 2 ^ 78999 < 1 ∧
    ((PQSB.Script.tag79TurboAllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ 10000 * 2 ^ 789994 < 1 :=
  PQSB.Script.tag79TurboAllKeysRO_ratio_lt

/-- Exact RO-averaged unconditional all-18-key forgery bound for `tags-87-h256` (ZERO `hdiff`):
    `α_RO = tag87H256AllKeysRONum / secpQ^19 < 2^(-86.9993)`. -/
noncomputable def tags87h256AlphaRO : ℝ≥0∞ :=
  (PQSB.Script.tag87H256AllKeysRONum : ℝ≥0∞) / ((PQSB.secpQ ^ 19 : ℕ) : ℝ≥0∞)

theorem tags87h256AlphaRO_bits :
    ((PQSB.Script.tag87H256AllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ 1000 * 2 ^ 86999 < 1 ∧
    ((PQSB.Script.tag87H256AllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ 10000 * 2 ^ 869993 < 1 :=
  PQSB.Script.tag87H256AllKeysRO_ratio_lt

private theorem tags79TurboPMax_nonneg : (0 : ℚ) ≤ PQSB.tags79TurboPMax := by
  unfold PQSB.tags79TurboPMax; norm_num

private theorem tags79TurboPMax_lt_one : PQSB.tags79TurboPMax < 1 := by
  unfold PQSB.tags79TurboPMax; norm_num

private theorem tags79TurboValidPMax_nonneg : (0 : ℚ) ≤ PQSB.tags79TurboValidPMax := by
  unfold PQSB.tags79TurboValidPMax; norm_num

private theorem tags79TurboValidPMax_lt_one : PQSB.tags79TurboValidPMax < 1 := by
  unfold PQSB.tags79TurboValidPMax; norm_num

/-- Exact unconditional all-18-key forgery bound for `tags-85-h256` (`W2-Opt9`, `μ ≤ 4`):
    `α = tag85H256AllKeysNum / secpQ^10 < 2^(-84.843)`. -/
noncomputable def tags85h256Alpha : ℝ≥0∞ :=
  (PQSB.Script.tag85H256AllKeysNum : ℝ≥0∞) / ((PQSB.secpQ ^ 10 : ℕ) : ℝ≥0∞)

theorem tags85h256Alpha_bits :
    ((PQSB.Script.tag85H256AllKeysNum : ℚ) / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 84843 < 1 := by
  rw [← Nat.cast_pow]
  exact PQSB.ratio_pow_lt_one (pow_pos PQSB.secpQ_pos 10) PQSB.Script.tag85H256AllKeys_target_84.1

/-- Matched-key star-topology reference constant for `tags-85-h256` (`W2-Opt9`, `μ ≤ 4`):
    `α_matched = tags85H256MatchedNum / secpQ^10 < 2^(-84.850)`. -/
noncomputable def tags85h256MatchedAlpha : ℝ≥0∞ :=
  (PQSB.tags85H256MatchedNum : ℝ≥0∞) / ((PQSB.secpQ ^ 10 : ℕ) : ℝ≥0∞)

theorem tags85h256MatchedAlpha_bits :
    ((PQSB.tags85H256MatchedNum : ℚ) / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 84850 < 1 := by
  rw [← Nat.cast_pow]
  exact PQSB.ratio_pow_lt_one (pow_pos PQSB.secpQ_pos 10) PQSB.tags85H256_target_85.1

/-- Exact RO-averaged unconditional all-18-key forgery bound for `tags-85-h256` (`W2-Opt9`, `μ ≤ 4`,
    ZERO `hdiff`): `α_RO = tag85H256AllKeysRONum / secpQ^19 < 2^(-84.9993)`. -/
noncomputable def tags85h256AlphaRO : ℝ≥0∞ :=
  (PQSB.Script.tag85H256AllKeysRONum : ℝ≥0∞) / ((PQSB.secpQ ^ 19 : ℕ) : ℝ≥0∞)

theorem tags85h256AlphaRO_bits :
    ((PQSB.Script.tag85H256AllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ 1000 * 2 ^ 84999 < 1 ∧
    ((PQSB.Script.tag85H256AllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 19) ^ 10000 * 2 ^ 849993 < 1 :=
  PQSB.Script.tag85H256AllKeysRO_ratio_lt

private theorem tags87h256PMax_nonneg : (0 : ℚ) ≤ PQSB.tags87H256PMax := by
  unfold PQSB.tags87H256PMax; norm_num

private theorem tags87h256PMax_lt_one : PQSB.tags87H256PMax < 1 := by
  unfold PQSB.tags87H256PMax; norm_num

private theorem tags87h256ValidPMax_nonneg : (0 : ℚ) ≤ PQSB.tags87H256ValidPMax := by
  unfold PQSB.tags87H256ValidPMax; norm_num

private theorem tags87h256ValidPMax_lt_one : PQSB.tags87H256ValidPMax < 1 := by
  unfold PQSB.tags87H256ValidPMax; norm_num

private theorem tags85h256ValidPMax_nonneg : (0 : ℚ) ≤ PQSB.tags85H256ValidPMax := by
  unfold PQSB.tags85H256ValidPMax; norm_num

private theorem tags85h256ValidPMax_lt_one : PQSB.tags85H256ValidPMax < 1 := by
  unfold PQSB.tags85H256ValidPMax; norm_num

/-- Each position's exact-length annulus for `tags-79-h256-turbo` is nonempty. -/
theorem tags79h256turbo_annulus_nonempty (i : Fin 9) :
    (annulus PQSB.secpQ (PQSB.Lmax (PQSB.Script.tag79TurboD i - 29))
      (PQSB.Lmax (PQSB.Script.tag79TurboD i - 28))).Nonempty := by
  rw [← card_pos]
  rw [card_annulus (PQSB.two_Lmax_lt_secpQ (tags79Turbo_D_le_59 i))
    (PQSB.Lmax_mono (by have := tags79Turbo_D_ge_29 i; omega))]
  fin_cases i <;> decide +kernel

/-- Each position's exact-length annulus for `tags-87-h256` is nonempty. -/
theorem tags87h256_annulus_nonempty (i : Fin 9) :
    (annulus PQSB.secpQ (PQSB.Lmax (PQSB.Script.tag87H256D i - 29))
      (PQSB.Lmax (PQSB.Script.tag87H256D i - 28))).Nonempty := by
  rw [← card_pos]
  rw [card_annulus (PQSB.two_Lmax_lt_secpQ (tags87h256_D_le_59 i))
    (PQSB.Lmax_mono (by have := tags87h256_D_ge_29 i; omega))]
  fin_cases i <;> decide +kernel

/-- Annulus subtype at position `i : Fin 9` for window profile `limits`. -/
abbrev TagH256Ann (limits : Fin 9 → ℕ) (i : Fin 9) : Type :=
  {w : ZMod PQSB.secpQ //
    w ∈ annulus PQSB.secpQ (PQSB.Lmax (limits i - 29)) (PQSB.Lmax (limits i - 28))}

noncomputable instance instNonemptyTag79TurboAnn (i : Fin 9) :
    Nonempty (TagH256Ann PQSB.Script.tag79TurboD i) :=
  ⟨⟨(tags79h256turbo_annulus_nonempty i).choose, (tags79h256turbo_annulus_nonempty i).choose_spec⟩⟩

noncomputable instance instSampleableTag79TurboAnn (i : Fin 9) :
    SampleableType (TagH256Ann PQSB.Script.tag79TurboD i) :=
  SampleableType.ofFintype (TagH256Ann PQSB.Script.tag79TurboD i)

noncomputable instance instNonemptyTag87H256Ann (i : Fin 9) :
    Nonempty (TagH256Ann PQSB.Script.tag87H256D i) :=
  ⟨⟨(tags87h256_annulus_nonempty i).choose, (tags87h256_annulus_nonempty i).choose_spec⟩⟩

noncomputable instance instSampleableTag87H256Ann (i : Fin 9) :
    SampleableType (TagH256Ann PQSB.Script.tag87H256D i) :=
  SampleableType.ofFintype (TagH256Ann PQSB.Script.tag87H256D i)

/-! ## 3. 256-Bit `HashChain` Base Scheme (`d = 1`, `N = 91`, `t = 13`) & Parameterized Construction -/

abbrev TagsH256In := HashChain.In (ZMod PQSB.secpQ) (BitVec 256) 1
abbrev TagsH256Val := HashChain.Val (ZMod PQSB.secpQ) (BitVec 256)
abbrev TagsH256Sel := HashChain.Sel 91 1
abbrev TagsH256Key := (Fin 91 → ZMod PQSB.secpQ) × (Fin 91 → BitVec 256)
abbrev TagsH256Pk := Fin 91 → BitVec 256
abbrev TagsH256Chal := Fin 10 → ZMod PQSB.secpQ

/-- Pack 9 gate selections (depth 0) and 4 tag selections (depth 1) into `Fin 13 → Sel 91 1`. -/
def tagsH256SelOf (es : Fin 9 → Fin 91) (ts : Fin 4 → Fin 91) : Fin 13 → TagsH256Sel := fun i =>
  if hi : i.val < 9 then (es ⟨i.val, hi⟩, 0)
  else (ts ⟨i.val - 9, by omega⟩, 1)

/-- Admissibility predicate on `Fin 13 → Sel 91 1` for tag schedule `tsched`:
    positions `0..8` open at depth 0, positions `9..12` open at depth 1, and
    `PQSB.TagH256Accepts tsched 91 es ts`. -/
noncomputable def tagsH256Adm (tsched : PQSB.TagH256Schedule) (n : Fin 13 → TagsH256Sel) : Bool :=
  @decide
    ((∀ i : Fin 9, (n ⟨i.val, by omega⟩).2 = 0) ∧
     (∀ k : Fin 4, (n ⟨9 + k.val, by omega⟩).2 = 1) ∧
     PQSB.TagH256Accepts tsched 91
       (fun i => (n ⟨i.val, by omega⟩).1)
       (fun k => (n ⟨9 + k.val, by omega⟩).1))
    (Classical.propDecidable _)

/-- Base malleable `13`-time signature scheme for `OP_HASH256` + `OP_SHA256` locks: `91` two-link
    256-bit hash chains with independent bucketed key generation (`bucketedSecrets 91`). -/
noncomputable def tagsH256Base (tsched : PQSB.TagH256Schedule) :
    Malleable.Scheme TagsH256In (BitVec 256) TagsH256Key TagsH256Pk TagsH256Sel TagsH256Val 13 :=
  HashChain.scheme (V := BitVec 256) (d := 1) (bucketedSecrets 91)
    (fun _ _ _ => true) (tagsH256Adm tsched) (by decide)

/-- Signature payload for `OP_HASH256` + `OP_SHA256` single-bank 9-gate locks: gate indices `es`,
    tag indices `ts`, the 9 opened scalars `sVals`, and the 4 revealed 256-bit `SHA256` tags. -/
structure TagsH256Payload where
  es : Fin 9 → Fin 91
  ts : Fin 4 → Fin 91
  sVals : Fin 9 → ZMod PQSB.secpQ
  tVals : Fin 4 → BitVec 256
deriving DecidableEq

/-- Honest payload assembled from `(H, k, es, ts)`. -/
def mkTagsH256Payload (H : TagsH256In → BitVec 256) (k : TagsH256Key)
    (es : Fin 9 → Fin 91) (ts : Fin 4 → Fin 91) : TagsH256Payload where
  es := es
  ts := ts
  sVals := fun i => k.1 (es i)
  tVals := fun j => HashChain.chainOut H k.1 (ts j) 0

/-- Extract the 13-component 256-bit `HashChain` base signature from a `TagsH256Payload`. -/
def tagsH256BaseOf (g : TagsH256Payload) : (Fin 13 → TagsH256Sel) × (Fin 13 → TagsH256Val) :=
  (tagsH256SelOf g.es g.ts, fun i =>
    if hi : i.val < 9 then .inl (g.sVals ⟨i.val, hi⟩)
    else .inr (g.tVals ⟨i.val - 9, by omega⟩))

theorem tagsH256BaseOf_mkPayload (tsched : PQSB.TagH256Schedule)
    (H : TagsH256In → BitVec 256) (k : TagsH256Key)
    (es : Fin 9 → Fin 91) (ts : Fin 4 → Fin 91) :
    ∀ i : Fin 13, (tagsH256BaseOf (mkTagsH256Payload H k es ts)).2 i =
      (tagsH256Base tsched).sign H k i ((tagsH256BaseOf (mkTagsH256Payload H k es ts)).1 i) := by
  intro i
  simp only [tagsH256BaseOf, mkTagsH256Payload, tagsH256SelOf, tagsH256Base, HashChain.sign_eq]
  split_ifs with hi <;> rfl

/-- Extract scalar from a depth-0 `TagsH256Val`. -/
def valToScalar256 (v : TagsH256Val) : ZMod PQSB.secpQ :=
  match v with
  | .inl s => s
  | .inr _ => 0

/-- Extract 256-bit tag from a depth-1 `TagsH256Val`. -/
def valToTag256 (v : TagsH256Val) : BitVec 256 :=
  match v with
  | .inl _ => 0
  | .inr t => t

/-- Default dummy payload used only when concrete witness extraction returns `none`. -/
def tagsH256DefaultPayload : TagsH256Payload where
  es := fun _ => 0
  ts := fun _ => 0
  sVals := fun _ => 0
  tVals := fun _ => 0

/-- Deterministic, zero-oracle-query witness-to-payload extractor for `tagH256Script`.
    Decodes the 9 witness pool numbers `tagH256WitIdx w i`, replays `PQSB.tagH256PoolRunDepth` on
    `List.finRange 91`, parses each gate opening's DER scalar from `tagH256WitSigma w i`, and
    decodes each 32-byte `OP_SHA256` tag `tagH256WitTag w k`. -/
def tagsH256ExtractPayload (tsched : PQSB.TagH256Schedule) (w : List ByteArray) :
    Option TagsH256Payload :=
  let numOpt : Fin 9 → Option Nat := fun i =>
    match PQSB.Script.decodeNum (PQSB.Script.tagH256WitIdx w i) with
    | some z => if 0 ≤ z then some z.toNat else none
    | none => none
  if hnum : ∀ i : Fin 9, (numOpt i).isSome then
    let nums : Fin 9 → Nat := fun i => (numOpt i).get (hnum i)
    match PQSB.tagH256PoolRunDepth tsched (List.finRange 91) nums with
    | none => none
    | some (es, ts, _) =>
      let sOpt : Fin 9 → Option (ZMod PQSB.secpQ) := fun i =>
        match PQSB.Script.parseStrictDER (PQSB.Script.tagH256WitSigma w i) with
        | some (_, sS, _) => some (sS : ZMod PQSB.secpQ)
        | none => none
      if hs : ∀ i : Fin 9, (sOpt i).isSome then
        some
          { es := es
            ts := ts
            sVals := fun i => (sOpt i).get (hs i)
            tVals := fun k => byteArrayToBitVec256 (PQSB.Script.tagH256WitTag w k) }
      else none
  else none

/-- Witness-level `OP_HASH256` / `OP_SHA256` consistency predicate linking Bitcoin Script hash
    ops on the concrete witness openings to the two-link 256-bit `HashChain` oracle `H`. -/
def TagsH256WitnessHashChainOK [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E]
    [Module (ZMod PQSB.secpQ) E]
    (C : PQSB.CurveData PQSB.secpQ E) (ops : PQSB.Script.CryptoOps)
    (H : TagsH256In → BitVec 256) (_pk : TagsH256Pk) (w : List ByteArray) : Prop :=
  (∀ i : Fin 9, ∃ rS sS,
    PQSB.Script.parseStrictDER (PQSB.Script.tagH256WitSigma w i) = some (rS, sS, 1) ∧
    (rS : ZMod PQSB.secpQ) = C.r ∧
    ops.hash256 (PQSB.Script.tagH256WitSigma w i) =
      bitVec256ToByteArray (H (.inr (0, H (.inl (sS : ZMod PQSB.secpQ)))))) ∧
  (∀ k : Fin 4,
    ops.sha256 (PQSB.Script.tagH256WitTag w k) =
      bitVec256ToByteArray (H (.inr (0, byteArrayToBitVec256 (PQSB.Script.tagH256WitTag w k)))))

/-- Concrete P2WSH witness script for `tagH256Script` generated from `tsched`, `limits`, `pk`,
    `pubOfPk pk`, and `padOfPk pk`. -/
def tagH256LockScript (tsched : PQSB.TagH256Schedule) (limits : Fin 9 → ℕ)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray) (pk : TagsH256Pk) : ByteArray :=
  PQSB.Script.tagH256Script tsched (fun e => bitVec256ToByteArray (pk e))
    (pubOfPk pk) (padOfPk pk) limits

/-- Concrete `OP_CODESEPARATOR` suffixes of `tagH256LockScript` (`d = 10`). -/
def tagH256CodeAfterSep (tsched : PQSB.TagH256Schedule) (limits : Fin 9 → ℕ)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray) (pk : TagsH256Pk) (k : Fin 10) : ByteArray :=
  PQSB.Script.tagH256CodeAfterSep tsched (fun e => bitVec256ToByteArray (pk e))
    (pubOfPk pk) (padOfPk pk) limits k

section GenericH256

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (tsched : PQSB.TagH256Schedule) (muCap : ℕ) (limits : Fin 9 → ℕ)
variable (C : PQSB.CurveData PQSB.secpQ E)
variable (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)

/-- Per-try signer search predicate for `tagH256` at window profile `limits`. -/
noncomputable def tagH256Search (H : TagsH256In → BitVec 256) (k : TagsH256Key)
    (z : TagsH256Chal) : Option TagsH256Payload := by
  classical
  exact if h : Function.Injective k.2 ∧
      ∃ es ∈ (tagsH256Rel tsched muCap),
        (∀ i : Fin 9,
          PQSB.DistPredExact (PQSB.Lmax (limits i - 29))
            (PQSB.Lmax (limits i - 28)) (starDAt9 z i) (k.1 (es i))) ∧
        starKeysNonDegen9 z k.1 es then
    let es := h.2.choose
    some (mkTagsH256Payload H k es ((tagsH256TagsOf tsched muCap) es))
  else none

/-- Verifier's all-18-key star-topology ECDSA gate predicate at window profile `limits`. -/
noncomputable def tagH256Check (_ : TagsH256Pk) (z : TagsH256Chal) (g : TagsH256Payload) : Bool :=
  @decide (PQSB.Script.StarH256AllKeysForF C limits g.sVals yHub yGate id z)
    (Classical.propDecidable _)

/-- Concrete `TwoLevel.Construction` for `tagH256` at window profile `limits`. -/
noncomputable def tagH256Construction :
    Construction TagsH256In (BitVec 256) TagsH256Key TagsH256Pk TagsH256Sel TagsH256Val 13
      TagsH256Chal TagsH256Payload where
  base := (tagsH256Base tsched)
  search := tagH256Search tsched muCap limits
  baseOf := tagsH256BaseOf
  check := tagH256Check limits C yHub yGate
  search_sign := by
    classical
    intro H k z g hg
    unfold tagH256Search at hg
    split_ifs at hg with hok
    cases Option.some.inj hg
    funext i
    exact tagsH256BaseOf_mkPayload tsched H k _ _ i

/-- Unconditional upper bound `successProb ≤ multiPins91RawThetaNum limits / secpQ^9`. -/
theorem tagH256_successProb_le_raw
    (hD59 : ∀ i, limits i ≤ 59) (hD29 : ∀ i, 29 ≤ limits i)
    (H : TagsH256In → BitVec 256) (k : TagsH256Key) :
    successProb (tagH256Construction tsched muCap limits C yHub yGate) H k ≤
      ENNReal.ofReal (((PQSB.multiPins91RawThetaNum limits : ℚ) / (PQSB.secpQ : ℚ) ^ 9 : ℚ) : ℝ) := by
  have hsub : ∀ z : TagsH256Chal,
      ((tagH256Construction tsched muCap limits C yHub yGate).search H k z).isSome = true →
      ∃ es ∈ tagsH256CandSet, ∀ i : Fin 9,
        PQSB.DistPredExact (PQSB.Lmax (limits i - 29))
          (PQSB.Lmax (limits i - 28)) (starDAt9 z i) (k.1 (es i)) := by
    intro z hz
    simp only [tagH256Construction, tagH256Search] at hz
    split_ifs at hz with hok
    · obtain ⟨es, hes, hdist, -⟩ := hok.2
      obtain ⟨ts, hacc, -⟩ := mem_tagsH256Rel.mp hes
      exact ⟨es, mem_tagsH256CandSet.mpr (PQSB.injective_of_tagH256Accepts hacc), hdist⟩
    · simp at hz
  have hpr := prEvent_star9_success_le_of_candSet limits hD59 hD29 tagsH256CandSet k.1
    (fun z => ((tagH256Construction tsched muCap limits C yHub yGate).search H k z).isSome = true) hsub
  refine hpr.trans (le_of_eq ?_)
  rw [card_tagsH256CandSet]
  have htheta : PQSB.multiPins91Tuples * ∏ i : Fin 9, exactPosCount limits i =
      PQSB.multiPins91RawThetaNum limits := rfl
  rw [htheta, ← Nat.cast_pow, ofReal_rat_div _ _ (pow_pos PQSB.secpQ_pos 9)]

/-- Exact combinatorial valid-tuple upper bound `successProb ≤ multiPins91ValidThetaNum tsched limits / secpQ^9`. -/
theorem tagH256_successProb_le_valid
    (hD59 : ∀ i, limits i ≤ 59) (hD29 : ∀ i, 29 ≤ limits i)
    (H : TagsH256In → BitVec 256) (k : TagsH256Key) :
    successProb (tagH256Construction tsched muCap limits C yHub yGate) H k ≤
      ENNReal.ofReal (((PQSB.multiPins91ValidThetaNum tsched limits : ℚ) / (PQSB.secpQ : ℚ) ^ 9 : ℚ) : ℝ) := by
  have hsub : ∀ z : TagsH256Chal,
      ((tagH256Construction tsched muCap limits C yHub yGate).search H k z).isSome = true →
      ∃ es ∈ (PQSB.tagH256ValidSet tsched), ∀ i : Fin 9,
        PQSB.DistPredExact (PQSB.Lmax (limits i - 29))
          (PQSB.Lmax (limits i - 28)) (starDAt9 z i) (k.1 (es i)) := by
    intro z hz
    simp only [tagH256Construction, tagH256Search] at hz
    split_ifs at hz with hok
    · obtain ⟨es, hes, hdist, -⟩ := hok.2
      obtain ⟨ts, hacc, -⟩ := mem_tagsH256Rel.mp hes
      exact ⟨es, PQSB.mem_tagH256ValidSet.mpr ⟨ts, hacc⟩, hdist⟩
    · simp at hz
  have hpr := prEvent_star9_success_le_of_candSet limits hD59 hD29 (PQSB.tagH256ValidSet tsched) k.1
    (fun z => ((tagH256Construction tsched muCap limits C yHub yGate).search H k z).isSome = true) hsub
  have hcard : (PQSB.tagH256ValidSet tsched).card * ∏ i : Fin 9, exactPosCount limits i ≤
      PQSB.multiPins91ValidThetaNum tsched limits := by
    unfold PQSB.multiPins91ValidThetaNum exactPosCount
    exact Nat.mul_le_mul_right _ (PQSB.card_tagH256ValidSet_le tsched)
  have hdiv :
      (((PQSB.tagH256ValidSet tsched).card * ∏ i : Fin 9, exactPosCount limits i : ℕ) : ℝ≥0∞) /
        ((PQSB.secpQ ^ 9 : ℕ) : ℝ≥0∞) ≤
      ((PQSB.multiPins91ValidThetaNum tsched limits : ℕ) : ℝ≥0∞) / ((PQSB.secpQ ^ 9 : ℕ) : ℝ≥0∞) :=
    ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _
  have heq :
      ((PQSB.multiPins91ValidThetaNum tsched limits : ℕ) : ℝ≥0∞) / ((PQSB.secpQ ^ 9 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (((PQSB.multiPins91ValidThetaNum tsched limits : ℚ) / (PQSB.secpQ : ℚ) ^ 9 : ℚ) : ℝ) := by
    rw [← Nat.cast_pow, ofReal_rat_div _ _ (pow_pos PQSB.secpQ_pos 9)]
  exact hpr.trans (hdiv.trans (le_of_eq heq))

private theorem starH256AllKeysForF_comp_h256 {N : ℕ}
    (sPool : Fin N → ZMod PQSB.secpQ) (f : Fin 9 → Fin N)
    (sVals : Fin 9 → ZMod PQSB.secpQ) (hs : ∀ i, sVals i = sPool (f i))
    (z : TagsH256Chal) :
    PQSB.Script.StarH256AllKeysForF C limits sVals yHub yGate id z ↔
    PQSB.Script.StarH256AllKeysForF C limits sPool yHub yGate f z := by
  have hsEq : sVals = fun i => sPool (f i) := funext hs
  subst hsEq
  unfold PQSB.Script.StarH256AllKeysForF PQSB.Script.StarH256GateAllKeysAccepts
  rfl

open scoped Classical in
/-- Generic `ForgerBoundOnKeygen` for `tagH256` from any secp256k1 all-18-key count bound `N_all`. -/
theorem tagH256_forgerBound_of_count (N_all : ℕ)
    (hcntAll : ∀ (s : Fin 91 → ZMod PQSB.secpQ),
      (∀ a b : Fin 91, a ≠ b → s a ≠ s b ∧ s a ≠ -s b) →
      ∀ (G Tg : Finset (Fin 91)), PQSB.tagH256ArrangementCount tsched 91 G Tg ≤ muCap →
      (univ.filter (PQSB.Script.StarH256AllKeysEvent tsched C limits s yHub yGate G Tg)).card ≤ N_all) :
    ForgerBoundOnKeygen (tagH256Construction tsched muCap limits C yHub yGate)
      ((N_all : ℝ≥0∞) / ((PQSB.secpQ ^ 10 : ℕ) : ℝ≥0∞)) := by
  classical
  intro H k hk g₀ ⟨w₀, hw₀⟩
  simp only [tagH256Construction, tagH256Search] at hw₀
  split_ifs at hw₀ with hok
  cases Option.some.inj hw₀
  obtain ⟨hinjPk, hExists⟩ := hok
  set es₀ : Fin 9 → Fin 91 := hExists.choose
  have hes₀ : es₀ ∈ (tagsH256Rel tsched muCap) := hExists.choose_spec.1
  obtain ⟨hacc₀, hA₀⟩ := tagsH256TagsOf_spec (mem_tagsH256Rel.mp hes₀)
  set ts₀ : Fin 4 → Fin 91 := (tagsH256TagsOf tsched muCap) es₀
  set G₀ : Finset (Fin 91) := univ.image es₀
  set Tg₀ : Finset (Fin 91) := univ.image ts₀
  have hG₀_card : G₀.card = 9 := PQSB.card_gates_of_tagH256Accepts hacc₀
  have hk_parts : k.1 ∈ support (bucketedSecrets 91) ∧ k.2 = HashChain.commit H k.1 := by
    simp only [GeneratedKey, tagH256Construction, tagsH256Base, HashChain.keygen_eq,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    exact ⟨hx, rfl⟩
  have hinjCom : Function.Injective (HashChain.commit H k.1) := hk_parts.2 ▸ hinjPk
  have hsSep : IsSeparated 91 k.1 :=
    mem_support_bucketedSecrets_isSeparated tagsH256_bucketSpan_pos hk_parts.1
  have hsDist := isSeparated_distinct hsSep
  set τ₀ := (tagH256Construction tsched muCap limits C yHub yGate).full (mkTagsH256Payload H k es₀ ts₀)
  have hτ0 : ∀ j e v, τ₀ j = some ((e, 0), v) →
      e ∈ G₀ ∧ v = HashChain.honestVal H k.1 e 0 := by
    intro j e v hj
    simp only [τ₀, Construction.full, tagH256Construction, tagsH256BaseOf, tagsH256SelOf,
      mkTagsH256Payload, Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨⟨rfl, -⟩, rfl⟩ := hj
      exact ⟨mem_image_of_mem es₀ (mem_univ _), rfl⟩
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      exact absurd (congrArg Prod.snd hj.1) hne
  have hτAll : ∀ j m v, τ₀ j = some (m, v) →
      m.1 ∈ G₀ ∪ Tg₀ ∧ v = HashChain.honestVal H k.1 m.1 m.2 := by
    intro j m v hj
    simp only [τ₀, Construction.full, tagH256Construction, tagsH256BaseOf, tagsH256SelOf,
      mkTagsH256Payload, Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_left _ (mem_image_of_mem es₀ (mem_univ _)), rfl⟩
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_right _ (mem_image_of_mem ts₀ (mem_univ _)), rfl⟩
  have hsub : ∀ z : TagsH256Chal,
      (∃ g : TagsH256Payload,
        (tagH256Construction tsched muCap limits C yHub yGate).check
            ((tagH256Construction tsched muCap limits C yHub yGate).base.pk k) z g = true ∧
        (tagH256Construction tsched muCap limits C yHub yGate).base.verify H
            ((tagH256Construction tsched muCap limits C yHub yGate).base.pk k)
            ((tagH256Construction tsched muCap limits C yHub yGate).baseOf g).1
            ((tagH256Construction tsched muCap limits C yHub yGate).baseOf g).2 = true ∧
        (tagH256Construction tsched muCap limits C yHub yGate).baseOf g ∈
          (tagH256Construction tsched muCap limits C yHub yGate).base.mall H
            ((tagH256Construction tsched muCap limits C yHub yGate).base.pk k) τ₀) →
      PQSB.Script.StarH256AllKeysEvent tsched C limits k.1 yHub yGate G₀ Tg₀ z := by
    rintro z ⟨g, hchk, hver, hmall⟩
    have hchkP : PQSB.Script.StarH256AllKeysForF C limits g.sVals yHub yGate id z :=
      (Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))).mp hchk
    have hder : ∀ i : Fin 13,
        HashChain.Derivable' H τ₀ ((tagsH256BaseOf g).1 i).2 ((tagsH256BaseOf g).2 i) := hmall.2
    have hvf : (tagsH256Base tsched).verify H (HashChain.commit H k.1)
        (tagsH256BaseOf g).1 (tagsH256BaseOf g).2 = true := by
      have hpk_eq : (tagH256Construction tsched muCap limits C yHub yGate).base.pk k =
          HashChain.commit H k.1 := hk_parts.2
      rw [← hpk_eq]; exact hver
    obtain ⟨hadm, hopen⟩ := (HashChain.verify_iff (V := BitVec 256) (secrets := bucketedSecrets 91)
      (allowed := fun _ _ _ => true) (adm := (tagsH256Adm tsched)) (ht := by decide)
      H (HashChain.commit H k.1) (tagsH256BaseOf g).1 (tagsH256BaseOf g).2).mp hvf
    simp only [tagsH256Adm, decide_eq_true_eq] at hadm
    have hacc : PQSB.TagH256Accepts tsched 91 g.es g.ts := by
      have h1 : (fun i : Fin 9 => ((tagsH256BaseOf g).1 ⟨i.val, by omega⟩).1) = g.es := by
        funext i; simp [tagsH256BaseOf, tagsH256SelOf, i.isLt]
      have h2 : (fun k : Fin 4 => ((tagsH256BaseOf g).1 ⟨9 + k.val, by omega⟩).1) = g.ts := by
        funext k
        have hnk : ¬ 9 + k.val < 9 := by omega
        simp [tagsH256BaseOf, tagsH256SelOf, hnk]
      rw [h1, h2] at hadm
      exact hadm.2.2
    have hgate : ∀ i : Fin 9, g.es i ∈ G₀ ∧ g.sVals i = k.1 (g.es i) := by
      intro i
      let idx : Fin 13 := ⟨i.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hsel : (tagsH256BaseOf g).1 idx = (g.es i, 0) := by
        simp [tagsH256BaseOf, tagsH256SelOf, idx, i.isLt]
      have hval : (tagsH256BaseOf g).2 idx = .inl (g.sVals i) := by
        simp [tagsH256BaseOf, idx, i.isLt]
      rw [hsel, hval] at ho hd
      obtain ⟨heG, hsEq⟩ := mall_extract_depth0_256 H k.1 hinjCom τ₀ G₀ hτ0 ho hd
      exact ⟨heG, Sum.inl.inj hsEq⟩
    have htags : ∀ j : Fin 4, g.ts j ∈ G₀ ∪ Tg₀ := by
      intro j
      let idx : Fin 13 := ⟨9 + j.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hnlt : ¬ 9 + j.val < 9 := by omega
      have hsel : (tagsH256BaseOf g).1 idx = (g.ts j, 1) := by
        simp [tagsH256BaseOf, tagsH256SelOf, idx, hnlt]
      have hval : (tagsH256BaseOf g).2 idx = .inr (g.tVals j) := by
        simp [tagsH256BaseOf, idx, hnlt]
      rw [hsel, hval] at ho hd
      exact mall_extract_depth1_256 H k.1 hinjCom τ₀ G₀ Tg₀ hτAll ho hd
    have hinj_es : Function.Injective g.es := PQSB.injective_of_tagH256Accepts hacc
    have hinj_ts : Function.Injective g.ts := PQSB.injective_tags_of_tagH256Accepts hacc
    have himg_es : univ.image g.es = G₀ := by
      apply eq_of_subset_of_card_le
      · intro a ha; obtain ⟨i, -, rfl⟩ := mem_image.mp ha; exact (hgate i).1
      · rw [card_image_of_injective _ hinj_es, card_univ, Fintype.card_fin, hG₀_card]
    have harr : PQSB.IsTagH256Arrangement tsched 91 G₀ Tg₀ g.es g.ts :=
      (PQSB.isTagH256Arrangement_iff_union g.es g.ts).mpr
        ⟨hinj_es, himg_es, hinj_ts, htags, hacc⟩
    exact ⟨g.es, g.ts, harr,
      (starH256AllKeysForF_comp_h256 limits C yHub yGate _ g.es g.sVals (fun i => (hgate i).2) z).mp hchkP⟩
  refine (prEvent_mono _ _ _ hsub).trans ?_
  rw [SampleableType.prEvent_uniformSample]
  have hden : Fintype.card TagsH256Chal = PQSB.secpQ ^ 10 := by simp [TagsH256Chal]
  rw [hden]
  have hcnt := hcntAll k.1 hsDist G₀ Tg₀ hA₀
  have hcnt' : (univ.filter (PQSB.Script.StarH256AllKeysEvent tsched C limits
      k.1 yHub yGate G₀ Tg₀)).card ≤ N_all := by
    convert hcnt using 2
  have hle : ((univ.filter (PQSB.Script.StarH256AllKeysEvent tsched C limits
      k.1 yHub yGate G₀ Tg₀)).card : ℝ≥0∞) ≤ (N_all : ℝ≥0∞) := by
    exact_mod_cast hcnt'
  exact ENNReal.div_le_div_right hle _

/-- Exact single-bank search simulator for `tagH256` at window profile `limits` (`Qs = 0`). -/
noncomputable def tagH256Sim [NeZero muCap]
    [∀ i : Fin 9, SampleableType (TagH256Ann limits i)] :
    Simulator TagsH256In (BitVec 256) TagsH256Pk TagsH256Sel TagsH256Val 13
      TagsH256Payload TagsH256Chal :=
  fun _pk => do
    let es ← $ᵗ {es // es ∈ (tagsH256Rel tsched muCap)}
    let zHub ← $ᵗ (ZMod PQSB.secpQ)
    let ps ← $ᵗ (∀ i : Fin 9, Bool × TagH256Ann limits i)
    let ts := (tagsH256TagsOf tsched muCap) es.1
    pure <| requestAll (tagsH256SelOf es.1 ts) fun resp =>
      let sVals : Fin 9 → ZMod PQSB.secpQ := fun i => valToScalar256 (resp ⟨i.val, by omega⟩)
      let tVals : Fin 4 → BitVec 256 := fun j => valToTag256 (resp ⟨9 + j.val, by omega⟩)
      let g : TagsH256Payload :=
        { es := es.1, ts := ts, sVals := sVals, tVals := tVals }
      let z : TagsH256Chal := starDiffsInv9 (zHub, fun i => exactAccParam (sVals i) (ps i))
      (g, z)

theorem tagH256_simBudget [NeZero muCap]
    [∀ i : Fin 9, SampleableType (TagH256Ann limits i)] :
    SimBudget (tagH256Sim tsched muCap limits) 0 := by
  intro pk s hs
  simp only [tagH256Sim, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hs
  exact requestAll_within _ _

open scoped Classical in
omit [Fact PQSB.secpQ.Prime] in
private theorem card_le_of_surj_map_h256 {α β : Type*}
    (sA : Finset α) (sB : Finset β) (Φ : β → α)
    (h : ∀ z ∈ sA, ∃ ω ∈ sB, Φ ω = z) :
    sA.card ≤ sB.card := by
  have hsub : sA ⊆ sB.image Φ := by
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := h z hz
    exact mem_image_of_mem Φ hω
  exact (card_le_card hsub).trans card_image_le

open scoped Classical in
/-- **`SimulatableOnKeygen` for `tagH256`** at any valid window profile `limits`, with exact
    single-bank key-retry factor `tagsH256Gamma = secpQ / (secpQ - 18)`. -/
theorem tagH256_simulatable [NeZero muCap]
    [∀ i : Fin 9, SampleableType (TagH256Ann limits i)]
    [∀ i : Fin 9, Nonempty (TagH256Ann limits i)]
    (hD59 : ∀ i, limits i ≤ 59) (hD29 : ∀ i, 29 ≤ limits i) :
    SimulatableOnKeygen (tagH256Construction tsched muCap limits C yHub yGate)
      (tagH256Sim tsched muCap limits) tagsH256Gamma := by
  have hrun_req : ∀ (H : TagsH256In → BitVec 256) (k : TagsH256Key)
      (es : Fin 9 → Fin 91) (zHub : ZMod PQSB.secpQ)
      (ps : ∀ i : Fin 9, Bool × TagH256Ann limits i),
      let ts := (tagsH256TagsOf tsched muCap) es
      let tree : SimTree TagsH256In (BitVec 256) TagsH256Sel TagsH256Val 13
          (TagsH256Payload × TagsH256Chal) :=
        requestAll (tagsH256SelOf es ts) fun resp =>
          let sVals : Fin 9 → ZMod PQSB.secpQ := fun i => valToScalar256 (resp ⟨i.val, by omega⟩)
          let tVals : Fin 4 → BitVec 256 := fun j => valToTag256 (resp ⟨9 + j.val, by omega⟩)
          ({ es := es, ts := ts, sVals := sVals, tVals := tVals },
           starDiffsInv9 (zHub, fun i => exactAccParam (sVals i) (ps i)))
      tree.run (tagsH256Base tsched) H k Requests.empty =
        some ((mkTagsH256Payload H k es ts,
               starDiffsInv9 (zHub, fun i => exactAccParam (k.1 (es i)) (ps i))),
              (tagH256Construction tsched muCap limits C yHub yGate).full (mkTagsH256Payload H k es ts)) := by
    intro H k es zHub ps
    dsimp only
    rw [requestAll_run (tagsH256Base tsched) (fun _ _ _ => rfl) H k]
    have hrespS : (fun i : Fin 9 =>
        valToScalar256 ((tagsH256Base tsched).sign H k ⟨i.val, by omega⟩
          (tagsH256SelOf es ((tagsH256TagsOf tsched muCap) es) ⟨i.val, by omega⟩))) =
        fun i => k.1 (es i) := by
      funext i
      simp [tagsH256Base, tagsH256SelOf, i.isLt, HashChain.sign_eq, HashChain.honestVal,
        HashChain.honestIn, HashChain.In.toVal, valToScalar256]
    have hrespT : (fun j : Fin 4 =>
        valToTag256 ((tagsH256Base tsched).sign H k ⟨9 + j.val, by omega⟩
          (tagsH256SelOf es ((tagsH256TagsOf tsched muCap) es) ⟨9 + j.val, by omega⟩))) =
        fun j => HashChain.chainOut H k.1 ((tagsH256TagsOf tsched muCap) es j) 0 := by
      funext j
      have hnlt : ¬ 9 + j.val < 9 := by omega
      simp [tagsH256Base, tagsH256SelOf, hnlt, HashChain.sign_eq, HashChain.honestVal,
        HashChain.honestIn, HashChain.In.toVal, valToTag256]
    refine congrArg some (Prod.ext (Prod.ext ?_ ?_) ?_)
    · simp only [mkTagsH256Payload, hrespS, hrespT]
    · exact congrArg starDiffsInv9
        (Prod.ext rfl (funext fun i => by dsimp only; rw [congrFun hrespS i]))
    · funext i
      simp only [Construction.full, tagH256Construction, tagsH256BaseOf, tagsH256SelOf,
        mkTagsH256Payload, tagsH256Base, HashChain.sign_eq]
      split_ifs with hi <;> rfl
  refine ⟨?_, ?_⟩
  · intro H k _ s hs
    simp only [tagH256Sim, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨es, -, zHub, -, ps, -, rfl⟩ := hs
    exact ⟨mkTagsH256Payload H k es.1 ((tagsH256TagsOf tsched muCap) es.1),
      starDiffsInv9 (zHub, fun i => exactAccParam (k.1 (es.1 i)) (ps i)),
      hrun_req H k es.1 zHub ps⟩
  · intro H k hk E
    by_cases hinjPk : Function.Injective k.2
    · have hk1 : k.1 ∈ support (bucketedSecrets 91) := by
        simp only [GeneratedKey, tagH256Construction, tagsH256Base, HashChain.keygen_eq,
          support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hk
        obtain ⟨x, hx, rfl⟩ := hk
        exact hx
      have hsep : IsSeparated 91 k.1 :=
        mem_support_bucketedSecrets_isSeparated tagsH256_bucketSpan_pos hk1
      have hL : ∀ i : Fin 9, 2 * PQSB.Lmax (limits i - 28) < PQSB.secpQ :=
        fun i => PQSB.two_Lmax_lt_secpQ (hD59 i)
      have hle : ∀ i : Fin 9, PQSB.Lmax (limits i - 29) ≤ PQSB.Lmax (limits i - 28) :=
        fun i => PQSB.Lmax_mono (by have := hD29 i; omega)
      have hLleMax : ∀ i : Fin 9, PQSB.Lmax (limits i - 28) ≤ segwitLMax :=
        fun i => PQSB.Lmax_mono (by have := hD59 i; omega)
      let A (i : Fin 9) (j : Fin 91) : Finset (ZMod PQSB.secpQ) :=
        exactAccSet PQSB.secpQ (PQSB.Lmax (limits i - 29))
          (PQSB.Lmax (limits i - 28)) (k.1 j)
      let gOf (es : Fin 9 → Fin 91) : TagsH256Payload :=
        mkTagsH256Payload H k es ((tagsH256TagsOf tsched muCap) es)
      let Ω_sim := {es // es ∈ (tagsH256Rel tsched muCap)} × ZMod PQSB.secpQ × (∀ i : Fin 9, Bool × TagH256Ann limits i)
      let Φ (ω : Ω_sim) : TagsH256Chal :=
        starDiffsInv9 (ω.2.1, fun i => exactAccParam (k.1 (ω.1.1 i)) (ω.2.2 i))
      let S_raw : Finset TagsH256Chal :=
        univ.filter fun z => ∃ es ∈ (tagsH256Rel tsched muCap), ∀ i, starDAt9 z i ∈ A i (es i)
      let S_good : Finset TagsH256Chal :=
        univ.filter fun z => ((tagH256Construction tsched muCap limits C yHub yGate).search H k z).isSome = true
      let S_E : Finset TagsH256Chal :=
        univ.filter fun z => ∃ g, (tagH256Construction tsched muCap limits C yHub yGate).search H k z = some g ∧
          (g, z) ∈ E
      let S_simE : Finset Ω_sim := univ.filter fun ω => (gOf ω.1.1, Φ ω) ∈ E
      have hSE_le : S_E.card ≤ S_simE.card := by
        refine card_le_of_surj_map_h256 S_E S_simE Φ fun z hz => ?_
        simp only [S_E, mem_filter, mem_univ, true_and] at hz
        obtain ⟨g, hg, hE⟩ := hz
        simp only [tagH256Construction, tagH256Search, hinjPk, true_and] at hg
        split_ifs at hg with hex
        cases Option.some.inj hg
        set es := hex.choose
        have hes : es ∈ (tagsH256Rel tsched muCap) := hex.choose_spec.1
        have hdist := hex.choose_spec.2.1
        have hps : ∀ i : Fin 9, ∃ x : Bool × TagH256Ann limits i,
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
          have hps : ∀ i : Fin 9, ∃ x : Bool × TagH256Ann limits i,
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
      have hΩ_lb : (PQSB.secpQ - 2 * 9) * Fintype.card Ω_sim ≤ PQSB.secpQ * S_good.card := by
        rw [hΩ_card]
        let D_raw : Finset (Fin 9 → ZMod PQSB.secpQ) :=
          univ.filter fun d => ∃ es ∈ (tagsH256Rel tsched muCap), ∀ i, d i ∈ A i (es i)
        have hSraw_eq : S_raw.card = PQSB.secpQ * D_raw.card := by
          have : S_raw = univ.filter fun z => starDAt9 z ∈ D_raw := by
            ext z; simp [S_raw, D_raw]
          rw [this, card_starDAt9_mem]
        let S_good_inner : Finset TagsH256Chal :=
          univ.filter fun z => ∃ es ∈ (tagsH256Rel tsched muCap), (∀ i, starDAt9 z i ∈ A i (es i)) ∧
            starKeysNonDegen9 z k.1 es
        have hSgood_eq : S_good_inner.card =
            ∑ d ∈ D_raw, (univ.filter fun zHub : ZMod PQSB.secpQ =>
              ∃ es ∈ (tagsH256Rel tsched muCap), (∀ i, d i ∈ A i (es i)) ∧
                starKeysNonDegen9 (starDiffsInv9 (zHub, d)) k.1 es).card := by
          have hbij : S_good_inner.card =
              (univ.filter fun p : ZMod PQSB.secpQ × (Fin 9 → ZMod PQSB.secpQ) =>
                p.2 ∈ D_raw ∧ ∃ es ∈ (tagsH256Rel tsched muCap), (∀ i, p.2 i ∈ A i (es i)) ∧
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
                if d ∈ D_raw ∧ ∃ es ∈ (tagsH256Rel tsched muCap), (∀ i, d i ∈ A i (es i)) ∧
                    starKeysNonDegen9 (starDiffsInv9 (zHub, d)) k.1 es then 1 else 0) =
              if d ∈ D_raw then
                (univ.filter fun zHub : ZMod PQSB.secpQ =>
                  ∃ es ∈ (tagsH256Rel tsched muCap), (∀ i, d i ∈ A i (es i)) ∧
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
                  ∃ es ∈ (tagsH256Rel tsched muCap), (∀ i, d i ∈ A i (es i)) ∧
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
          simp only [tagH256Construction, tagH256Search, hinjPk, true_and]
          have hex : ∃ es' ∈ (tagsH256Rel tsched muCap),
              (∀ i, PQSB.DistPredExact (PQSB.Lmax (limits i - 29))
                (PQSB.Lmax (limits i - 28)) (starDAt9 z i) (k.1 (es' i))) ∧
              starKeysNonDegen9 z k.1 es' :=
            ⟨es, hes,
              fun i => (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mpr (hda i), hnd⟩
          simp [hex]
        rw [hSraw_eq]
        calc (PQSB.secpQ - 2 * 9) * (PQSB.secpQ * D_raw.card)
            = PQSB.secpQ * ((PQSB.secpQ - 2 * 9) * D_raw.card) := by ring
          _ ≤ PQSB.secpQ * S_good_inner.card := Nat.mul_le_mul_left _ hD_lb
          _ ≤ PQSB.secpQ * S_good.card := Nat.mul_le_mul_left _ (card_le_card hsub_good)
      have hsim :
          Pr{let s ← tagH256Sim tsched muCap limits ((tagH256Construction tsched muCap limits C yHub yGate).base.pk k)}[
              ∃ o ∈ (tagH256Construction tsched muCap limits C yHub yGate).simOut H k s, o ∈ E] =
          (S_simE.card : ℝ≥0∞) / (Fintype.card Ω_sim : ℝ≥0∞) := by
        have hsim1 :
            Pr{let s ← tagH256Sim tsched muCap limits ((tagH256Construction tsched muCap limits C yHub yGate).base.pk k)}[
                ∃ o ∈ (tagH256Construction tsched muCap limits C yHub yGate).simOut H k s, o ∈ E] =
            Pr{let es ← $ᵗ {es // es ∈ (tagsH256Rel tsched muCap)}
               let zHub ← $ᵗ (ZMod PQSB.secpQ)
               let ps ← $ᵗ (∀ i : Fin 9, Bool × TagH256Ann limits i)}[
                (gOf es.1, starDiffsInv9 (zHub, fun i => exactAccParam (k.1 (es.1 i)) (ps i))) ∈ E] := by
          simp only [tagH256Sim, Construction.simOut, prEvent_norm]
          refine prEvent_bind_congr' _ _ _ fun es =>
            prEvent_bind_congr' _ _ _ fun zHub => ?_
          have hps : ∀ ps : ∀ i : Fin 9, Bool × TagH256Ann limits i,
              (∃ o ∈ ((requestAll (tagsH256SelOf es.1 ((tagsH256TagsOf tsched muCap) es.1)) fun resp =>
                ({ es := es.1, ts := (tagsH256TagsOf tsched muCap) es.1,
                   sVals := fun i : Fin 9 => valToScalar256 (resp ⟨i.val, by omega⟩),
                   tVals := fun j : Fin 4 => valToTag256 (resp ⟨9 + j.val, by omega⟩) },
                 starDiffsInv9 (zHub, fun i => exactAccParam (valToScalar256 (resp ⟨i.val, by omega⟩)) (ps i)))).run
                (tagsH256Base tsched) H k Requests.empty).map Prod.fst, o ∈ E) ↔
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
            Pr{let es ← $ᵗ {es // es ∈ (tagsH256Rel tsched muCap)}
               let zHub ← $ᵗ (ZMod PQSB.secpQ)
               let ps ← $ᵗ (∀ i : Fin 9, Bool × TagH256Ann limits i)}[
              (gOf es.1, starDiffsInv9 (zHub, fun i => exactAccParam (k.1 (es.1 i)) (ps i))) ∈ E] := by
          simp only [Ω_sim, Φ, SampleableType.uniformSample_prod_eq_bind, bind_assoc, prEvent_norm]
        rw [hsim1, ← hprod, SampleableType.prEvent_uniformSample]
      unfold successProb
      rw [hsim, SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
      set Ndom : ℕ := Fintype.card TagsH256Chal
      have hΩ_pos : 0 < Fintype.card Ω_sim := Fintype.card_pos
      have hΩ_ne0 : (Fintype.card Ω_sim : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hΩ_pos.ne'
      have hΩ_top : (Fintype.card Ω_sim : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hsub_pos : 0 < PQSB.secpQ - 2 * 9 := by have := tagsH256_2h_lt_secpQ; omega
      have hsub_ne0 : ((PQSB.secpQ - 2 * 9 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hsub_pos.ne'
      have hsub_top : ((PQSB.secpQ - 2 * 9 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hratio : (Fintype.card Ω_sim : ℝ≥0∞) ≤ tagsH256Gamma * (S_good.card : ℝ≥0∞) := by
        unfold tagsH256Gamma keyRetryGamma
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
        _ ≤ (tagsH256Gamma * ((S_good.card : ℝ≥0∞) / (Ndom : ℝ≥0∞))) *
              ((S_simE.card : ℝ≥0∞) / (Fintype.card Ω_sim : ℝ≥0∞)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv (S_good.card : ℝ≥0∞), ← mul_assoc]
            gcongr
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun z hz => ?_) zero_le
      obtain ⟨g, hg, -⟩ := hz
      simp only [tagH256Construction, tagH256Search, hinjPk, false_and, ↓reduceDIte] at hg
      cases hg

/-- Core script extraction lemma for `tagH256Script`: any `evalSegwitV0`-accepted witness under
    `CryptoSpec` and `TagsH256WitnessHashChainOK` produces `cert`, matching `g` with
    `tagsH256ExtractPayload tsched w = some g`, `(tagsH256Base tsched).verify = true`, and `tagH256Check = true`. -/
private theorem tagH256_evalSegwit_extract_core
    (hlim : PQSB.Script.TagH256LimitsValid limits)
    (hdz : ∀ i : Fin 9, PQSB.Script.tagH256GateDeadZoneHits limits i = 0)
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : TagsH256In → BitVec 256) (pk : TagsH256Pk) (z : TagsH256Chal)
    (hz : ∀ k : Fin 10, dig .witnessV0 (tagH256CodeAfterSep tsched limits pubOfPk padOfPk pk k) 1 = z k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tagH256CodeAfterSep tsched limits pubOfPk padOfPk pk (Fin.last 9)) v = yHub v)
    (hyGate : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tagH256CodeAfterSep tsched limits pubOfPk padOfPk pk i.castSucc) v = yGate i v)
    (w : List ByteArray)
    (hacc : PQSB.Script.evalSegwitV0 ops (tagH256LockScript tsched limits pubOfPk padOfPk pk) w = true)
    (hhc : TagsH256WitnessHashChainOK C ops H pk w) :
    ∃ (cert : PQSB.Script.TagH256Cert) (g : TagsH256Payload),
      PQSB.Script.TagH256Extracted tsched ops C dig decodePt
        (fun e => bitVec256ToByteArray (pk e)) (pubOfPk pk) (padOfPk pk) limits w cert ∧
      g.es = cert.es ∧ g.ts = cert.tags ∧
      tagsH256ExtractPayload tsched w = some g ∧
      (tagsH256Base tsched).verify H pk (tagsH256BaseOf g).1 (tagsH256BaseOf g).2 = true ∧
      (tagH256Construction tsched muCap limits C yHub yGate).check pk z g = true := by
  have hcoms : ∀ j : Fin 91, (bitVec256ToByteArray (pk j)).size = 32 :=
    fun j => bitVec256ToByteArray_size (pk j)
  obtain ⟨cert, hext⟩ := PQSB.Script.tagH256_accept_extract tsched ops C dig decodePt hspec
    (fun e => bitVec256ToByteArray (pk e)) (pubOfPk pk) (padOfPk pk) limits
    hcoms (hpub pk) (hpad pk) hlim hdz w hacc
  obtain ⟨nums, rest, hpool, hnums⟩ := hext.picks_from_witness
  have hdepth := PQSB.tagH256PoolRunDepth_of_tagH256PoolRun hpool
  obtain ⟨hhcS, hhcT⟩ := hhc
  have hsVal : ∀ i : Fin 9, ∃ rS sS,
      PQSB.Script.parseStrictDER (PQSB.Script.tagH256WitSigma w i) = some (rS, sS, 1) ∧
      (rS : ZMod PQSB.secpQ) = C.r ∧
      H (.inr (0, H (.inl (sS : ZMod PQSB.secpQ)))) = pk (cert.es i) := by
    intro i
    obtain ⟨rS, sS, hder, hrS, hhash⟩ := hhcS i
    have hcom := hext.sigma_commit i
    rw [hhash] at hcom
    exact ⟨rS, sS, hder, hrS, bitVec256ToByteArray_injective hcom⟩
  have htVal : ∀ k : Fin 4,
      H (.inr (0, byteArrayToBitVec256 (PQSB.Script.tagH256WitTag w k))) = pk (cert.tags k) := by
    intro k
    have hcom := hext.tag_commit k
    rw [hhcT k] at hcom
    exact bitVec256ToByteArray_injective hcom
  let g : TagsH256Payload :=
    { es := cert.es
      ts := cert.tags
      sVals := fun i => ((hsVal i).choose_spec.choose : ZMod PQSB.secpQ)
      tVals := fun k => byteArrayToBitVec256 (PQSB.Script.tagH256WitTag w k) }
  have hextract : tagsH256ExtractPayload tsched w = some g := by
    unfold tagsH256ExtractPayload
    have hnumSome : ∀ i : Fin 9,
        (match PQSB.Script.decodeNum (PQSB.Script.tagH256WitIdx w i) with
          | some z => if 0 ≤ z then some z.toNat else none
          | none => none).isSome = true := by
      intro i; rw [hnums i]; simp
    rw [dite_eq_left hnumSome]
    dsimp only
    have hnumsEq : (fun i : Fin 9 =>
        (match PQSB.Script.decodeNum (PQSB.Script.tagH256WitIdx w i) with
          | some z => if 0 ≤ z then some z.toNat else none
          | none => none).get (hnumSome i)) = nums := by
      funext i
      have hni := hnums i
      simp only [hni, Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte, Option.get_some,
        Int.toNat_natCast]
    rw [hnumsEq, hdepth]
    dsimp only
    have hsSome : ∀ i : Fin 9,
        (match PQSB.Script.parseStrictDER (PQSB.Script.tagH256WitSigma w i) with
          | some (_, sS, _) => some (sS : ZMod PQSB.secpQ)
          | none => none).isSome = true := by
      intro i; rw [(hsVal i).choose_spec.choose_spec.1]; rfl
    rw [dite_eq_left hsSome]
    dsimp only [g]
    rw [Option.some.injEq, TagsH256Payload.mk.injEq]
    refine ⟨rfl, rfl, ?_, rfl⟩
    funext i
    have hspeci := (hsVal i).choose_spec.choose_spec.1
    apply Option.some.inj
    rw [Option.some_get]
    conv_lhs => rw [hspeci]
  have hbase : (tagsH256Base tsched).verify H pk (tagsH256BaseOf g).1 (tagsH256BaseOf g).2 = true := by
    unfold tagsH256Base HashChain.scheme
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · unfold tagsH256Adm tagsH256BaseOf tagsH256SelOf
      simp only [decide_eq_true_eq]
      refine ⟨fun i => by simp [i.isLt], fun k => by simp, ?_⟩
      have h1 : (fun i : Fin 9 =>
          (if hi : i.val < 9 then (g.es ⟨i.val, hi⟩, (0 : Fin 2))
           else (g.ts ⟨i.val - 9, by omega⟩, 1)).1) = cert.es := by
        funext i; simp [i.isLt, g]
      have h2 : (fun k : Fin 4 =>
          (if hi : 9 + k.val < 9 then (g.es ⟨9 + k.val, hi⟩, (0 : Fin 2))
           else (g.ts ⟨9 + k.val - 9, by omega⟩, 1)).1) = cert.tags := by
        funext k
        have hnk : ¬ 9 + k.val < 9 := by omega
        simp [hnk, g]
      rw [h1, h2]
      exact hext.accepts
    · intro idx
      unfold tagsH256BaseOf tagsH256SelOf HashChain.checkOpening
      by_cases hi : idx.val < 9
      · simp only [hi, ↓reduceDIte, HashChain.Val.toIn, HashChain.evalIn, HashChain.In.level,
          HashChain.hashTo, decide_eq_true_eq]
        exact (hsVal ⟨idx.val, hi⟩).choose_spec.choose_spec.2.2
      · simp only [hi, ↓reduceDIte, HashChain.Val.toIn, HashChain.evalIn, HashChain.In.level,
          HashChain.hashTo, decide_eq_true_eq]
        exact htVal ⟨idx.val - 9, by omega⟩
  have hchk : (tagH256Construction tsched muCap limits C yHub yGate).check pk z g = true := by
    dsimp only [tagH256Construction, tagH256Check]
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
          PQSB.Script.tagH256CodeAfterSep tsched (fun e => bitVec256ToByteArray (pk e))
            (pubOfPk pk) (padOfPk pk) limits k =
          tagH256CodeAfterSep tsched limits pubOfPk padOfPk pk k := fun _ => rfl
      rw [hcode_eq, hvEq, hz, hrEq, hr_j, hsEq] at eSA eSB
      exact ⟨eSA, eSB⟩
    have hdigHub : ∀ (v : Fin 256),
        dig .witnessV0 (PQSB.Script.tagH256CodeAfterSep tsched (fun e => bitVec256ToByteArray (pk e))
          (pubOfPk pk) (padOfPk pk) limits (Fin.last 9)) v =
        PQSB.dig yHub v (z (Fin.last 9)) := fun v => by
      by_cases hv : v = 1
      · subst hv; rw [PQSB.dig, ite_eq_left rfl]; exact hz (Fin.last 9)
      · rw [PQSB.dig, ite_eq_right hv]; exact hyHub v hv
    have hdigGate : ∀ (i : Fin 9) (v : Fin 256),
        dig .witnessV0 (PQSB.Script.tagH256CodeAfterSep tsched (fun e => bitVec256ToByteArray (pk e))
          (pubOfPk pk) (padOfPk pk) limits i.castSucc) v =
        PQSB.dig (yGate i) v (z i.castSucc) := fun i v => by
      by_cases hv : v = 1
      · subst hv; rw [PQSB.dig, ite_eq_left rfl]; exact hz i.castSucc
      · rw [PQSB.dig, ite_eq_right hv]; exact hyGate i v hv
    intro i
    obtain ⟨-, -, -, -, -, -, -, -, hx0, hxq, ht0, htq, hlen, -, -, eTA, eTPk⟩ := hAll i
    obtain ⟨_, _, _, -, -, -, -, -, -, h63, -, hdep, -⟩ := hext.T_sig i
    have hdep63 : PQSB.Script.tagH256SlotDepth limits i (cert.pkSlot i) ≤ 63 := by omega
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
        rw [PQSB.Script.tagH256SlotDepth_self] at hlen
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

/-- Generic script soundness bridge for `tagH256Script`. -/
theorem tagH256_script_soundness_bridge {M : Type}
    (hlim : PQSB.Script.TagH256LimitsValid limits)
    (hdz : ∀ i : Fin 9, PQSB.Script.tagH256GateDeadZoneHits limits i = 0)
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : TagsH256In → BitVec 256) (pk : TagsH256Pk)
    (chal : M × (BitVec 256 × BitVec 32) → TagsH256Chal) (m : M) (ρ : BitVec 256 × BitVec 32)
    (hz : ∀ k : Fin 10,
      dig .witnessV0 (tagH256CodeAfterSep tsched limits pubOfPk padOfPk pk k) 1 = chal (m, ρ) k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tagH256CodeAfterSep tsched limits pubOfPk padOfPk pk (Fin.last 9)) v = yHub v)
    (hyGate : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tagH256CodeAfterSep tsched limits pubOfPk padOfPk pk i.castSucc) v = yGate i v)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (w : List ByteArray)
    (hacc : PQSB.Script.evalSegwitV0 ops (tagH256LockScript tsched limits pubOfPk padOfPk pk) w = true)
    (hhc : TagsH256WitnessHashChainOK C ops H pk w)
    (hbind : ∀ cert, PQSB.Script.TagH256Extracted tsched ops C dig decodePt
        (fun e => bitVec256ToByteArray (pk e)) (pubOfPk pk) (padOfPk pk) limits w cert →
      PQSB.Script.TagH256OpeningBound C G Tg sPool w cert) :
    ∃ (cert : PQSB.Script.TagH256Cert) (g : TagsH256Payload),
      PQSB.IsTagH256Arrangement tsched 91 G Tg cert.es cert.tags ∧
      tagsH256ExtractPayload tsched w = some g ∧
      verifyWith (tagH256Construction tsched muCap limits C yHub yGate)
        (fun pk' _ z g' => (tagH256Construction tsched muCap limits C yHub yGate).check pk' z g')
        H chal pk m ρ g = true := by
  obtain ⟨cert, g, hext, -, -, hextr, hbase, hchk⟩ :=
    tagH256_evalSegwit_extract_core tsched muCap limits C yHub yGate hlim hdz ops dig decodePt hspec
      pubOfPk padOfPk hpub hpad H pk (chal (m, ρ)) hz hyHub hyGate w hacc hhc
  have hbd := hbind cert hext
  have hinj : Function.Injective cert.es := PQSB.injective_of_tagH256Accepts hext.accepts
  have htinj : Function.Injective cert.tags := PQSB.injective_tags_of_tagH256Accepts hext.accepts
  have himg : univ.image cert.es = G := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro e hm; obtain ⟨i, -, rfl⟩ := mem_image.mp hm; exact hbd.1 i
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hGcard]
  have harr : PQSB.IsTagH256Arrangement tsched 91 G Tg cert.es cert.tags :=
    (PQSB.isTagH256Arrangement_iff_union cert.es cert.tags).mpr
      ⟨hinj, himg, htinj, hbd.2.1, hext.accepts⟩
  refine ⟨cert, g, harr, hextr, ?_⟩
  unfold verifyWith
  simp only [Bool.and_eq_true]
  exact ⟨hbase, hchk⟩

end GenericH256

/-! ## 4. Shared Public SHA-256 ROM + Concrete `Sha256OutTree` Engine for `tagH256Script` -/

private theorem nonAllHubGateDistinct9_eq_true_iff_h256 (f : Fin 10 → Fin 256 → Fin (2 ^ 256)) :
    nonAllHubGateDistinct9 f = true ↔
    ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      secp256k1ZModReduction.reduce (f (Fin.last 9) v) ≠
      secp256k1ZModReduction.reduce (f i.castSucc v) := by
  unfold nonAllHubGateDistinct9
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

section GenericSha256RO

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (tsched : PQSB.TagH256Schedule) (muCap : ℕ) (limits : Fin 9 → ℕ)
variable (C : PQSB.CurveData PQSB.secpQ E)

/-- Key-independent base construction for `tagH256` at window profile `limits`. -/
noncomputable def tagH256BaseConstruction :
    Construction TagsH256In (BitVec 256) TagsH256Key TagsH256Pk TagsH256Sel TagsH256Val 13
      TagsH256Chal TagsH256Payload :=
  tagH256Construction tsched muCap limits C (fun _ => 0) (fun _ _ => 0)

/-- Non-`SIGHASH_ALL` verifier check parameterized by raw 256-bit digest table `f`. -/
noncomputable def tagH256CheckOfNonAll (f : Fin 10 → Fin 256 → Fin (2 ^ 256))
    (pk : TagsH256Pk) (z : TagsH256Chal) (g : TagsH256Payload) : Bool :=
  nonAllHubGateDistinct9 f &&
    tagH256Check limits C
      (fun v => secp256k1ZModReduction.reduce (f (Fin.last 9) v))
      (fun i v => secp256k1ZModReduction.reduce (f i.castSucc v))
      pk z g

private theorem starH256AllKeysForF_congr_nonAll_h256
    (yHub yHub' : Fin 256 → ZMod PQSB.secpQ)
    (yGate yGate' : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hHub : ∀ v ≠ 1, yHub v = yHub' v)
    (hGate : ∀ i, ∀ v ≠ 1, yGate i v = yGate' i v)
    (sVals : Fin 9 → ZMod PQSB.secpQ) (z : TagsH256Chal) :
    PQSB.Script.StarH256AllKeysForF C limits sVals yHub yGate id z ↔
    PQSB.Script.StarH256AllKeysForF C limits sVals yHub' yGate' id z := by
  have hdigH : ∀ v, PQSB.dig yHub v (z (Fin.last 9)) = PQSB.dig yHub' v (z (Fin.last 9)) := by
    intro v; unfold PQSB.dig; split_ifs with hv
    · rfl
    · exact hHub v hv
  have hdigG : ∀ i v, PQSB.dig (yGate i) v (z i.castSucc) = PQSB.dig (yGate' i) v (z i.castSucc) := by
    intro i v; unfold PQSB.dig; split_ifs with hv
    · rfl
    · exact hGate i v hv
  unfold PQSB.Script.StarH256AllKeysForF PQSB.Script.StarH256GateAllKeysAccepts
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

private theorem tagH256CheckOfNonAll_nonAllOnly
    (f₁ f₂ : Fin 10 → Fin 256 → Fin (2 ^ 256)) (pk : TagsH256Pk)
    (z : TagsH256Chal) (g : TagsH256Payload)
    (h : ∀ i v, v ≠ 1 → f₁ i v = f₂ i v) :
    tagH256CheckOfNonAll limits C f₁ pk z g = tagH256CheckOfNonAll limits C f₂ pk z g := by
  have h1 : nonAllHubGateDistinct9 f₁ = nonAllHubGateDistinct9 f₂ := by
    rw [Bool.eq_iff_iff, nonAllHubGateDistinct9_eq_true_iff_h256,
      nonAllHubGateDistinct9_eq_true_iff_h256]
    refine forall_congr' fun i => forall_congr' fun v => imp_congr_right fun hv => ?_
    rw [h (Fin.last 9) v hv, h i.castSucc v hv]
  have h2 :
      tagH256Check limits C (fun v => secp256k1ZModReduction.reduce (f₁ (Fin.last 9) v))
        (fun i v => secp256k1ZModReduction.reduce (f₁ i.castSucc v)) pk z g =
      tagH256Check limits C (fun v => secp256k1ZModReduction.reduce (f₂ (Fin.last 9) v))
        (fun i v => secp256k1ZModReduction.reduce (f₂ i.castSucc v)) pk z g := by
    rw [Bool.eq_iff_iff]
    unfold tagH256Check
    rw [Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _)),
      Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))]
    exact starH256AllKeysForF_congr_nonAll_h256 limits C _ _ _ _
      (fun v hv => congrArg secp256k1ZModReduction.reduce (h (Fin.last 9) v hv))
      (fun i v hv => congrArg secp256k1ZModReduction.reduce (h i.castSucc v hv)) g.sVals z
  unfold tagH256CheckOfNonAll
  rw [h1, h2]

private theorem tagH256CheckOfNonAll_forgerBound {M : Type} {α : ℝ≥0∞}
    (hfbAll : ∀ (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ),
      (∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) →
      ForgerBoundOnKeygen (tagH256Construction tsched muCap limits C yHub yGate) α)
    (f : Fin 10 → Fin 256 → Fin (2 ^ 256)) :
    ForgerBoundLOnKeygen (tagH256BaseConstruction tsched muCap limits C)
      (fun pk (_ : M × (BitVec 256 × BitVec 32)) z g => tagH256CheckOfNonAll limits C f pk z g)
      α := by
  intro H k hk _ g₀ hg₀
  by_cases hd : nonAllHubGateDistinct9 f = true
  · have hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
        secp256k1ZModReduction.reduce (f (Fin.last 9) v) ≠
        secp256k1ZModReduction.reduce (f i.castSucc v) :=
      (nonAllHubGateDistinct9_eq_true_iff_h256 f).mp hd
    let yHub : Fin 256 → ZMod PQSB.secpQ := fun v =>
      secp256k1ZModReduction.reduce (f (Fin.last 9) v)
    let yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ := fun i v =>
      secp256k1ZModReduction.reduce (f i.castSucc v)
    have hk' : GeneratedKey (tagH256Construction tsched muCap limits C yHub yGate) H k := hk
    have hg₀' : ∃ w, (tagH256Construction tsched muCap limits C yHub yGate).search H k w = some g₀ := hg₀
    have hfb := hfbAll yHub yGate hdiff H k hk' g₀ hg₀'
    refine (le_of_eq ?_).trans hfb
    exact prEvent_iff _ _ _ fun z => exists_congr fun g => by
      have hfull : (tagH256BaseConstruction tsched muCap limits C).full g₀ =
          (tagH256Construction tsched muCap limits C yHub yGate).full g₀ := rfl
      rw [hfull]
      simp only [tagH256CheckOfNonAll, hd, Bool.true_and, tagH256BaseConstruction,
        tagH256Construction, yHub, yGate]
  · have hfalse : nonAllHubGateDistinct9 f = false := Bool.eq_false_iff.mpr hd
    have hzero :
        Pr{let z ← $ᵗ TagsH256Chal}[
          ∃ g, tagH256CheckOfNonAll limits C f ((tagH256BaseConstruction tsched muCap limits C).base.pk k) z g = true ∧
            (tagH256BaseConstruction tsched muCap limits C).base.verify H
              ((tagH256BaseConstruction tsched muCap limits C).base.pk k)
              ((tagH256BaseConstruction tsched muCap limits C).baseOf g).1
              ((tagH256BaseConstruction tsched muCap limits C).baseOf g).2 = true ∧
            (tagH256BaseConstruction tsched muCap limits C).baseOf g ∈
              (tagH256BaseConstruction tsched muCap limits C).base.mall H
                ((tagH256BaseConstruction tsched muCap limits C).base.pk k)
                ((tagH256BaseConstruction tsched muCap limits C).full g₀)] = 0 :=
      prEvent_eq_zero_of_forall_not _ _ fun z ⟨g, hchk, _⟩ => by
        simp [tagH256CheckOfNonAll, hfalse] at hchk
    dsimp only
    rw [hzero]
    exact zero_le

/-- Concrete script-to-`verifyWith` bridge for `tagH256Script` at window profile `limits`. -/
theorem tagH256_evalSegwit_to_verifyWith {M : Type} {maxLen : Nat}
    (hlim : PQSB.Script.TagH256LimitsValid limits)
    (hdz : ∀ i : Fin 9, PQSB.Script.tagH256GateDeadZoneHits limits i = 0)
    (h36 : 36 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : TagsH256In → BitVec 256) (R : BoundedBytes maxLen → Bytes32)
    (pk : TagsH256Pk) (m : M) (s : BitVec 256) (lt : BitVec 32) (w : List ByteArray)
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (hacc : PQSB.Script.evalSegwitV0 ops (tagH256LockScript tsched limits pubOfPk padOfPk pk) w = true)
    (hdig : ∀ (k : Fin 10) (v : Fin 256),
      dig .witnessV0 (tagH256CodeAfterSep tsched limits pubOfPk padOfPk pk k) v =
        secp256k1ZModReduction.reduce
          (bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
            (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
            R (toMsg m) s lt k v))
    (hhc : TagsH256WitnessHashChainOK C ops H pk w)
    (hdist : nonAllHubGateDistinct9
      (fun k v => bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
        (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
        R (toMsg m) s lt k v) = true) :
    ∃ g, tagsH256ExtractPayload tsched w = some g ∧
      verifyWith (tagH256BaseConstruction tsched muCap limits C)
        (checkOfNonAllSha256 h36 specOfPk hSigBound toMsg (tagH256CheckOfNonAll limits C) R)
        H (sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R)
        pk m (s, lt) g = true := by
  let fR : Fin 10 → Fin 256 → Fin (2 ^ 256) := fun k v =>
    bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
      (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _) R (toMsg m) s lt k v
  let yHub : Fin 256 → ZMod PQSB.secpQ := fun v => secp256k1ZModReduction.reduce (fR (Fin.last 9) v)
  let yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ := fun i v =>
    secp256k1ZModReduction.reduce (fR i.castSucc v)
  have hz : ∀ k : Fin 10, dig .witnessV0 (tagH256CodeAfterSep tsched limits pubOfPk padOfPk pk k) 1 =
      sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R (m, s, lt) k :=
    fun k => by
      rw [hdig k 1]
      exact bip143NonAllSha256dDigest_one_eq_sha256dChal h36 (specOfPk pk) (hht pk) (hSigBound pk)
        toMsg secp256k1ZModReduction R m s lt k
  obtain ⟨_, g, -, -, -, hextr, hbase, hchk⟩ :=
    tagH256_evalSegwit_extract_core tsched muCap limits C yHub yGate hlim hdz ops dig decodePt hspec
      pubOfPk padOfPk hpub hpad H pk _ hz (fun v _ => hdig (Fin.last 9) v)
      (fun i v _ => hdig i.castSucc v) w hacc hhc
  refine ⟨g, hextr, ?_⟩
  unfold verifyWith checkOfNonAllSha256 tagH256CheckOfNonAll tagH256BaseConstruction
  simp only [Bool.and_eq_true]
  exact ⟨hbase, hdist, hchk⟩

/-- Generic public SHA-256 ROM two-level bound for `tagH256` at any `(limits, α, B, CK)`. -/
private theorem unforgeable_twoLevel_tagH256_sha256RO_of_ratio [NeZero muCap]
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat} {α : ℝ≥0∞}
    [∀ i : Fin 9, SampleableType (TagH256Ann limits i)]
    [∀ i : Fin 9, Nonempty (TagH256Ann limits i)]
    (hD59 : ∀ i, limits i ≤ 59) (hD29 : ∀ i, 29 ≤ limits i)
    (hfbAll : ∀ (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ),
      (∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) →
      ForgerBoundOnKeygen (tagH256Construction tsched muCap limits C yHub yGate) α)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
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
    (hratio : EpochRatioBound (tagH256BaseConstruction tsched muCap limits C) B CK)
    (qH qR : Nat)
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    advSha256TwoLevel (tagH256BaseConstruction tsched muCap limits C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tagH256CheckOfNonAll limits C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      CK * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * α +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  have hmain := unforgeable_twoLevel_sha256RO (tagH256BaseConstruction tsched muCap limits C) hKdfBound specOfPk
    hht hseq hSigBound toMsg hmSpk secp256k1ZModReduction (tagH256CheckOfNonAll limits C)
    (tagH256CheckOfNonAll_nonAllOnly limits C) BitVec.xor sched B (kdfIdxUInt64 hE)
    (tagH256Sim tsched muCap limits) α tagsH256Gamma CK (hashChainBaseBound256 91) 0 qH qR adv
    bitVecXor_isMaskAction hsched (tagH256CheckOfNonAll_forgerBound tsched muCap limits C hfbAll)
    (tagH256_simulatable tsched muCap limits C (fun _ => 0) (fun _ _ => 0) hD59 hD29) hratio
    (fun q B_adv hB => hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) q B_adv hB)
    (tagH256_simBudget tsched muCap limits) hb
  simpa only [Nat.add_zero, secp256k1ZModReduction_bias] using hmain

/-- Generic public SHA-256 ROM Normal (`fresh`) bound for `tagH256` at any `(limits, α)`. -/
private theorem unforgeable_fresh_tagH256_sha256RO_gen [NeZero muCap]
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat} {α : ℝ≥0∞}
    [∀ i : Fin 9, SampleableType (TagH256Ann limits i)]
    [∀ i : Fin 9, Nonempty (TagH256Ann limits i)]
    (hD59 : ∀ i, limits i ≤ 59) (hD29 : ∀ i, 29 ≤ limits i)
    (hfbAll : ∀ (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ),
      (∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) →
      ForgerBoundOnKeygen (tagH256Construction tsched muCap limits C yHub yGate) α)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    advSha256Fresh (tagH256BaseConstruction tsched muCap limits C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tagH256CheckOfNonAll limits C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv ≤
      tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * α +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  have hmain := unforgeable_fresh_sha256RO (tagH256BaseConstruction tsched muCap limits C) hKdfBound specOfPk
    hht hseq hSigBound toMsg hmSpk secp256k1ZModReduction (tagH256CheckOfNonAll limits C)
    (tagH256CheckOfNonAll_nonAllOnly limits C) (freshLabelAt lt₀) (kdfIdxUInt64 hT)
    (tagH256Sim tsched muCap limits) α tagsH256Gamma (hashChainBaseBound256 91) 0 qH qR adv
    (tagH256CheckOfNonAll_forgerBound tsched muCap limits C hfbAll)
    (tagH256_simulatable tsched muCap limits C (fun _ => 0) (fun _ _ => 0) hD59 hD29)
    (fun q B_adv hB => hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) q B_adv hB)
    (tagH256_simBudget tsched muCap limits) hb
  simpa only [Nat.add_zero, secp256k1ZModReduction_bias] using hmain

end GenericSha256RO

/-! ### Explicit `Sha256OutTree` Bound on Non-ALL Hub/Gate Mod-`secpQ` Collisions (Shared) -/

private theorem two_mul_secpQ_gt_pow256_h256 : 2 ^ 256 < 2 * PQSB.secpQ := by decide +kernel
private theorem secpQ_lt_pow256_h256 : PQSB.secpQ < 2 ^ 256 := by decide +kernel

private def modSecpQFiberH (d : Bytes32) : List Bytes32 :=
  let r := (bytes32EquivFin256 d).val % PQSB.secpQ
  have hr : r < 2 ^ 256 := lt_trans (Nat.mod_lt _ PQSB.secpQ_pos) secpQ_lt_pow256_h256
  let b0 := bytes32EquivFin256.symm ⟨r, hr⟩
  if h2 : r + PQSB.secpQ < 2 ^ 256 then
    [b0, bytes32EquivFin256.symm ⟨r + PQSB.secpQ, h2⟩]
  else [b0]

private theorem modSecpQFiberH_length_le (d : Bytes32) : (modSecpQFiberH d).length ≤ 2 := by
  unfold modSecpQFiberH; dsimp only; split_ifs <;> simp

private theorem mem_modSecpQFiberH_of_reduce_eq {d₁ d₂ : Bytes32}
    (h : secp256k1ZModReduction.reduce (bytes32EquivFin256 d₁) =
         secp256k1ZModReduction.reduce (bytes32EquivFin256 d₂)) :
    d₁ ∈ modSecpQFiberH d₂ := by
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
  have hq := two_mul_secpQ_gt_pow256_h256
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
  unfold modSecpQFiberH; dsimp only
  have hq01 : n / PQSB.secpQ = 0 ∨ n / PQSB.secpQ = 1 := by
    cases hqval : n / PQSB.secpQ with
    | zero => exact Or.inl rfl
    | succ k =>
      rw [hqval] at hqlt
      have hk0 : k = 0 := by omega
      exact Or.inr (by rw [hk0])
  rcases hq01 with h0 | h1
  · have hnr : n = r := by rw [h0, mul_zero, zero_add] at hdiv; exact hdiv
    have hd : d₁ = bytes32EquivFin256.symm ⟨r, lt_trans (Nat.mod_lt _ PQSB.secpQ_pos) secpQ_lt_pow256_h256⟩ := by
      apply bytes32EquivFin256.injective; rw [bytes32EquivFin256.apply_symm_apply]; exact Fin.ext hnr
    split_ifs <;> simp [hd, r]
  · have hnr : n = r + PQSB.secpQ := by rw [h1, mul_one, add_comm] at hdiv; exact hdiv
    have hrq : r + PQSB.secpQ < 2 ^ 256 := hnr ▸ hnlt
    have hd : d₁ = bytes32EquivFin256.symm ⟨r + PQSB.secpQ, hrq⟩ := by
      apply bytes32EquivFin256.injective; rw [bytes32EquivFin256.apply_symm_apply]; exact Fin.ext hnr
    rw [dite_eq_left hrq]; simp [hd, r]

private def BoundedDoubleH {D A : Type} : Nat → Nat → Sha256OutTree D A → Prop
  | _, _, .done => True
  | prev, rem, .query _ badSet next =>
    0 < rem ∧ badSet.length ≤ 2 * prev ∧ ∀ u, BoundedDoubleH (prev + 1) (rem - 1) (next u)

private theorem boundedDoubleH_mono {D A : Type} {t : Sha256OutTree D A} {prev rem₁ rem₂ : Nat}
    (hle : rem₁ ≤ rem₂) (hb : BoundedDoubleH prev rem₁ t) : BoundedDoubleH prev rem₂ t := by
  induction t generalizing prev rem₁ rem₂ with
  | done => trivial
  | query p badSet next ih =>
    obtain ⟨hpos, hlen, hnext⟩ := hb
    exact ⟨by omega, hlen, fun u => ih u (by omega) (hnext u)⟩

private theorem sha256OutTree_hits_le_doubleH {D A : Type}
    [Finite D] [DecidableEq D] [Fintype A] [SampleableType A] [SampleableType (D → A)]
    (t : Sha256OutTree D A) (avoid : List D) (prev rem : Nat)
    (hfresh : t.Fresh avoid) (hb : BoundedDoubleH prev rem t) :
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

private theorem sum_range_two_mul_eq_h256 (n : Nat) :
    ∑ k ∈ Finset.range n, (2 * (0 + k)) = 2 * n.choose 2 := by
  have h := Sha256OutTree.sum_range_add_eq n 0
  simp only [Nat.add_zero, zero_mul] at h
  calc ∑ k ∈ Finset.range n, (2 * (0 + k))
      = 2 * ∑ k ∈ Finset.range n, (0 + k) := by rw [Finset.mul_sum]
    _ = 2 * n.choose 2 := by rw [h]

private theorem bip143GeneralPreimage_inj_idx_h256 {d : Nat} (ctx : Bip143VaultContext d)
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

section CollTreeH

variable {maxLen : Nat}

private abbrev CollCacheH (maxLen : Nat) := List (BoundedBytes maxLen × Bytes32)

private def cacheLookupH (c : CollCacheH maxLen) (p : BoundedBytes maxLen) : Option Bytes32 :=
  (c.find? fun kv => kv.1 == p).map Prod.snd

private def cacheGetH (c : CollCacheH maxLen) (p : BoundedBytes maxLen) : Bytes32 :=
  (cacheLookupH c p).getD zeroBytes32

private def collBadSetH (c : CollCacheH maxLen) : List Bytes32 :=
  c.flatMap fun kv => modSecpQFiberH kv.2

private theorem collBadSetH_length_le (c : CollCacheH maxLen) :
    (collBadSetH c).length ≤ 2 * c.length := by
  induction c with
  | nil => simp [collBadSetH]
  | cons kv rest ih =>
    simp only [collBadSetH, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have h1 := modSecpQFiberH_length_le kv.2
    omega

private def CacheConsistentH (R : BoundedBytes maxLen → Bytes32) (c : CollCacheH maxLen) : Prop :=
  ∀ kv ∈ c, R kv.1 = kv.2

private def CacheNoModCollH (c : CollCacheH maxLen) : Prop :=
  ∀ kv₁ ∈ c, ∀ kv₂ ∈ c, kv₁.1 ≠ kv₂.1 →
    secp256k1ZModReduction.reduce (bytes32EquivFin256 kv₁.2) ≠
    secp256k1ZModReduction.reduce (bytes32EquivFin256 kv₂.2)

private theorem cacheLookupH_some_of_mem {R : BoundedBytes maxLen → Bytes32} {c : CollCacheH maxLen}
    (hc : CacheConsistentH R c) {p : BoundedBytes maxLen} {d : Bytes32}
    (hl : cacheLookupH c p = some d) : R p = d := by
  unfold cacheLookupH at hl
  obtain ⟨kv, hfind, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hmem := List.mem_of_find?_eq_some hfind
  have heq : kv.1 = p := by simpa using List.find?_some hfind
  rw [← heq]; exact hc kv hmem

private theorem cacheGetH_eq_of_mem {R : BoundedBytes maxLen → Bytes32} {c : CollCacheH maxLen}
    (hc : CacheConsistentH R c) {p : BoundedBytes maxLen} (hm : p ∈ c.map Prod.fst) :
    cacheGetH c p = R p := by
  have hex : ∃ kv ∈ c, (kv.1 == p) = true := by
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hm
    exact ⟨kv, hkv, by simp⟩
  have hsome : (c.find? fun kv => kv.1 == p).isSome = true := List.find?_isSome.mpr hex
  obtain ⟨kv, hfind⟩ := Option.isSome_iff_exists.mp hsome
  have hlu : cacheLookupH c p = some kv.2 := by simp [cacheLookupH, hfind]
  unfold cacheGetH
  rw [hlu, Option.getD_some]
  exact (cacheLookupH_some_of_mem hc hlu).symm

private def collQueryOneH (p : BoundedBytes maxLen) (c : CollCacheH maxLen)
    (cont : Bytes32 → CollCacheH maxLen → Sha256OutTree (BoundedBytes maxLen) Bytes32) :
    Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
  match cacheLookupH c p with
  | some d => cont d c
  | none => .query p (collBadSetH c) fun d => cont d ((p, d) :: c)

private theorem collQueryOneH_fresh (p : BoundedBytes maxLen) (c : CollCacheH maxLen) (cont)
    (hcont : ∀ d c', (∀ x ∈ c.map Prod.fst, x ∈ c'.map Prod.fst) → p ∈ c'.map Prod.fst →
      (cont d c').Fresh (c'.map Prod.fst)) :
    (collQueryOneH p c cont).Fresh (c.map Prod.fst) := by
  unfold collQueryOneH
  cases hlu : cacheLookupH c p with
  | some d =>
    unfold cacheLookupH at hlu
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
      unfold cacheLookupH at hlu
      rw [Option.map_eq_none_iff] at hlu
      rw [hlu] at hsome; simp at hsome
    refine ⟨hnot, fun u => ?_⟩
    exact hcont u ((p, u) :: c) (fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self

private theorem collQueryOneH_bounded (p : BoundedBytes maxLen) (c : CollCacheH maxLen)
    (prev rem : Nat) (hcp : c.length ≤ prev) (hrem : 0 < rem) (cont)
    (hcont : ∀ d c', c'.length ≤ prev + 1 → BoundedDoubleH (prev + 1) (rem - 1) (cont d c'))
    (hcont0 : ∀ d, BoundedDoubleH prev rem (cont d c)) :
    BoundedDoubleH prev rem (collQueryOneH p c cont) := by
  unfold collQueryOneH
  cases cacheLookupH c p with
  | some d => exact hcont0 d
  | none =>
    refine ⟨hrem, (collBadSetH_length_le c).trans (by omega), fun u =>
      hcont u ((p, u) :: c) (by simp; omega)⟩

private theorem collQueryOneH_not_hits {R : BoundedBytes maxLen → Bytes32}
    (p : BoundedBytes maxLen) (c : CollCacheH maxLen) (cont)
    (hcons : CacheConsistentH R c) (hnoc : CacheNoModCollH c)
    (hnot : ¬ (collQueryOneH p c cont).hits R) :
    ∃ c', CacheConsistentH R c' ∧ CacheNoModCollH c' ∧
      (∀ kv ∈ c, kv ∈ c') ∧ (p, R p) ∈ c' ∧ ¬ (cont (R p) c').hits R := by
  unfold collQueryOneH at hnot
  cases hlu : cacheLookupH c p with
  | some d =>
    rw [hlu] at hnot
    have hRd : R p = d := cacheLookupH_some_of_mem hcons hlu
    unfold cacheLookupH at hlu
    obtain ⟨kv, hfind, rfl⟩ := Option.map_eq_some_iff.mp hlu
    have heq : kv.1 = p := by simpa using List.find?_some hfind
    have hmem : (p, R p) ∈ c := by
      have hm := List.mem_of_find?_eq_some hfind
      rcases kv with ⟨k1, k2⟩
      dsimp only at heq hRd; subst heq; rw [hRd]; exact hm
    exact ⟨c, hcons, hnoc, fun _ h => h, hmem, hRd ▸ hnot⟩
  | none =>
    rw [hlu] at hnot
    simp only [Sha256OutTree.hits, not_or] at hnot
    obtain ⟨hnbad, hncont⟩ := hnot
    refine ⟨(p, R p) :: c, ?_, ?_, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self, hncont⟩
    · intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hkv'
      · rfl
      · exact hcons kv hkv'
    · intro kv₁ h1 kv₂ h2 hne hred
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · exact hne rfl
      · exact hnbad (List.mem_flatMap.mpr ⟨kv₂, h2', mem_modSecpQFiberH_of_reduce_eq hred⟩)
      · exact hnbad (List.mem_flatMap.mpr ⟨kv₁, h1', mem_modSecpQFiberH_of_reduce_eq hred.symm⟩)
      · exact hnoc kv₁ h1' kv₂ h2' hne hred

private def collQueryDoubleH (h32 : 32 ≤ maxLen) (p : BoundedBytes maxLen) (c : CollCacheH maxLen)
    (cont : Bytes32 → CollCacheH maxLen → Sha256OutTree (BoundedBytes maxLen) Bytes32) :
    Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
  collQueryOneH p c fun d1 c1 => collQueryOneH (embed32 h32 d1) c1 cont

private theorem collQueryDoubleH_fresh (h32 : 32 ≤ maxLen) (p : BoundedBytes maxLen)
    (c : CollCacheH maxLen) (cont)
    (hcont : ∀ d c', (∀ x ∈ c.map Prod.fst, x ∈ c'.map Prod.fst) →
      (cont d c').Fresh (c'.map Prod.fst)) :
    (collQueryDoubleH h32 p c cont).Fresh (c.map Prod.fst) :=
  collQueryOneH_fresh p c _ fun d1 c1 hsub1 _ =>
    collQueryOneH_fresh (embed32 h32 d1) c1 cont fun d2 c2 hsub2 _ =>
      hcont d2 c2 fun x hx => hsub2 x (hsub1 x hx)

private theorem collQueryDoubleH_bounded (h32 : 32 ≤ maxLen) (p : BoundedBytes maxLen)
    (c : CollCacheH maxLen) (prev rem : Nat) (hcp : c.length ≤ prev) (hrem : 2 ≤ rem) (cont)
    (hcont : ∀ k ≤ 2, ∀ d c', c'.length ≤ prev + k → BoundedDoubleH (prev + k) (rem - k) (cont d c')) :
    BoundedDoubleH prev rem (collQueryDoubleH h32 p c cont) :=
  collQueryOneH_bounded p c prev rem hcp (by omega) _
    (fun d1 c1 hc1 => collQueryOneH_bounded (embed32 h32 d1) c1 (prev + 1) (rem - 1) hc1 (by omega) cont
      (fun d2 c2 hc2 => by
        have h := hcont 2 (le_refl 2) d2 c2 (by omega)
        simpa [Nat.add_assoc, Nat.sub_sub] using h)
      (fun d2 => hcont 1 (by omega) d2 c1 hc1))
    (fun d1 => collQueryOneH_bounded (embed32 h32 d1) c prev rem hcp (by omega) cont
      (fun d2 c2 hc2 => hcont 1 (by omega) d2 c2 hc2)
      (fun d2 => hcont 0 (by omega) d2 c (by simpa using hcp)))

private theorem collQueryDoubleH_not_hits {R : BoundedBytes maxLen → Bytes32}
    (h32 : 32 ≤ maxLen) (p : BoundedBytes maxLen) (c : CollCacheH maxLen) (cont)
    (hcons : CacheConsistentH R c) (hnoc : CacheNoModCollH c)
    (hnot : ¬ (collQueryDoubleH h32 p c cont).hits R) :
    ∃ c', CacheConsistentH R c' ∧ CacheNoModCollH c' ∧
      (∀ kv ∈ c, kv ∈ c') ∧ (p, R p) ∈ c' ∧ (embed32 h32 (R p), sha256d h32 R p) ∈ c' ∧
      ¬ (cont (sha256d h32 R p) c').hits R := by
  obtain ⟨c1, hc1, hnoc1, hsub1, hp1, hnot1⟩ := collQueryOneH_not_hits p c _ hcons hnoc hnot
  obtain ⟨c2, hc2, hnoc2, hsub2, hp2, hnot2⟩ :=
    collQueryOneH_not_hits (embed32 h32 (R p)) c1 cont hc1 hnoc1 hnot1
  exact ⟨c2, hc2, hnoc2, fun kv hkv => hsub2 kv (hsub1 kv hkv), hsub2 _ hp1, hp2, hnot2⟩

private def collQueryListH (ps : List (BoundedBytes maxLen)) (c : CollCacheH maxLen)
    (cont : CollCacheH maxLen → Sha256OutTree (BoundedBytes maxLen) Bytes32) :
    Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
  match ps with
  | [] => cont c
  | p :: rest => collQueryOneH p c fun _ c' => collQueryListH rest c' cont

private theorem collQueryListH_fresh (ps : List (BoundedBytes maxLen)) (c : CollCacheH maxLen) (cont)
    (hcont : ∀ c', (∀ x ∈ c.map Prod.fst, x ∈ c'.map Prod.fst) → (cont c').Fresh (c'.map Prod.fst)) :
    (collQueryListH ps c cont).Fresh (c.map Prod.fst) := by
  induction ps generalizing c with
  | nil => exact hcont c (fun _ h => h)
  | cons p rest ih =>
    exact collQueryOneH_fresh p c _ fun _ c1 hsub1 _ =>
      ih c1 fun c2 hsub2 => hcont c2 fun x hx => hsub2 x (hsub1 x hx)

private theorem collQueryListH_bounded (ps : List (BoundedBytes maxLen)) (c : CollCacheH maxLen)
    (prev rem : Nat) (hcp : c.length ≤ prev) (hrem : ps.length ≤ rem) (cont)
    (hcont : ∀ k ≤ ps.length, ∀ c', c'.length ≤ prev + k →
      BoundedDoubleH (prev + k) (rem - k) (cont c')) :
    BoundedDoubleH prev rem (collQueryListH ps c cont) := by
  induction ps generalizing c prev rem with
  | nil => simp only [collQueryListH]; simpa using hcont 0 (le_refl 0) c (by simpa using hcp)
  | cons p rest ih =>
    simp only [List.length_cons] at hrem
    exact collQueryOneH_bounded p c prev rem hcp (by omega) _
      (fun _ c1 hc1 => ih c1 (prev + 1) (rem - 1) hc1 (by omega) fun k hk c2 hc2 => by
        have h := hcont (k + 1) (by simp; omega) c2 (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.sub_sub] using h)
      (fun _ => ih c prev rem hcp (by omega) fun k hk c2 hc2 =>
        hcont k (by simp; omega) c2 hc2)

private theorem collQueryListH_not_hits {R : BoundedBytes maxLen → Bytes32}
    (ps : List (BoundedBytes maxLen)) (c : CollCacheH maxLen) (cont)
    (hcons : CacheConsistentH R c) (hnoc : CacheNoModCollH c)
    (hnot : ¬ (collQueryListH ps c cont).hits R) :
    ∃ c', CacheConsistentH R c' ∧ CacheNoModCollH c' ∧
      (∀ kv ∈ c, kv ∈ c') ∧ (∀ p ∈ ps, (p, R p) ∈ c') ∧ ¬ (cont c').hits R := by
  induction ps generalizing c with
  | nil => exact ⟨c, hcons, hnoc, fun _ h => h, (fun _ h => by cases h), hnot⟩
  | cons p rest ih =>
    obtain ⟨c1, hc1, hnoc1, hsub1, hp1, hnot1⟩ := collQueryOneH_not_hits p c _ hcons hnoc hnot
    obtain ⟨c2, hc2, hnoc2, hsub2, hps2, hnot2⟩ := ih c1 hc1 hnoc1 hnot1
    refine ⟨c2, hc2, hnoc2, fun kv hkv => hsub2 kv (hsub1 kv hkv), fun q hq => ?_, hnot2⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hsub2 _ hp1
    · exact hps2 q hq'

private def collQueryDoubleListH (h32 : 32 ≤ maxLen) (ps : List (BoundedBytes maxLen))
    (c : CollCacheH maxLen)
    (cont : CollCacheH maxLen → Sha256OutTree (BoundedBytes maxLen) Bytes32) :
    Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
  match ps with
  | [] => cont c
  | p :: rest => collQueryDoubleH h32 p c fun _ c' => collQueryDoubleListH h32 rest c' cont

private theorem collQueryDoubleListH_fresh (h32 : 32 ≤ maxLen)
    (ps : List (BoundedBytes maxLen)) (c : CollCacheH maxLen) (cont)
    (hcont : ∀ c', (∀ x ∈ c.map Prod.fst, x ∈ c'.map Prod.fst) → (cont c').Fresh (c'.map Prod.fst)) :
    (collQueryDoubleListH h32 ps c cont).Fresh (c.map Prod.fst) := by
  induction ps generalizing c with
  | nil => exact hcont c (fun _ h => h)
  | cons p rest ih =>
    exact collQueryDoubleH_fresh h32 p c _ fun _ c1 hsub1 =>
      ih c1 fun c2 hsub2 => hcont c2 fun x hx => hsub2 x (hsub1 x hx)

private theorem collQueryDoubleListH_bounded (h32 : 32 ≤ maxLen)
    (ps : List (BoundedBytes maxLen)) (c : CollCacheH maxLen)
    (prev rem : Nat) (hcp : c.length ≤ prev) (hrem : 2 * ps.length ≤ rem) (cont)
    (hcont : ∀ k ≤ 2 * ps.length, ∀ c', c'.length ≤ prev + k →
      BoundedDoubleH (prev + k) (rem - k) (cont c')) :
    BoundedDoubleH prev rem (collQueryDoubleListH h32 ps c cont) := by
  induction ps generalizing c prev rem with
  | nil => simp only [collQueryDoubleListH]; simpa using hcont 0 (le_refl 0) c (by simpa using hcp)
  | cons p rest ih =>
    simp only [List.length_cons] at hrem
    exact collQueryDoubleH_bounded h32 p c prev rem hcp (by omega) _
      fun j hj _ c1 hc1 =>
        ih c1 (prev + j) (rem - j) hc1 (by omega) fun k hk c2 hc2 => by
          have h := hcont (j + k) (by simp; omega) c2 (by omega)
          simpa [Nat.add_assoc, Nat.sub_sub] using h

private theorem collQueryDoubleListH_not_hits {R : BoundedBytes maxLen → Bytes32}
    (h32 : 32 ≤ maxLen) (ps : List (BoundedBytes maxLen)) (c : CollCacheH maxLen) (cont)
    (hcons : CacheConsistentH R c) (hnoc : CacheNoModCollH c)
    (hnot : ¬ (collQueryDoubleListH h32 ps c cont).hits R) :
    ∃ c', CacheConsistentH R c' ∧ CacheNoModCollH c' ∧
      (∀ kv ∈ c, kv ∈ c') ∧
      (∀ p ∈ ps, (p, R p) ∈ c' ∧ (embed32 h32 (R p), sha256d h32 R p) ∈ c') ∧
      ¬ (cont c').hits R := by
  induction ps generalizing c with
  | nil => exact ⟨c, hcons, hnoc, fun _ h => h, (fun _ h => by cases h), hnot⟩
  | cons p rest ih =>
    obtain ⟨c1, hc1, hnoc1, hsub1, hp1, hpe1, hnot1⟩ :=
      collQueryDoubleH_not_hits h32 p c _ hcons hnoc hnot
    obtain ⟨c2, hc2, hnoc2, hsub2, hps2, hnot2⟩ := ih c1 hc1 hnoc1 hnot1
    refine ⟨c2, hc2, hnoc2, fun kv hkv => hsub2 kv (hsub1 kv hkv), fun q hq => ?_, hnot2⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨hsub2 _ hp1, hsub2 _ hpe1⟩
    · exact hps2 q hq'

private def collWalkStratH {X V α : Type} (H : X → V) :
    SingleROStrategy X V (BoundedBytes maxLen) α → CollCacheH maxLen →
    (α → CollCacheH maxLen → Sha256OutTree (BoundedBytes maxLen) Bytes32) →
    Sha256OutTree (BoundedBytes maxLen) Bytes32
  | .done a, c, cont => cont a c
  | .hash x next, c, cont => collWalkStratH H (next (H x)) c cont
  | .ro p next, c, cont => collQueryOneH p c fun d c' => collWalkStratH H (next d) c' cont

private theorem collWalkStratH_fresh {X V α : Type} (H : X → V)
    (st : SingleROStrategy X V (BoundedBytes maxLen) α) (c : CollCacheH maxLen) (cont)
    (hcont : ∀ a c', (∀ x ∈ c.map Prod.fst, x ∈ c'.map Prod.fst) →
      (cont a c').Fresh (c'.map Prod.fst)) :
    (collWalkStratH H st c cont).Fresh (c.map Prod.fst) := by
  induction st generalizing c with
  | done a => exact hcont a c (fun _ h => h)
  | hash x next ih => exact ih (H x) c hcont
  | ro p next ih =>
    exact collQueryOneH_fresh p c _ fun d c1 hsub1 _ =>
      ih d c1 fun a c2 hsub2 => hcont a c2 fun x hx => hsub2 x (hsub1 x hx)

private theorem collWalkStratH_bounded {X V α : Type} (H : X → V)
    (st : SingleROStrategy X V (BoundedBytes maxLen) α)
    {P : α → Nat → Prop} {q : Nat}
    (hb : st.PredROWithin (fun _ => True) P q)
    (c : CollCacheH maxLen) (prev extra : Nat) (hcp : c.length ≤ prev) (cont)
    (hcont : ∀ a q' k, q' + k ≤ q → P a q' → ∀ c', c'.length ≤ prev + k →
      BoundedDoubleH (prev + k) (q' + extra) (cont a c')) :
    BoundedDoubleH prev (q + extra) (collWalkStratH H st c cont) := by
  induction hb generalizing c prev with
  | done a q' hp => exact hcont a q' 0 (by omega) hp c (by simpa using hcp)
  | hash x next q' _ ih => exact ih (H x) c prev hcp hcont
  | roHit p next q' _ _ ih =>
    exact collQueryOneH_bounded p c prev (q' + 1 + extra) hcp (by omega) _
      (fun d c1 hc1 =>
        have h1 : BoundedDoubleH (prev + 1) (q' + extra) (collWalkStratH H (next d) c1 cont) :=
          ih d c1 (prev + 1) hc1 fun a q'' k hk hpa c2 hc2 => by
            have h := hcont a q'' (k + 1) (by omega) hpa c2 (by omega)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
        have hremEq : q' + 1 + extra - 1 = q' + extra := by omega
        hremEq ▸ h1)
      (fun d =>
        boundedDoubleH_mono (by omega : q' + extra ≤ q' + 1 + extra)
          (ih d c prev hcp fun a q'' k hk hpa c2 hc2 =>
            hcont a q'' k (by omega) hpa c2 hc2))
  | roMiss p next q' hnp _ _ => exact absurd trivial hnp

private theorem collWalkStratH_not_hits {X V α : Type} (H : X → V)
    {R : BoundedBytes maxLen → Bytes32}
    (st : SingleROStrategy X V (BoundedBytes maxLen) α) (c : CollCacheH maxLen) (cont)
    (hcons : CacheConsistentH R c) (hnoc : CacheNoModCollH c)
    (hnot : ¬ (collWalkStratH H st c cont).hits R) :
    ∃ c', CacheConsistentH R c' ∧ CacheNoModCollH c' ∧
      (∀ kv ∈ c, kv ∈ c') ∧ ¬ (cont (st.run H R) c').hits R := by
  induction st generalizing c with
  | done a => exact ⟨c, hcons, hnoc, fun _ h => h, hnot⟩
  | hash x next ih => exact ih (H x) c hcons hnoc hnot
  | ro p next ih =>
    obtain ⟨c1, hc1, hnoc1, hsub1, -, hnot1⟩ := collQueryOneH_not_hits p c _ hcons hnoc hnot
    obtain ⟨c2, hc2, hnoc2, hsub2, hnot2⟩ := ih (R p) c1 hc1 hnoc1 hnot1
    exact ⟨c2, hc2, hnoc2, fun kv hkv => hsub2 kv (hsub1 kv hkv), hnot2⟩

private def singleOutPreListH (msg : Bip143BoundedMsg maxLen) (sBytes : Bytes32) :
    List (BoundedBytes maxLen) :=
  match hlist : msg.1 with
  | [] => [toBoundedBytes (bip143EncodeOut ([], sBytes)) (by
      have h := msg.2; rw [hlist] at h
      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length,
        serializeOutputs, List.flatMap_nil, List.length_nil, zero_add] at h ⊢; omega)]
  | o₀ :: _ => [toBoundedBytes (serializeTxOut o₀) (by
      have h := msg.2; rw [hlist] at h
      simp only [serializeOutputs, List.flatMap_cons, List.length_append] at h; omega)]

private theorem singleOutPreListH_length (msg : Bip143BoundedMsg maxLen) (sBytes : Bytes32) :
    (singleOutPreListH msg sBytes).length = 1 := by
  rcases msg with ⟨xs, hxs⟩; cases xs <;> rfl

private theorem bip143GeneralOutputsSha256d_congr_cacheH (h32 : 32 ≤ maxLen)
    {R : BoundedBytes maxLen → Bytes32} {c : CollCacheH maxLen}
    (hc : CacheConsistentH R c) (msg : Bip143BoundedMsg maxLen) (sBytes : Bytes32)
    (hpOut :
      let pOut := toBoundedBytes (bip143EncodeOut (msg.1, sBytes)) (by
        have h := msg.2
        simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)
      (pOut, R pOut) ∈ c ∧ (embed32 h32 (R pOut), sha256d h32 R pOut) ∈ c)
    (hpSing : ∀ p ∈ singleOutPreListH msg sBytes,
      (p, R p) ∈ c ∧ (embed32 h32 (R p), sha256d h32 R p) ∈ c)
    (v : Fin 256) :
    bip143GeneralOutputsSha256d h32 (cacheGetH c) msg sBytes v =
    bip143GeneralOutputsSha256d h32 R msg sBytes v := by
  have hsha_eq : ∀ p : BoundedBytes maxLen,
      (p, R p) ∈ c → (embed32 h32 (R p), sha256d h32 R p) ∈ c →
      sha256d h32 (cacheGetH c) p = sha256d h32 R p := by
    intro p hp1 hp2; unfold sha256d
    rw [cacheGetH_eq_of_mem hc (List.mem_map.mpr ⟨(p, R p), hp1, rfl⟩)]
    exact cacheGetH_eq_of_mem hc
      (List.mem_map.mpr ⟨(embed32 h32 (R p), sha256d h32 R p), hp2, rfl⟩)
  rcases msg with ⟨xs, hxs⟩
  unfold bip143GeneralOutputsSha256d; dsimp only
  split_ifs with h1 h2
  · exact hsha_eq _ hpOut.1 hpOut.2
  · cases xs with
    | nil =>
      have hmem := hpSing (toBoundedBytes (bip143EncodeOut ([], sBytes)) (by
          simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length,
            serializeOutputs, List.flatMap_nil, List.length_nil, zero_add] at hxs ⊢; omega))
        (by simp only [singleOutPreListH, List.mem_singleton])
      exact hsha_eq _ hmem.1 hmem.2
    | cons o₀ rest =>
      have hmem := hpSing (toBoundedBytes (serializeTxOut o₀) (by
          simp only [serializeOutputs, List.flatMap_cons, List.length_append] at hxs; omega))
        (by simp only [singleOutPreListH, List.mem_singleton])
      exact hsha_eq _ hmem.1 hmem.2
  · rfl

private theorem toBoundedBytes_eq_of_eq_h256 {xs ys : List UInt8}
    (hx : xs.length ≤ maxLen) (hy : ys.length ≤ maxLen) (h : xs = ys) :
    toBoundedBytes xs hx = toBoundedBytes ys hy := by
  subst h; exact toBoundedBytes_proof_irrel xs hx hy

private def collCheckNonAll9H {M : Type} (h36 : 36 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M) (s : BitVec 256) (lt : BitVec 32) (c : CollCacheH maxLen) :
    Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
  let sBytes := bytes32EquivBitVec256.symm s
  let pOut := toBoundedBytes (bip143EncodeOut ((toMsg m).1, sBytes)) (by
    have h := (toMsg m).2
    simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)
  collQueryDoubleH (by omega) (prevoutsPre spec h36) c fun hPrev c1 =>
  collQueryDoubleH (by omega) (sequencePre spec (by omega)) c1 fun hSeq c2 =>
  collQueryDoubleH (by omega) pOut c2 fun _ c3 =>
  collQueryDoubleListH (by omega) (singleOutPreListH (toMsg m) sBytes) c3 fun c4 =>
  let ctx := spec.toContext hPrev hSeq
  let preList : List (BoundedBytes maxLen) :=
    (List.finRange 256).flatMap fun v =>
      let oh := bip143GeneralOutputsSha256d (by omega) (cacheGetH c4) (toMsg m) sBytes v
      (List.finRange 10).map fun k =>
        toBoundedBytes (bip143GeneralPreimage ctx k oh (uint32EquivBitVec32.symm lt) v) (by
          rw [bip143GeneralPreimage_length]
          exact bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)
  collQueryDoubleListH (by omega) preList c4 fun _ => .done

private theorem collCheckNonAll9H_fresh {M : Type} (h36 : 36 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M) (s : BitVec 256) (lt : BitVec 32) (c : CollCacheH maxLen) :
    (collCheckNonAll9H h36 spec hSigBound toMsg m s lt c).Fresh (c.map Prod.fst) :=
  collQueryDoubleH_fresh _ _ _ _ fun _ _ _ =>
  collQueryDoubleH_fresh _ _ _ _ fun _ _ _ =>
  collQueryDoubleH_fresh _ _ _ _ fun _ _ _ =>
  collQueryDoubleListH_fresh _ _ _ _ fun _ _ =>
  collQueryDoubleListH_fresh _ _ _ _ fun _ _ => trivial

private theorem collCheckNonAll9H_bounded {M : Type} (h36 : 36 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M) (s : BitVec 256) (lt : BitVec 32) (c : CollCacheH maxLen)
    (prev rem : Nat) (hcp : c.length ≤ prev) (hrem : 512 * 10 + 8 ≤ rem) :
    BoundedDoubleH prev rem (collCheckNonAll9H h36 spec hSigBound toMsg m s lt c) := by
  unfold collCheckNonAll9H
  refine collQueryDoubleH_bounded _ _ c prev rem hcp (by omega) _ fun k1 hk1 hPrev c1 hc1 =>
    collQueryDoubleH_bounded _ _ c1 _ _ hc1 (by omega) _ fun k2 hk2 hSeq c2 hc2 =>
    collQueryDoubleH_bounded _ _ c2 _ _ hc2 (by omega) _ fun k3 hk3 _ c3 hc3 => ?_
  refine collQueryDoubleListH_bounded _ _ c3 _ _ hc3 (by rw [singleOutPreListH_length]; omega) _
    fun k4 hk4 c4 hc4 => ?_
  rw [singleOutPreListH_length] at hk4
  have hpreLen : ((List.finRange 256).flatMap fun v =>
      let oh := bip143GeneralOutputsSha256d (by omega) (cacheGetH c4) (toMsg m)
        (bytes32EquivBitVec256.symm s) v
      (List.finRange 10).map fun k =>
        toBoundedBytes (bip143GeneralPreimage (spec.toContext hPrev hSeq) k oh
          (uint32EquivBitVec32.symm lt) v) (by
            rw [bip143GeneralPreimage_length]
            exact bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)).length = 256 * 10 := by
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
      smul_eq_mul]
  exact collQueryDoubleListH_bounded _ _ c4 _ _ hc4 (by rw [hpreLen]; omega) _
    fun _ _ _ _ => trivial

private theorem collCheckNonAll9H_distinct_of_not_hits {M : Type} (h36 : 36 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    {R : BoundedBytes maxLen → Bytes32}
    (m : M) (s : BitVec 256) (lt : BitVec 32) (c : CollCacheH maxLen)
    (hcons : CacheConsistentH R c) (hnoc : CacheNoModCollH c)
    (hnot : ¬ (collCheckNonAll9H h36 spec hSigBound toMsg m s lt c).hits R) :
    nonAllHubGateDistinct9
      (fun k v => bip143NonAllSha256dDigest (by omega) (spec.toContextWithR h36 R)
        (bip143EncodeSig_toContext_le spec hSigBound _ _) R (toMsg m) s lt k v) = true := by
  have h32 : 32 ≤ maxLen := by omega
  unfold collCheckNonAll9H at hnot
  obtain ⟨c1, hc1, hnoc1, hsub1, -, -, hnot1⟩ :=
    collQueryDoubleH_not_hits h32 _ c _ hcons hnoc hnot
  obtain ⟨c2, hc2, hnoc2, hsub2, -, -, hnot2⟩ :=
    collQueryDoubleH_not_hits h32 _ c1 _ hc1 hnoc1 hnot1
  obtain ⟨c3, hc3, hnoc3, hsub3, hpOut, hpOut2, hnot3⟩ :=
    collQueryDoubleH_not_hits h32 _ c2 _ hc2 hnoc2 hnot2
  obtain ⟨c4, hc4, hnoc4, hsub4, hpSing, hnot4⟩ :=
    collQueryDoubleListH_not_hits h32 _ c3 _ hc3 hnoc3 hnot3
  have hoh_eq : ∀ v : Fin 256,
      bip143GeneralOutputsSha256d h32 (cacheGetH c4) (toMsg m) (bytes32EquivBitVec256.symm s) v =
      bip143GeneralOutputsSha256d h32 R (toMsg m) (bytes32EquivBitVec256.symm s) v :=
    bip143GeneralOutputsSha256d_congr_cacheH h32 hc4 (toMsg m) (bytes32EquivBitVec256.symm s)
      ⟨hsub4 _ hpOut, hsub4 _ hpOut2⟩ hpSing
  obtain ⟨c5, hc5, hnoc5, -, hpre, -⟩ :=
    collQueryDoubleListH_not_hits h32 _ c4 _ hc4 hnoc4 hnot4
  rw [nonAllHubGateDistinct9_eq_true_iff_h256]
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
        let oh' := bip143GeneralOutputsSha256d h32 (cacheGetH c4) (toMsg m)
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
      exact toBoundedBytes_eq_of_eq_h256 _ _
        (congrArg (fun oh' => bip143GeneralPreimage ctx k oh' (uint32EquivBitVec32.symm lt) v) (hoh_eq v))
    exact hpre (pOf k) hm
  have hpNe : pOf (Fin.last 9) ≠ pOf i.castSucc := by
    intro hEq
    have hidx := bip143GeneralPreimage_inj_idx_h256 ctx oh (uint32EquivBitVec32.symm lt) v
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

private def twoLevelKdfPreListH {E_ep : Nat} (hKdfBound : 59 ≤ maxLen) (hE : E_ep ≤ 2 ^ 64)
    (seed : Bytes32) : List (BoundedBytes maxLen) :=
  (List.finRange E_ep).flatMap fun e =>
    [toBoundedBytes (kdfSaltPreimage (seed, kdfIdxUInt64 hE e))
      (by rw [kdfSaltPreimage_length]; exact hKdfBound),
     toBoundedBytes (kdfMaskPreimage (seed, kdfIdxUInt64 hE e))
      (by rw [kdfMaskPreimage_length]; exact hKdfBound)]

private theorem twoLevelKdfPreListH_length {E_ep : Nat} (hKdfBound : 59 ≤ maxLen)
    (hE : E_ep ≤ 2 ^ 64) (seed : Bytes32) :
    (twoLevelKdfPreListH hKdfBound hE seed).length = 2 * E_ep := by
  unfold twoLevelKdfPreListH; rw [List.length_flatMap]; simp [mul_comm]

private def twoLevelOutPreListH {M : Type} {E_ep : Nat} (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M) (ss : Fin E_ep → BitVec 256) : List (BoundedBytes maxLen) :=
  (List.finRange E_ep).map fun e =>
    toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm (ss e))) (by
      have h := (toMsg m).2
      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)

private theorem twoLevelOutPreListH_length {M : Type} {E_ep : Nat}
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (m : M) (ss : Fin E_ep → BitVec 256) :
    (twoLevelOutPreListH toMsg m ss).length = E_ep := by
  simp [twoLevelOutPreListH]

private def twoLevelSigPreListH {M : Type} {E_ep : Nat} (h32 : 32 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (sched : EpochSchedule (BitVec 32) E_ep)
    (hPrev hSeq : Bytes32) (m : M) (ss : Fin E_ep → BitVec 256) (μs : Fin E_ep → BitVec 32)
    (c5 : CollCacheH maxLen) : List (BoundedBytes maxLen) :=
  let ctx := spec.toContext hPrev hSeq
  (List.finRange E_ep).flatMap fun e =>
    let hOut := sha256d h32 (cacheGetH c5)
      (toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm (ss e))) (by
        have h := (toMsg m).2
        simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h))
    (List.finRange (sched.size e)).flatMap fun j =>
      let lt := BitVec.xor (sched.index e j) (μs e)
      (List.finRange 10).map fun i =>
        toBoundedBytes (bip143EncodeSig ctx (i, hOut, uint32EquivBitVec32.symm lt))
          (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)

private theorem twoLevelSigPreListH_length {M : Type} {E_ep : Nat} (h32 : 32 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (sched : EpochSchedule (BitVec 32) E_ep)
    (hPrev hSeq : Bytes32) (m : M) (ss : Fin E_ep → BitVec 256) (μs : Fin E_ep → BitVec 32)
    (c5 : CollCacheH maxLen) :
    (twoLevelSigPreListH h32 spec hSigBound toMsg sched hPrev hSeq m ss μs c5).length =
      10 * sched.totalTries := by
  unfold twoLevelSigPreListH
  rw [List.length_flatMap]
  have hmap : ((List.finRange E_ep).map fun e =>
      ((List.finRange (sched.size e)).flatMap fun j =>
        let hOut := sha256d h32 (cacheGetH c5)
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
    intro e _; rw [List.length_flatMap]; simp [mul_comm]
  rw [hmap, ← Fin.sum_univ_def, ← Finset.mul_sum]; rfl

private def freshKdfPreListH {T : Nat} (hKdfBound : 40 ≤ maxLen) (hT : T ≤ 2 ^ 64)
    (seed : Bytes32) : List (BoundedBytes maxLen) :=
  (List.finRange T).map fun j =>
    toBoundedBytes (kdfFreshPreimage (seed, kdfIdxUInt64 hT j))
      (by rw [kdfFreshPreimage_length]; exact hKdfBound)

private theorem freshKdfPreListH_length {T : Nat} (hKdfBound : 40 ≤ maxLen) (hT : T ≤ 2 ^ 64)
    (seed : Bytes32) : (freshKdfPreListH hKdfBound hT seed).length = T := by
  simp [freshKdfPreListH]

private def freshSigPreListH {M : Type} {T : Nat} (h32 : 32 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (lt₀ : BitVec 32)
    (hPrev hSeq : Bytes32) (m : M) (ss : Fin T → BitVec 256)
    (c5 : CollCacheH maxLen) : List (BoundedBytes maxLen) :=
  let ctx := spec.toContext hPrev hSeq
  (List.finRange T).flatMap fun j =>
    let hOut := sha256d h32 (cacheGetH c5)
      (toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm (ss j))) (by
        have h := (toMsg m).2
        simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h))
    (List.finRange 10).map fun i =>
      toBoundedBytes (bip143EncodeSig ctx (i, hOut, uint32EquivBitVec32.symm lt₀))
        (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)

private theorem freshSigPreListH_length {M : Type} {T : Nat} (h32 : 32 ≤ maxLen)
    (spec : Bip143VaultSpec 10)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (lt₀ : BitVec 32)
    (hPrev hSeq : Bytes32) (m : M) (ss : Fin T → BitVec 256)
    (c5 : CollCacheH maxLen) :
    (freshSigPreListH h32 spec hSigBound toMsg lt₀ hPrev hSeq m ss c5).length = 10 * T := by
  unfold freshSigPreListH; rw [List.length_flatMap]; simp [mul_comm]

end CollTreeH

private theorem prEvent_uniformSample_bind_inst_irrel_h256 {α : Type}
    (s₁ s₂ : SampleableType α) (P : α → ProbComp Prop) :
    prEvent (@uniformSample α s₁ >>= P) = prEvent (@uniformSample α s₂ >>= P) := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    SampleableType.evalDist_uniformSample_inst_irrel s₁ s₂]

private theorem pr_swap_uniform_h256 {α β : Type}
    (sα₁ sα₂ : SampleableType α) (sβ₁ sβ₂ : SampleableType β) (P : α → β → Prop) :
    Pr{let a ← @uniformSample α sα₁; let b ← @uniformSample β sβ₁}[P a b] =
    Pr{let b ← @uniformSample β sβ₂; let a ← @uniformSample α sα₂}[P a b] := by
  refine (prEvent_uniformSample_bind_inst_irrel_h256 sα₁ sα₂ _).trans ?_
  refine (prEvent_bind_congr' (@uniformSample α sα₂) _ _ fun a =>
    SampleableType.prEvent_uniformSample_inst_irrel sβ₁ sβ₂ (P a)).trans ?_
  exact pr_swap (@uniformSample α sα₂) (@uniformSample β sβ₂) P

private theorem prEvent_map_bind_h256 {α β : Type} (mx : ProbComp α) (f : α → β)
    (g : β → ProbComp Prop) :
    prEvent ((f <$> mx) >>= g) = prEvent (mx >>= fun a => g (f a)) := by
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]

private theorem prEvent_uniform_le_add_of_imp_h256 {α : Type}
    (s₁ s₂ s₃ : SampleableType α) (P Q R : α → Prop) {e : ℝ≥0∞}
    (himp : ∀ x, P x → Q x ∨ R x)
    (hR : Pr{let x ← @uniformSample α s₃}[R x] ≤ e) :
    Pr{let x ← @uniformSample α s₁}[P x] ≤
      Pr{let x ← @uniformSample α s₂}[Q x] + e := by
  refine (le_of_eq (SampleableType.prEvent_uniformSample_inst_irrel s₁ s₃ P)).trans ?_
  refine (prEvent_mono (@uniformSample α s₃) P (fun x => Q x ∨ R x) himp).trans ?_
  refine (prEvent_or_le (@uniformSample α s₃) Q R).trans ?_
  exact add_le_add (le_of_eq (SampleableType.prEvent_uniformSample_inst_irrel s₃ s₂ Q)) hR

private theorem realChangedPaymentAdv_reorder_h256 {X V K P M : Type} {maxLen : Nat}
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
  refine (prEvent_uniformSample_bind_inst_irrel_h256 _ _ _).trans <|
    prEvent_bind_congr' _ _ _ fun H => ?_
  rw [hkg H, hpk]
  refine prEvent_bind_congr' (cKeygen H) _ _ fun k => ?_
  refine (prEvent_uniformSample_bind_inst_irrel_h256 _
    (inferInstance : SampleableType (BoundedBytes maxLen → Bytes32)) _).trans ?_
  rw [prEvent_swap ($ᵗ (BoundedBytes maxLen → Bytes32)) (adv (cPk k))]
  refine prEvent_bind_congr' (adv (cPk k)) _ _ fun a => ?_
  exact pr_swap_uniform_h256 _ _ _ _ _

private theorem advSha256TwoLevel_reorder_h256 {X V K P N S_sig M G Scalar : Type}
    {t d E_ep maxLen : Nat}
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
  refine (prEvent_uniformSample_bind_inst_irrel_h256 _ _ _).trans <|
    prEvent_bind_congr' _ _ _ fun H =>
    prEvent_bind_congr' (c.base.keygen H) _ _ fun k => ?_
  refine (prEvent_uniformSample_bind_inst_irrel_h256 _
    (inferInstance : SampleableType (BoundedBytes maxLen → Bytes32)) _).trans ?_
  rw [prEvent_swap ($ᵗ (BoundedBytes maxLen → Bytes32))
    (translateConcreteTree (assembleWitness (c.base.pk k)) extractPayload defaultG <$> adv (c.base.pk k)),
    prEvent_map_bind_h256]
  refine prEvent_bind_congr' (adv (c.base.pk k)) _ _ fun a => ?_
  exact pr_swap_uniform_h256 _ _ _ _ _

private theorem advSha256Fresh_reorder_h256 {X V K P N S_sig M G Scalar : Type}
    {t d T maxLen : Nat}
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
  refine (prEvent_uniformSample_bind_inst_irrel_h256 _ _ _).trans <|
    prEvent_bind_congr' _ _ _ fun H =>
    prEvent_bind_congr' (c.base.keygen H) _ _ fun k => ?_
  refine (prEvent_uniformSample_bind_inst_irrel_h256 _
    (inferInstance : SampleableType (BoundedBytes maxLen → Bytes32)) _).trans ?_
  rw [prEvent_swap ($ᵗ (BoundedBytes maxLen → Bytes32))
    (translateConcreteTree (assembleWitness (c.base.pk k)) extractPayload defaultG <$> adv (c.base.pk k)),
    prEvent_map_bind_h256]
  refine prEvent_bind_congr' (adv (c.base.pk k)) _ _ fun a => ?_
  exact pr_swap_uniform_h256 _ _ _ _ _

section GenericConcrete

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (tsched : PQSB.TagH256Schedule) (muCap : ℕ) [NeZero muCap] (limits : Fin 9 → ℕ) (C : PQSB.CurveData PQSB.secpQ E)

/-- Generic zero-free-epsilon concrete changed-payment two-level theorem for `tagH256Script`. -/
private theorem unforgeable_twoLevel_tagH256_concrete_of_ratio_gen
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat} {α : ℝ≥0∞}
    [∀ i : Fin 9, SampleableType (TagH256Ann limits i)]
    [∀ i : Fin 9, Nonempty (TagH256Ann limits i)]
    (hD59 : ∀ i, limits i ≤ 59) (hD29 : ∀ i, 29 ≤ limits i)
    (hlim : PQSB.Script.TagH256LimitsValid limits)
    (hdz : ∀ i : Fin 9, PQSB.Script.tagH256GateDeadZoneHits limits i = 0)
    (hfbAll : ∀ (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ),
      (∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) →
      ForgerBoundOnKeygen (tagH256Construction tsched muCap limits C yHub yGate) α)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (B : Nat) (CK : ℝ≥0∞)
    (hsched : ∀ e, sched.size e ≤ B)
    (hratio : EpochRatioBound (tagH256BaseConstruction tsched muCap limits C) B CK)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tagH256LockScript tsched limits pubOfPk padOfPk) (tagH256CodeAfterSep tsched limits pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base tsched).keygen (tagsH256Base tsched).pk
      (sha256TwoLevelModelSign (tagH256BaseConstruction tsched muCap limits C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    let nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      CK * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * α +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  dsimp only
  have h36 : 36 ≤ maxLen := by omega
  have h32 : 32 ≤ maxLen := by omega
  set nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
  let tAdv := translateConcreteAdv assembleWitness (tagsH256ExtractPayload tsched) tagsH256DefaultPayload adv
  have hmodel := unforgeable_twoLevel_tagH256_sha256RO_of_ratio tsched muCap limits C hD59 hD29 hfbAll
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk hE sched B CK hsched hratio qH qR tAdv
    (translateConcreteAdv_budget assembleWitness (tagsH256ExtractPayload tsched) tagsH256DefaultPayload adv qH qR hb)
  have hsplit : realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      advSha256TwoLevel (tagH256BaseConstruction tsched muCap limits C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tagH256CheckOfNonAll limits C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) tAdv +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
    let eColl : ℝ≥0∞ := ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)
    have hreordL := realChangedPaymentAdv_reorder_h256 (tagsH256Base tsched).keygen (tagsH256Base tsched).pk
      realKeygen realPk himpl.keygen_eq himpl.pk_eq realSign coreAccepts adv
    have hreordR := advSha256TwoLevel_reorder_h256 (tagH256BaseConstruction tsched muCap limits C) hKdfBound specOfPk
      hSigBound toMsg secp256k1ZModReduction (tagH256CheckOfNonAll limits C) BitVec.xor sched
      (kdfIdxUInt64 hE) assembleWitness (tagsH256ExtractPayload tsched) tagsH256DefaultPayload adv
    rw [hreordL, hreordR]
    refine (le_of_eq (prEvent_uniformSample_bind_inst_irrel_h256 _ _ _)).trans <|
      prEvent_bind_le_add _ _ _ eColl fun H _ =>
      prEvent_bind_le_add _ _ _ eColl fun k hk =>
      prEvent_bind_le_add _ _ _ eColl fun a ha =>
      (le_of_eq (prEvent_uniformSample_bind_inst_irrel_h256 _ _ _)).trans <|
      prEvent_bind_le_add _ _ _ eColl fun seed _ => ?_
    let pk := (tagsH256Base tsched).pk k
    let spec := specOfPk pk
    obtain ⟨-, hRbud⟩ := hb pk a ha
    let ssOf (f : BoundedBytes maxLen → Bytes32) : Fin E_ep → BitVec 256 := fun e =>
      bytes32EquivBitVec256 (f (toBoundedBytes (kdfSaltPreimage (seed, kdfIdxUInt64 hE e))
        (by rw [kdfSaltPreimage_length]; exact hKdfBound)))
    let μsOf (f : BoundedBytes maxLen → Bytes32) : Fin E_ep → BitVec 32 := fun e =>
      (bytes32MaskEquiv (f (toBoundedBytes (kdfMaskPreimage (seed, kdfIdxUInt64 hE e))
        (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1
    let tree : Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
      collWalkStratH H a [] fun mv c1 =>
        match mv with
        | .output m ρ _ => collCheckNonAll9H h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1
        | .request m next =>
          collQueryDoubleH h32 (prevoutsPre spec h36) c1 fun hPrev c2 =>
          collQueryDoubleH h32 (sequencePre spec (by omega)) c2 fun hSeq c3 =>
          collQueryListH (twoLevelKdfPreListH hKdfBound hE seed) c3 fun c4 =>
          collQueryDoubleListH h32 (twoLevelOutPreListH toMsg m (ssOf (cacheGetH c4))) c4 fun c5 =>
          collQueryDoubleListH h32 (twoLevelSigPreListH h32 spec (hSigBound pk) toMsg sched hPrev hSeq m
            (ssOf (cacheGetH c4)) (μsOf (cacheGetH c4)) c5) c5 fun c6 =>
          let chalC := sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGetH c6)
          let repC := (signTwoLevel (tagH256BaseConstruction tsched muCap limits C) BitVec.xor sched H chalC k m
            (ssOf (cacheGetH c4)) (μsOf (cacheGetH c4))).map
            fun x => (x.1, assembleWitness pk m x.1 x.2)
          collWalkStratH H (next repC) c6 fun out c7 =>
            collCheckNonAll9H h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7
    have htreeFresh : tree.Fresh [] := by
      refine collWalkStratH_fresh H a [] _ fun mv c1 _ => ?_
      cases mv with
      | output m ρ w => exact collCheckNonAll9H_fresh h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1
      | request m next =>
        refine collQueryDoubleH_fresh h32 _ _ _ fun _ _ _ =>
          collQueryDoubleH_fresh h32 _ _ _ fun _ _ _ =>
          collQueryListH_fresh _ _ _ fun _ _ =>
          collQueryDoubleListH_fresh h32 _ _ _ fun _ _ =>
          collQueryDoubleListH_fresh h32 _ _ _ fun _ _ =>
          collWalkStratH_fresh H _ _ _ fun _ _ _ =>
          collCheckNonAll9H_fresh h36 spec (hSigBound pk) toMsg _ _ _ _
    have htreeBounded : BoundedDoubleH 0 nColl tree := by
      have hnColl_eq : nColl = qR + (4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12) := by
        dsimp only [nColl]; omega
      rw [hnColl_eq]
      refine collWalkStratH_bounded H a hRbud [] 0 _ (by simp) _ fun mv q' k0 _ hmv c1 hc1 => ?_
      cases mv with
      | output m ρ w =>
        exact collCheckNonAll9H_bounded h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1 _ _ hc1 (by omega)
      | request m next =>
        refine collQueryDoubleH_bounded h32 _ c1 _ _ hc1 (by omega) _ fun j1 hj1 hPrev c2 hc2 =>
          collQueryDoubleH_bounded h32 _ c2 _ _ hc2 (by omega) _ fun j2 hj2 hSeq c3 hc3 => ?_
        refine collQueryListH_bounded _ c3 _ _ hc3 (by rw [twoLevelKdfPreListH_length]; omega) _
          fun j3 hj3 c4 hc4 => ?_
        rw [twoLevelKdfPreListH_length] at hj3
        refine collQueryDoubleListH_bounded h32 _ c4 _ _ hc4 (by rw [twoLevelOutPreListH_length]; omega) _
          fun j4 hj4 c5 hc5 => ?_
        rw [twoLevelOutPreListH_length] at hj4
        refine collQueryDoubleListH_bounded h32 _ c5 _ _ hc5 (by rw [twoLevelSigPreListH_length]; omega) _
          fun j5 hj5 c6 hc6 => ?_
        rw [twoLevelSigPreListH_length] at hj5
        refine boundedDoubleH_mono (by omega : q' + (512 * 10 + 8) ≤ _) ?_
        exact collWalkStratH_bounded H _ (hmv _) c6 _ (512 * 10 + 8) hc6 _
          fun out _ _ _ _ c7 hc7 =>
            collCheckNonAll9H_bounded h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7 _ _ hc7 (by omega)
    have htreeProb : Pr{let R ← $ᵗ (BoundedBytes maxLen → Bytes32)}[tree.hits R] ≤ eColl := by
      have h := sha256OutTree_hits_le_doubleH tree [] 0 nColl htreeFresh htreeBounded
      rwa [sum_range_two_mul_eq_h256, card_bytes32_eq] at h
    refine prEvent_uniform_le_add_of_imp_h256 _ _ _ _ _ (fun R => tree.hits R) ?_ htreeProb
    intro R hwin
    by_cases hhit : tree.hits R
    · exact Or.inr hhit
    · left
      obtain ⟨c1, hc1, hnoc1, -, hnot1⟩ :=
        collWalkStratH_not_hits H a [] _ (fun _ h => by cases h) (fun _ h => by cases h) hhit
      dsimp only [translateConcreteTree]
      rw [mapSingleROStrategy_run]
      cases hmv : a.run H R with
        | output m ρ w =>
          rw [hmv] at hwin hnot1
          have hdist := collCheckNonAll9H_distinct_of_not_hits h36 spec (hSigBound pk)
            toMsg m ρ.1 ρ.2 c1 hc1 hnoc1 hnot1
          obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ :=
            hcore.accepts_refines H R pk m ρ.1 ρ.2 w hwin
          obtain ⟨g, hg, hver⟩ := tagH256_evalSegwit_to_verifyWith tsched muCap limits C hlim hdz h36 specOfPk hht
            hSigBound toMsg pubOfPk padOfPk hpub hpad H R pk m ρ.1 ρ.2 w ops dig decodePt
            hspec hacc hdig hhc hdist
          dsimp only [translateConcreteMove]
          rw [hg, Option.getD_some]
          exact hver
        | request m next =>
          rw [hmv] at hwin hnot1
          obtain ⟨c2, hc2, hnoc2, hsub2, hpPrev, hpPrev2, hnot2⟩ :=
            collQueryDoubleH_not_hits h32 _ c1 _ hc1 hnoc1 hnot1
          obtain ⟨c3, hc3, hnoc3, hsub3, hpSeq, hpSeq2, hnot3⟩ :=
            collQueryDoubleH_not_hits h32 _ c2 _ hc2 hnoc2 hnot2
          obtain ⟨c4, hc4, hnoc4, hsub4, hkdfM, hnot4⟩ :=
            collQueryListH_not_hits _ c3 _ hc3 hnoc3 hnot3
          have hss_eq : ssOf (cacheGetH c4) = ssOf R := funext fun e => by
            have hm := hkdfM _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, List.mem_cons_self⟩)
            exact congrArg bytes32EquivBitVec256
              (cacheGetH_eq_of_mem hc4 (List.mem_map.mpr ⟨_, hm, rfl⟩))
          have hμs_eq : μsOf (cacheGetH c4) = μsOf R := funext fun e => by
            have hm := hkdfM _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e,
              List.mem_cons_of_mem _ List.mem_cons_self⟩)
            exact congrArg (fun d => (bytes32MaskEquiv d).1)
              (cacheGetH_eq_of_mem hc4 (List.mem_map.mpr ⟨_, hm, rfl⟩))
          obtain ⟨c5, hc5, hnoc5, hsub5, houtM, hnot5⟩ :=
            collQueryDoubleListH_not_hits h32 _ c4 _ hc4 hnoc4 hnot4
          obtain ⟨c6, hc6, hnoc6, hsub6, hsigM, hnot6⟩ :=
            collQueryDoubleListH_not_hits h32 _ c5 _ hc5 hnoc5 hnot5
          have hsha6 : ∀ p : BoundedBytes maxLen,
              (p, R p) ∈ c6 → (embed32 h32 (R p), sha256d h32 R p) ∈ c6 →
              sha256d h32 (cacheGetH c6) p = sha256d h32 R p := by
            intro p h1 h2; unfold sha256d
            rw [cacheGetH_eq_of_mem hc6 (List.mem_map.mpr ⟨_, h1, rfl⟩)]
            exact cacheGetH_eq_of_mem hc6 (List.mem_map.mpr ⟨_, h2, rfl⟩)
          have hctx6 : spec.toContextWithR h36 (cacheGetH c6) = spec.toContextWithR h36 R := by
            have h1 := hsha6 _ (hsub6 _ (hsub5 _ (hsub4 _ (hsub3 _ hpPrev))))
              (hsub6 _ (hsub5 _ (hsub4 _ (hsub3 _ hpPrev2))))
            have h2 := hsha6 _ (hsub6 _ (hsub5 _ (hsub4 _ hpSeq)))
              (hsub6 _ (hsub5 _ (hsub4 _ hpSeq2)))
            unfold Bip143VaultSpec.toContextWithR; rw [h1, h2]
          have hchal_agree : ∀ ρ ∈ scheduleLabels BitVec.xor sched (ssOf R) (μsOf R),
              sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGetH c6) (m, ρ) =
              sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R (m, ρ) := by
            intro ρ hρ
            unfold scheduleLabels at hρ; rw [List.mem_flatMap] at hρ
            obtain ⟨e, -, hρe⟩ := hρ; rw [List.mem_map] at hρe; obtain ⟨j, -, rfl⟩ := hρe
            funext i; unfold sha256dChal; dsimp only
            have hout_e := houtM _ (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩)
            have hss_e : ssOf (cacheGetH c4) e = ssOf R e := congrFun hss_eq e
            have hμs_e : μsOf (cacheGetH c4) e = μsOf R e := congrFun hμs_eq e
            let pOut_e : BoundedBytes maxLen :=
              toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm (ssOf R e))) (by
                have h := (toMsg m).2
                simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)
            have hout_eR : (pOut_e, R pOut_e) ∈ c5 ∧ (embed32 h32 (R pOut_e), sha256d h32 R pOut_e) ∈ c5 := by
              simpa only [pOut_e, hss_e] using hout_e
            have hout5 : sha256d h32 (cacheGetH c5) pOut_e = sha256d h32 R pOut_e := by
              unfold sha256d
              rw [cacheGetH_eq_of_mem hc5 (List.mem_map.mpr ⟨_, hout_eR.1, rfl⟩)]
              exact cacheGetH_eq_of_mem hc5 (List.mem_map.mpr ⟨_, hout_eR.2, rfl⟩)
            have hout6 : sha256d h32 (cacheGetH c6) pOut_e = sha256d h32 R pOut_e :=
              hsha6 _ (hsub6 _ hout_eR.1) (hsub6 _ hout_eR.2)
            let pSigR : BoundedBytes maxLen :=
              toBoundedBytes (bip143EncodeSig (spec.toContextWithR h36 R)
                (i, sha256d h32 R pOut_e, uint32EquivBitVec32.symm (BitVec.xor (sched.index e j) (μsOf R e))))
                (bip143EncodeSig_toContext_le spec (hSigBound pk) _ _ _)
            have hsig_m : (pSigR, R pSigR) ∈ c6 ∧ (embed32 h32 (R pSigR), sha256d h32 R pSigR) ∈ c6 := by
              refine hsigM pSigR ?_
              unfold twoLevelSigPreListH
              rw [List.mem_flatMap]
              refine ⟨e, List.mem_finRange e, List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
                List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩⟩⟩
              have hEqL : bip143EncodeSig (spec.toContext
                  (sha256d h32 R (prevoutsPre spec h36))
                  (sha256d h32 R (sequencePre spec (by omega))))
                  (i, sha256d h32 (cacheGetH c5) (toBoundedBytes (bip143EncodeOut ((toMsg m).1,
                    bytes32EquivBitVec256.symm (ssOf (cacheGetH c4) e))) (by
                      have h := (toMsg m).2
                      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)),
                    uint32EquivBitVec32.symm (BitVec.xor (sched.index e j) (μsOf (cacheGetH c4) e))) =
                bip143EncodeSig (spec.toContextWithR h36 R)
                  (i, sha256d h32 R pOut_e,
                    uint32EquivBitVec32.symm (BitVec.xor (sched.index e j) (μsOf R e))) := by
                simp only [hss_e, hμs_e, pOut_e, hout5, Bip143VaultSpec.toContextWithR]
              exact toBoundedBytes_eq_of_eq_h256 _ _ hEqL
            have hPreEq :
                toBoundedBytes (bip143EncodeSig (spec.toContextWithR h36 (cacheGetH c6))
                  (i, sha256d h32 (cacheGetH c6) pOut_e,
                    uint32EquivBitVec32.symm (BitVec.xor (sched.index e j) (μsOf R e))))
                  (bip143EncodeSig_toContext_le spec (hSigBound pk) _ _ _) = pSigR := by
              dsimp only [pSigR]; generalize_proofs pf1 pf2; revert pf1
              rw [hctx6, hout6]; intro pf1; exact toBoundedBytes_proof_irrel _ pf1 pf2
            exact congrArg (fun d => secp256k1ZModReduction.reduce (bytes32EquivFin256 d))
              (by rw [hPreEq]; exact hsha6 _ hsig_m.1 hsig_m.2)
          have hsignEq :
              signTwoLevel (tagH256BaseConstruction tsched muCap limits C) BitVec.xor sched H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGetH c6))
                k m (ssOf (cacheGetH c4)) (μsOf (cacheGetH c4)) =
              signTwoLevel (tagH256BaseConstruction tsched muCap limits C) BitVec.xor sched H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R)
                k m (ssOf R) (μsOf R) := by
            rw [hss_eq, hμs_eq]
            exact (twoLevelSpec (tagH256BaseConstruction tsched muCap limits C) BitVec.xor sched).congr_labels
              H _ _ k m (ssOf R) (μsOf R) hchal_agree
          have hrealEq := himpl.sign_eq H k hk R seed m
          dsimp only [sha256TwoLevelModelSign] at hrealEq
          have hrepC_eq :
              (signTwoLevel (tagH256BaseConstruction tsched muCap limits C) BitVec.xor sched H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGetH c6))
                k m (ssOf (cacheGetH c4)) (μsOf (cacheGetH c4))).map
                (fun x => (x.1, assembleWitness pk m x.1 x.2)) =
              realSign H R k seed m := by
            rw [hsignEq]; exact hrealEq.symm
          have hnot6' : ¬ (collWalkStratH H (next (realSign H R k seed m)) c6 fun out c7 =>
              collCheckNonAll9H h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7).hits R := by
            rwa [← hrepC_eq]
          obtain ⟨c7, hc7, hnoc7, -, hnot7⟩ := collWalkStratH_not_hits H (next (realSign H R k seed m))
            c6 _ hc6 hnoc6 hnot6'
          set out := (next (realSign H R k seed m)).run H R
          have hdist := collCheckNonAll9H_distinct_of_not_hits h36 spec (hSigBound pk)
            toMsg out.1 out.2.1.1 out.2.1.2 c7 hc7 hnoc7 hnot7
          dsimp only [translateConcreteMove, changedMessageRule]
          rw [mapSingleROStrategy_run]
          have hpkBase : (tagH256BaseConstruction tsched muCap limits C).base.pk k = pk := rfl
          rw [hpkBase]
          have hrepEq : (signTwoLevel (tagH256BaseConstruction tsched muCap limits C) BitVec.xor sched H
              (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R)
              k m (ssOf R) (μsOf R)).map (fun x => (x.1, assembleWitness pk m x.1 x.2)) =
              realSign H R k seed m := hrealEq.symm
          dsimp only [ssOf, μsOf, spec] at hrepEq
          rw [hrepEq]
          refine ⟨hwin.1, ?_⟩
          obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ :=
            hcore.accepts_refines H R pk out.1 out.2.1.1 out.2.1.2 out.2.2 hwin.2
          obtain ⟨g, hg, hver⟩ := tagH256_evalSegwit_to_verifyWith tsched muCap limits C hlim hdz h36 specOfPk hht
            hSigBound toMsg pubOfPk padOfPk hpub hpad H R pk out.1 out.2.1.1 out.2.1.2 out.2.2
            ops dig decodePt hspec hacc hdig hhc hdist
          rw [hg, Option.getD_some]
          exact hver
  exact hsplit.trans (add_le_add hmodel le_rfl)

/-- Generic zero-free-epsilon concrete changed-payment Normal (`fresh`) theorem for `tagH256Script`. -/
private theorem unforgeable_fresh_tagH256_concrete_gen
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat} {α : ℝ≥0∞}
    [∀ i : Fin 9, SampleableType (TagH256Ann limits i)]
    [∀ i : Fin 9, Nonempty (TagH256Ann limits i)]
    (hD59 : ∀ i, limits i ≤ 59) (hD29 : ∀ i, 29 ≤ limits i)
    (hlim : PQSB.Script.TagH256LimitsValid limits)
    (hdz : ∀ i : Fin 9, PQSB.Script.tagH256GateDeadZoneHits limits i = 0)
    (hfbAll : ∀ (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ),
      (∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) →
      ForgerBoundOnKeygen (tagH256Construction tsched muCap limits C yHub yGate) α)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tagH256LockScript tsched limits pubOfPk padOfPk) (tagH256CodeAfterSep tsched limits pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base tsched).keygen (tagsH256Base tsched).pk
      (sha256FreshModelSign (tagH256BaseConstruction tsched muCap limits C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (freshLabelAt lt₀) (kdfIdxUInt64 hT))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    let nColl := qR + 3 * T + 2 * 10 * T + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * α +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  dsimp only
  have h36 : 36 ≤ maxLen := by omega
  have h32 : 32 ≤ maxLen := by omega
  set nColl := qR + 3 * T + 2 * 10 * T + 512 * 10 + 12
  let tAdv := translateConcreteAdv assembleWitness (tagsH256ExtractPayload tsched) tagsH256DefaultPayload adv
  have hmodel := unforgeable_fresh_tagH256_sha256RO_gen tsched muCap limits C hD59 hD29 hfbAll
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk lt₀ hT qH qR tAdv
    (translateConcreteAdv_budget assembleWitness (tagsH256ExtractPayload tsched) tagsH256DefaultPayload adv qH qR hb)
  have hsplit : realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      advSha256Fresh (tagH256BaseConstruction tsched muCap limits C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tagH256CheckOfNonAll limits C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) tAdv +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
    let eColl : ℝ≥0∞ := ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)
    have hreordL := realChangedPaymentAdv_reorder_h256 (tagsH256Base tsched).keygen (tagsH256Base tsched).pk
      realKeygen realPk himpl.keygen_eq himpl.pk_eq realSign coreAccepts adv
    have hreordR := advSha256Fresh_reorder_h256 (tagH256BaseConstruction tsched muCap limits C) hKdfBound specOfPk
      hSigBound toMsg secp256k1ZModReduction (tagH256CheckOfNonAll limits C) (freshLabelAt lt₀)
      (kdfIdxUInt64 hT) assembleWitness (tagsH256ExtractPayload tsched) tagsH256DefaultPayload adv
    rw [hreordL, hreordR]
    refine (le_of_eq (prEvent_uniformSample_bind_inst_irrel_h256 _ _ _)).trans <|
      prEvent_bind_le_add _ _ _ eColl fun H _ =>
      prEvent_bind_le_add _ _ _ eColl fun k hk =>
      prEvent_bind_le_add _ _ _ eColl fun a ha =>
      (le_of_eq (prEvent_uniformSample_bind_inst_irrel_h256 _ _ _)).trans <|
      prEvent_bind_le_add _ _ _ eColl fun seed _ => ?_
    let pk := (tagsH256Base tsched).pk k
    let spec := specOfPk pk
    obtain ⟨-, hRbud⟩ := hb pk a ha
    let ssOf (f : BoundedBytes maxLen → Bytes32) : Fin T → BitVec 256 := fun j =>
      bytes32EquivBitVec256 (f (toBoundedBytes (kdfFreshPreimage (seed, kdfIdxUInt64 hT j))
        (by rw [kdfFreshPreimage_length]; exact hKdfBound)))
    let tree : Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
      collWalkStratH H a [] fun mv c1 =>
        match mv with
        | .output m ρ _ => collCheckNonAll9H h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1
        | .request m next =>
          collQueryDoubleH h32 (prevoutsPre spec h36) c1 fun hPrev c2 =>
          collQueryDoubleH h32 (sequencePre spec (by omega)) c2 fun hSeq c3 =>
          collQueryListH (freshKdfPreListH hKdfBound hT seed) c3 fun c4 =>
          collQueryDoubleListH h32 (twoLevelOutPreListH toMsg m (ssOf (cacheGetH c4))) c4 fun c5 =>
          collQueryDoubleListH h32 (freshSigPreListH h32 spec (hSigBound pk) toMsg lt₀ hPrev hSeq m
            (ssOf (cacheGetH c4)) c5) c5 fun c6 =>
          let chalC := sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGetH c6)
          let repC := ((tagH256BaseConstruction tsched muCap limits C).sign H chalC k m
            (fun j => freshLabelAt lt₀ (ssOf (cacheGetH c4) j))).map
            fun x => (x.1, assembleWitness pk m x.1 x.2)
          collWalkStratH H (next repC) c6 fun out c7 =>
            collCheckNonAll9H h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7
    have htreeFresh : tree.Fresh [] := by
      refine collWalkStratH_fresh H a [] _ fun mv c1 _ => ?_
      cases mv with
      | output m ρ w => exact collCheckNonAll9H_fresh h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1
      | request m next =>
        refine collQueryDoubleH_fresh h32 _ _ _ fun _ _ _ =>
          collQueryDoubleH_fresh h32 _ _ _ fun _ _ _ =>
          collQueryListH_fresh _ _ _ fun _ _ =>
          collQueryDoubleListH_fresh h32 _ _ _ fun _ _ =>
          collQueryDoubleListH_fresh h32 _ _ _ fun _ _ =>
          collWalkStratH_fresh H _ _ _ fun _ _ _ =>
          collCheckNonAll9H_fresh h36 spec (hSigBound pk) toMsg _ _ _ _
    have htreeBounded : BoundedDoubleH 0 nColl tree := by
      have hnColl_eq : nColl = qR + (3 * T + 2 * 10 * T + 512 * 10 + 12) := by
        dsimp only [nColl]; omega
      rw [hnColl_eq]
      refine collWalkStratH_bounded H a hRbud [] 0 _ (by simp) _ fun mv q' k0 _ hmv c1 hc1 => ?_
      cases mv with
      | output m ρ w =>
        exact collCheckNonAll9H_bounded h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1 _ _ hc1 (by omega)
      | request m next =>
        refine collQueryDoubleH_bounded h32 _ c1 _ _ hc1 (by omega) _ fun j1 hj1 hPrev c2 hc2 =>
          collQueryDoubleH_bounded h32 _ c2 _ _ hc2 (by omega) _ fun j2 hj2 hSeq c3 hc3 => ?_
        refine collQueryListH_bounded _ c3 _ _ hc3 (by rw [freshKdfPreListH_length]; omega) _
          fun j3 hj3 c4 hc4 => ?_
        rw [freshKdfPreListH_length] at hj3
        refine collQueryDoubleListH_bounded h32 _ c4 _ _ hc4 (by rw [twoLevelOutPreListH_length]; omega) _
          fun j4 hj4 c5 hc5 => ?_
        rw [twoLevelOutPreListH_length] at hj4
        refine collQueryDoubleListH_bounded h32 _ c5 _ _ hc5 (by rw [freshSigPreListH_length]; omega) _
          fun j5 hj5 c6 hc6 => ?_
        rw [freshSigPreListH_length] at hj5
        refine boundedDoubleH_mono (by omega : q' + (512 * 10 + 8) ≤ _) ?_
        exact collWalkStratH_bounded H _ (hmv _) c6 _ (512 * 10 + 8) hc6 _
          fun out _ _ _ _ c7 hc7 =>
            collCheckNonAll9H_bounded h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7 _ _ hc7 (by omega)
    have htreeProb : Pr{let R ← $ᵗ (BoundedBytes maxLen → Bytes32)}[tree.hits R] ≤ eColl := by
      have h := sha256OutTree_hits_le_doubleH tree [] 0 nColl htreeFresh htreeBounded
      rwa [sum_range_two_mul_eq_h256, card_bytes32_eq] at h
    refine prEvent_uniform_le_add_of_imp_h256 _ _ _ _ _ (fun R => tree.hits R) ?_ htreeProb
    intro R hwin
    by_cases hhit : tree.hits R
    · exact Or.inr hhit
    · left
      obtain ⟨c1, hc1, hnoc1, -, hnot1⟩ :=
        collWalkStratH_not_hits H a [] _ (fun _ h => by cases h) (fun _ h => by cases h) hhit
      dsimp only [translateConcreteTree]
      rw [mapSingleROStrategy_run]
      cases hmv : a.run H R with
        | output m ρ w =>
          rw [hmv] at hwin hnot1
          have hdist := collCheckNonAll9H_distinct_of_not_hits h36 spec (hSigBound pk)
            toMsg m ρ.1 ρ.2 c1 hc1 hnoc1 hnot1
          obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ :=
            hcore.accepts_refines H R pk m ρ.1 ρ.2 w hwin
          obtain ⟨g, hg, hver⟩ := tagH256_evalSegwit_to_verifyWith tsched muCap limits C hlim hdz h36 specOfPk hht
            hSigBound toMsg pubOfPk padOfPk hpub hpad H R pk m ρ.1 ρ.2 w ops dig decodePt
            hspec hacc hdig hhc hdist
          dsimp only [translateConcreteMove]
          rw [hg, Option.getD_some]
          exact hver
        | request m next =>
          rw [hmv] at hwin hnot1
          obtain ⟨c2, hc2, hnoc2, hsub2, hpPrev, hpPrev2, hnot2⟩ :=
            collQueryDoubleH_not_hits h32 _ c1 _ hc1 hnoc1 hnot1
          obtain ⟨c3, hc3, hnoc3, hsub3, hpSeq, hpSeq2, hnot3⟩ :=
            collQueryDoubleH_not_hits h32 _ c2 _ hc2 hnoc2 hnot2
          obtain ⟨c4, hc4, hnoc4, hsub4, hkdfM, hnot4⟩ :=
            collQueryListH_not_hits _ c3 _ hc3 hnoc3 hnot3
          have hss_eq : ssOf (cacheGetH c4) = ssOf R := funext fun j => by
            have hm := hkdfM _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
            exact congrArg bytes32EquivBitVec256
              (cacheGetH_eq_of_mem hc4 (List.mem_map.mpr ⟨_, hm, rfl⟩))
          obtain ⟨c5, hc5, hnoc5, hsub5, houtM, hnot5⟩ :=
            collQueryDoubleListH_not_hits h32 _ c4 _ hc4 hnoc4 hnot4
          obtain ⟨c6, hc6, hnoc6, hsub6, hsigM, hnot6⟩ :=
            collQueryDoubleListH_not_hits h32 _ c5 _ hc5 hnoc5 hnot5
          have hsha6 : ∀ p : BoundedBytes maxLen,
              (p, R p) ∈ c6 → (embed32 h32 (R p), sha256d h32 R p) ∈ c6 →
              sha256d h32 (cacheGetH c6) p = sha256d h32 R p := by
            intro p h1 h2; unfold sha256d
            rw [cacheGetH_eq_of_mem hc6 (List.mem_map.mpr ⟨_, h1, rfl⟩)]
            exact cacheGetH_eq_of_mem hc6 (List.mem_map.mpr ⟨_, h2, rfl⟩)
          have hctx6 : spec.toContextWithR h36 (cacheGetH c6) = spec.toContextWithR h36 R := by
            have h1 := hsha6 _ (hsub6 _ (hsub5 _ (hsub4 _ (hsub3 _ hpPrev))))
              (hsub6 _ (hsub5 _ (hsub4 _ (hsub3 _ hpPrev2))))
            have h2 := hsha6 _ (hsub6 _ (hsub5 _ (hsub4 _ hpSeq)))
              (hsub6 _ (hsub5 _ (hsub4 _ hpSeq2)))
            unfold Bip143VaultSpec.toContextWithR; rw [h1, h2]
          have hchal_agree : ∀ j : Fin T,
              sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGetH c6)
                (m, freshLabelAt lt₀ (ssOf R j)) =
              sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R
                (m, freshLabelAt lt₀ (ssOf R j)) := by
            intro j; funext i
            have hfl : freshLabelAt lt₀ (ssOf R j) = (ssOf R j, lt₀) := rfl
            rw [hfl]; unfold sha256dChal; dsimp only
            have hout_j := houtM _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
            have hss_j : ssOf (cacheGetH c4) j = ssOf R j := congrFun hss_eq j
            let pOut_j : BoundedBytes maxLen :=
              toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm (ssOf R j))) (by
                have h := (toMsg m).2
                simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)
            have hout_jR : (pOut_j, R pOut_j) ∈ c5 ∧ (embed32 h32 (R pOut_j), sha256d h32 R pOut_j) ∈ c5 := by
              simpa only [pOut_j, hss_j] using hout_j
            have hout5 : sha256d h32 (cacheGetH c5) pOut_j = sha256d h32 R pOut_j := by
              unfold sha256d
              rw [cacheGetH_eq_of_mem hc5 (List.mem_map.mpr ⟨_, hout_jR.1, rfl⟩)]
              exact cacheGetH_eq_of_mem hc5 (List.mem_map.mpr ⟨_, hout_jR.2, rfl⟩)
            have hout6 : sha256d h32 (cacheGetH c6) pOut_j = sha256d h32 R pOut_j :=
              hsha6 _ (hsub6 _ hout_jR.1) (hsub6 _ hout_jR.2)
            let pSigR : BoundedBytes maxLen :=
              toBoundedBytes (bip143EncodeSig (spec.toContextWithR h36 R)
                (i, sha256d h32 R pOut_j, uint32EquivBitVec32.symm lt₀))
                (bip143EncodeSig_toContext_le spec (hSigBound pk) _ _ _)
            have hsig_m : (pSigR, R pSigR) ∈ c6 ∧ (embed32 h32 (R pSigR), sha256d h32 R pSigR) ∈ c6 := by
              refine hsigM pSigR ?_
              unfold freshSigPreListH
              rw [List.mem_flatMap]
              refine ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩⟩
              have hEqL : bip143EncodeSig (spec.toContext
                  (sha256d h32 R (prevoutsPre spec h36))
                  (sha256d h32 R (sequencePre spec (by omega))))
                  (i, sha256d h32 (cacheGetH c5) (toBoundedBytes (bip143EncodeOut ((toMsg m).1,
                    bytes32EquivBitVec256.symm (ssOf (cacheGetH c4) j))) (by
                      have h := (toMsg m).2
                      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)),
                    uint32EquivBitVec32.symm lt₀) =
                bip143EncodeSig (spec.toContextWithR h36 R)
                  (i, sha256d h32 R pOut_j, uint32EquivBitVec32.symm lt₀) := by
                simp only [hss_j, pOut_j, hout5, Bip143VaultSpec.toContextWithR]
              exact toBoundedBytes_eq_of_eq_h256 _ _ hEqL
            have hPreEq :
                toBoundedBytes (bip143EncodeSig (spec.toContextWithR h36 (cacheGetH c6))
                  (i, sha256d h32 (cacheGetH c6) pOut_j, uint32EquivBitVec32.symm lt₀))
                  (bip143EncodeSig_toContext_le spec (hSigBound pk) _ _ _) = pSigR := by
              dsimp only [pSigR]; generalize_proofs pf1 pf2; revert pf1
              rw [hctx6, hout6]; intro pf1; exact toBoundedBytes_proof_irrel _ pf1 pf2
            exact congrArg (fun d => secp256k1ZModReduction.reduce (bytes32EquivFin256 d))
              (by rw [hPreEq]; exact hsha6 _ hsig_m.1 hsig_m.2)
          have hsignEq :
              (tagH256BaseConstruction tsched muCap limits C).sign H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGetH c6))
                k m (fun j => freshLabelAt lt₀ (ssOf (cacheGetH c4) j)) =
              (tagH256BaseConstruction tsched muCap limits C).sign H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R)
                k m (fun j => freshLabelAt lt₀ (ssOf R j)) := by
            have hlist :
                (List.ofFn fun j : Fin T => (freshLabelAt lt₀ (ssOf R j),
                  sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGetH c6)
                    (m, freshLabelAt lt₀ (ssOf R j)))) =
                (List.ofFn fun j : Fin T => (freshLabelAt lt₀ (ssOf R j),
                  sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R
                    (m, freshLabelAt lt₀ (ssOf R j)))) :=
              congrArg List.ofFn (funext fun j => congrArg (Prod.mk _) (hchal_agree j))
            rw [hss_eq]; unfold Construction.sign
            exact congrArg (fun l => ((tagH256BaseConstruction tsched muCap limits C).rounds H k l).map
              (fun r => (r.1, r.2.1))) hlist
          have hrealEq := himpl.sign_eq H k hk R seed m
          dsimp only [sha256FreshModelSign] at hrealEq
          have hrepC_eq :
              ((tagH256BaseConstruction tsched muCap limits C).sign H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGetH c6))
                k m (fun j => freshLabelAt lt₀ (ssOf (cacheGetH c4) j))).map
                (fun x => (x.1, assembleWitness pk m x.1 x.2)) =
              realSign H R k seed m := by
            rw [hsignEq]; exact hrealEq.symm
          have hnot6' : ¬ (collWalkStratH H (next (realSign H R k seed m)) c6 fun out c7 =>
              collCheckNonAll9H h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7).hits R := by
            rwa [← hrepC_eq]
          obtain ⟨c7, hc7, hnoc7, -, hnot7⟩ := collWalkStratH_not_hits H (next (realSign H R k seed m))
            c6 _ hc6 hnoc6 hnot6'
          set out := (next (realSign H R k seed m)).run H R
          have hdist := collCheckNonAll9H_distinct_of_not_hits h36 spec (hSigBound pk)
            toMsg out.1 out.2.1.1 out.2.1.2 c7 hc7 hnoc7 hnot7
          dsimp only [translateConcreteMove, changedMessageRule]
          rw [mapSingleROStrategy_run]
          have hpkBase : (tagH256BaseConstruction tsched muCap limits C).base.pk k = pk := rfl
          rw [hpkBase]
          have hrepEq : ((tagH256BaseConstruction tsched muCap limits C).sign H
              (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R)
              k m (fun j => freshLabelAt lt₀ (ssOf R j))).map
              (fun x => (x.1, assembleWitness pk m x.1 x.2)) =
              realSign H R k seed m := hrealEq.symm
          dsimp only [ssOf, spec] at hrepEq
          rw [hrepEq]
          refine ⟨hwin.1, ?_⟩
          obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ :=
            hcore.accepts_refines H R pk out.1 out.2.1.1 out.2.1.2 out.2.2 hwin.2
          obtain ⟨g, hg, hver⟩ := tagH256_evalSegwit_to_verifyWith tsched muCap limits C hlim hdz h36 specOfPk hht
            hSigBound toMsg pubOfPk padOfPk hpub hpad H R pk out.1 out.2.1.1 out.2.1.2 out.2.2
            ops dig decodePt hspec hacc hdig hhc hdist
          rw [hg, Option.getD_some]
          exact hver
  exact hsplit.trans (add_le_add hmodel le_rfl)

end GenericConcrete

/-! ## 5. Instantiation 1: **`tags-79-h256-turbo`** (`B = 2^20`, `B = 2^22`, `Fresh`) -/

section Tags79H256Turbo

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)
variable (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)

abbrev tags79h256turboLockScript := tagH256LockScript .w1a PQSB.Script.tag79TurboD
abbrev tags79h256turboCodeAfterSep := tagH256CodeAfterSep .w1a PQSB.Script.tag79TurboD

noncomputable abbrev tags79h256turboConstruction :=
  tagH256Construction .w1a 1 PQSB.Script.tag79TurboD C yHub yGate

noncomputable abbrev tags79h256turboBaseConstruction :=
  tagH256BaseConstruction .w1a 1 PQSB.Script.tag79TurboD C

noncomputable abbrev tags79h256turboCheckOfNonAll :=
  tagH256CheckOfNonAll PQSB.Script.tag79TurboD C

noncomputable abbrev tags79h256turboSim :=
  tagH256Sim .w1a 1 PQSB.Script.tag79TurboD

theorem tags79h256turbo_simBudget : SimBudget tags79h256turboSim 0 :=
  tagH256_simBudget .w1a 1 PQSB.Script.tag79TurboD

theorem tags79h256turbo_successProb_le_raw (H : TagsH256In → BitVec 256) (k : TagsH256Key) :
    successProb (tags79h256turboConstruction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags79TurboRawP : ℝ) := by
  have h := tagH256_successProb_le_raw .w1a 1 PQSB.Script.tag79TurboD C yHub yGate
    tags79Turbo_D_le_59 tags79Turbo_D_ge_29 H k
  unfold PQSB.tags79TurboRawP
  rw [← tag79TurboD_eq_tags79TurboD]
  exact h

theorem tags79h256turbo_successProb_le_pMax (H : TagsH256In → BitVec 256) (k : TagsH256Key) :
    successProb (tags79h256turboConstruction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags79TurboPMax : ℝ) :=
  (tags79h256turbo_successProb_le_raw C yHub yGate H k).trans
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast PQSB.tags79TurboRawP_lt_pMax.le))

theorem tags79h256turbo_successProb_le_valid (H : TagsH256In → BitVec 256) (k : TagsH256Key) :
    successProb (tags79h256turboConstruction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags79TurboValidP : ℝ) := by
  have h := tagH256_successProb_le_valid .w1a 1 PQSB.Script.tag79TurboD C yHub yGate
    tags79Turbo_D_le_59 tags79Turbo_D_ge_29 H k
  unfold PQSB.tags79TurboValidP
  rw [← tag79TurboD_eq_tags79TurboD]
  exact h

theorem tags79h256turbo_successProb_le_validPMax (H : TagsH256In → BitVec 256) (k : TagsH256Key) :
    successProb (tags79h256turboConstruction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags79TurboValidPMax : ℝ) :=
  (tags79h256turbo_successProb_le_valid C yHub yGate H k).trans
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast PQSB.tags79TurboValidP_lt_pMax.le))

/-- **Tight `EpochRatioBound` for `tags-79-h256-turbo` at `B = 2^20`:**
    `C = 11372 / 10000 < 2^0.186` (down from `< 2^0.160`). -/
theorem tags79h256turbo_epochRatioBound_B20 :
    EpochRatioBound (tags79h256turboConstruction C yHub yGate) (2 ^ 20) ((11372 : ℝ≥0∞) / 10000) :=
  epochRatioBound_of_rat_cert (tags79h256turboConstruction C yHub yGate) (by decide)
    tags79TurboValidPMax_nonneg tags79TurboValidPMax_lt_one.le
    (PQSB.tags79Turbo_twoLevel_ratio_valid_B20_le tags79TurboValidPMax_nonneg le_rfl)
    (fun H k _ => tags79h256turbo_successProb_le_validPMax C yHub yGate H k)

/-- **Tight `EpochRatioBound` for `tags-79-h256-turbo` at `B = 2^21` (`EpochWidth::Bits21`):**
    `C = 12858 / 10000 < 2^0.363 < 2^0.25` (halving GPU epoch switches while staying well below
    `0.25` bits!). -/
theorem tags79h256turbo_epochRatioBound_B21 :
    EpochRatioBound (tags79h256turboConstruction C yHub yGate) (2 ^ 21) ((12858 : ℝ≥0∞) / 10000) :=
  epochRatioBound_of_rat_cert (tags79h256turboConstruction C yHub yGate) (by decide)
    tags79TurboValidPMax_nonneg tags79TurboValidPMax_lt_one.le
    (PQSB.tags79Turbo_twoLevel_ratio_valid_B21_le tags79TurboValidPMax_nonneg le_rfl)
    (fun H k _ => tags79h256turbo_successProb_le_validPMax C yHub yGate H k)

/-- **Tight `EpochRatioBound` for `tags-79-h256-turbo` at `B = 2^22`:**
    `C = 16161 / 10000 < 2^0.693` (down from `< 2^0.599`). -/
theorem tags79h256turbo_epochRatioBound_B22 :
    EpochRatioBound (tags79h256turboConstruction C yHub yGate) (2 ^ 22) ((16161 : ℝ≥0∞) / 10000) :=
  epochRatioBound_of_rat_cert (tags79h256turboConstruction C yHub yGate) (by decide)
    tags79TurboValidPMax_nonneg tags79TurboValidPMax_lt_one.le
    (PQSB.tags79Turbo_twoLevel_ratio_valid_B22_le tags79TurboValidPMax_nonneg le_rfl)
    (fun H k _ => tags79h256turbo_successProb_le_validPMax C yHub yGate H k)

open scoped Classical in
/-- **`ForgerBoundOnKeygen` for `tags-79-h256-turbo`** (`tags79h256turboAlpha < 2^(-78.854)`,
    unconditional over all 18 pubkeys and all 256 sighash bytes). -/
theorem tags79h256turbo_forgerBound
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    ForgerBoundOnKeygen (tags79h256turboConstruction C yHub yGate) tags79h256turboAlpha :=
  tagH256_forgerBound_of_count .w1a 1 PQSB.Script.tag79TurboD C yHub yGate
    PQSB.Script.tag79TurboAllKeysNum
    (fun s hsDist G Tg hA => by
      convert PQSB.Script.star9_allkeys_tags79Turbo_secp C hr hc s hsDist yHub yGate hdiff G Tg hA using 2)

theorem tags79h256turbo_simulatable :
    SimulatableOnKeygen (tags79h256turboConstruction C yHub yGate)
      tags79h256turboSim tagsH256Gamma :=
  tagH256_simulatable .w1a 1 PQSB.Script.tag79TurboD C yHub yGate
    tags79Turbo_D_le_59 tags79Turbo_D_ge_29

theorem tags79h256turbo_script_soundness_bridge {M : Type}
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : TagsH256In → BitVec 256) (pk : TagsH256Pk)
    (chal : M × (BitVec 256 × BitVec 32) → TagsH256Chal) (m : M) (ρ : BitVec 256 × BitVec 32)
    (hz : ∀ k : Fin 10,
      dig .witnessV0 (tags79h256turboCodeAfterSep pubOfPk padOfPk pk k) 1 = chal (m, ρ) k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tags79h256turboCodeAfterSep pubOfPk padOfPk pk (Fin.last 9)) v = yHub v)
    (hyGate : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tags79h256turboCodeAfterSep pubOfPk padOfPk pk i.castSucc) v = yGate i v)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (w : List ByteArray)
    (hacc : PQSB.Script.evalSegwitV0 ops (tags79h256turboLockScript pubOfPk padOfPk pk) w = true)
    (hhc : TagsH256WitnessHashChainOK C ops H pk w)
    (hbind : ∀ cert, PQSB.Script.TagH256Extracted .w1a ops C dig decodePt
        (fun e => bitVec256ToByteArray (pk e)) (pubOfPk pk) (padOfPk pk)
        PQSB.Script.tag79TurboD w cert →
      PQSB.Script.TagH256OpeningBound C G Tg sPool w cert) :
    ∃ (cert : PQSB.Script.TagH256Cert) (g : TagsH256Payload),
      PQSB.IsTagH256Arrangement .w1a 91 G Tg cert.es cert.tags ∧
      tagsH256ExtractPayload .w1a w = some g ∧
      verifyWith (tags79h256turboConstruction C yHub yGate)
        (fun pk' _ z g' => (tags79h256turboConstruction C yHub yGate).check pk' z g')
        H chal pk m ρ g = true :=
  tagH256_script_soundness_bridge .w1a 1 PQSB.Script.tag79TurboD C yHub yGate
    PQSB.Script.tag79TurboD_limitsValid PQSB.Script.tag79TurboD_deadZone_zero_hits
    ops dig decodePt hspec pubOfPk padOfPk hpub hpad H pk chal m ρ hz hyHub hyGate
    G Tg hGcard sPool w hacc hhc hbind

theorem tags79h256turbo_evalSegwit_to_verifyWith {M : Type} {maxLen : Nat}
    (h36 : 36 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : TagsH256In → BitVec 256) (R : BoundedBytes maxLen → Bytes32)
    (pk : TagsH256Pk) (m : M) (s : BitVec 256) (lt : BitVec 32) (w : List ByteArray)
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (hacc : PQSB.Script.evalSegwitV0 ops (tags79h256turboLockScript pubOfPk padOfPk pk) w = true)
    (hdig : ∀ (k : Fin 10) (v : Fin 256),
      dig .witnessV0 (tags79h256turboCodeAfterSep pubOfPk padOfPk pk k) v =
        secp256k1ZModReduction.reduce
          (bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
            (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
            R (toMsg m) s lt k v))
    (hhc : TagsH256WitnessHashChainOK C ops H pk w)
    (hdist : nonAllHubGateDistinct9
      (fun k v => bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
        (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
        R (toMsg m) s lt k v) = true) :
    ∃ g, tagsH256ExtractPayload .w1a w = some g ∧
      verifyWith (tags79h256turboBaseConstruction C)
        (checkOfNonAllSha256 h36 specOfPk hSigBound toMsg (tags79h256turboCheckOfNonAll C) R)
        H (sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R)
        pk m (s, lt) g = true :=
  tagH256_evalSegwit_to_verifyWith .w1a 1 PQSB.Script.tag79TurboD C
    PQSB.Script.tag79TurboD_limitsValid PQSB.Script.tag79TurboD_deadZone_zero_hits
    h36 specOfPk hht hSigBound toMsg pubOfPk padOfPk hpub hpad H R pk m s lt w
    ops dig decodePt hspec hacc hdig hhc hdist

/-- **Headline Layer-1 Corollary — `tags-79-h256-turbo` at `B = 2^20`** (`C = 11372/10000 < 2^0.186`,
    `α < 2^(-78.854)`, 256-bit `hashChainBaseBound256 91`). -/
theorem unforgeable_twoLevel_tags79h256turbo_B20
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 20)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags79h256turboConstruction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags79h256turboConstruction C yHub yGate) BitVec.xor sched) adv ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags79h256turboAlpha := by
  have h := unforgeable_twoLevel_resources (tags79h256turboConstruction C yHub yGate) BitVec.xor sched
    (2 ^ 20) tags79h256turboSim tags79h256turboAlpha tagsH256Gamma ((11372 : ℝ≥0∞) / 10000)
    (hashChainBaseBound256 91) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags79h256turbo_forgerBound C yHub yGate hr hc hdiff)
    (tags79h256turbo_simulatable C yHub yGate)
    (tags79h256turbo_epochRatioBound_B20 C yHub yGate)
    (fun q B_adv hB => hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh tags79h256turbo_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

theorem unforgeable_twoLevel_tags79h256turbo_B20_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (T Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags79h256turboConstruction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags79h256turboConstruction C yHub yGate) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 20) locktimeIdx20 T)) adv ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc ((T + 2 ^ 20 - 1) / 2 ^ 20) (2 ^ 256) + (Qc + 1) * tags79h256turboAlpha :=
  unforgeable_twoLevel_tags79h256turbo_B20 C yHub yGate hr hc hdiff
    (EpochSchedule.capped (by decide : 0 < 2 ^ 20) locktimeIdx20 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

theorem strong_unforgeable_twoLevel_tags79h256turbo_B20
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 20)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags79h256turboConstruction C yHub yGate) changedLabelRule
        (twoLevelSigner (tags79h256turboConstruction C yHub yGate) BitVec.xor sched) adv ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError (Qc + 1) E_ep (2 ^ 256) +
      (Qc + 1) * (tags79h256turboAlpha / (1 - ENNReal.ofReal (PQSB.tags79TurboValidPMax : ℝ))) := by
  have hpMaxLt : ENNReal.ofReal (PQSB.tags79TurboValidPMax : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by exact_mod_cast tags79TurboValidPMax_lt_one)
  have hC := strong_unforgeable_twoLevel (tags79h256turboConstruction C yHub yGate) BitVec.xor sched
    (2 ^ 20) tags79h256turboSim tags79h256turboAlpha tagsH256Gamma ((11372 : ℝ≥0∞) / 10000)
    (ENNReal.ofReal (PQSB.tags79TurboValidPMax : ℝ)) Qc adv
    bitVecXor_isMaskAction hsched
    (tags79h256turbo_forgerBound C yHub yGate hr hc hdiff)
    (tags79h256turbo_simulatable C yHub yGate)
    (tags79h256turbo_epochRatioBound_B20 C yHub yGate)
    (fun H k _ => tags79h256turbo_successProb_le_validPMax C yHub yGate H k)
    hpMaxLt hQc
  have hB1 : Malleable.advantage (tags79h256turboConstruction C yHub yGate).base
      ((tags79h256turboConstruction C yHub yGate).simReduction tags79h256turboSim adv) ≤
      hashChainBaseBound256 91 Qh := by
    have hW := (tags79h256turboConstruction C yHub yGate).simReduction_within tags79h256turboSim
      adv Qh 0 hQh tags79h256turbo_simBudget
    have hle := hashChain_baseBound256_le tagsH256_bucketSpan_pos (fun _ _ _ => true) (tagsH256Adm .w1a)
      (by decide) (Qh + 0) _ hW
    rw [Nat.add_zero] at hle; exact hle
  have hB2 : Malleable.advantage (tags79h256turboConstruction C yHub yGate).base
      ((tags79h256turboConstruction C yHub yGate).botReduction adv) ≤
      hashChainBaseBound256 91 Qh := by
    change Malleable.advantage (tagsH256Base .w1a) _ ≤ _
    exact hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) Qh _
      ((tags79h256turboConstruction C yHub yGate).botReduction_within adv Qh hQh)
  rw [card_bitVec256] at hC
  exact hC.trans (by gcongr)

/-- **Headline Layer-1 Corollary — `tags-79-h256-turbo` at `B = 2^21` (`EpochWidth::Bits21`)**
    (`C = 12858/10000 < 2^0.363 < 2^0.25`, `α < 2^(-78.854)`, 256-bit `hashChainBaseBound256 91`). -/
theorem unforgeable_twoLevel_tags79h256turbo_B21
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 21)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags79h256turboConstruction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags79h256turboConstruction C yHub yGate) BitVec.xor sched) adv ≤
      ((12858 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags79h256turboAlpha := by
  have h := unforgeable_twoLevel_resources (tags79h256turboConstruction C yHub yGate) BitVec.xor sched
    (2 ^ 21) tags79h256turboSim tags79h256turboAlpha tagsH256Gamma ((12858 : ℝ≥0∞) / 10000)
    (hashChainBaseBound256 91) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags79h256turbo_forgerBound C yHub yGate hr hc hdiff)
    (tags79h256turbo_simulatable C yHub yGate)
    (tags79h256turbo_epochRatioBound_B21 C yHub yGate)
    (fun q B_adv hB => hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh tags79h256turbo_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

theorem unforgeable_twoLevel_tags79h256turbo_B21_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (T Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags79h256turboConstruction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags79h256turboConstruction C yHub yGate) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 21) locktimeIdx21 T)) adv ≤
      ((12858 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc ((T + 2 ^ 21 - 1) / 2 ^ 21) (2 ^ 256) + (Qc + 1) * tags79h256turboAlpha :=
  unforgeable_twoLevel_tags79h256turbo_B21 C yHub yGate hr hc hdiff
    (EpochSchedule.capped (by decide : 0 < 2 ^ 21) locktimeIdx21 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

theorem strong_unforgeable_twoLevel_tags79h256turbo_B21
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 21)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags79h256turboConstruction C yHub yGate) changedLabelRule
        (twoLevelSigner (tags79h256turboConstruction C yHub yGate) BitVec.xor sched) adv ≤
      ((12858 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError (Qc + 1) E_ep (2 ^ 256) +
      (Qc + 1) * (tags79h256turboAlpha / (1 - ENNReal.ofReal (PQSB.tags79TurboValidPMax : ℝ))) := by
  have hpMaxLt : ENNReal.ofReal (PQSB.tags79TurboValidPMax : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by exact_mod_cast tags79TurboValidPMax_lt_one)
  have hC := strong_unforgeable_twoLevel (tags79h256turboConstruction C yHub yGate) BitVec.xor sched
    (2 ^ 21) tags79h256turboSim tags79h256turboAlpha tagsH256Gamma ((12858 : ℝ≥0∞) / 10000)
    (ENNReal.ofReal (PQSB.tags79TurboValidPMax : ℝ)) Qc adv
    bitVecXor_isMaskAction hsched
    (tags79h256turbo_forgerBound C yHub yGate hr hc hdiff)
    (tags79h256turbo_simulatable C yHub yGate)
    (tags79h256turbo_epochRatioBound_B21 C yHub yGate)
    (fun H k _ => tags79h256turbo_successProb_le_validPMax C yHub yGate H k)
    hpMaxLt hQc
  have hB1 : Malleable.advantage (tags79h256turboConstruction C yHub yGate).base
      ((tags79h256turboConstruction C yHub yGate).simReduction tags79h256turboSim adv) ≤
      hashChainBaseBound256 91 Qh := by
    have hW := (tags79h256turboConstruction C yHub yGate).simReduction_within tags79h256turboSim
      adv Qh 0 hQh tags79h256turbo_simBudget
    have hle := hashChain_baseBound256_le tagsH256_bucketSpan_pos (fun _ _ _ => true) (tagsH256Adm .w1a)
      (by decide) (Qh + 0) _ hW
    rw [Nat.add_zero] at hle; exact hle
  have hB2 : Malleable.advantage (tags79h256turboConstruction C yHub yGate).base
      ((tags79h256turboConstruction C yHub yGate).botReduction adv) ≤
      hashChainBaseBound256 91 Qh := by
    change Malleable.advantage (tagsH256Base .w1a) _ ≤ _
    exact hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) Qh _
      ((tags79h256turboConstruction C yHub yGate).botReduction_within adv Qh hQh)
  rw [card_bitVec256] at hC
  exact hC.trans (by gcongr)

/-- **Headline Layer-1 Corollary — `tags-79-h256-turbo` at `B = 2^22`** (`C = 16161/10000 < 2^0.693`,
    `α < 2^(-78.854)`, 256-bit `hashChainBaseBound256 91`). -/
theorem unforgeable_twoLevel_tags79h256turbo_B22
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 22)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags79h256turboConstruction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags79h256turboConstruction C yHub yGate) BitVec.xor sched) adv ≤
      ((16161 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags79h256turboAlpha := by
  have h := unforgeable_twoLevel_resources (tags79h256turboConstruction C yHub yGate) BitVec.xor sched
    (2 ^ 22) tags79h256turboSim tags79h256turboAlpha tagsH256Gamma ((16161 : ℝ≥0∞) / 10000)
    (hashChainBaseBound256 91) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags79h256turbo_forgerBound C yHub yGate hr hc hdiff)
    (tags79h256turbo_simulatable C yHub yGate)
    (tags79h256turbo_epochRatioBound_B22 C yHub yGate)
    (fun q B_adv hB => hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh tags79h256turbo_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

theorem unforgeable_twoLevel_tags79h256turbo_B22_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (T Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags79h256turboConstruction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags79h256turboConstruction C yHub yGate) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 22) locktimeIdx22 T)) adv ≤
      ((16161 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc ((T + 2 ^ 22 - 1) / 2 ^ 22) (2 ^ 256) + (Qc + 1) * tags79h256turboAlpha :=
  unforgeable_twoLevel_tags79h256turbo_B22 C yHub yGate hr hc hdiff
    (EpochSchedule.capped (by decide : 0 < 2 ^ 22) locktimeIdx22 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

theorem strong_unforgeable_twoLevel_tags79h256turbo_B22
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 22)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags79h256turboConstruction C yHub yGate) changedLabelRule
        (twoLevelSigner (tags79h256turboConstruction C yHub yGate) BitVec.xor sched) adv ≤
      ((16161 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError (Qc + 1) E_ep (2 ^ 256) +
      (Qc + 1) * (tags79h256turboAlpha / (1 - ENNReal.ofReal (PQSB.tags79TurboValidPMax : ℝ))) := by
  have hpMaxLt : ENNReal.ofReal (PQSB.tags79TurboValidPMax : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by exact_mod_cast tags79TurboValidPMax_lt_one)
  have hC := strong_unforgeable_twoLevel (tags79h256turboConstruction C yHub yGate) BitVec.xor sched
    (2 ^ 22) tags79h256turboSim tags79h256turboAlpha tagsH256Gamma ((16161 : ℝ≥0∞) / 10000)
    (ENNReal.ofReal (PQSB.tags79TurboValidPMax : ℝ)) Qc adv
    bitVecXor_isMaskAction hsched
    (tags79h256turbo_forgerBound C yHub yGate hr hc hdiff)
    (tags79h256turbo_simulatable C yHub yGate)
    (tags79h256turbo_epochRatioBound_B22 C yHub yGate)
    (fun H k _ => tags79h256turbo_successProb_le_validPMax C yHub yGate H k)
    hpMaxLt hQc
  have hB1 : Malleable.advantage (tags79h256turboConstruction C yHub yGate).base
      ((tags79h256turboConstruction C yHub yGate).simReduction tags79h256turboSim adv) ≤
      hashChainBaseBound256 91 Qh := by
    have hW := (tags79h256turboConstruction C yHub yGate).simReduction_within tags79h256turboSim
      adv Qh 0 hQh tags79h256turbo_simBudget
    have hle := hashChain_baseBound256_le tagsH256_bucketSpan_pos (fun _ _ _ => true) (tagsH256Adm .w1a)
      (by decide) (Qh + 0) _ hW
    rw [Nat.add_zero] at hle; exact hle
  have hB2 : Malleable.advantage (tags79h256turboConstruction C yHub yGate).base
      ((tags79h256turboConstruction C yHub yGate).botReduction adv) ≤
      hashChainBaseBound256 91 Qh := by
    change Malleable.advantage (tagsH256Base .w1a) _ ≤ _
    exact hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) Qh _
      ((tags79h256turboConstruction C yHub yGate).botReduction_within adv Qh hQh)
  rw [card_bitVec256] at hC
  exact hC.trans (by gcongr)

theorem unforgeable_twoLevel_tags79h256turbo_sha256RO_B20
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 20)
    (qH qR : Nat)
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    advSha256TwoLevel (tags79h256turboBaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags79h256turboCheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags79h256turboAlpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tagH256_sha256RO_of_ratio .w1a 1 PQSB.Script.tag79TurboD C
    tags79Turbo_D_le_59 tags79Turbo_D_ge_29
    (fun yH yG hd => tags79h256turbo_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk hE sched (2 ^ 20)
    ((11372 : ℝ≥0∞) / 10000) hsched
    (tags79h256turbo_epochRatioBound_B20 C (fun _ => 0) (fun _ _ => 0)) qH qR adv hb

theorem unforgeable_twoLevel_tags79h256turbo_bitcoin_B20
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 20)
    (qH qR : Nat)
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (tags79h256turboBaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags79h256turboCheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    realForgeProb ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags79h256turboAlpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags79h256turbo_sha256RO_B20 C hr hc hKdfBound specOfPk hht hseq
      hSigBound toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

theorem unforgeable_twoLevel_tags79h256turbo_sha256RO_B21
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 21)
    (qH qR : Nat)
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    advSha256TwoLevel (tags79h256turboBaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags79h256turboCheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((12858 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags79h256turboAlpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tagH256_sha256RO_of_ratio .w1a 1 PQSB.Script.tag79TurboD C
    tags79Turbo_D_le_59 tags79Turbo_D_ge_29
    (fun yH yG hd => tags79h256turbo_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk hE sched (2 ^ 21)
    ((12858 : ℝ≥0∞) / 10000) hsched
    (tags79h256turbo_epochRatioBound_B21 C (fun _ => 0) (fun _ _ => 0)) qH qR adv hb

theorem unforgeable_twoLevel_tags79h256turbo_bitcoin_B21
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 21)
    (qH qR : Nat)
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (tags79h256turboBaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags79h256turboCheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    realForgeProb ≤
      ((12858 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags79h256turboAlpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags79h256turbo_sha256RO_B21 C hr hc hKdfBound specOfPk hht hseq
      hSigBound toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

theorem unforgeable_twoLevel_tags79h256turbo_sha256RO_B22
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 22)
    (qH qR : Nat)
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    advSha256TwoLevel (tags79h256turboBaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags79h256turboCheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((16161 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags79h256turboAlpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tagH256_sha256RO_of_ratio .w1a 1 PQSB.Script.tag79TurboD C
    tags79Turbo_D_le_59 tags79Turbo_D_ge_29
    (fun yH yG hd => tags79h256turbo_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk hE sched (2 ^ 22)
    ((16161 : ℝ≥0∞) / 10000) hsched
    (tags79h256turbo_epochRatioBound_B22 C (fun _ => 0) (fun _ _ => 0)) qH qR adv hb

theorem unforgeable_twoLevel_tags79h256turbo_bitcoin_B22
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 22)
    (qH qR : Nat)
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (tags79h256turboBaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags79h256turboCheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    realForgeProb ≤
      ((16161 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags79h256turboAlpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags79h256turbo_sha256RO_B22 C hr hc hKdfBound specOfPk hht hseq
      hSigBound toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

theorem unforgeable_fresh_tags79h256turbo_sha256RO
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    advSha256Fresh (tags79h256turboBaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags79h256turboCheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv ≤
      tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags79h256turboAlpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_fresh_tagH256_sha256RO_gen .w1a 1 PQSB.Script.tag79TurboD C
    tags79Turbo_D_le_59 tags79Turbo_D_ge_29
    (fun yH yG hd => tags79h256turbo_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk lt₀ hT qH qR adv hb

theorem unforgeable_fresh_tags79h256turbo_bitcoin
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256Fresh (tags79h256turboBaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags79h256turboCheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv)) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    realForgeProb ≤
      tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags79h256turboAlpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_fresh_tags79h256turbo_sha256RO C hr hc hKdfBound specOfPk hht hseq
      hSigBound toMsg hmSpk lt₀ hT qH qR adv hb
    gcongr)

theorem unforgeable_twoLevel_tags79h256turbo_concrete_of_ratio
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (B : Nat) (CK : ℝ≥0∞)
    (hsched : ∀ e, sched.size e ≤ B)
    (hratio : EpochRatioBound (tags79h256turboBaseConstruction C) B CK)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags79h256turboLockScript pubOfPk padOfPk) (tags79h256turboCodeAfterSep pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base .w1a).keygen (tagsH256Base .w1a).pk
      (sha256TwoLevelModelSign (tags79h256turboBaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    let nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      CK * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags79h256turboAlpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tagH256_concrete_of_ratio_gen .w1a 1 PQSB.Script.tag79TurboD C
    tags79Turbo_D_le_59 tags79Turbo_D_ge_29
    PQSB.Script.tag79TurboD_limitsValid PQSB.Script.tag79TurboD_deadZone_zero_hits
    (fun yH yG hd => tags79h256turbo_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk pubOfPk padOfPk hpub hpad hE sched B CK
    hsched hratio realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

theorem unforgeable_twoLevel_tags79h256turbo_concrete_B20
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 20)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags79h256turboLockScript pubOfPk padOfPk) (tags79h256turboCodeAfterSep pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base .w1a).keygen (tagsH256Base .w1a).pk
      (sha256TwoLevelModelSign (tags79h256turboBaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    let nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags79h256turboAlpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags79h256turbo_concrete_of_ratio C hr hc hKdfBound specOfPk hht hseq
    hSigBound toMsg hmSpk pubOfPk padOfPk hpub hpad hE sched (2 ^ 20) ((11372 : ℝ≥0∞) / 10000)
    hsched (tags79h256turbo_epochRatioBound_B20 C (fun _ => 0) (fun _ _ => 0))
    realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

theorem unforgeable_twoLevel_tags79h256turbo_concrete_B21
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 21)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags79h256turboLockScript pubOfPk padOfPk) (tags79h256turboCodeAfterSep pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base .w1a).keygen (tagsH256Base .w1a).pk
      (sha256TwoLevelModelSign (tags79h256turboBaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    let nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((12858 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags79h256turboAlpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags79h256turbo_concrete_of_ratio C hr hc hKdfBound specOfPk hht hseq
    hSigBound toMsg hmSpk pubOfPk padOfPk hpub hpad hE sched (2 ^ 21) ((12858 : ℝ≥0∞) / 10000)
    hsched (tags79h256turbo_epochRatioBound_B21 C (fun _ => 0) (fun _ _ => 0))
    realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

theorem unforgeable_twoLevel_tags79h256turbo_concrete_B22
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 22)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags79h256turboLockScript pubOfPk padOfPk) (tags79h256turboCodeAfterSep pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base .w1a).keygen (tagsH256Base .w1a).pk
      (sha256TwoLevelModelSign (tags79h256turboBaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    let nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((16161 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags79h256turboAlpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags79h256turbo_concrete_of_ratio C hr hc hKdfBound specOfPk hht hseq
    hSigBound toMsg hmSpk pubOfPk padOfPk hpub hpad hE sched (2 ^ 22) ((16161 : ℝ≥0∞) / 10000)
    hsched (tags79h256turbo_epochRatioBound_B22 C (fun _ => 0) (fun _ _ => 0))
    realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

theorem unforgeable_fresh_tags79h256turbo_concrete
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags79h256turboLockScript pubOfPk padOfPk) (tags79h256turboCodeAfterSep pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base .w1a).keygen (tagsH256Base .w1a).pk
      (sha256FreshModelSign (tags79h256turboBaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (freshLabelAt lt₀) (kdfIdxUInt64 hT))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    let nColl := qR + 3 * T + 2 * 10 * T + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags79h256turboAlpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_fresh_tagH256_concrete_gen .w1a 1 PQSB.Script.tag79TurboD C
    tags79Turbo_D_le_59 tags79Turbo_D_ge_29
    PQSB.Script.tag79TurboD_limitsValid PQSB.Script.tag79TurboD_deadZone_zero_hits
    (fun yH yG hd => tags79h256turbo_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk pubOfPk padOfPk hpub hpad lt₀ hT
    realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

/-- Alias exposing `unforgeable_fresh_tags79h256turbo_bitcoin` under the `twoLevel_*_fresh_*`
    naming scheme. -/
abbrev unforgeable_twoLevel_tags79h256turbo_fresh_bitcoin :=
  @unforgeable_fresh_tags79h256turbo_bitcoin

/-- Alias exposing `unforgeable_fresh_tags79h256turbo_concrete` under the `twoLevel_*_fresh_*`
    naming scheme. -/
abbrev unforgeable_twoLevel_tags79h256turbo_fresh_concrete :=
  @unforgeable_fresh_tags79h256turbo_concrete

end Tags79H256Turbo

/-! ## 6. Instantiation 2: **`tags-87-h256`** (`B = 2^28`, `B = 2^24`, `Fresh`) -/

section Tags87H256

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)
variable (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)

abbrev tags87h256LockScript := tagH256LockScript .w1a PQSB.Script.tag87H256D
abbrev tags87h256CodeAfterSep := tagH256CodeAfterSep .w1a PQSB.Script.tag87H256D

noncomputable abbrev tags87h256Construction :=
  tagH256Construction .w1a 1 PQSB.Script.tag87H256D C yHub yGate

noncomputable abbrev tags87h256BaseConstruction :=
  tagH256BaseConstruction .w1a 1 PQSB.Script.tag87H256D C

noncomputable abbrev tags87h256CheckOfNonAll :=
  tagH256CheckOfNonAll PQSB.Script.tag87H256D C

noncomputable abbrev tags87h256Sim :=
  tagH256Sim .w1a 1 PQSB.Script.tag87H256D

theorem tags87h256_simBudget : SimBudget tags87h256Sim 0 :=
  tagH256_simBudget .w1a 1 PQSB.Script.tag87H256D

theorem tags87h256_successProb_le_raw (H : TagsH256In → BitVec 256) (k : TagsH256Key) :
    successProb (tags87h256Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags87H256RawP : ℝ) := by
  have h := tagH256_successProb_le_raw .w1a 1 PQSB.Script.tag87H256D C yHub yGate
    tags87h256_D_le_59 tags87h256_D_ge_29 H k
  unfold PQSB.tags87H256RawP
  rw [← tag87H256D_eq_tags87H256D]
  exact h

theorem tags87h256_successProb_le_pMax (H : TagsH256In → BitVec 256) (k : TagsH256Key) :
    successProb (tags87h256Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags87H256PMax : ℝ) :=
  (tags87h256_successProb_le_raw C yHub yGate H k).trans
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast PQSB.tags87H256RawP_lt_pMax.le))

theorem tags87h256_successProb_le_valid (H : TagsH256In → BitVec 256) (k : TagsH256Key) :
    successProb (tags87h256Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags87H256ValidP : ℝ) := by
  have h := tagH256_successProb_le_valid .w1a 1 PQSB.Script.tag87H256D C yHub yGate
    tags87h256_D_le_59 tags87h256_D_ge_29 H k
  unfold PQSB.tags87H256ValidP
  rw [← tag87H256D_eq_tags87H256D]
  exact h

theorem tags87h256_successProb_le_validPMax (H : TagsH256In → BitVec 256) (k : TagsH256Key) :
    successProb (tags87h256Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags87H256ValidPMax : ℝ) :=
  (tags87h256_successProb_le_valid C yHub yGate H k).trans
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast PQSB.tags87H256ValidP_lt_pMax.le))

/-- **Tight `EpochRatioBound` for `tags-87-h256` at shipping width `B = 2^28`:**
    `C = 11372 / 10000 < 2^0.186` (down from `< 2^0.160`). -/
theorem tags87h256_epochRatioBound_B28 :
    EpochRatioBound (tags87h256Construction C yHub yGate) (2 ^ 28) ((11372 : ℝ≥0∞) / 10000) :=
  epochRatioBound_of_rat_cert (tags87h256Construction C yHub yGate) (by decide)
    tags87h256ValidPMax_nonneg tags87h256ValidPMax_lt_one.le
    (PQSB.tags87H256_twoLevel_ratio_valid_B28_le tags87h256ValidPMax_nonneg le_rfl)
    (fun H k _ => tags87h256_successProb_le_validPMax C yHub yGate H k)

/-- **Tight `EpochRatioBound` for `tags-87-h256` at comparison width `B = 2^24`:**
    `C = 10083 / 10000 < 2^0.012` (down from `< 2^0.011`). -/
theorem tags87h256_epochRatioBound_B24 :
    EpochRatioBound (tags87h256Construction C yHub yGate) (2 ^ 24) ((10083 : ℝ≥0∞) / 10000) :=
  epochRatioBound_of_rat_cert (tags87h256Construction C yHub yGate) (by decide)
    tags87h256ValidPMax_nonneg tags87h256ValidPMax_lt_one.le
    (PQSB.tags87H256_twoLevel_ratio_valid_B24_le tags87h256ValidPMax_nonneg le_rfl)
    (fun H k _ => tags87h256_successProb_le_validPMax C yHub yGate H k)

open scoped Classical in
/-- **`ForgerBoundOnKeygen` for `tags-87-h256`** (`tags87h256Alpha < 2^(-86.843)`,
    unconditional over all 18 pubkeys and all 256 sighash bytes). -/
theorem tags87h256_forgerBound
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    ForgerBoundOnKeygen (tags87h256Construction C yHub yGate) tags87h256Alpha :=
  tagH256_forgerBound_of_count .w1a 1 PQSB.Script.tag87H256D C yHub yGate
    PQSB.Script.tag87H256AllKeysNum
    (fun s hsDist G Tg hA => by
      convert PQSB.Script.star9_allkeys_tags87H256_secp C hr hc s hsDist yHub yGate hdiff G Tg hA using 2)

theorem tags87h256_simulatable :
    SimulatableOnKeygen (tags87h256Construction C yHub yGate)
      tags87h256Sim tagsH256Gamma :=
  tagH256_simulatable .w1a 1 PQSB.Script.tag87H256D C yHub yGate
    tags87h256_D_le_59 tags87h256_D_ge_29

theorem tags87h256_script_soundness_bridge {M : Type}
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : TagsH256In → BitVec 256) (pk : TagsH256Pk)
    (chal : M × (BitVec 256 × BitVec 32) → TagsH256Chal) (m : M) (ρ : BitVec 256 × BitVec 32)
    (hz : ∀ k : Fin 10,
      dig .witnessV0 (tags87h256CodeAfterSep pubOfPk padOfPk pk k) 1 = chal (m, ρ) k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tags87h256CodeAfterSep pubOfPk padOfPk pk (Fin.last 9)) v = yHub v)
    (hyGate : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tags87h256CodeAfterSep pubOfPk padOfPk pk i.castSucc) v = yGate i v)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (w : List ByteArray)
    (hacc : PQSB.Script.evalSegwitV0 ops (tags87h256LockScript pubOfPk padOfPk pk) w = true)
    (hhc : TagsH256WitnessHashChainOK C ops H pk w)
    (hbind : ∀ cert, PQSB.Script.TagH256Extracted .w1a ops C dig decodePt
        (fun e => bitVec256ToByteArray (pk e)) (pubOfPk pk) (padOfPk pk)
        PQSB.Script.tag87H256D w cert →
      PQSB.Script.TagH256OpeningBound C G Tg sPool w cert) :
    ∃ (cert : PQSB.Script.TagH256Cert) (g : TagsH256Payload),
      PQSB.IsTagH256Arrangement .w1a 91 G Tg cert.es cert.tags ∧
      tagsH256ExtractPayload .w1a w = some g ∧
      verifyWith (tags87h256Construction C yHub yGate)
        (fun pk' _ z g' => (tags87h256Construction C yHub yGate).check pk' z g')
        H chal pk m ρ g = true :=
  tagH256_script_soundness_bridge .w1a 1 PQSB.Script.tag87H256D C yHub yGate
    PQSB.Script.tag87H256D_limitsValid PQSB.Script.tag87H256D_deadZone_zero_hits
    ops dig decodePt hspec pubOfPk padOfPk hpub hpad H pk chal m ρ hz hyHub hyGate
    G Tg hGcard sPool w hacc hhc hbind

theorem tags87h256_evalSegwit_to_verifyWith {M : Type} {maxLen : Nat}
    (h36 : 36 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : TagsH256In → BitVec 256) (R : BoundedBytes maxLen → Bytes32)
    (pk : TagsH256Pk) (m : M) (s : BitVec 256) (lt : BitVec 32) (w : List ByteArray)
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (hacc : PQSB.Script.evalSegwitV0 ops (tags87h256LockScript pubOfPk padOfPk pk) w = true)
    (hdig : ∀ (k : Fin 10) (v : Fin 256),
      dig .witnessV0 (tags87h256CodeAfterSep pubOfPk padOfPk pk k) v =
        secp256k1ZModReduction.reduce
          (bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
            (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
            R (toMsg m) s lt k v))
    (hhc : TagsH256WitnessHashChainOK C ops H pk w)
    (hdist : nonAllHubGateDistinct9
      (fun k v => bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
        (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
        R (toMsg m) s lt k v) = true) :
    ∃ g, tagsH256ExtractPayload .w1a w = some g ∧
      verifyWith (tags87h256BaseConstruction C)
        (checkOfNonAllSha256 h36 specOfPk hSigBound toMsg (tags87h256CheckOfNonAll C) R)
        H (sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R)
        pk m (s, lt) g = true :=
  tagH256_evalSegwit_to_verifyWith .w1a 1 PQSB.Script.tag87H256D C
    PQSB.Script.tag87H256D_limitsValid PQSB.Script.tag87H256D_deadZone_zero_hits
    h36 specOfPk hht hSigBound toMsg pubOfPk padOfPk hpub hpad H R pk m s lt w
    ops dig decodePt hspec hacc hdig hhc hdist

/-- **Headline Layer-1 Corollary — `tags-87-h256` at `B = 2^28`** (`C = 11372/10000 < 2^0.186`,
    `α < 2^(-86.843)`, 256-bit `hashChainBaseBound256 91`). -/
theorem unforgeable_twoLevel_tags87h256_B28
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87h256Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags87h256Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags87h256Alpha := by
  have h := unforgeable_twoLevel_resources (tags87h256Construction C yHub yGate) BitVec.xor sched
    (2 ^ 28) tags87h256Sim tags87h256Alpha tagsH256Gamma ((11372 : ℝ≥0∞) / 10000)
    (hashChainBaseBound256 91) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags87h256_forgerBound C yHub yGate hr hc hdiff)
    (tags87h256_simulatable C yHub yGate)
    (tags87h256_epochRatioBound_B28 C yHub yGate)
    (fun q B_adv hB => hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh tags87h256_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

theorem unforgeable_twoLevel_tags87h256_B28_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (T Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87h256Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags87h256Construction C yHub yGate) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)) adv ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc ((T + 2 ^ 28 - 1) / 2 ^ 28) (2 ^ 256) + (Qc + 1) * tags87h256Alpha :=
  unforgeable_twoLevel_tags87h256_B28 C yHub yGate hr hc hdiff
    (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

theorem strong_unforgeable_twoLevel_tags87h256_B28
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87h256Construction C yHub yGate) changedLabelRule
        (twoLevelSigner (tags87h256Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError (Qc + 1) E_ep (2 ^ 256) +
      (Qc + 1) * (tags87h256Alpha / (1 - ENNReal.ofReal (PQSB.tags87H256ValidPMax : ℝ))) := by
  have hpMaxLt : ENNReal.ofReal (PQSB.tags87H256ValidPMax : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by exact_mod_cast tags87h256ValidPMax_lt_one)
  have hC := strong_unforgeable_twoLevel (tags87h256Construction C yHub yGate) BitVec.xor sched
    (2 ^ 28) tags87h256Sim tags87h256Alpha tagsH256Gamma ((11372 : ℝ≥0∞) / 10000)
    (ENNReal.ofReal (PQSB.tags87H256ValidPMax : ℝ)) Qc adv
    bitVecXor_isMaskAction hsched
    (tags87h256_forgerBound C yHub yGate hr hc hdiff)
    (tags87h256_simulatable C yHub yGate)
    (tags87h256_epochRatioBound_B28 C yHub yGate)
    (fun H k _ => tags87h256_successProb_le_validPMax C yHub yGate H k)
    hpMaxLt hQc
  have hB1 : Malleable.advantage (tags87h256Construction C yHub yGate).base
      ((tags87h256Construction C yHub yGate).simReduction tags87h256Sim adv) ≤
      hashChainBaseBound256 91 Qh := by
    have hW := (tags87h256Construction C yHub yGate).simReduction_within tags87h256Sim
      adv Qh 0 hQh tags87h256_simBudget
    have hle := hashChain_baseBound256_le tagsH256_bucketSpan_pos (fun _ _ _ => true) (tagsH256Adm .w1a)
      (by decide) (Qh + 0) _ hW
    rw [Nat.add_zero] at hle; exact hle
  have hB2 : Malleable.advantage (tags87h256Construction C yHub yGate).base
      ((tags87h256Construction C yHub yGate).botReduction adv) ≤
      hashChainBaseBound256 91 Qh := by
    change Malleable.advantage (tagsH256Base .w1a) _ ≤ _
    exact hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) Qh _
      ((tags87h256Construction C yHub yGate).botReduction_within adv Qh hQh)
  rw [card_bitVec256] at hC
  exact hC.trans (by gcongr)

/-- **Comparison Layer-1 Corollary — `tags-87-h256` at `B = 2^24`** (`C = 10083/10000 < 2^0.012`,
    `α < 2^(-86.843)`, 256-bit `hashChainBaseBound256 91`). -/
theorem unforgeable_twoLevel_tags87h256_B24
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87h256Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags87h256Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((10083 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags87h256Alpha := by
  have h := unforgeable_twoLevel_resources (tags87h256Construction C yHub yGate) BitVec.xor sched
    (2 ^ 24) tags87h256Sim tags87h256Alpha tagsH256Gamma ((10083 : ℝ≥0∞) / 10000)
    (hashChainBaseBound256 91) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags87h256_forgerBound C yHub yGate hr hc hdiff)
    (tags87h256_simulatable C yHub yGate)
    (tags87h256_epochRatioBound_B24 C yHub yGate)
    (fun q B_adv hB => hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh tags87h256_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

theorem unforgeable_twoLevel_tags87h256_B24_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (T Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87h256Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags87h256Construction C yHub yGate) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 24) locktimeIdx24 T)) adv ≤
      ((10083 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc ((T + 2 ^ 24 - 1) / 2 ^ 24) (2 ^ 256) + (Qc + 1) * tags87h256Alpha :=
  unforgeable_twoLevel_tags87h256_B24 C yHub yGate hr hc hdiff
    (EpochSchedule.capped (by decide : 0 < 2 ^ 24) locktimeIdx24 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

theorem strong_unforgeable_twoLevel_tags87h256_B24
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87h256Construction C yHub yGate) changedLabelRule
        (twoLevelSigner (tags87h256Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((10083 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError (Qc + 1) E_ep (2 ^ 256) +
      (Qc + 1) * (tags87h256Alpha / (1 - ENNReal.ofReal (PQSB.tags87H256ValidPMax : ℝ))) := by
  have hpMaxLt : ENNReal.ofReal (PQSB.tags87H256ValidPMax : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by exact_mod_cast tags87h256ValidPMax_lt_one)
  have hC := strong_unforgeable_twoLevel (tags87h256Construction C yHub yGate) BitVec.xor sched
    (2 ^ 24) tags87h256Sim tags87h256Alpha tagsH256Gamma ((10083 : ℝ≥0∞) / 10000)
    (ENNReal.ofReal (PQSB.tags87H256ValidPMax : ℝ)) Qc adv
    bitVecXor_isMaskAction hsched
    (tags87h256_forgerBound C yHub yGate hr hc hdiff)
    (tags87h256_simulatable C yHub yGate)
    (tags87h256_epochRatioBound_B24 C yHub yGate)
    (fun H k _ => tags87h256_successProb_le_validPMax C yHub yGate H k)
    hpMaxLt hQc
  have hB1 : Malleable.advantage (tags87h256Construction C yHub yGate).base
      ((tags87h256Construction C yHub yGate).simReduction tags87h256Sim adv) ≤
      hashChainBaseBound256 91 Qh := by
    have hW := (tags87h256Construction C yHub yGate).simReduction_within tags87h256Sim
      adv Qh 0 hQh tags87h256_simBudget
    have hle := hashChain_baseBound256_le tagsH256_bucketSpan_pos (fun _ _ _ => true) (tagsH256Adm .w1a)
      (by decide) (Qh + 0) _ hW
    rw [Nat.add_zero] at hle; exact hle
  have hB2 : Malleable.advantage (tags87h256Construction C yHub yGate).base
      ((tags87h256Construction C yHub yGate).botReduction adv) ≤
      hashChainBaseBound256 91 Qh := by
    change Malleable.advantage (tagsH256Base .w1a) _ ≤ _
    exact hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) Qh _
      ((tags87h256Construction C yHub yGate).botReduction_within adv Qh hQh)
  rw [card_bitVec256] at hC
  exact hC.trans (by gcongr)

theorem unforgeable_twoLevel_tags87h256_sha256RO_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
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
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    advSha256TwoLevel (tags87h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87h256CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tagH256_sha256RO_of_ratio .w1a 1 PQSB.Script.tag87H256D C
    tags87h256_D_le_59 tags87h256_D_ge_29
    (fun yH yG hd => tags87h256_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk hE sched (2 ^ 28)
    ((11372 : ℝ≥0∞) / 10000) hsched
    (tags87h256_epochRatioBound_B28 C (fun _ => 0) (fun _ _ => 0)) qH qR adv hb

theorem unforgeable_twoLevel_tags87h256_bitcoin_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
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
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (tags87h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87h256CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    realForgeProb ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags87h256_sha256RO_B28 C hr hc hKdfBound specOfPk hht hseq
      hSigBound toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

theorem unforgeable_twoLevel_tags87h256_sha256RO_B24
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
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
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    advSha256TwoLevel (tags87h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87h256CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((10083 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tagH256_sha256RO_of_ratio .w1a 1 PQSB.Script.tag87H256D C
    tags87h256_D_le_59 tags87h256_D_ge_29
    (fun yH yG hd => tags87h256_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk hE sched (2 ^ 24)
    ((10083 : ℝ≥0∞) / 10000) hsched
    (tags87h256_epochRatioBound_B24 C (fun _ => 0) (fun _ _ => 0)) qH qR adv hb

theorem unforgeable_twoLevel_tags87h256_bitcoin_B24
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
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
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (tags87h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87h256CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    realForgeProb ≤
      ((10083 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags87h256_sha256RO_B24 C hr hc hKdfBound specOfPk hht hseq
      hSigBound toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

theorem unforgeable_fresh_tags87h256_sha256RO
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    advSha256Fresh (tags87h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87h256CheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv ≤
      tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags87h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_fresh_tagH256_sha256RO_gen .w1a 1 PQSB.Script.tag87H256D C
    tags87h256_D_le_59 tags87h256_D_ge_29
    (fun yH yG hd => tags87h256_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk lt₀ hT qH qR adv hb

theorem unforgeable_fresh_tags87h256_bitcoin
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256Fresh (tags87h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags87h256CheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv)) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    realForgeProb ≤
      tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags87h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_fresh_tags87h256_sha256RO C hr hc hKdfBound specOfPk hht hseq
      hSigBound toMsg hmSpk lt₀ hT qH qR adv hb
    gcongr)

theorem unforgeable_twoLevel_tags87h256_concrete_of_ratio
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (B : Nat) (CK : ℝ≥0∞)
    (hsched : ∀ e, sched.size e ≤ B)
    (hratio : EpochRatioBound (tags87h256BaseConstruction C) B CK)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags87h256LockScript pubOfPk padOfPk) (tags87h256CodeAfterSep pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base .w1a).keygen (tagsH256Base .w1a).pk
      (sha256TwoLevelModelSign (tags87h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    let nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      CK * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tagH256_concrete_of_ratio_gen .w1a 1 PQSB.Script.tag87H256D C
    tags87h256_D_le_59 tags87h256_D_ge_29
    PQSB.Script.tag87H256D_limitsValid PQSB.Script.tag87H256D_deadZone_zero_hits
    (fun yH yG hd => tags87h256_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk pubOfPk padOfPk hpub hpad hE sched B CK
    hsched hratio realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

theorem unforgeable_twoLevel_tags87h256_concrete_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags87h256LockScript pubOfPk padOfPk) (tags87h256CodeAfterSep pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base .w1a).keygen (tagsH256Base .w1a).pk
      (sha256TwoLevelModelSign (tags87h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    let nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags87h256_concrete_of_ratio C hr hc hKdfBound specOfPk hht hseq
    hSigBound toMsg hmSpk pubOfPk padOfPk hpub hpad hE sched (2 ^ 28) ((11372 : ℝ≥0∞) / 10000)
    hsched (tags87h256_epochRatioBound_B28 C (fun _ => 0) (fun _ _ => 0))
    realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

theorem unforgeable_twoLevel_tags87h256_concrete_B24
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags87h256LockScript pubOfPk padOfPk) (tags87h256CodeAfterSep pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base .w1a).keygen (tagsH256Base .w1a).pk
      (sha256TwoLevelModelSign (tags87h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    let nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((10083 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags87h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags87h256_concrete_of_ratio C hr hc hKdfBound specOfPk hht hseq
    hSigBound toMsg hmSpk pubOfPk padOfPk hpub hpad hE sched (2 ^ 24) ((10083 : ℝ≥0∞) / 10000)
    hsched (tags87h256_epochRatioBound_B24 C (fun _ => 0) (fun _ _ => 0))
    realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

theorem unforgeable_fresh_tags87h256_concrete
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags87h256LockScript pubOfPk padOfPk) (tags87h256CodeAfterSep pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base .w1a).keygen (tagsH256Base .w1a).pk
      (sha256FreshModelSign (tags87h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (freshLabelAt lt₀) (kdfIdxUInt64 hT))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    let nColl := qR + 3 * T + 2 * 10 * T + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags87h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_fresh_tagH256_concrete_gen .w1a 1 PQSB.Script.tag87H256D C
    tags87h256_D_le_59 tags87h256_D_ge_29
    PQSB.Script.tag87H256D_limitsValid PQSB.Script.tag87H256D_deadZone_zero_hits
    (fun yH yG hd => tags87h256_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk pubOfPk padOfPk hpub hpad lt₀ hT
    realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

/-- Alias exposing `unforgeable_fresh_tags87h256_bitcoin` under the `twoLevel_*_fresh_*`
    naming scheme. -/
abbrev unforgeable_twoLevel_tags87h256_fresh_bitcoin :=
  @unforgeable_fresh_tags87h256_bitcoin

/-- Alias exposing `unforgeable_fresh_tags87h256_concrete` under the `twoLevel_*_fresh_*`
    naming scheme. -/
abbrev unforgeable_twoLevel_tags87h256_fresh_concrete :=
  @unforgeable_fresh_tags87h256_concrete

end Tags87H256

/-! ## 6b. Instantiation 3: **`tags-85-h256`** (`W2-Opt9`, `μ ≤ 4`) (`B = 2^28`, `B = 2^24`, `Fresh`) -/

section Tags85H256

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)
variable (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 9 → Fin 256 → ZMod PQSB.secpQ)

abbrev tags85h256LockScript := tagH256LockScript .w2Opt9 PQSB.Script.tag87H256D
abbrev tags85h256CodeAfterSep := tagH256CodeAfterSep .w2Opt9 PQSB.Script.tag87H256D

noncomputable abbrev tags85h256Construction :=
  tagH256Construction .w2Opt9 4 PQSB.Script.tag87H256D C yHub yGate

noncomputable abbrev tags85h256BaseConstruction :=
  tagH256BaseConstruction .w2Opt9 4 PQSB.Script.tag87H256D C

noncomputable abbrev tags85h256CheckOfNonAll :=
  tagH256CheckOfNonAll PQSB.Script.tag87H256D C

noncomputable abbrev tags85h256Sim :=
  tagH256Sim .w2Opt9 4 PQSB.Script.tag87H256D

theorem tags85h256_simBudget : SimBudget tags85h256Sim 0 :=
  tagH256_simBudget .w2Opt9 4 PQSB.Script.tag87H256D

theorem tags85h256_successProb_le_raw (H : TagsH256In → BitVec 256) (k : TagsH256Key) :
    successProb (tags85h256Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags87H256RawP : ℝ) := by
  have h := tagH256_successProb_le_raw .w2Opt9 4 PQSB.Script.tag87H256D C yHub yGate
    tags87h256_D_le_59 tags87h256_D_ge_29 H k
  unfold PQSB.tags87H256RawP
  rw [← tag87H256D_eq_tags87H256D]
  exact h

theorem tags85h256_successProb_le_pMax (H : TagsH256In → BitVec 256) (k : TagsH256Key) :
    successProb (tags85h256Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags87H256PMax : ℝ) :=
  (tags85h256_successProb_le_raw C yHub yGate H k).trans
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast PQSB.tags87H256RawP_lt_pMax.le))

theorem tags85h256_successProb_le_valid (H : TagsH256In → BitVec 256) (k : TagsH256Key) :
    successProb (tags85h256Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags85H256ValidP : ℝ) := by
  have h := tagH256_successProb_le_valid .w2Opt9 4 PQSB.Script.tag87H256D C yHub yGate
    tags87h256_D_le_59 tags87h256_D_ge_29 H k
  unfold PQSB.tags85H256ValidP PQSB.tags85H256D
  rw [← tag87H256D_eq_tags87H256D]
  exact h

theorem tags85h256_successProb_le_validPMax (H : TagsH256In → BitVec 256) (k : TagsH256Key) :
    successProb (tags85h256Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags85H256ValidPMax : ℝ) :=
  (tags85h256_successProb_le_valid C yHub yGate H k).trans
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast PQSB.tags85H256ValidP_lt_pMax.le))

/-- **Tight `EpochRatioBound` for `tags-85-h256` at shipping width `B = 2^28`:**
    `C = 12133 / 10000 < 2^0.279` (down from `< 2^0.160`). -/
theorem tags85h256_epochRatioBound_B28 :
    EpochRatioBound (tags85h256Construction C yHub yGate) (2 ^ 28) ((12133 : ℝ≥0∞) / 10000) :=
  epochRatioBound_of_rat_cert (tags85h256Construction C yHub yGate) (by decide)
    tags85h256ValidPMax_nonneg tags85h256ValidPMax_lt_one.le
    (PQSB.tags85H256_twoLevel_ratio_valid_B28_le tags85h256ValidPMax_nonneg le_rfl)
    (fun H k _ => tags85h256_successProb_le_validPMax C yHub yGate H k)

/-- **Tight `EpochRatioBound` for `tags-85-h256` at comparison width `B = 2^24`:**
    `C = 10126 / 10000 < 2^0.019` (down from `< 2^0.011`). -/
theorem tags85h256_epochRatioBound_B24 :
    EpochRatioBound (tags85h256Construction C yHub yGate) (2 ^ 24) ((10126 : ℝ≥0∞) / 10000) :=
  epochRatioBound_of_rat_cert (tags85h256Construction C yHub yGate) (by decide)
    tags85h256ValidPMax_nonneg tags85h256ValidPMax_lt_one.le
    (PQSB.tags85H256_twoLevel_ratio_valid_B24_le tags85h256ValidPMax_nonneg le_rfl)
    (fun H k _ => tags85h256_successProb_le_validPMax C yHub yGate H k)

open scoped Classical in
/-- **`ForgerBoundOnKeygen` for `tags-85-h256`** (`tags85h256Alpha < 2^(-84.843)`,
    unconditional over all 18 pubkeys and all 256 sighash bytes). -/
theorem tags85h256_forgerBound
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    ForgerBoundOnKeygen (tags85h256Construction C yHub yGate) tags85h256Alpha :=
  tagH256_forgerBound_of_count .w2Opt9 4 PQSB.Script.tag87H256D C yHub yGate
    PQSB.Script.tag85H256AllKeysNum
    (fun s hsDist G Tg hA => by
      convert PQSB.Script.star9_allkeys_tags85H256_secp C hr hc s hsDist yHub yGate hdiff G Tg hA using 2
      rfl)

theorem tags85h256_simulatable :
    SimulatableOnKeygen (tags85h256Construction C yHub yGate)
      tags85h256Sim tagsH256Gamma :=
  tagH256_simulatable .w2Opt9 4 PQSB.Script.tag87H256D C yHub yGate
    tags87h256_D_le_59 tags87h256_D_ge_29

theorem tags85h256_script_soundness_bridge {M : Type}
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : TagsH256In → BitVec 256) (pk : TagsH256Pk)
    (chal : M × (BitVec 256 × BitVec 32) → TagsH256Chal) (m : M) (ρ : BitVec 256 × BitVec 32)
    (hz : ∀ k : Fin 10,
      dig .witnessV0 (tags85h256CodeAfterSep pubOfPk padOfPk pk k) 1 = chal (m, ρ) k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tags85h256CodeAfterSep pubOfPk padOfPk pk (Fin.last 9)) v = yHub v)
    (hyGate : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tags85h256CodeAfterSep pubOfPk padOfPk pk i.castSucc) v = yGate i v)
    (G Tg : Finset (Fin 91)) (hGcard : G.card = 9)
    (sPool : Fin 91 → ZMod PQSB.secpQ)
    (w : List ByteArray)
    (hacc : PQSB.Script.evalSegwitV0 ops (tags85h256LockScript pubOfPk padOfPk pk) w = true)
    (hhc : TagsH256WitnessHashChainOK C ops H pk w)
    (hbind : ∀ cert, PQSB.Script.TagH256Extracted .w2Opt9 ops C dig decodePt
        (fun e => bitVec256ToByteArray (pk e)) (pubOfPk pk) (padOfPk pk)
        PQSB.Script.tag87H256D w cert →
      PQSB.Script.TagH256OpeningBound C G Tg sPool w cert) :
    ∃ (cert : PQSB.Script.TagH256Cert) (g : TagsH256Payload),
      PQSB.IsTagH256Arrangement .w2Opt9 91 G Tg cert.es cert.tags ∧
      tagsH256ExtractPayload .w2Opt9 w = some g ∧
      verifyWith (tags85h256Construction C yHub yGate)
        (fun pk' _ z g' => (tags85h256Construction C yHub yGate).check pk' z g')
        H chal pk m ρ g = true :=
  tagH256_script_soundness_bridge .w2Opt9 4 PQSB.Script.tag87H256D C yHub yGate
    PQSB.Script.tag87H256D_limitsValid PQSB.Script.tag87H256D_deadZone_zero_hits
    ops dig decodePt hspec pubOfPk padOfPk hpub hpad H pk chal m ρ hz hyHub hyGate
    G Tg hGcard sPool w hacc hhc hbind

theorem tags85h256_evalSegwit_to_verifyWith {M : Type} {maxLen : Nat}
    (h36 : 36 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : TagsH256In → BitVec 256) (R : BoundedBytes maxLen → Bytes32)
    (pk : TagsH256Pk) (m : M) (s : BitVec 256) (lt : BitVec 32) (w : List ByteArray)
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (hacc : PQSB.Script.evalSegwitV0 ops (tags85h256LockScript pubOfPk padOfPk pk) w = true)
    (hdig : ∀ (k : Fin 10) (v : Fin 256),
      dig .witnessV0 (tags85h256CodeAfterSep pubOfPk padOfPk pk k) v =
        secp256k1ZModReduction.reduce
          (bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
            (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
            R (toMsg m) s lt k v))
    (hhc : TagsH256WitnessHashChainOK C ops H pk w)
    (hdist : nonAllHubGateDistinct9
      (fun k v => bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
        (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
        R (toMsg m) s lt k v) = true) :
    ∃ g, tagsH256ExtractPayload .w2Opt9 w = some g ∧
      verifyWith (tags85h256BaseConstruction C)
        (checkOfNonAllSha256 h36 specOfPk hSigBound toMsg (tags85h256CheckOfNonAll C) R)
        H (sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R)
        pk m (s, lt) g = true :=
  tagH256_evalSegwit_to_verifyWith .w2Opt9 4 PQSB.Script.tag87H256D C
    PQSB.Script.tag87H256D_limitsValid PQSB.Script.tag87H256D_deadZone_zero_hits
    h36 specOfPk hht hSigBound toMsg pubOfPk padOfPk hpub hpad H R pk m s lt w
    ops dig decodePt hspec hacc hdig hhc hdist

/-- **Headline Layer-1 Corollary — `tags-85-h256` at `B = 2^28`** (`C = 12133/10000 < 2^0.279`,
    `α < 2^(-84.843)`, 256-bit `hashChainBaseBound256 91`). -/
theorem unforgeable_twoLevel_tags85h256_B28
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags85h256Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags85h256Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((12133 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags85h256Alpha := by
  have h := unforgeable_twoLevel_resources (tags85h256Construction C yHub yGate) BitVec.xor sched
    (2 ^ 28) tags85h256Sim tags85h256Alpha tagsH256Gamma ((12133 : ℝ≥0∞) / 10000)
    (hashChainBaseBound256 91) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags85h256_forgerBound C yHub yGate hr hc hdiff)
    (tags85h256_simulatable C yHub yGate)
    (tags85h256_epochRatioBound_B28 C yHub yGate)
    (fun q B_adv hB => hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh tags85h256_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

theorem unforgeable_twoLevel_tags85h256_B28_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (T Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags85h256Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags85h256Construction C yHub yGate) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)) adv ≤
      ((12133 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc ((T + 2 ^ 28 - 1) / 2 ^ 28) (2 ^ 256) + (Qc + 1) * tags85h256Alpha :=
  unforgeable_twoLevel_tags85h256_B28 C yHub yGate hr hc hdiff
    (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

theorem strong_unforgeable_twoLevel_tags85h256_B28
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags85h256Construction C yHub yGate) changedLabelRule
        (twoLevelSigner (tags85h256Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((12133 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError (Qc + 1) E_ep (2 ^ 256) +
      (Qc + 1) * (tags85h256Alpha / (1 - ENNReal.ofReal (PQSB.tags85H256ValidPMax : ℝ))) := by
  have hpMaxLt : ENNReal.ofReal (PQSB.tags85H256ValidPMax : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by exact_mod_cast tags85h256ValidPMax_lt_one)
  have hC := strong_unforgeable_twoLevel (tags85h256Construction C yHub yGate) BitVec.xor sched
    (2 ^ 28) tags85h256Sim tags85h256Alpha tagsH256Gamma ((12133 : ℝ≥0∞) / 10000)
    (ENNReal.ofReal (PQSB.tags85H256ValidPMax : ℝ)) Qc adv
    bitVecXor_isMaskAction hsched
    (tags85h256_forgerBound C yHub yGate hr hc hdiff)
    (tags85h256_simulatable C yHub yGate)
    (tags85h256_epochRatioBound_B28 C yHub yGate)
    (fun H k _ => tags85h256_successProb_le_validPMax C yHub yGate H k)
    hpMaxLt hQc
  have hB1 : Malleable.advantage (tags85h256Construction C yHub yGate).base
      ((tags85h256Construction C yHub yGate).simReduction tags85h256Sim adv) ≤
      hashChainBaseBound256 91 Qh := by
    have hW := (tags85h256Construction C yHub yGate).simReduction_within tags85h256Sim
      adv Qh 0 hQh tags85h256_simBudget
    have hle := hashChain_baseBound256_le tagsH256_bucketSpan_pos (fun _ _ _ => true) (tagsH256Adm .w2Opt9)
      (by decide) (Qh + 0) _ hW
    rw [Nat.add_zero] at hle; exact hle
  have hB2 : Malleable.advantage (tags85h256Construction C yHub yGate).base
      ((tags85h256Construction C yHub yGate).botReduction adv) ≤
      hashChainBaseBound256 91 Qh := by
    change Malleable.advantage (tagsH256Base .w2Opt9) _ ≤ _
    exact hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) Qh _
      ((tags85h256Construction C yHub yGate).botReduction_within adv Qh hQh)
  rw [card_bitVec256] at hC
  exact hC.trans (by gcongr)

/-- **Comparison Layer-1 Corollary — `tags-85-h256` at `B = 2^24`** (`C = 10126/10000 < 2^0.019`,
    `α < 2^(-84.843)`, 256-bit `hashChainBaseBound256 91`). -/
theorem unforgeable_twoLevel_tags85h256_B24
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags85h256Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags85h256Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((10126 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags85h256Alpha := by
  have h := unforgeable_twoLevel_resources (tags85h256Construction C yHub yGate) BitVec.xor sched
    (2 ^ 24) tags85h256Sim tags85h256Alpha tagsH256Gamma ((10126 : ℝ≥0∞) / 10000)
    (hashChainBaseBound256 91) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags85h256_forgerBound C yHub yGate hr hc hdiff)
    (tags85h256_simulatable C yHub yGate)
    (tags85h256_epochRatioBound_B24 C yHub yGate)
    (fun q B_adv hB => hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh tags85h256_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

theorem unforgeable_twoLevel_tags85h256_B24_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (T Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags85h256Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags85h256Construction C yHub yGate) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 24) locktimeIdx24 T)) adv ≤
      ((10126 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc ((T + 2 ^ 24 - 1) / 2 ^ 24) (2 ^ 256) + (Qc + 1) * tags85h256Alpha :=
  unforgeable_twoLevel_tags85h256_B24 C yHub yGate hr hc hdiff
    (EpochSchedule.capped (by decide : 0 < 2 ^ 24) locktimeIdx24 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

theorem strong_unforgeable_twoLevel_tags85h256_B24
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256Chal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags85h256Construction C yHub yGate) changedLabelRule
        (twoLevelSigner (tags85h256Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((10126 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError (Qc + 1) E_ep (2 ^ 256) +
      (Qc + 1) * (tags85h256Alpha / (1 - ENNReal.ofReal (PQSB.tags85H256ValidPMax : ℝ))) := by
  have hpMaxLt : ENNReal.ofReal (PQSB.tags85H256ValidPMax : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by exact_mod_cast tags85h256ValidPMax_lt_one)
  have hC := strong_unforgeable_twoLevel (tags85h256Construction C yHub yGate) BitVec.xor sched
    (2 ^ 24) tags85h256Sim tags85h256Alpha tagsH256Gamma ((10126 : ℝ≥0∞) / 10000)
    (ENNReal.ofReal (PQSB.tags85H256ValidPMax : ℝ)) Qc adv
    bitVecXor_isMaskAction hsched
    (tags85h256_forgerBound C yHub yGate hr hc hdiff)
    (tags85h256_simulatable C yHub yGate)
    (tags85h256_epochRatioBound_B24 C yHub yGate)
    (fun H k _ => tags85h256_successProb_le_validPMax C yHub yGate H k)
    hpMaxLt hQc
  have hB1 : Malleable.advantage (tags85h256Construction C yHub yGate).base
      ((tags85h256Construction C yHub yGate).simReduction tags85h256Sim adv) ≤
      hashChainBaseBound256 91 Qh := by
    have hW := (tags85h256Construction C yHub yGate).simReduction_within tags85h256Sim
      adv Qh 0 hQh tags85h256_simBudget
    have hle := hashChain_baseBound256_le tagsH256_bucketSpan_pos (fun _ _ _ => true) (tagsH256Adm .w2Opt9)
      (by decide) (Qh + 0) _ hW
    rw [Nat.add_zero] at hle; exact hle
  have hB2 : Malleable.advantage (tags85h256Construction C yHub yGate).base
      ((tags85h256Construction C yHub yGate).botReduction adv) ≤
      hashChainBaseBound256 91 Qh := by
    change Malleable.advantage (tagsH256Base .w2Opt9) _ ≤ _
    exact hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) Qh _
      ((tags85h256Construction C yHub yGate).botReduction_within adv Qh hQh)
  rw [card_bitVec256] at hC
  exact hC.trans (by gcongr)

theorem unforgeable_twoLevel_tags85h256_sha256RO_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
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
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    advSha256TwoLevel (tags85h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags85h256CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((12133 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags85h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tagH256_sha256RO_of_ratio .w2Opt9 4 PQSB.Script.tag87H256D C
    tags87h256_D_le_59 tags87h256_D_ge_29
    (fun yH yG hd => tags85h256_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk hE sched (2 ^ 28)
    ((12133 : ℝ≥0∞) / 10000) hsched
    (tags85h256_epochRatioBound_B28 C (fun _ => 0) (fun _ _ => 0)) qH qR adv hb

theorem unforgeable_twoLevel_tags85h256_bitcoin_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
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
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (tags85h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags85h256CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    realForgeProb ≤
      ((12133 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags85h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags85h256_sha256RO_B28 C hr hc hKdfBound specOfPk hht hseq
      hSigBound toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

theorem unforgeable_twoLevel_tags85h256_sha256RO_B24
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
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
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    advSha256TwoLevel (tags85h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags85h256CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((10126 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags85h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tagH256_sha256RO_of_ratio .w2Opt9 4 PQSB.Script.tag87H256D C
    tags87h256_D_le_59 tags87h256_D_ge_29
    (fun yH yG hd => tags85h256_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk hE sched (2 ^ 24)
    ((10126 : ℝ≥0∞) / 10000) hsched
    (tags85h256_epochRatioBound_B24 C (fun _ => 0) (fun _ _ => 0)) qH qR adv hb

theorem unforgeable_twoLevel_tags85h256_bitcoin_B24
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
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
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (tags85h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags85h256CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    realForgeProb ≤
      ((10126 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags85h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags85h256_sha256RO_B24 C hr hc hKdfBound specOfPk hht hseq
      hSigBound toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

theorem unforgeable_fresh_tags85h256_sha256RO
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    advSha256Fresh (tags85h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags85h256CheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv ≤
      tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags85h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_fresh_tagH256_sha256RO_gen .w2Opt9 4 PQSB.Script.tag87H256D C
    tags87h256_D_le_59 tags87h256_D_ge_29
    (fun yH yG hd => tags85h256_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk lt₀ hT qH qR adv hb

theorem unforgeable_fresh_tags85h256_bitcoin
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256) (BitVec 32)
      TagsH256Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256Fresh (tags85h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags85h256CheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv)) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    realForgeProb ≤
      tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags85h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_fresh_tags85h256_sha256RO C hr hc hKdfBound specOfPk hht hseq
      hSigBound toMsg hmSpk lt₀ hT qH qR adv hb
    gcongr)

theorem unforgeable_twoLevel_tags85h256_concrete_of_ratio
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (B : Nat) (CK : ℝ≥0∞)
    (hsched : ∀ e, sched.size e ≤ B)
    (hratio : EpochRatioBound (tags85h256BaseConstruction C) B CK)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags85h256LockScript pubOfPk padOfPk) (tags85h256CodeAfterSep pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base .w2Opt9).keygen (tagsH256Base .w2Opt9).pk
      (sha256TwoLevelModelSign (tags85h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    let nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      CK * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags85h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tagH256_concrete_of_ratio_gen .w2Opt9 4 PQSB.Script.tag87H256D C
    tags87h256_D_le_59 tags87h256_D_ge_29
    PQSB.Script.tag87H256D_limitsValid PQSB.Script.tag87H256D_deadZone_zero_hits
    (fun yH yG hd => tags85h256_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk pubOfPk padOfPk hpub hpad hE sched B CK
    hsched hratio realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

theorem unforgeable_twoLevel_tags85h256_concrete_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags85h256LockScript pubOfPk padOfPk) (tags85h256CodeAfterSep pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base .w2Opt9).keygen (tagsH256Base .w2Opt9).pk
      (sha256TwoLevelModelSign (tags85h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    let nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((12133 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags85h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags85h256_concrete_of_ratio C hr hc hKdfBound specOfPk hht hseq
    hSigBound toMsg hmSpk pubOfPk padOfPk hpub hpad hE sched (2 ^ 28) ((12133 : ℝ≥0∞) / 10000)
    hsched (tags85h256_epochRatioBound_B28 C (fun _ => 0) (fun _ _ => 0))
    realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

theorem unforgeable_twoLevel_tags85h256_concrete_B24
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags85h256LockScript pubOfPk padOfPk) (tags85h256CodeAfterSep pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base .w2Opt9).keygen (tagsH256Base .w2Opt9).pk
      (sha256TwoLevelModelSign (tags85h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    let nColl := qR + 4 * E_ep + 2 * 10 * sched.totalTries + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((10126 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags85h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags85h256_concrete_of_ratio C hr hc hKdfBound specOfPk hht hseq
    hSigBound toMsg hmSpk pubOfPk padOfPk hpub hpad hE sched (2 ^ 24) ((10126 : ℝ≥0∞) / 10000)
    hsched (tags85h256_epochRatioBound_B24 C (fun _ => 0) (fun _ _ => 0))
    realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

theorem unforgeable_fresh_tags85h256_concrete
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : TagsH256Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (pubOfPk padOfPk : TagsH256Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (realKeygen : (TagsH256In → BitVec 256) → ProbComp TagsH256Key)
    (realPk : TagsH256Key → TagsH256Pk)
    (realSign : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) →
      TagsH256Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (TagsH256In → BitVec 256) → (BoundedBytes maxLen → Bytes32) → TagsH256Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : TagsH256Pk → M → (BitVec 256 × BitVec 32) → TagsH256Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags85h256LockScript pubOfPk padOfPk) (tags85h256CodeAfterSep pubOfPk padOfPk)
      (TagsH256WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation (tagsH256Base .w2Opt9).keygen (tagsH256Base .w2Opt9).pk
      (sha256FreshModelSign (tags85h256BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (freshLabelAt lt₀) (kdfIdxUInt64 hT))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary TagsH256In (BitVec 256) TagsH256Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    let nColl := qR + 3 * T + 2 * 10 * T + 512 * 10 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      tagsH256Gamma * hashChainBaseBound256 91 qH +
      hashChainBaseBound256 91 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags85h256Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_fresh_tagH256_concrete_gen .w2Opt9 4 PQSB.Script.tag87H256D C
    tags87h256_D_le_59 tags87h256_D_ge_29
    PQSB.Script.tag87H256D_limitsValid PQSB.Script.tag87H256D_deadZone_zero_hits
    (fun yH yG hd => tags85h256_forgerBound C yH yG hr hc hd)
    hKdfBound specOfPk hht hseq hSigBound toMsg hmSpk pubOfPk padOfPk hpub hpad lt₀ hT
    realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

/-- Alias exposing `unforgeable_fresh_tags85h256_bitcoin` under the `twoLevel_*_fresh_*`
    naming scheme. -/
abbrev unforgeable_twoLevel_tags85h256_fresh_bitcoin :=
  @unforgeable_fresh_tags85h256_bitcoin

/-- Alias exposing `unforgeable_fresh_tags85h256_concrete` under the `twoLevel_*_fresh_*`
    naming scheme. -/
abbrev unforgeable_twoLevel_tags85h256_fresh_concrete :=
  @unforgeable_fresh_tags85h256_concrete

end Tags85H256

/-! ## 7. RO-Averaged Unconditional All-18-Key Bounds (Zero `hdiff`, `< 2^(-78.9994)` & `< 2^(-86.9993)`) -/

abbrev TagsH256YGate := Fin 9 → Fin 256 → ZMod PQSB.secpQ
abbrev TagsH256ROChal := TagsH256Chal × TagsH256YGate

section ROAveragedH256

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)
variable (yHub : Fin 256 → ZMod PQSB.secpQ)

noncomputable def tagH256ROConstruction (tsched : PQSB.TagH256Schedule) (muCap : ℕ) (limits : Fin 9 → ℕ) :
    Construction TagsH256In (BitVec 256) TagsH256Key TagsH256Pk TagsH256Sel TagsH256Val 13
      TagsH256ROChal TagsH256Payload :=
  roLiftConstruction (tagH256Construction tsched muCap limits C yHub (fun _ _ => 0))
    (fun yGate => tagH256Check limits C yHub yGate)

noncomputable def tagH256ROSim (tsched : PQSB.TagH256Schedule) (muCap : ℕ) [NeZero muCap] (limits : Fin 9 → ℕ)
    [∀ i : Fin 9, SampleableType (TagH256Ann limits i)] :
    Simulator TagsH256In (BitVec 256) TagsH256Pk TagsH256Sel TagsH256Val 13
      TagsH256Payload TagsH256ROChal :=
  roLiftSim TagsH256YGate (tagH256Sim tsched muCap limits)

theorem tagH256_ro_simBudget (tsched : PQSB.TagH256Schedule) (muCap : ℕ) [NeZero muCap] (limits : Fin 9 → ℕ)
    [∀ i : Fin 9, SampleableType (TagH256Ann limits i)] :
    SimBudget (tagH256ROSim tsched muCap limits) 0 :=
  roLift_simBudget TagsH256YGate (tagH256_simBudget tsched muCap limits)

theorem tagH256_ro_simulatable (tsched : PQSB.TagH256Schedule) (muCap : ℕ) [NeZero muCap] (limits : Fin 9 → ℕ)
    [∀ i : Fin 9, SampleableType (TagH256Ann limits i)]
    [∀ i : Fin 9, Nonempty (TagH256Ann limits i)]
    (hD59 : ∀ i, limits i ≤ 59) (hD29 : ∀ i, 29 ≤ limits i) :
    SimulatableOnKeygen (tagH256ROConstruction C yHub tsched muCap limits) (tagH256ROSim tsched muCap limits) tagsH256Gamma :=
  roLift_simulatable _ _ (tagH256_simulatable tsched muCap limits C yHub (fun _ _ => 0) hD59 hD29)

open scoped Classical in
/-- Generic RO-averaged `ForgerBoundOnKeygen` for `tagH256` from any secp256k1 RO-averaged count
    bound `N_ro * (secpQ ^ 255) ^ 9` (ZERO `hdiff` hypothesis). -/
theorem tagH256_ro_forgerBound_of_count (tsched : PQSB.TagH256Schedule) (muCap : ℕ) (limits : Fin 9 → ℕ) (N_ro : ℕ)
    (hcntRO : ∀ (s : Fin 91 → ZMod PQSB.secpQ),
      (∀ a b : Fin 91, a ≠ b → s a ≠ s b ∧ s a ≠ -s b) →
      ∀ (G Tg : Finset (Fin 91)), PQSB.tagH256ArrangementCount tsched 91 G Tg ≤ muCap →
      (univ.filter (PQSB.Script.StarH256AllKeysROEvent tsched C limits s yHub G Tg)).card ≤
        N_ro * (PQSB.secpQ ^ 255) ^ 9) :
    ForgerBoundOnKeygen (tagH256ROConstruction C yHub tsched muCap limits)
      ((N_ro : ℝ≥0∞) / ((PQSB.secpQ ^ 19 : ℕ) : ℝ≥0∞)) := by
  classical
  intro H k hk g₀ ⟨w₀, hw₀⟩
  simp only [tagH256ROConstruction, roLiftConstruction, tagH256Construction, tagH256Search] at hw₀
  split_ifs at hw₀ with hok
  cases Option.some.inj hw₀
  obtain ⟨hinjPk, hExists⟩ := hok
  set es₀ : Fin 9 → Fin 91 := hExists.choose
  have hes₀ : es₀ ∈ (tagsH256Rel tsched muCap) := hExists.choose_spec.1
  obtain ⟨hacc₀, hA₀⟩ := tagsH256TagsOf_spec (mem_tagsH256Rel.mp hes₀)
  set ts₀ : Fin 4 → Fin 91 := (tagsH256TagsOf tsched muCap) es₀
  set G₀ : Finset (Fin 91) := univ.image es₀
  set Tg₀ : Finset (Fin 91) := univ.image ts₀
  have hG₀_card : G₀.card = 9 := PQSB.card_gates_of_tagH256Accepts hacc₀
  have hk_parts : k.1 ∈ support (bucketedSecrets 91) ∧ k.2 = HashChain.commit H k.1 := by
    simp only [GeneratedKey, tagH256ROConstruction, roLiftConstruction, tagH256Construction,
      tagsH256Base, HashChain.keygen_eq, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    exact ⟨hx, rfl⟩
  have hinjCom : Function.Injective (HashChain.commit H k.1) := hk_parts.2 ▸ hinjPk
  have hsSep : IsSeparated 91 k.1 :=
    mem_support_bucketedSecrets_isSeparated tagsH256_bucketSpan_pos hk_parts.1
  have hsDist := isSeparated_distinct hsSep
  set τ₀ := (tagH256ROConstruction C yHub tsched muCap limits).full (mkTagsH256Payload H k es₀ ts₀)
  have hτ0 : ∀ j e v, τ₀ j = some ((e, 0), v) →
      e ∈ G₀ ∧ v = HashChain.honestVal H k.1 e 0 := by
    intro j e v hj
    simp only [τ₀, Construction.full, tagH256ROConstruction, roLiftConstruction,
      tagH256Construction, tagsH256BaseOf, tagsH256SelOf, mkTagsH256Payload,
      Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨⟨rfl, -⟩, rfl⟩ := hj
      exact ⟨mem_image_of_mem es₀ (mem_univ _), rfl⟩
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      exact absurd (congrArg Prod.snd hj.1) hne
  have hτAll : ∀ j m v, τ₀ j = some (m, v) →
      m.1 ∈ G₀ ∪ Tg₀ ∧ v = HashChain.honestVal H k.1 m.1 m.2 := by
    intro j m v hj
    simp only [τ₀, Construction.full, tagH256ROConstruction, roLiftConstruction,
      tagH256Construction, tagsH256BaseOf, tagsH256SelOf, mkTagsH256Payload,
      Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_left _ (mem_image_of_mem es₀ (mem_univ _)), rfl⟩
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_right _ (mem_image_of_mem ts₀ (mem_univ _)), rfl⟩
  have hsub : ∀ p : TagsH256ROChal,
      (∃ g : TagsH256Payload,
        (tagH256ROConstruction C yHub tsched muCap limits).check
            ((tagH256ROConstruction C yHub tsched muCap limits).base.pk k) p g = true ∧
        (tagH256ROConstruction C yHub tsched muCap limits).base.verify H
            ((tagH256ROConstruction C yHub tsched muCap limits).base.pk k)
            ((tagH256ROConstruction C yHub tsched muCap limits).baseOf g).1
            ((tagH256ROConstruction C yHub tsched muCap limits).baseOf g).2 = true ∧
        (tagH256ROConstruction C yHub tsched muCap limits).baseOf g ∈
          (tagH256ROConstruction C yHub tsched muCap limits).base.mall H
            ((tagH256ROConstruction C yHub tsched muCap limits).base.pk k) τ₀) →
      PQSB.Script.StarH256AllKeysROEvent tsched C limits k.1 yHub G₀ Tg₀ p := by
    rintro ⟨z, yGate⟩ ⟨g, hchk, hver, hmall⟩
    have hchkP : PQSB.Script.StarH256AllKeysForF C limits g.sVals yHub yGate id z :=
      (Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))).mp hchk
    have hder : ∀ i : Fin 13,
        HashChain.Derivable' H τ₀ ((tagsH256BaseOf g).1 i).2 ((tagsH256BaseOf g).2 i) := hmall.2
    have hvf : (tagsH256Base tsched).verify H (HashChain.commit H k.1)
        (tagsH256BaseOf g).1 (tagsH256BaseOf g).2 = true := by
      have hpk_eq : (tagH256ROConstruction C yHub tsched muCap limits).base.pk k =
          HashChain.commit H k.1 := hk_parts.2
      rw [← hpk_eq]; exact hver
    obtain ⟨hadm, hopen⟩ := (HashChain.verify_iff (V := BitVec 256) (secrets := bucketedSecrets 91)
      (allowed := fun _ _ _ => true) (adm := (tagsH256Adm tsched)) (ht := by decide)
      H (HashChain.commit H k.1) (tagsH256BaseOf g).1 (tagsH256BaseOf g).2).mp hvf
    simp only [tagsH256Adm, decide_eq_true_eq] at hadm
    have hacc : PQSB.TagH256Accepts tsched 91 g.es g.ts := by
      have h1 : (fun i : Fin 9 => ((tagsH256BaseOf g).1 ⟨i.val, by omega⟩).1) = g.es := by
        funext i; simp [tagsH256BaseOf, tagsH256SelOf, i.isLt]
      have h2 : (fun k : Fin 4 => ((tagsH256BaseOf g).1 ⟨9 + k.val, by omega⟩).1) = g.ts := by
        funext k
        have hnk : ¬ 9 + k.val < 9 := by omega
        simp [tagsH256BaseOf, tagsH256SelOf, hnk]
      rw [h1, h2] at hadm
      exact hadm.2.2
    have hgate : ∀ i : Fin 9, g.es i ∈ G₀ ∧ g.sVals i = k.1 (g.es i) := by
      intro i
      let idx : Fin 13 := ⟨i.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hsel : (tagsH256BaseOf g).1 idx = (g.es i, 0) := by
        simp [tagsH256BaseOf, tagsH256SelOf, idx, i.isLt]
      have hval : (tagsH256BaseOf g).2 idx = .inl (g.sVals i) := by
        simp [tagsH256BaseOf, idx, i.isLt]
      rw [hsel, hval] at ho hd
      obtain ⟨heG, hsEq⟩ := mall_extract_depth0_256 H k.1 hinjCom τ₀ G₀ hτ0 ho hd
      exact ⟨heG, Sum.inl.inj hsEq⟩
    have htags : ∀ j : Fin 4, g.ts j ∈ G₀ ∪ Tg₀ := by
      intro j
      let idx : Fin 13 := ⟨9 + j.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hnlt : ¬ 9 + j.val < 9 := by omega
      have hsel : (tagsH256BaseOf g).1 idx = (g.ts j, 1) := by
        simp [tagsH256BaseOf, tagsH256SelOf, idx, hnlt]
      have hval : (tagsH256BaseOf g).2 idx = .inr (g.tVals j) := by
        simp [tagsH256BaseOf, idx, hnlt]
      rw [hsel, hval] at ho hd
      exact mall_extract_depth1_256 H k.1 hinjCom τ₀ G₀ Tg₀ hτAll ho hd
    have hinj_es : Function.Injective g.es := PQSB.injective_of_tagH256Accepts hacc
    have hinj_ts : Function.Injective g.ts := PQSB.injective_tags_of_tagH256Accepts hacc
    have himg_es : univ.image g.es = G₀ := by
      apply eq_of_subset_of_card_le
      · intro a ha; obtain ⟨i, -, rfl⟩ := mem_image.mp ha; exact (hgate i).1
      · rw [card_image_of_injective _ hinj_es, card_univ, Fintype.card_fin, hG₀_card]
    have harr : PQSB.IsTagH256Arrangement tsched 91 G₀ Tg₀ g.es g.ts :=
      (PQSB.isTagH256Arrangement_iff_union g.es g.ts).mpr
        ⟨hinj_es, himg_es, hinj_ts, htags, hacc⟩
    exact ⟨g.es, g.ts, harr,
      (starH256AllKeysForF_comp_h256 limits C yHub yGate _ g.es g.sVals (fun i => (hgate i).2) z).mp hchkP⟩
  refine (prEvent_mono _ _ _ hsub).trans ?_
  rw [SampleableType.prEvent_uniformSample]
  have hden : Fintype.card TagsH256ROChal = PQSB.secpQ ^ 19 * (PQSB.secpQ ^ 255) ^ 9 := by
    simp only [TagsH256ROChal, TagsH256Chal, TagsH256YGate, Fintype.card_prod,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  rw [hden]
  have hcnt := hcntRO k.1 hsDist G₀ Tg₀ hA₀
  have hcnt' : (univ.filter (PQSB.Script.StarH256AllKeysROEvent tsched C limits k.1 yHub G₀ Tg₀)).card ≤
      N_ro * (PQSB.secpQ ^ 255) ^ 9 := by
    convert hcnt using 2
  have hfac_ne0 : (((PQSB.secpQ ^ 255) ^ 9 : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_pos (pow_pos PQSB.secpQ_pos 255) 9).ne'
  have hfac_top : (((PQSB.secpQ ^ 255) ^ 9 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ((univ.filter (PQSB.Script.StarH256AllKeysROEvent tsched C limits k.1 yHub G₀ Tg₀)).card : ℝ≥0∞) /
        ((PQSB.secpQ ^ 19 * (PQSB.secpQ ^ 255) ^ 9 : ℕ) : ℝ≥0∞)
      ≤ ((N_ro * (PQSB.secpQ ^ 255) ^ 9 : ℕ) : ℝ≥0∞) /
          ((PQSB.secpQ ^ 19 * (PQSB.secpQ ^ 255) ^ 9 : ℕ) : ℝ≥0∞) :=
        ENNReal.div_le_div_right (by exact_mod_cast hcnt') _
    _ = (N_ro : ℝ≥0∞) / ((PQSB.secpQ ^ 19 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_right _ _ hfac_ne0 hfac_top]

noncomputable abbrev tags79h256turboROConstruction :=
  tagH256ROConstruction C yHub .w1a 1 PQSB.Script.tag79TurboD

noncomputable abbrev tags79h256turboROSim :=
  tagH256ROSim .w1a 1 PQSB.Script.tag79TurboD

open scoped Classical in
theorem tags79h256turbo_ro_forgerBound
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ) :
    ForgerBoundOnKeygen (tags79h256turboROConstruction C yHub) tags79h256turboAlphaRO :=
  tagH256_ro_forgerBound_of_count C yHub .w1a 1 PQSB.Script.tag79TurboD PQSB.Script.tag79TurboAllKeysRONum
    (fun s hsDist G Tg hA => by
      convert PQSB.Script.star9_allkeys_tags79Turbo_ro_secp C hr hc s hsDist yHub G Tg hA using 2)

/-- **RO-Averaged Headline Layer-1 Corollary — `tags-79-h256-turbo` at `B = 2^20`**
    (ZERO `hdiff`, `< 2^(-78.9994)` all-18-key bound, `C = 11372 / 10000 < 2^0.186`). -/
theorem unforgeable_twoLevel_tags79h256turbo_ro_B20
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 20)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256ROChal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags79h256turboROConstruction C yHub) changedMessageRule
        (twoLevelSigner (tags79h256turboROConstruction C yHub) BitVec.xor sched) adv ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags79h256turboAlphaRO := by
  have h := unforgeable_twoLevel_resources (tags79h256turboROConstruction C yHub) BitVec.xor sched
    (2 ^ 20) tags79h256turboROSim tags79h256turboAlphaRO tagsH256Gamma ((11372 : ℝ≥0∞) / 10000)
    (hashChainBaseBound256 91) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags79h256turbo_ro_forgerBound C yHub hr hc)
    (tagH256_ro_simulatable C yHub .w1a 1 PQSB.Script.tag79TurboD tags79Turbo_D_le_59 tags79Turbo_D_ge_29)
    (roLift_epochRatioBound _ _ (tags79h256turbo_epochRatioBound_B20 C yHub (fun _ _ => 0)))
    (fun q B_adv hB => hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh (tagH256_ro_simBudget .w1a 1 PQSB.Script.tag79TurboD)
  simpa only [Nat.add_zero, card_bitVec256] using h

/-- **RO-Averaged Headline Layer-1 Corollary — `tags-79-h256-turbo` at `B = 2^21` (`EpochWidth::Bits21`)**
    (ZERO `hdiff`, `< 2^(-78.9994)` all-18-key bound, `C = 12858 / 10000 < 2^0.363 < 2^0.25`). -/
theorem unforgeable_twoLevel_tags79h256turbo_ro_B21
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 21)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256ROChal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags79h256turboROConstruction C yHub) changedMessageRule
        (twoLevelSigner (tags79h256turboROConstruction C yHub) BitVec.xor sched) adv ≤
      ((12858 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags79h256turboAlphaRO := by
  have h := unforgeable_twoLevel_resources (tags79h256turboROConstruction C yHub) BitVec.xor sched
    (2 ^ 21) tags79h256turboROSim tags79h256turboAlphaRO tagsH256Gamma ((12858 : ℝ≥0∞) / 10000)
    (hashChainBaseBound256 91) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags79h256turbo_ro_forgerBound C yHub hr hc)
    (tagH256_ro_simulatable C yHub .w1a 1 PQSB.Script.tag79TurboD tags79Turbo_D_le_59 tags79Turbo_D_ge_29)
    (roLift_epochRatioBound _ _ (tags79h256turbo_epochRatioBound_B21 C yHub (fun _ _ => 0)))
    (fun q B_adv hB => hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh (tagH256_ro_simBudget .w1a 1 PQSB.Script.tag79TurboD)
  simpa only [Nat.add_zero, card_bitVec256] using h

theorem unforgeable_twoLevel_tags79h256turbo_ro_B21_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (T Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256ROChal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags79h256turboROConstruction C yHub) changedMessageRule
        (twoLevelSigner (tags79h256turboROConstruction C yHub) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 21) locktimeIdx21 T)) adv ≤
      ((12858 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc ((T + 2 ^ 21 - 1) / 2 ^ 21) (2 ^ 256) + (Qc + 1) * tags79h256turboAlphaRO :=
  unforgeable_twoLevel_tags79h256turbo_ro_B21 C yHub hr hc
    (EpochSchedule.capped (by decide : 0 < 2 ^ 21) locktimeIdx21 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

noncomputable abbrev tags87h256ROConstruction :=
  tagH256ROConstruction C yHub .w1a 1 PQSB.Script.tag87H256D

noncomputable abbrev tags87h256ROSim :=
  tagH256ROSim .w1a 1 PQSB.Script.tag87H256D

open scoped Classical in
theorem tags87h256_ro_forgerBound
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ) :
    ForgerBoundOnKeygen (tags87h256ROConstruction C yHub) tags87h256AlphaRO :=
  tagH256_ro_forgerBound_of_count C yHub .w1a 1 PQSB.Script.tag87H256D PQSB.Script.tag87H256AllKeysRONum
    (fun s hsDist G Tg hA => by
      convert PQSB.Script.star9_allkeys_tags87H256_ro_secp C hr hc s hsDist yHub G Tg hA using 2)

/-- **RO-Averaged Headline Layer-1 Corollary — `tags-87-h256` at `B = 2^28`**
    (ZERO `hdiff`, `< 2^(-86.9993)` all-18-key bound, `C = 11372 / 10000 < 2^0.186`). -/
theorem unforgeable_twoLevel_tags87h256_ro_B28
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256ROChal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87h256ROConstruction C yHub) changedMessageRule
        (twoLevelSigner (tags87h256ROConstruction C yHub) BitVec.xor sched) adv ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags87h256AlphaRO := by
  have h := unforgeable_twoLevel_resources (tags87h256ROConstruction C yHub) BitVec.xor sched
    (2 ^ 28) tags87h256ROSim tags87h256AlphaRO tagsH256Gamma ((11372 : ℝ≥0∞) / 10000)
    (hashChainBaseBound256 91) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags87h256_ro_forgerBound C yHub hr hc)
    (tagH256_ro_simulatable C yHub .w1a 1 PQSB.Script.tag87H256D tags87h256_D_le_59 tags87h256_D_ge_29)
    (roLift_epochRatioBound _ _ (tags87h256_epochRatioBound_B28 C yHub (fun _ _ => 0)))
    (fun q B_adv hB => hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh (tagH256_ro_simBudget .w1a 1 PQSB.Script.tag87H256D)
  simpa only [Nat.add_zero, card_bitVec256] using h

theorem unforgeable_twoLevel_tags87h256_ro_B28_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (T Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256ROChal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags87h256ROConstruction C yHub) changedMessageRule
        (twoLevelSigner (tags87h256ROConstruction C yHub) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)) adv ≤
      ((11372 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc ((T + 2 ^ 28 - 1) / 2 ^ 28) (2 ^ 256) + (Qc + 1) * tags87h256AlphaRO :=
  unforgeable_twoLevel_tags87h256_ro_B28 C yHub hr hc
    (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh


noncomputable abbrev tags85h256ROConstruction :=
  tagH256ROConstruction C yHub .w2Opt9 4 PQSB.Script.tag87H256D

noncomputable abbrev tags85h256ROSim :=
  tagH256ROSim .w2Opt9 4 PQSB.Script.tag87H256D

open scoped Classical in
theorem tags85h256_ro_forgerBound
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ) :
    ForgerBoundOnKeygen (tags85h256ROConstruction C yHub) tags85h256AlphaRO :=
  tagH256_ro_forgerBound_of_count C yHub .w2Opt9 4 PQSB.Script.tag87H256D
    PQSB.Script.tag85H256AllKeysRONum
    (fun s hsDist G Tg hA => by
      convert PQSB.Script.star9_allkeys_tags85H256_ro_secp C hr hc s hsDist yHub G Tg hA using 2
      rfl)

/-- **RO-Averaged Headline Layer-1 Corollary — `tags-85-h256` (`W2-Opt9`, `μ ≤ 4`) at `B = 2^28`**
    (ZERO `hdiff`, `< 2^(-84.9993)` all-18-key bound, `C = 12133 / 10000 < 2^0.279`). -/
theorem unforgeable_twoLevel_tags85h256_ro_B28
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256ROChal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags85h256ROConstruction C yHub) changedMessageRule
        (twoLevelSigner (tags85h256ROConstruction C yHub) BitVec.xor sched) adv ≤
      ((12133 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags85h256AlphaRO := by
  have h := unforgeable_twoLevel_resources (tags85h256ROConstruction C yHub) BitVec.xor sched
    (2 ^ 28) tags85h256ROSim tags85h256AlphaRO tagsH256Gamma ((12133 : ℝ≥0∞) / 10000)
    (hashChainBaseBound256 91) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags85h256_ro_forgerBound C yHub hr hc)
    (tagH256_ro_simulatable C yHub .w2Opt9 4 PQSB.Script.tag87H256D tags87h256_D_le_59 tags87h256_D_ge_29)
    (roLift_epochRatioBound _ _ (tags85h256_epochRatioBound_B28 C yHub (fun _ _ => 0)))
    (fun q B_adv hB => hashChain_baseBound256_le tagsH256_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh (tagH256_ro_simBudget .w2Opt9 4 PQSB.Script.tag87H256D)
  simpa only [Nat.add_zero, card_bitVec256] using h

theorem unforgeable_twoLevel_tags85h256_ro_B28_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (T Qc Qh : Nat)
    (adv : Adversary TagsH256In (BitVec 256) TagsH256Pk M (BitVec 256 × BitVec 32)
      TagsH256ROChal TagsH256Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags85h256ROConstruction C yHub) changedMessageRule
        (twoLevelSigner (tags85h256ROConstruction C yHub) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)) adv ≤
      ((12133 : ℝ≥0∞) / 10000) * tagsH256Gamma * hashChainBaseBound256 91 Qh +
      hashChainBaseBound256 91 Qh +
      saltError Qc ((T + 2 ^ 28 - 1) / 2 ^ 28) (2 ^ 256) + (Qc + 1) * tags85h256AlphaRO :=
  unforgeable_twoLevel_tags85h256_ro_B28 C yHub hr hc
    (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

end ROAveragedH256

end Introspection.Script.TwoLevel.TagsH256
