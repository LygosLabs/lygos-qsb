import Introspection.Script.TwoLevel.Layer2
import Introspection.Script.TwoLevel.Main
import Introspection.Script.TwoLevel.Fresh
import Introspection.Script.TwoLevel.Step1
import Introspection.Script.TwoLevel.Step3

/-! Single public byte-string random oracle model, cross-role domain separation, and
    joint key-dependent / label-dependent reduction to Layer 1 for both two-level (`2×`)
    and fresh (`Normal`) signing modes.

    ## Model and Residual Idealization
    SHA-256d (and the KDF's tagged SHA-256) is modelled as one single classical public
    random oracle `RO : RawPreimage → Bytes32` over bounded byte strings. Every protocol
    role (KDF salt, KDF mask, `hashOutputs`, canonical `SIGHASH_ALL` sighash digests,
    non-`SIGHASH_ALL` sighash digests, and arbitrary public adversary byte queries) reads
    the exact same table `RO`, so identical byte strings always return identical 32-byte
    digests. Evaluating a BIP-143 preimage via a shared SHA-256 midstate computes the same
    function of the full preimage bytes, so no midstate or PRF assumption is needed.

    Normal (`fresh`) and `2×` (`two-level`) rest on this identical oracle model.

    ## Contents
    1. **Explicit type transports**: `Bytes32 ≃ Fin (2^256)` (big-endian, matching secp256k1),
       `Bytes32 ≃ BitVec 256`, `UInt32 ≃ BitVec 32`, `Bytes32 ≃ BitVec 32 × (Fin 28 → UInt8)`
       (little-endian first 4 bytes for `epoch_mask`, matching `spend.rs:155`), and
       `DigestReduction` transport along scalar equivalences.
    2. **Single-RO adversary & budgets**: `SingleROStrategy`, `SingleROAdversary`,
       per-role budgets `SingleROBudgetOK` (`qH, qKdf, qOut, qSig`) and total-query budget
       `SingleROTotalBudgetOK` (`qH, qRO`), plus key-dependent `SingleRODomain` (two-level)
       and `SingleROFreshDomain` (normal/fresh) with explicit `prRoleOverlap` term.
    3. **Budget-preserving cross-role reduction**: exact partition bijections `splitROEquiv`
       and `splitROEquivFresh` coupling `RO` to typed Layer-2 oracles plus an independent
       non-canonical table `Haux` (answering all cross-role queries consistently).
    4. **Concrete literal Bitcoin BIP-143 + Lygos KDF domains**:
       - `kdfSaltPreimage` (`"lqsb/two-level/salt" || seed || LE64(epoch)`, 59 bytes),
       - `kdfMaskPreimage` (`"lqsb/two-level/mask" || seed || LE64(epoch)`, 59 bytes),
       - `kdfFreshPreimage` (`seed || LE64(k)`, 40 bytes),
       - `bip143EncodeOut` (`serializeOutputs m ++ serializeNonceOut s`, `≥ 43` bytes),
       - `bip143EncodeSig ctx` (`≥ 157` bytes, final sequence `0xffffffff`, `SIGHASH_ALL = 1`),
       with kernel-checked proofs that all canonical role ranges are pairwise disjoint
       (`prRoleOverlap = 0`) and that literal non-`SIGHASH_ALL` BIP-143 preimages (`v ≠ 1`)
       fall strictly outside all canonical ranges.
    5. **Joint key-dependent, label-dependent security theorems**:
       `unforgeable_twoLevel_singleRO` and `unforgeable_fresh_singleRO` composing the
       single-RO reduction, `layer2_fixed_bound_gen`, and label-dependent Layer-1 bounds
       into the full quantitative bound with explicit `A₁` (`ChalBudget A₁ qSig`,
       `HashBudget A₁ qH`). -/

namespace Introspection.Script.TwoLevel
open OracleComp OracleSpec Malleable Introspection.Script
open scoped ENNReal

/-! ## 1. Explicit Byte / BitVec / UInt32 / Fin Type Transports -/

section TypeTransports

/-- Equivalence between `UInt8` and `Fin 256`. -/
def uint8EquivFin256 : UInt8 ≃ Fin 256 where
  toFun b := ⟨b.toNat, b.toBitVec.isLt⟩
  invFun n := UInt8.ofNat n.val
  left_inv b := by
    apply UInt8.ext
    dsimp only
    exact Nat.mod_eq_of_lt b.toBitVec.isLt
  right_inv n := by
    apply Fin.ext
    dsimp only
    rw [uint8_ofNat_toNat, Nat.mod_eq_of_lt n.isLt]

instance instFintypeUInt8 : Fintype UInt8 :=
  Fintype.ofEquiv (Fin 256) uint8EquivFin256.symm

instance instSampleableTypeUInt8 : SampleableType UInt8 :=
  SampleableType.ofEquiv uint8EquivFin256.symm

/-- Equivalence between `UInt32` and `BitVec 32`. -/
def uint32EquivBitVec32 : UInt32 ≃ BitVec 32 where
  toFun u := u.toBitVec
  invFun b := UInt32.ofBitVec b
  left_inv u := by cases u; rfl
  right_inv _ := rfl

/-- Equivalence between `UInt64` and `BitVec 64`. -/
def uint64EquivBitVec64 : UInt64 ≃ BitVec 64 where
  toFun u := u.toBitVec
  invFun b := UInt64.ofBitVec b
  left_inv u := by cases u; rfl
  right_inv _ := rfl

instance instFintypeUInt64 : Fintype UInt64 :=
  Fintype.ofEquiv (BitVec 64) uint64EquivBitVec64.symm

/-- Big-endian base-256 interpretation of an `n`-byte array as a natural number. -/
def bytesToNatBE : ∀ {n : Nat}, (Fin n → UInt8) → Nat
  | 0, _ => 0
  | n + 1, b => (b 0).toNat * 256 ^ n + bytesToNatBE (fun i : Fin n => b i.succ)

theorem bytesToNatBE_lt : ∀ {n : Nat} (b : Fin n → UInt8), bytesToNatBE b < 256 ^ n
  | 0, _ => by simp [bytesToNatBE]
  | n + 1, b => by
    unfold bytesToNatBE
    have h0 : (b 0).toNat < 256 := (b 0).toBitVec.isLt
    have hr : bytesToNatBE (fun i : Fin n => b i.succ) < 256 ^ n := bytesToNatBE_lt _
    have hpow : 0 < 256 ^ n := by positivity
    rw [pow_succ']
    nlinarith

/-- Inverse big-endian base-256 encoding of a natural number `< 256^n` into `Fin n → UInt8`. -/
def natToBytesBE : (n : Nat) → Nat → (Fin n → UInt8)
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, x =>
    Fin.cases (UInt8.ofNat (x / 256 ^ n)) (fun i => natToBytesBE n (x % 256 ^ n) i)

theorem natToBytesBE_bytesToNatBE : ∀ {n : Nat} (b : Fin n → UInt8),
    natToBytesBE n (bytesToNatBE b) = b
  | 0, b => funext fun i => Fin.elim0 i
  | n + 1, b => by
    have hpow : 0 < 256 ^ n := by positivity
    have hr : bytesToNatBE (fun i : Fin n => b i.succ) < 256 ^ n := bytesToNatBE_lt _
    have hdiv : bytesToNatBE b / 256 ^ n = (b 0).toNat := by
      unfold bytesToNatBE
      rw [Nat.mul_comm, Nat.mul_add_div hpow, Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod : bytesToNatBE b % 256 ^ n = bytesToNatBE (fun i : Fin n => b i.succ) := by
      conv_lhs => unfold bytesToNatBE
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [natToBytesBE, Fin.cases_zero, hdiv]
      apply UInt8.ext
      exact Nat.mod_eq_of_lt (b 0).toBitVec.isLt
    · intro j
      simp only [natToBytesBE, Fin.cases_succ, hmod]
      exact congrFun (natToBytesBE_bytesToNatBE (fun k : Fin n => b k.succ)) j

theorem bytesToNatBE_natToBytesBE : ∀ {n : Nat} {x : Nat}, x < 256 ^ n →
    bytesToNatBE (natToBytesBE n x) = x
  | 0, x, hx => by simp [bytesToNatBE]; omega
  | n + 1, x, hx => by
    have hpow : 0 < 256 ^ n := by positivity
    have hq_lt : x / 256 ^ n < 256 := by
      rw [pow_succ'] at hx
      exact (Nat.div_lt_iff_lt_mul hpow).mpr (by simpa [mul_comm] using hx)
    have h0 : (natToBytesBE (n + 1) x 0).toNat = x / 256 ^ n := by
      simp only [natToBytesBE, Fin.cases_zero, uint8_ofNat_toNat, Nat.mod_eq_of_lt hq_lt]
    have htail : (fun i : Fin n => natToBytesBE (n + 1) x i.succ) = natToBytesBE n (x % 256 ^ n) := by
      funext i; rfl
    unfold bytesToNatBE
    rw [h0, htail, bytesToNatBE_natToBytesBE (Nat.mod_lt x hpow), Nat.mul_comm]
    exact Nat.div_add_mod x (256 ^ n)

private theorem pow256_32_eq : 256 ^ 32 = 2 ^ 256 := by decide

/-- Exact big-endian equivalence `Bytes32 ≃ Fin (2 ^ 256)`, matching secp256k1's big-endian
    interpretation of 32-byte SHA-256d digests (`crates/lygos-qsb/src/tx.rs:13`). -/
def bytes32EquivFin256 : Bytes32 ≃ Fin (2 ^ 256) where
  toFun b := ⟨bytesToNatBE b, lt_of_lt_of_eq (bytesToNatBE_lt b) pow256_32_eq⟩
  invFun n := natToBytesBE 32 n.val
  left_inv b := natToBytesBE_bytesToNatBE b
  right_inv n := Fin.ext (bytesToNatBE_natToBytesBE (lt_of_lt_of_eq n.isLt pow256_32_eq.symm))

/-- Exact big-endian equivalence `Bytes32 ≃ BitVec 256`. -/
def bytes32EquivBitVec256 : Bytes32 ≃ BitVec 256 :=
  bytes32EquivFin256.trans
    { toFun := fun n => BitVec.ofFin n
      invFun := fun b => b.toFin
      left_inv := fun n => by apply Fin.ext; simp
      right_inv := fun b => by apply BitVec.eq_of_toNat_eq; simp }

theorem card_bytes32 : Fintype.card Bytes32 = 2 ^ 256 := by
  rw [Fintype.card_congr bytes32EquivFin256, Fintype.card_fin]

/-- Little-endian 32-bit unsigned integer read from the first 4 bytes of a 32-byte digest,
    matching `u32::from_le_bytes([d[0], d[1], d[2], d[3]])` in `crates/lygos-qsb/src/spend.rs:155`. -/
def bytes32First4LE (b : Bytes32) : UInt32 :=
  UInt32.ofNat ((b 0).toNat + 256 * (b 1).toNat + 65536 * (b 2).toNat + 16777216 * (b 3).toNat)

/-- Reassemble a `Bytes32` from a 32-bit little-endian prefix and the remaining 28 bytes. -/
def bytes32OfMaskTail (l : BitVec 32) (tail : Fin 28 → UInt8) : Bytes32 := fun i =>
  if _h0 : i.val = 0 then UInt8.ofNat (l.toNat % 256)
  else if _h1 : i.val = 1 then UInt8.ofNat ((l.toNat / 256) % 256)
  else if _h2 : i.val = 2 then UInt8.ofNat ((l.toNat / 65536) % 256)
  else if _h3 : i.val = 3 then UInt8.ofNat ((l.toNat / 16777216) % 256)
  else tail ⟨i.val - 4, by omega⟩

/-- Exact bijection `Bytes32 ≃ BitVec 32 × (Fin 28 → UInt8)` whose first projection is
    `(bytes32First4LE b).toBitVec`. Used to simulate 32-byte `KdfMask` outputs consistently
    from a 32-bit Layer-2 mask oracle `HkdfMask` plus an independent 28-byte tail table. -/
def bytes32MaskEquiv : Bytes32 ≃ BitVec 32 × (Fin 28 → UInt8) where
  toFun b := ((bytes32First4LE b).toBitVec, fun i => b ⟨4 + i.val, by omega⟩)
  invFun p := bytes32OfMaskTail p.1 p.2
  left_inv b := by
    funext i
    have h0 : (b 0).toNat < 256 := (b 0).toBitVec.isLt
    have h1 : (b 1).toNat < 256 := (b 1).toBitVec.isLt
    have h2 : (b 2).toNat < 256 := (b 2).toBitVec.isLt
    have h3 : (b 3).toNat < 256 := (b 3).toBitVec.isLt
    have hlt : (b 0).toNat + 256 * (b 1).toNat + 65536 * (b 2).toNat + 16777216 * (b 3).toNat < 2 ^ 32 := by
      omega
    have hv : ((bytes32First4LE b).toBitVec).toNat =
        (b 0).toNat + 256 * (b 1).toNat + 65536 * (b 2).toNat + 16777216 * (b 3).toNat := by
      change (UInt32.ofNat _).toNat = _
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    dsimp only
    unfold bytes32OfMaskTail
    split_ifs with c0 c1 c2 c3
    · have hi : i = 0 := Fin.ext c0
      subst hi; apply UInt8.ext; rw [uint8_ofNat_toNat, hv]; omega
    · have hi : i = 1 := Fin.ext c1
      subst hi; apply UInt8.ext; rw [uint8_ofNat_toNat, hv]; omega
    · have hi : i = 2 := Fin.ext c2
      subst hi; apply UInt8.ext; rw [uint8_ofNat_toNat, hv]; omega
    · have hi : i = 3 := Fin.ext c3
      subst hi; apply UInt8.ext; rw [uint8_ofNat_toNat, hv]; omega
    · show b ⟨4 + (i.val - 4), by omega⟩ = b i
      congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨l, tail⟩
    refine Prod.ext ?_ ?_
    · apply BitVec.eq_of_toNat_eq
      have hl : l.toNat < 2 ^ 32 := l.isLt
      have h0 : (bytes32OfMaskTail l tail 0).toNat = l.toNat % 256 := by
        simp only [bytes32OfMaskTail, Fin.val_zero, ↓reduceDIte, uint8_ofNat_toNat, Nat.mod_mod]
      have h1 : (bytes32OfMaskTail l tail 1).toNat = (l.toNat / 256) % 256 := by
        have h1v : (1 : Fin 32).val = 1 := rfl
        simp only [bytes32OfMaskTail, h1v, Nat.one_ne_zero, ↓reduceDIte,
          uint8_ofNat_toNat, Nat.mod_mod]
      have h2 : (bytes32OfMaskTail l tail 2).toNat = (l.toNat / 65536) % 256 := by
        have h2v : (2 : Fin 32).val = 2 := rfl
        simp only [bytes32OfMaskTail, h2v, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceDIte,
          uint8_ofNat_toNat, Nat.mod_mod]
      have h3 : (bytes32OfMaskTail l tail 3).toNat = (l.toNat / 16777216) % 256 := by
        have h3v : (3 : Fin 32).val = 3 := rfl
        simp only [bytes32OfMaskTail, h3v, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          Nat.reduceEqDiff, ↓reduceDIte, uint8_ofNat_toNat, Nat.mod_mod]
      have hsum : l.toNat % 256 + 256 * ((l.toNat / 256) % 256) +
          65536 * ((l.toNat / 65536) % 256) + 16777216 * ((l.toNat / 16777216) % 256) = l.toNat := by
        omega
      change (UInt32.ofNat _).toNat = l.toNat
      rw [h0, h1, h2, h3, hsum, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hl]
    · funext i
      unfold bytes32OfMaskTail
      have hne0 : ¬ (4 + i.val = 0) := by omega
      have hne1 : ¬ (4 + i.val = 1) := by omega
      have hne2 : ¬ (4 + i.val = 2) := by omega
      have hne3 : ¬ (4 + i.val = 3) := by omega
      simp only [hne0, hne1, hne2, hne3, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega

/-- Transport any `DigestReduction RawDigest S₁` along an equivalence `e : S₁ ≃ S₂`
    (preserving `bias` identically). Used to lift `secp256k1Reduction` from `Fin secpQ`
    to `ZMod PQSB.secpQ`. -/
noncomputable def DigestReduction.mapEquiv {RawDigest S₁ S₂ : Type}
    [SampleableType RawDigest] [SampleableType S₁] [SampleableType S₂]
    (red : DigestReduction RawDigest S₁) (e : S₁ ≃ S₂) :
    DigestReduction RawDigest S₂ where
  reduce z := e (red.reduce z)
  Fiber := red.Fiber
  lift f s₂ := red.lift f (e.symm s₂)
  reduce_lift f s₂ := by simp [red.reduce_lift]
  bias := red.bias
  dom P := by
    classical
    let : Fintype S₁ := Fintype.ofFinite S₁
    let : Fintype S₂ := Fintype.ofFinite S₂
    have h1 := red.dom P
    have h2 :
        prEvent (do let f ← $ᵗ red.Fiber; let s₁ ← $ᵗ S₁; P (red.lift f s₁)) =
        prEvent (do let f ← $ᵗ red.Fiber; let s₂ ← $ᵗ S₂; P (red.lift f (e.symm s₂))) := by
      refine prEvent_bind_congr' ($ᵗ red.Fiber) _ _ fun f => ?_
      have hc : Fintype.card S₁ = Fintype.card S₂ := Fintype.card_congr e
      have hpos : 0 < Fintype.card S₂ := Fintype.card_pos_iff.mpr (SampleableType.nonempty S₂)
      have hne0 : (Fintype.card S₂ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      have htop : (Fintype.card S₂ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have ha := SampleableType.natCast_card_mul_prEvent_uniformSample_bind
        (α := S₁) (fun s₁ => P (red.lift f s₁)) id
      have hb := SampleableType.natCast_card_mul_prEvent_uniformSample_bind
        (α := S₂) (fun s₂ => P (red.lift f (e.symm s₂))) id
      rw [hc] at ha
      have hsum : (∑ s₁ : S₁, prEvent (P (red.lift f s₁))) =
          ∑ s₂ : S₂, prEvent (P (red.lift f (e.symm s₂))) := by
        symm
        exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
      have hmul :
          (Fintype.card S₂ : ℝ≥0∞) * prEvent (do let s₁ ← $ᵗ S₁; P (red.lift f s₁)) =
          (Fintype.card S₂ : ℝ≥0∞) * prEvent (do let s₂ ← $ᵗ S₂; P (red.lift f (e.symm s₂))) := by
        simpa [prEvent_norm, hsum] using ha.trans (by simpa [prEvent_norm, hsum] using hb.symm)
      exact (ENNReal.mul_right_inj hne0 htop).mp hmul
    rw [h2] at h1
    exact h1

end TypeTransports

/-! ## 2. Single Public Byte-String Random Oracle Model -/

section SingleROMModel

variable {X V K P N S_sig M S L G Seed KdfIdx RawPreimage Scalar : Type} {t : Nat}

/-- Deterministic adversary strategy with adaptive query access to the base commitment hash
    `H : X → V` and ONE single public 256-bit byte-string random oracle
    `RO : RawPreimage → Bytes32`. Every protocol role (KDF salt, KDF mask, `hashOutputs`,
    canonical `SIGHASH_ALL` sighash, non-`SIGHASH_ALL` sighash, and arbitrary raw byte
    queries) queries this same `RO`. -/
inductive SingleROStrategy (X V RawPreimage α : Type) where
  | done (out : α)
  | hash (x : X) (next : V → SingleROStrategy X V RawPreimage α)
  | ro (p : RawPreimage) (next : Bytes32 → SingleROStrategy X V RawPreimage α)

namespace SingleROStrategy

/-- Execute a single-RO strategy against `(H, RO)`. -/
def run (H : X → V) (RO : RawPreimage → Bytes32) :
    SingleROStrategy X V RawPreimage α → α
  | .done out => out
  | .hash x next => run H RO (next (H x))
  | .ro p next => run H RO (next (RO p))

/-- Base-hash (`H`) query budget on every path. -/
inductive HashWithin (leaf : α → Nat → Prop) :
    SingleROStrategy X V RawPreimage α → Nat → Prop where
  | done (out : α) (q : Nat) : leaf out q → HashWithin leaf (.done out) q
  | hash (x : X) (next : _) (q : Nat) :
      (∀ v, HashWithin leaf (next v) q) → HashWithin leaf (.hash x next) (q + 1)
  | ro (p : RawPreimage) (next : _) (q : Nat) :
      (∀ d, HashWithin leaf (next d) q) → HashWithin leaf (.ro p next) q

/-- Filtered `RO` query budget: counts `.ro p` queries satisfying `pred p` on every path. -/
inductive PredROWithin (pred : RawPreimage → Prop) (leaf : α → Nat → Prop) :
    SingleROStrategy X V RawPreimage α → Nat → Prop where
  | done (out : α) (q : Nat) : leaf out q → PredROWithin pred leaf (.done out) q
  | hash (x : X) (next : _) (q : Nat) :
      (∀ v, PredROWithin pred leaf (next v) q) → PredROWithin pred leaf (.hash x next) q
  | roHit (p : RawPreimage) (next : _) (q : Nat) :
      pred p → (∀ d, PredROWithin pred leaf (next d) q) →
      PredROWithin pred leaf (.ro p next) (q + 1)
  | roMiss (p : RawPreimage) (next : _) (q : Nat) :
      ¬ pred p → (∀ d, PredROWithin pred leaf (next d) q) →
      PredROWithin pred leaf (.ro p next) q

theorem predROWithin_mono {pred₁ pred₂ : RawPreimage → Prop} {leaf₁ leaf₂ : α → Nat → Prop}
    (hpred : ∀ p, pred₂ p → pred₁ p)
    (hleaf : ∀ out q₁ q₂, q₁ ≤ q₂ → leaf₁ out q₁ → leaf₂ out q₂) :
    ∀ {st : SingleROStrategy X V RawPreimage α} {q₁ q₂ : Nat},
      q₁ ≤ q₂ → PredROWithin pred₁ leaf₁ st q₁ → PredROWithin pred₂ leaf₂ st q₂
  | .done out, _, _, hle, .done _ _ hl => .done out _ (hleaf out _ _ hle hl)
  | .hash x next, _, _, hle, .hash _ _ _ ih =>
    .hash x next _ fun v => predROWithin_mono hpred hleaf hle (ih v)
  | .ro p next, q₁ + 1, q₂, hle, .roHit _ _ _ _ ih => by
    by_cases hp₂ : pred₂ p
    · obtain ⟨q₂', rfl⟩ : ∃ q₂', q₂ = q₂' + 1 := ⟨q₂ - 1, by omega⟩
      exact .roHit p next q₂' hp₂ fun d => predROWithin_mono hpred hleaf (by omega) (ih d)
    · exact .roMiss p next q₂ hp₂ fun d => predROWithin_mono hpred hleaf (by omega) (ih d)
  | .ro p next, _, _, hle, .roMiss _ _ _ hnp₁ ih =>
    .roMiss p next _ (fun hp₂ => hnp₁ (hpred p hp₂)) fun d =>
      predROWithin_mono hpred hleaf hle (ih d)

end SingleROStrategy

/-- Phase-1 ending move of a single-RO adversary. -/
inductive SingleROMove (X V M S L G RawPreimage : Type) where
  | output (m : M) (ρ : S × L) (g : G)
  | request (m : M)
      (next : Option ((S × L) × G) →
        SingleROStrategy X V RawPreimage (M × (S × L) × G))

abbrev SingleROTree (X V M S L G RawPreimage : Type) :=
  SingleROStrategy X V RawPreimage (SingleROMove X V M S L G RawPreimage)

abbrev SingleROAdversary (X V P M S L G RawPreimage : Type) :=
  P → ProbComp (SingleROTree X V M S L G RawPreimage)

def SingleROMove.HashWithin : SingleROMove X V M S L G RawPreimage → Nat → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).HashWithin (fun _ _ => True) q

def SingleROMove.PredROWithin (pred : RawPreimage → Prop) :
    SingleROMove X V M S L G RawPreimage → Nat → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).PredROWithin pred (fun _ _ => True) q

/-- Total-query budget `(qH, qRO)` on a `SingleROAdversary` (independent of any role layout). -/
def SingleROTotalBudgetOK
    (adv : SingleROAdversary X V P M S L G RawPreimage) (qH qRO : Nat) : Prop :=
  ∀ p, ∀ a ∈ support (adv p),
    a.HashWithin SingleROMove.HashWithin qH ∧
    a.PredROWithin (fun _ => True) (SingleROMove.PredROWithin (fun _ => True)) qRO

/-- Embedding of all four two-level cryptographic roles into a single byte-string space
    `RawPreimage` queried to one public random oracle `RO : RawPreimage → Bytes32`. -/
structure SingleRODomain (M S L Seed KdfIdx RawPreimage : Type) (d : Nat) where
  encKdfSalt : Seed × KdfIdx → RawPreimage
  encKdfMask : Seed × KdfIdx → RawPreimage
  encOut : M × S → RawPreimage
  encSig : Fin d × Bytes32 × L → RawPreimage
  saltEquiv : Bytes32 ≃ S
  MaskTail : Type
  [instFintypeMaskTail : Fintype MaskTail]
  [instDecEqMaskTail : DecidableEq MaskTail]
  [instSampleMaskTail : SampleableType MaskTail]
  maskEquiv : Bytes32 ≃ L × MaskTail

attribute [instance] SingleRODomain.instFintypeMaskTail
attribute [instance] SingleRODomain.instDecEqMaskTail
attribute [instance] SingleRODomain.instSampleMaskTail

namespace SingleRODomain

def maskProj {d : Nat} (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (b : Bytes32) : L :=
  (dom.maskEquiv b).1

/-- Induced typed `Layer2Encoding` on `OutPreimage = SigPreimage = RawPreimage`. -/
def toLayer2Encoding {d : Nat} (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d) :
    Layer2Encoding M S L RawPreimage Bytes32 RawPreimage d where
  encodeOut := dom.encOut
  encodeSig := dom.encSig

/-- Role membership predicates inside `RawPreimage`. -/
def isKdfSalt {d : Nat} (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d) (p : RawPreimage) : Prop :=
  ∃ x, dom.encKdfSalt x = p

def isKdfMask {d : Nat} (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d) (p : RawPreimage) : Prop :=
  ∃ x, dom.encKdfMask x = p

def isKdf {d : Nat} (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d) (p : RawPreimage) : Prop :=
  dom.isKdfSalt p ∨ dom.isKdfMask p

def isOut {d : Nat} (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d) (p : RawPreimage) : Prop :=
  ∃ x, dom.encOut x = p

def isSig {d : Nat} (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d) (p : RawPreimage) : Prop :=
  ∃ x, dom.encSig x = p

/-- Complete injectivity and pairwise disjointness of all four two-level roles inside
    the single public random oracle domain `RawPreimage`. -/
def RoleDisjoint {d : Nat} (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d) : Prop :=
  Function.Injective dom.encKdfSalt ∧
  Function.Injective dom.encKdfMask ∧
  Function.Injective dom.encOut ∧
  Function.Injective dom.encSig ∧
  (∀ a b, dom.encKdfSalt a ≠ dom.encKdfMask b) ∧
  (∀ a b, dom.encKdfSalt a ≠ dom.encOut b) ∧
  (∀ a b, dom.encKdfSalt a ≠ dom.encSig b) ∧
  (∀ a b, dom.encKdfMask a ≠ dom.encOut b) ∧
  (∀ a b, dom.encKdfMask a ≠ dom.encSig b) ∧
  (∀ a b, dom.encOut a ≠ dom.encSig b)

end SingleRODomain

/-- Embedding of the three Normal (`fresh`) cryptographic roles (`Kdf`, `Out`, `Sig`) into
    the exact same single byte-string space `RawPreimage` queried to `RO : RawPreimage → Bytes32`. -/
structure SingleROFreshDomain (M S L Seed KdfIdx RawPreimage : Type) (d : Nat) where
  encKdf : Seed × KdfIdx → RawPreimage
  encOut : M × S → RawPreimage
  encSig : Fin d × Bytes32 × L → RawPreimage
  saltEquiv : Bytes32 ≃ S

namespace SingleROFreshDomain

def toLayer2Encoding {d : Nat} (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d) :
    Layer2Encoding M S L RawPreimage Bytes32 RawPreimage d where
  encodeOut := dom.encOut
  encodeSig := dom.encSig

def isKdf {d : Nat} (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d) (p : RawPreimage) : Prop :=
  ∃ x, dom.encKdf x = p

def isOut {d : Nat} (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d) (p : RawPreimage) : Prop :=
  ∃ x, dom.encOut x = p

def isSig {d : Nat} (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d) (p : RawPreimage) : Prop :=
  ∃ x, dom.encSig x = p

/-- Complete injectivity and pairwise disjointness of all three Normal (`fresh`) roles
    inside `RawPreimage`. -/
def RoleDisjoint {d : Nat} (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d) : Prop :=
  Function.Injective dom.encKdf ∧
  Function.Injective dom.encOut ∧
  Function.Injective dom.encSig ∧
  (∀ a b, dom.encKdf a ≠ dom.encOut b) ∧
  (∀ a b, dom.encKdf a ≠ dom.encSig b) ∧
  (∀ a b, dom.encOut a ≠ dom.encSig b)

end SingleROFreshDomain

/-- Role-classified query budgets `(qH, qKdf, qOut, qSig)` for a `SingleROAdversary` under
    a key-dependent two-level domain `dom : P → SingleRODomain ...`. -/
def SingleROBudgetOK {d : Nat}
    (dom : P → SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (adv : SingleROAdversary X V P M S L G RawPreimage)
    (b : Layer2Budget) : Prop :=
  ∀ p, ∀ a ∈ support (adv p),
    a.HashWithin SingleROMove.HashWithin b.qH ∧
    a.PredROWithin (dom p).isKdf (SingleROMove.PredROWithin (dom p).isKdf) b.qKdf ∧
    a.PredROWithin (dom p).isOut (SingleROMove.PredROWithin (dom p).isOut) b.qOut ∧
    a.PredROWithin (dom p).isSig (SingleROMove.PredROWithin (dom p).isSig) b.qSig

/-- Role-classified query budgets `(qH, qKdf, qOut, qSig)` for a `SingleROAdversary` under
    a key-dependent Normal (`fresh`) domain `dom : P → SingleROFreshDomain ...`. -/
def SingleROFreshBudgetOK {d : Nat}
    (dom : P → SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (adv : SingleROAdversary X V P M S L G RawPreimage)
    (b : Layer2Budget) : Prop :=
  ∀ p, ∀ a ∈ support (adv p),
    a.HashWithin SingleROMove.HashWithin b.qH ∧
    a.PredROWithin (dom p).isKdf (SingleROMove.PredROWithin (dom p).isKdf) b.qKdf ∧
    a.PredROWithin (dom p).isOut (SingleROMove.PredROWithin (dom p).isOut) b.qOut ∧
    a.PredROWithin (dom p).isSig (SingleROMove.PredROWithin (dom p).isSig) b.qSig

theorem singleROBudgetOK_of_total {d : Nat}
    (dom : P → SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (adv : SingleROAdversary X V P M S L G RawPreimage) (qH qRO : Nat)
    (htot : SingleROTotalBudgetOK adv qH qRO) :
    SingleROBudgetOK dom adv ⟨qH, qRO, qRO, qRO⟩ := by
  intro p a ha
  obtain ⟨hH, hRO⟩ := htot p a ha
  have lift (pred : RawPreimage → Prop) :
      a.PredROWithin pred (SingleROMove.PredROWithin pred) qRO :=
    SingleROStrategy.predROWithin_mono (fun _ _ => trivial)
      (fun mv q₁ q₂ hle hmv => by
        cases mv with
        | output _ _ _ => trivial
        | request _ next =>
          intro r
          exact SingleROStrategy.predROWithin_mono (fun _ _ => trivial)
            (fun _ _ _ _ _ => trivial) hle (hmv r))
      le_rfl hRO
  exact ⟨hH, lift _, lift _, lift _⟩

theorem singleROFreshBudgetOK_of_total {d : Nat}
    (dom : P → SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (adv : SingleROAdversary X V P M S L G RawPreimage) (qH qRO : Nat)
    (htot : SingleROTotalBudgetOK adv qH qRO) :
    SingleROFreshBudgetOK dom adv ⟨qH, qRO, qRO, qRO⟩ := by
  intro p a ha
  obtain ⟨hH, hRO⟩ := htot p a ha
  have lift (pred : RawPreimage → Prop) :
      a.PredROWithin pred (SingleROMove.PredROWithin pred) qRO :=
    SingleROStrategy.predROWithin_mono (fun _ _ => trivial)
      (fun mv q₁ q₂ hle hmv => by
        cases mv with
        | output _ _ _ => trivial
        | request _ next =>
          intro r
          exact SingleROStrategy.predROWithin_mono (fun _ _ => trivial)
            (fun _ _ _ _ _ => trivial) hle (hmv r))
      le_rfl hRO
  exact ⟨hH, lift _, lift _, lift _⟩

/-- Derived `d`-suffix challenge vector from a single public byte-string random oracle `RO`:
    `chal(m, (s, lt))(i) = red.reduce (bytes32EquivFin256 (RO (encSig (i, RO (encOut (m, s)), lt))))`. -/
def singleROChal {d : Nat} [SampleableType Scalar]
    (encOut : M × S → RawPreimage) (encSig : Fin d × Bytes32 × L → RawPreimage)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (RO : RawPreimage → Bytes32) : M × (S × L) → (Fin d → Scalar) :=
  fun l i => red.reduce (bytes32EquivFin256 (RO (encSig (i, RO (encOut (l.1, l.2.1)), l.2.2))))

/-- **Joint key-dependent Single-RO advantage for Two-Level (`2×`) signing.**
    SHA-256d (and the KDF's tagged SHA-256) is modelled as one single classical public
    random oracle `RO : RawPreimage → Bytes32` over byte strings. The vault encoding
    `dom (c.base.pk k)` depends on the generated key `k`, and the verifier `checkRO RO`
    may depend on `RO` (in particular, computing literal non-`SIGHASH_ALL` BIP-143 digests
    from the same `RO`). -/
noncomputable def advSingleROTwoLevel {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype RawPreimage] [DecidableEq RawPreimage]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (dom : P → SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (checkRO : (RawPreimage → Bytes32) → P → M × (S × L) → (Fin d → Scalar) → G → Bool)
    (rule : WinRule M (S × L) G)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (embedIdx : Fin E ↪ KdfIdx)
    (adv : SingleROAdversary X V P M S L G RawPreimage) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → V)
     let k ← c.base.keygen H
     let RO ← $ᵗ (RawPreimage → Bytes32)
     let a ← adv (c.base.pk k)
     let seed ← $ᵗ Seed}[
    let pk := c.base.pk k
    let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
    match a.run H RO with
    | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
    | .request m next =>
      let ss : Fin E → S := fun e => (dom pk).saltEquiv (RO ((dom pk).encKdfSalt (seed, embedIdx e)))
      let μs : Fin E → L := fun e => (dom pk).maskProj (RO ((dom pk).encKdfMask (seed, embedIdx e)))
      let rep := signTwoLevel c act sched H chal k m ss μs
      let out := (next rep).run H RO
      rule m rep out ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true]

/-- **Joint key-dependent Single-RO advantage for Normal (`fresh`) signing.**
    Rests on the exact same single public random oracle `RO : RawPreimage → Bytes32` as
    `advSingleROTwoLevel`, with zero extra assumptions between modes. -/
noncomputable def advSingleROFresh {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype RawPreimage] [DecidableEq RawPreimage]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (dom : P → SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (checkRO : (RawPreimage → Bytes32) → P → M × (S × L) → (Fin d → Scalar) → G → Bool)
    (rule : WinRule M (S × L) G)
    (ι : S ↪ S × L) {T : Nat} (embedIdx : Fin T ↪ KdfIdx)
    (adv : SingleROAdversary X V P M S L G RawPreimage) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → V)
     let k ← c.base.keygen H
     let RO ← $ᵗ (RawPreimage → Bytes32)
     let a ← adv (c.base.pk k)
     let seed ← $ᵗ Seed}[
    let pk := c.base.pk k
    let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
    match a.run H RO with
    | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
    | .request m next =>
      let ρs : Fin T → S × L := fun j => ι ((dom pk).saltEquiv (RO ((dom pk).encKdf (seed, embedIdx j))))
      let rep := c.sign H chal k m ρs
      let out := (next rep).run H RO
      rule m rep out ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true]

/-- Explicit probability of the domain-overlap / role-collision event for a key-dependent
    two-level domain family (`0` whenever every generated key satisfies `RoleDisjoint`). -/
noncomputable def prRoleOverlap {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (dom : P → SingleRODomain M S L Seed KdfIdx RawPreimage d) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[¬ (dom (c.base.pk k)).RoleDisjoint]

/-- Explicit probability of the domain-overlap / role-collision event for a key-dependent
    fresh domain family (`0` whenever every generated key satisfies `RoleDisjoint`). -/
noncomputable def prFreshRoleOverlap {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (dom : P → SingleROFreshDomain M S L Seed KdfIdx RawPreimage d) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H}[¬ (dom (c.base.pk k)).RoleDisjoint]

end SingleROMModel

/-! ## 3. Exact Partition Bijection & Cross-Role Reduction (`SingleRO → Layer2`) -/

section SingleROToLayer2

variable {X V K P N S_sig M S L G Seed KdfIdx RawPreimage Scalar : Type} {t : Nat}

/-- Glue typed Layer-2 oracle tables plus independent non-canonical `Haux` and mask-tail
    `HmaskTail` into ONE single byte-string oracle `RawPreimage → Bytes32`. -/
noncomputable def glueRO {d : Nat}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) : RawPreimage → Bytes32 := by
  classical
  exact fun p =>
    if h1 : ∃ x, dom.encKdfSalt x = p then dom.saltEquiv.symm (HkdfSalt h1.choose)
    else if h2 : ∃ x, dom.encKdfMask x = p then dom.maskEquiv.symm (HkdfMask h2.choose, HmaskTail h2.choose)
    else if _h3 : ∃ x, dom.encOut x = p then Hout p
    else if _h4 : ∃ x, dom.encSig x = p then bytes32EquivFin256.symm (Hsig p)
    else Haux p

/-- Glue typed fresh-mode Layer-2 oracle tables plus independent `Haux` into ONE single
    byte-string oracle `RawPreimage → Bytes32`. -/
noncomputable def glueROFresh {d : Nat}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (Hkdf : Seed × KdfIdx → S)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) : RawPreimage → Bytes32 := by
  classical
  exact fun p =>
    if h1 : ∃ x, dom.encKdf x = p then dom.saltEquiv.symm (Hkdf h1.choose)
    else if _h2 : ∃ x, dom.encOut x = p then Hout p
    else if _h3 : ∃ x, dom.encSig x = p then bytes32EquivFin256.symm (Hsig p)
    else Haux p

theorem glueRO_encKdfSalt {d : Nat}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d) (hd : dom.RoleDisjoint)
    (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) (x : Seed × KdfIdx) :
    glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux (dom.encKdfSalt x) =
      dom.saltEquiv.symm (HkdfSalt x) := by
  classical
  unfold glueRO
  have h1 : ∃ y, dom.encKdfSalt y = dom.encKdfSalt x := ⟨x, rfl⟩
  rw [dite_eq_left h1, hd.1 h1.choose_spec]

theorem glueRO_encKdfMask {d : Nat}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d) (hd : dom.RoleDisjoint)
    (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) (x : Seed × KdfIdx) :
    glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux (dom.encKdfMask x) =
      dom.maskEquiv.symm (HkdfMask x, HmaskTail x) := by
  classical
  unfold glueRO
  have hn1 : ¬ ∃ y, dom.encKdfSalt y = dom.encKdfMask x := by
    rintro ⟨y, hy⟩; exact hd.2.2.2.2.1 y x hy
  have h2 : ∃ y, dom.encKdfMask y = dom.encKdfMask x := ⟨x, rfl⟩
  rw [dite_eq_right hn1, dite_eq_left h2, hd.2.1 h2.choose_spec]

theorem glueRO_encOut {d : Nat}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d) (hd : dom.RoleDisjoint)
    (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) (x : M × S) :
    glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux (dom.encOut x) = Hout (dom.encOut x) := by
  classical
  unfold glueRO
  have hn1 : ¬ ∃ y, dom.encKdfSalt y = dom.encOut x := by
    rintro ⟨y, hy⟩; exact hd.2.2.2.2.2.1 y x hy
  have hn2 : ¬ ∃ y, dom.encKdfMask y = dom.encOut x := by
    rintro ⟨y, hy⟩; exact hd.2.2.2.2.2.2.2.1 y x hy
  have h3 : ∃ y, dom.encOut y = dom.encOut x := ⟨x, rfl⟩
  rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left h3]

theorem glueRO_encSig {d : Nat}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d) (hd : dom.RoleDisjoint)
    (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) (x : Fin d × Bytes32 × L) :
    glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux (dom.encSig x) =
      bytes32EquivFin256.symm (Hsig (dom.encSig x)) := by
  classical
  unfold glueRO
  have hn1 : ¬ ∃ y, dom.encKdfSalt y = dom.encSig x := by
    rintro ⟨y, hy⟩; exact hd.2.2.2.2.2.2.1 y x hy
  have hn2 : ¬ ∃ y, dom.encKdfMask y = dom.encSig x := by
    rintro ⟨y, hy⟩; exact hd.2.2.2.2.2.2.2.2.1 y x hy
  have hn3 : ¬ ∃ y, dom.encOut y = dom.encSig x := by
    rintro ⟨y, hy⟩; exact hd.2.2.2.2.2.2.2.2.2 y x hy
  have h4 : ∃ y, dom.encSig y = dom.encSig x := ⟨x, rfl⟩
  rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3, dite_eq_left h4]

theorem glueRO_other {d : Nat}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) (p : RawPreimage)
    (h1 : ¬ dom.isKdfSalt p) (h2 : ¬ dom.isKdfMask p) (h3 : ¬ dom.isOut p) (h4 : ¬ dom.isSig p) :
    glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux p = Haux p := by
  classical
  unfold glueRO
  unfold SingleRODomain.isKdfSalt at h1
  unfold SingleRODomain.isKdfMask at h2
  unfold SingleRODomain.isOut at h3
  unfold SingleRODomain.isSig at h4
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]

theorem glueROFresh_encKdf {d : Nat}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d) (hd : dom.RoleDisjoint)
    (Hkdf : Seed × KdfIdx → S)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) (x : Seed × KdfIdx) :
    glueROFresh dom Hkdf Hout Hsig Haux (dom.encKdf x) = dom.saltEquiv.symm (Hkdf x) := by
  classical
  unfold glueROFresh
  have h1 : ∃ y, dom.encKdf y = dom.encKdf x := ⟨x, rfl⟩
  rw [dite_eq_left h1, hd.1 h1.choose_spec]

theorem glueROFresh_encOut {d : Nat}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d) (hd : dom.RoleDisjoint)
    (Hkdf : Seed × KdfIdx → S)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) (x : M × S) :
    glueROFresh dom Hkdf Hout Hsig Haux (dom.encOut x) = Hout (dom.encOut x) := by
  classical
  unfold glueROFresh
  have hn1 : ¬ ∃ y, dom.encKdf y = dom.encOut x := by
    rintro ⟨y, hy⟩; exact hd.2.2.2.1 y x hy
  have h2 : ∃ y, dom.encOut y = dom.encOut x := ⟨x, rfl⟩
  rw [dite_eq_right hn1, dite_eq_left h2]

theorem glueROFresh_encSig {d : Nat}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d) (hd : dom.RoleDisjoint)
    (Hkdf : Seed × KdfIdx → S)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) (x : Fin d × Bytes32 × L) :
    glueROFresh dom Hkdf Hout Hsig Haux (dom.encSig x) =
      bytes32EquivFin256.symm (Hsig (dom.encSig x)) := by
  classical
  unfold glueROFresh
  have hn1 : ¬ ∃ y, dom.encKdf y = dom.encSig x := by
    rintro ⟨y, hy⟩; exact hd.2.2.2.2.1 y x hy
  have hn2 : ¬ ∃ y, dom.encOut y = dom.encSig x := by
    rintro ⟨y, hy⟩; exact hd.2.2.2.2.2 y x hy
  have h3 : ∃ y, dom.encSig y = dom.encSig x := ⟨x, rfl⟩
  rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left h3]

theorem glueROFresh_other {d : Nat}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (Hkdf : Seed × KdfIdx → S)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) (p : RawPreimage)
    (h1 : ¬ dom.isKdf p) (h2 : ¬ dom.isOut p) (h3 : ¬ dom.isSig p) :
    glueROFresh dom Hkdf Hout Hsig Haux p = Haux p := by
  classical
  unfold glueROFresh
  unfold SingleROFreshDomain.isKdf at h1
  unfold SingleROFreshDomain.isOut at h2
  unfold SingleROFreshDomain.isSig at h3
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]

/-- Exact measure-preserving partition equivalence for two-level `glueRO` under `RoleDisjoint`:
    sampling `(HkdfSalt, HkdfMask, HmaskTail, Hout, Hsig, Haux)` uniformly induces the exact
    uniform distribution on `RO : RawPreimage → Bytes32`. -/
theorem prEvent_singleRO_eq_glueRO {d : Nat}
    [Fintype Seed] [DecidableEq Seed] [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype RawPreimage] [DecidableEq RawPreimage]
    [SampleableType S] [SampleableType L]
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d) (hd : dom.RoleDisjoint)
    (E : (RawPreimage → Bytes32) → Prop) :
    Pr{let RO ← $ᵗ (RawPreimage → Bytes32)}[E RO] =
    Pr{let Haux ← $ᵗ (RawPreimage → Bytes32)
       let HmaskTail ← $ᵗ (Seed × KdfIdx → dom.MaskTail)
       let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
       let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
       let Hout ← $ᵗ (RawPreimage → Bytes32)
       let Hsig ← $ᵗ (RawPreimage → Fin (2 ^ 256))}[
      E (glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux)] := by
  classical
  let UOut := {p : RawPreimage // ¬ dom.isOut p} → Bytes32
  let USig := {p : RawPreimage // ¬ dom.isSig p} → Fin (2 ^ 256)
  let UAux := {p : RawPreimage // dom.isKdfSalt p ∨ dom.isKdfMask p ∨ dom.isOut p ∨ dom.isSig p} → Bytes32
  let Ω₆ := (RawPreimage → Bytes32) × (Seed × KdfIdx → dom.MaskTail) ×
            (Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
            (RawPreimage → Bytes32) × (RawPreimage → Fin (2 ^ 256))
  let e : Ω₆ ≃ (RawPreimage → Bytes32) × (UOut × USig × UAux) :=
    { toFun := fun x =>
        (glueRO dom x.2.2.1 x.2.2.2.1 x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 x.1,
         (fun p => x.2.2.2.2.1 p.1,
          fun p => x.2.2.2.2.2 p.1,
          fun p => x.1 p.1))
      invFun := fun y =>
        (fun p => if h : dom.isKdfSalt p ∨ dom.isKdfMask p ∨ dom.isOut p ∨ dom.isSig p
                  then y.2.2.2 ⟨p, h⟩ else y.1 p,
         fun k => (dom.maskEquiv (y.1 (dom.encKdfMask k))).2,
         fun k => dom.saltEquiv (y.1 (dom.encKdfSalt k)),
         fun k => (dom.maskEquiv (y.1 (dom.encKdfMask k))).1,
         fun p => if h : dom.isOut p then y.1 p else y.2.1 ⟨p, h⟩,
         fun p => if h : dom.isSig p then bytes32EquivFin256 (y.1 p) else y.2.2.1 ⟨p, h⟩)
      left_inv := fun ⟨Haux, HmaskTail, HkdfSalt, HkdfMask, Hout, Hsig⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
        · funext p
          dsimp only
          by_cases h : dom.isKdfSalt p ∨ dom.isKdfMask p ∨ dom.isOut p ∨ dom.isSig p
          · rw [dite_eq_left h]
          · rw [dite_eq_right h]
            push Not at h
            exact glueRO_other dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux p h.1 h.2.1 h.2.2.1 h.2.2.2
        · funext k
          dsimp only; rw [glueRO_encKdfMask dom hd]; simp
        · funext k
          dsimp only; rw [glueRO_encKdfSalt dom hd]; simp
        · funext k
          dsimp only; rw [glueRO_encKdfMask dom hd]; simp
        · funext p
          dsimp only
          by_cases h : dom.isOut p
          · rw [dite_eq_left h]
            obtain ⟨x, rfl⟩ := h
            exact glueRO_encOut dom hd HkdfSalt HkdfMask HmaskTail Hout Hsig Haux x
          · rw [dite_eq_right h]
        · funext p
          dsimp only
          by_cases h : dom.isSig p
          · rw [dite_eq_left h]
            obtain ⟨x, rfl⟩ := h
            rw [glueRO_encSig dom hd]; simp
          · rw [dite_eq_right h]
      right_inv := fun ⟨RO, uOut, uSig, uAux⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · funext p
          dsimp only; unfold glueRO
          split_ifs with h1 h2 h3 h4
          · simp [h1.choose_spec]
          · simp [h2.choose_spec]
          · exact dite_eq_left h3
          · change dom.isSig p at h4; dsimp only; rw [dite_eq_left h4]; simp
          · have hnot : ¬ (dom.isKdfSalt p ∨ dom.isKdfMask p ∨ dom.isOut p ∨ dom.isSig p) := by
              rintro (a | a | a | a)
              · exact h1 a
              · exact h2 a
              · exact h3 a
              · exact h4 a
            exact dite_eq_right hnot
        · funext ⟨p, hp⟩; dsimp only; exact dite_eq_right hp
        · funext ⟨p, hp⟩; dsimp only; exact dite_eq_right hp
        · funext ⟨p, hp⟩; dsimp only; exact dite_eq_left hp }
  have h1 :
      Pr{let RO ← $ᵗ (RawPreimage → Bytes32)}[E RO] =
      Pr{let x ← $ᵗ Ω₆}[E (glueRO dom x.2.2.1 x.2.2.2.1 x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 x.1)] := by
    rw [← SampleableType.prEvent_uniformSample_fst (β := UOut × USig × UAux) E]
    exact (SampleableType.prEvent_uniformSample_equiv e (fun y => E y.1)).symm
  rw [h1]
  rw [SampleableType.prEvent_uniformSample_prod]
  refine prEvent_bind_congr' _ _ _ fun Haux => ?_
  rw [SampleableType.prEvent_uniformSample_prod]
  refine prEvent_bind_congr' _ _ _ fun HmaskTail => ?_
  rw [SampleableType.prEvent_uniformSample_prod]
  refine prEvent_bind_congr' _ _ _ fun HkdfSalt => ?_
  rw [SampleableType.prEvent_uniformSample_prod]
  refine prEvent_bind_congr' _ _ _ fun HkdfMask => ?_
  rw [SampleableType.prEvent_uniformSample_prod]

/-- Exact measure-preserving partition equivalence for fresh-mode `glueROFresh` under `RoleDisjoint`. -/
theorem prEvent_singleRO_eq_glueROFresh {d : Nat}
    [Fintype Seed] [DecidableEq Seed] [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype RawPreimage] [DecidableEq RawPreimage]
    [SampleableType S]
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d) (hd : dom.RoleDisjoint)
    (E : (RawPreimage → Bytes32) → Prop) :
    Pr{let RO ← $ᵗ (RawPreimage → Bytes32)}[E RO] =
    Pr{let Haux ← $ᵗ (RawPreimage → Bytes32)
       let Hkdf ← $ᵗ (Seed × KdfIdx → S)
       let Hout ← $ᵗ (RawPreimage → Bytes32)
       let Hsig ← $ᵗ (RawPreimage → Fin (2 ^ 256))}[
      E (glueROFresh dom Hkdf Hout Hsig Haux)] := by
  classical
  let UOut := {p : RawPreimage // ¬ dom.isOut p} → Bytes32
  let USig := {p : RawPreimage // ¬ dom.isSig p} → Fin (2 ^ 256)
  let UAux := {p : RawPreimage // dom.isKdf p ∨ dom.isOut p ∨ dom.isSig p} → Bytes32
  let Ω₄ := (RawPreimage → Bytes32) × (Seed × KdfIdx → S) ×
            (RawPreimage → Bytes32) × (RawPreimage → Fin (2 ^ 256))
  let e : Ω₄ ≃ (RawPreimage → Bytes32) × (UOut × USig × UAux) :=
    { toFun := fun x =>
        (glueROFresh dom x.2.1 x.2.2.1 x.2.2.2 x.1,
         (fun p => x.2.2.1 p.1, fun p => x.2.2.2 p.1, fun p => x.1 p.1))
      invFun := fun y =>
        (fun p => if h : dom.isKdf p ∨ dom.isOut p ∨ dom.isSig p then y.2.2.2 ⟨p, h⟩ else y.1 p,
         fun k => dom.saltEquiv (y.1 (dom.encKdf k)),
         fun p => if h : dom.isOut p then y.1 p else y.2.1 ⟨p, h⟩,
         fun p => if h : dom.isSig p then bytes32EquivFin256 (y.1 p) else y.2.2.1 ⟨p, h⟩)
      left_inv := fun ⟨Haux, Hkdf, Hout, Hsig⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · funext p
          dsimp only
          by_cases h : dom.isKdf p ∨ dom.isOut p ∨ dom.isSig p
          · rw [dite_eq_left h]
          · rw [dite_eq_right h]
            push Not at h
            exact glueROFresh_other dom Hkdf Hout Hsig Haux p h.1 h.2.1 h.2.2
        · funext k; dsimp only; rw [glueROFresh_encKdf dom hd]; simp
        · funext p
          dsimp only
          by_cases h : dom.isOut p
          · rw [dite_eq_left h]; obtain ⟨x, rfl⟩ := h
            exact glueROFresh_encOut dom hd Hkdf Hout Hsig Haux x
          · rw [dite_eq_right h]
        · funext p
          dsimp only
          by_cases h : dom.isSig p
          · rw [dite_eq_left h]; obtain ⟨x, rfl⟩ := h
            rw [glueROFresh_encSig dom hd]; simp
          · rw [dite_eq_right h]
      right_inv := fun ⟨RO, uOut, uSig, uAux⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · funext p
          dsimp only; unfold glueROFresh
          split_ifs with h1 h2 h3
          · simp [h1.choose_spec]
          · exact dite_eq_left h2
          · change dom.isSig p at h3; dsimp only; rw [dite_eq_left h3]; simp
          · have hnot : ¬ (dom.isKdf p ∨ dom.isOut p ∨ dom.isSig p) := by
              rintro (a | a | a)
              · exact h1 a
              · exact h2 a
              · exact h3 a
            exact dite_eq_right hnot
        · funext ⟨p, hp⟩; dsimp only; exact dite_eq_right hp
        · funext ⟨p, hp⟩; dsimp only; exact dite_eq_right hp
        · funext ⟨p, hp⟩; dsimp only; exact dite_eq_left hp }
  have h1 :
      Pr{let RO ← $ᵗ (RawPreimage → Bytes32)}[E RO] =
      Pr{let x ← $ᵗ Ω₄}[E (glueROFresh dom x.2.1 x.2.2.1 x.2.2.2 x.1)] := by
    rw [← SampleableType.prEvent_uniformSample_fst (β := UOut × USig × UAux) E]
    exact (SampleableType.prEvent_uniformSample_equiv e (fun y => E y.1)).symm
  rw [h1]
  rw [SampleableType.prEvent_uniformSample_prod]
  refine prEvent_bind_congr' _ _ _ fun Haux => ?_
  rw [SampleableType.prEvent_uniformSample_prod]
  refine prEvent_bind_congr' _ _ _ fun Hkdf => ?_
  rw [SampleableType.prEvent_uniformSample_prod]

/-- Translate a single-RO strategy into a typed Layer-2 strategy using `(Haux, HmaskTail)`,
    routing every `.ro p` query to the unique role containing `p` (or `Haux p` if outside
    all four canonical roles). Answers all cross-role queries consistently. -/
noncomputable def singleToLayer2Strat {d : Nat} {α β : Type}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32) (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (leaf : α → β) :
    SingleROStrategy X V RawPreimage α →
    Layer2Strategy X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L β
  | .done out => .done (leaf out)
  | .hash x next => .hash x fun v => singleToLayer2Strat dom Haux HmaskTail leaf (next v)
  | .ro p next => by
    classical
    exact
      if h1 : ∃ x, dom.encKdfSalt x = p then
        .kdfSalt h1.choose.1 h1.choose.2 fun s =>
          singleToLayer2Strat dom Haux HmaskTail leaf (next (dom.saltEquiv.symm s))
      else if h2 : ∃ x, dom.encKdfMask x = p then
        .kdfMask h2.choose.1 h2.choose.2 fun l =>
          singleToLayer2Strat dom Haux HmaskTail leaf
            (next (dom.maskEquiv.symm (l, HmaskTail h2.choose)))
      else if _h3 : ∃ x, dom.encOut x = p then
        .hashOut p fun h => singleToLayer2Strat dom Haux HmaskTail leaf (next h)
      else if _h4 : ∃ x, dom.encSig x = p then
        .hashSig p fun z =>
          singleToLayer2Strat dom Haux HmaskTail leaf (next (bytes32EquivFin256.symm z))
      else
        singleToLayer2Strat dom Haux HmaskTail leaf (next (Haux p))

noncomputable def singleToLayer2Tree {d : Nat}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32) (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (a : SingleROTree X V M S L G RawPreimage) :
    Layer2Tree X V M S L (Fin (2 ^ 256)) G Seed KdfIdx RawPreimage Bytes32 RawPreimage :=
  singleToLayer2Strat dom Haux HmaskTail
    (fun
      | .output m ρ g => .output m ρ g
      | .request m next =>
        .request m fun rep => singleToLayer2Strat dom Haux HmaskTail id (next rep))
    a

/-- Translate a single-RO strategy into a typed Layer-2 strategy for Normal (`fresh`) mode. -/
noncomputable def singleFreshToLayer2Strat {d : Nat} {α β : Type}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32) (leaf : α → β) :
    SingleROStrategy X V RawPreimage α →
    Layer2Strategy X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L β
  | .done out => .done (leaf out)
  | .hash x next => .hash x fun v => singleFreshToLayer2Strat dom Haux leaf (next v)
  | .ro p next => by
    classical
    exact
      if h1 : ∃ x, dom.encKdf x = p then
        .kdfSalt h1.choose.1 h1.choose.2 fun s =>
          singleFreshToLayer2Strat dom Haux leaf (next (dom.saltEquiv.symm s))
      else if _h2 : ∃ x, dom.encOut x = p then
        .hashOut p fun h => singleFreshToLayer2Strat dom Haux leaf (next h)
      else if _h3 : ∃ x, dom.encSig x = p then
        .hashSig p fun z =>
          singleFreshToLayer2Strat dom Haux leaf (next (bytes32EquivFin256.symm z))
      else
        singleFreshToLayer2Strat dom Haux leaf (next (Haux p))

noncomputable def singleFreshToLayer2Tree {d : Nat}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32)
    (a : SingleROTree X V M S L G RawPreimage) :
    Layer2Tree X V M S L (Fin (2 ^ 256)) G Seed KdfIdx RawPreimage Bytes32 RawPreimage :=
  singleFreshToLayer2Strat dom Haux
    (fun
      | .output m ρ g => .output m ρ g
      | .request m next =>
        .request m fun rep => singleFreshToLayer2Strat dom Haux id (next rep))
    a

private theorem singleToLayer2Strat_trace_res {d : Nat} {α β : Type}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) (leaf : α → β) :
    ∀ (st : SingleROStrategy X V RawPreimage α) (seen : List Bytes32),
      ((singleToLayer2Strat dom Haux HmaskTail leaf st).trace
        { H, HkdfSalt, HkdfMask, Hout, Hsig } seen).1 =
        leaf (st.run H (glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux))
  | .done out, _ => rfl
  | .hash x next, seen =>
    singleToLayer2Strat_trace_res dom H HkdfSalt HkdfMask HmaskTail Hout Hsig Haux leaf (next (H x)) seen
  | .ro p next, seen => by
    classical
    unfold singleToLayer2Strat SingleROStrategy.run
    conv_rhs => rw [show glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux p =
      (if h1 : ∃ x, dom.encKdfSalt x = p then dom.saltEquiv.symm (HkdfSalt h1.choose)
       else if h2 : ∃ x, dom.encKdfMask x = p then dom.maskEquiv.symm (HkdfMask h2.choose, HmaskTail h2.choose)
       else if _h3 : ∃ x, dom.encOut x = p then Hout p
       else if _h4 : ∃ x, dom.encSig x = p then bytes32EquivFin256.symm (Hsig p)
       else Haux p) from rfl]
    split_ifs with h1 h2 h3 h4
    · simp only [Layer2Strategy.trace]
      exact singleToLayer2Strat_trace_res dom H HkdfSalt HkdfMask HmaskTail Hout Hsig Haux leaf _ seen
    · simp only [Layer2Strategy.trace]
      exact singleToLayer2Strat_trace_res dom H HkdfSalt HkdfMask HmaskTail Hout Hsig Haux leaf _ seen
    · simp only [Layer2Strategy.trace]
      exact singleToLayer2Strat_trace_res dom H HkdfSalt HkdfMask HmaskTail Hout Hsig Haux leaf _ (Hout p :: seen)
    · simp only [Layer2Strategy.trace]
      exact singleToLayer2Strat_trace_res dom H HkdfSalt HkdfMask HmaskTail Hout Hsig Haux leaf _ seen
    · exact singleToLayer2Strat_trace_res dom H HkdfSalt HkdfMask HmaskTail Hout Hsig Haux leaf _ seen

theorem singleToLayer2Strat_run {d : Nat} {α β : Type}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (H : X → V) (HkdfSalt : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) (leaf : α → β)
    (st : SingleROStrategy X V RawPreimage α) :
    (singleToLayer2Strat dom Haux HmaskTail leaf st).run
      { H, HkdfSalt, HkdfMask, Hout, Hsig } =
      leaf (st.run H (glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux)) :=
  singleToLayer2Strat_trace_res dom H HkdfSalt HkdfMask HmaskTail Hout Hsig Haux leaf st []

private theorem singleFreshToLayer2Strat_trace_res {d : Nat} {α β : Type}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (H : X → V) (Hkdf : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) (leaf : α → β) :
    ∀ (st : SingleROStrategy X V RawPreimage α) (seen : List Bytes32),
      ((singleFreshToLayer2Strat dom Haux leaf st).trace
        { H, HkdfSalt := Hkdf, HkdfMask, Hout, Hsig } seen).1 =
        leaf (st.run H (glueROFresh dom Hkdf Hout Hsig Haux))
  | .done out, _ => rfl
  | .hash x next, seen =>
    singleFreshToLayer2Strat_trace_res dom H Hkdf HkdfMask Hout Hsig Haux leaf (next (H x)) seen
  | .ro p next, seen => by
    classical
    unfold singleFreshToLayer2Strat SingleROStrategy.run
    conv_rhs => rw [show glueROFresh dom Hkdf Hout Hsig Haux p =
      (if h1 : ∃ x, dom.encKdf x = p then dom.saltEquiv.symm (Hkdf h1.choose)
       else if _h2 : ∃ x, dom.encOut x = p then Hout p
       else if _h3 : ∃ x, dom.encSig x = p then bytes32EquivFin256.symm (Hsig p)
       else Haux p) from rfl]
    split_ifs with h1 h2 h3
    · simp only [Layer2Strategy.trace]
      exact singleFreshToLayer2Strat_trace_res dom H Hkdf HkdfMask Hout Hsig Haux leaf _ seen
    · simp only [Layer2Strategy.trace]
      exact singleFreshToLayer2Strat_trace_res dom H Hkdf HkdfMask Hout Hsig Haux leaf _ (Hout p :: seen)
    · simp only [Layer2Strategy.trace]
      exact singleFreshToLayer2Strat_trace_res dom H Hkdf HkdfMask Hout Hsig Haux leaf _ seen
    · exact singleFreshToLayer2Strat_trace_res dom H Hkdf HkdfMask Hout Hsig Haux leaf _ seen

theorem singleFreshToLayer2Strat_run {d : Nat} {α β : Type}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (H : X → V) (Hkdf : Seed × KdfIdx → S) (HkdfMask : Seed × KdfIdx → L)
    (Hout : RawPreimage → Bytes32) (Hsig : RawPreimage → Fin (2 ^ 256))
    (Haux : RawPreimage → Bytes32) (leaf : α → β)
    (st : SingleROStrategy X V RawPreimage α) :
    (singleFreshToLayer2Strat dom Haux leaf st).run
      { H, HkdfSalt := Hkdf, HkdfMask, Hout, Hsig } =
      leaf (st.run H (glueROFresh dom Hkdf Hout Hsig Haux)) :=
  singleFreshToLayer2Strat_trace_res dom H Hkdf HkdfMask Hout Hsig Haux leaf st []

/-! ### Budget Preservation for `singleToLayer2Tree` and `singleFreshToLayer2Tree` -/

private theorem l2HashWithin_mono {α : Type} {leaf : α → Nat → Prop}
    (hmono : ∀ out q₁ q₂, q₁ ≤ q₂ → leaf out q₁ → leaf out q₂) :
    ∀ {st : Layer2Strategy X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L α}
      {q₁ q₂}, q₁ ≤ q₂ → st.HashWithin leaf q₁ → st.HashWithin leaf q₂
  | .done _, _, _, hle, .done _ _ hl => .done _ _ (hmono _ _ _ hle hl)
  | .hash x next, q₁ + 1, q₂, hle, .hash _ _ _ ih => by
    obtain ⟨q₂', rfl⟩ : ∃ q₂', q₂ = q₂' + 1 := ⟨q₂ - 1, by omega⟩
    exact .hash x next q₂' fun v => l2HashWithin_mono hmono (by omega) (ih v)
  | .kdfSalt _ _ _, _, _, hle, .kdfSalt _ _ _ _ ih =>
    .kdfSalt _ _ _ _ fun s => l2HashWithin_mono hmono hle (ih s)
  | .kdfMask _ _ _, _, _, hle, .kdfMask _ _ _ _ ih =>
    .kdfMask _ _ _ _ fun l => l2HashWithin_mono hmono hle (ih l)
  | .hashOut _ _, _, _, hle, .hashOut _ _ _ ih =>
    .hashOut _ _ _ fun h => l2HashWithin_mono hmono hle (ih h)
  | .hashSig _ _, _, _, hle, .hashSig _ _ _ ih =>
    .hashSig _ _ _ fun z => l2HashWithin_mono hmono hle (ih z)

private theorem l2KdfWithin_mono {α : Type} {leaf : α → Nat → Prop}
    (hmono : ∀ out q₁ q₂, q₁ ≤ q₂ → leaf out q₁ → leaf out q₂) :
    ∀ {st : Layer2Strategy X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L α}
      {q₁ q₂}, q₁ ≤ q₂ → st.KdfWithin leaf q₁ → st.KdfWithin leaf q₂
  | .done _, _, _, hle, .done _ _ hl => .done _ _ (hmono _ _ _ hle hl)
  | .hash _ _, _, _, hle, .hash _ _ _ ih =>
    .hash _ _ _ fun v => l2KdfWithin_mono hmono hle (ih v)
  | .kdfSalt sd idx next, q₁ + 1, q₂, hle, .kdfSalt _ _ _ _ ih => by
    obtain ⟨q₂', rfl⟩ : ∃ q₂', q₂ = q₂' + 1 := ⟨q₂ - 1, by omega⟩
    exact .kdfSalt sd idx next q₂' fun s => l2KdfWithin_mono hmono (by omega) (ih s)
  | .kdfMask sd idx next, q₁ + 1, q₂, hle, .kdfMask _ _ _ _ ih => by
    obtain ⟨q₂', rfl⟩ : ∃ q₂', q₂ = q₂' + 1 := ⟨q₂ - 1, by omega⟩
    exact .kdfMask sd idx next q₂' fun l => l2KdfWithin_mono hmono (by omega) (ih l)
  | .hashOut _ _, _, _, hle, .hashOut _ _ _ ih =>
    .hashOut _ _ _ fun h => l2KdfWithin_mono hmono hle (ih h)
  | .hashSig _ _, _, _, hle, .hashSig _ _ _ ih =>
    .hashSig _ _ _ fun z => l2KdfWithin_mono hmono hle (ih z)

private theorem l2OutWithin_mono {α : Type} {leaf : α → Nat → Prop}
    (hmono : ∀ out q₁ q₂, q₁ ≤ q₂ → leaf out q₁ → leaf out q₂) :
    ∀ {st : Layer2Strategy X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L α}
      {q₁ q₂}, q₁ ≤ q₂ → st.OutWithin leaf q₁ → st.OutWithin leaf q₂
  | .done _, _, _, hle, .done _ _ hl => .done _ _ (hmono _ _ _ hle hl)
  | .hash _ _, _, _, hle, .hash _ _ _ ih =>
    .hash _ _ _ fun v => l2OutWithin_mono hmono hle (ih v)
  | .kdfSalt _ _ _, _, _, hle, .kdfSalt _ _ _ _ ih =>
    .kdfSalt _ _ _ _ fun s => l2OutWithin_mono hmono hle (ih s)
  | .kdfMask _ _ _, _, _, hle, .kdfMask _ _ _ _ ih =>
    .kdfMask _ _ _ _ fun l => l2OutWithin_mono hmono hle (ih l)
  | .hashOut p next, q₁ + 1, q₂, hle, .hashOut _ _ _ ih => by
    obtain ⟨q₂', rfl⟩ : ∃ q₂', q₂ = q₂' + 1 := ⟨q₂ - 1, by omega⟩
    exact .hashOut p next q₂' fun h => l2OutWithin_mono hmono (by omega) (ih h)
  | .hashSig _ _, _, _, hle, .hashSig _ _ _ ih =>
    .hashSig _ _ _ fun z => l2OutWithin_mono hmono hle (ih z)

private theorem l2SigWithin_mono {α : Type} {leaf : α → Nat → Prop}
    (hmono : ∀ out q₁ q₂, q₁ ≤ q₂ → leaf out q₁ → leaf out q₂) :
    ∀ {st : Layer2Strategy X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L α}
      {q₁ q₂}, q₁ ≤ q₂ → st.SigWithin leaf q₁ → st.SigWithin leaf q₂
  | .done _, _, _, hle, .done _ _ hl => .done _ _ (hmono _ _ _ hle hl)
  | .hash _ _, _, _, hle, .hash _ _ _ ih =>
    .hash _ _ _ fun v => l2SigWithin_mono hmono hle (ih v)
  | .kdfSalt _ _ _, _, _, hle, .kdfSalt _ _ _ _ ih =>
    .kdfSalt _ _ _ _ fun s => l2SigWithin_mono hmono hle (ih s)
  | .kdfMask _ _ _, _, _, hle, .kdfMask _ _ _ _ ih =>
    .kdfMask _ _ _ _ fun l => l2SigWithin_mono hmono hle (ih l)
  | .hashOut _ _, _, _, hle, .hashOut _ _ _ ih =>
    .hashOut _ _ _ fun h => l2SigWithin_mono hmono hle (ih h)
  | .hashSig p next, q₁ + 1, q₂, hle, .hashSig _ _ _ ih => by
    obtain ⟨q₂', rfl⟩ : ∃ q₂', q₂ = q₂' + 1 := ⟨q₂ - 1, by omega⟩
    exact .hashSig p next q₂' fun z => l2SigWithin_mono hmono (by omega) (ih z)

private theorem singleToLayer2Strat_hashWithin {d : Nat} {α β : Type}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32) (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (leaf : α → β) (leafS : α → Nat → Prop) (leafL : β → Nat → Prop)
    (hleaf : ∀ out q, leafS out q → leafL (leaf out) q)
    {st : SingleROStrategy X V RawPreimage α} {q : Nat}
    (h : st.HashWithin leafS q) :
    (singleToLayer2Strat dom Haux HmaskTail leaf st).HashWithin leafL q := by
  induction h with
  | done out q hl => exact .done _ q (hleaf out q hl)
  | hash x next q _ ih => exact .hash x _ q fun v => ih v
  | ro p next q _ ih =>
    classical
    unfold singleToLayer2Strat
    split_ifs
    · exact .kdfSalt _ _ _ q fun s => ih _
    · exact .kdfMask _ _ _ q fun l => ih _
    · exact .hashOut _ _ q fun h => ih _
    · exact .hashSig _ _ q fun z => ih _
    · exact ih _

private theorem singleToLayer2Strat_kdfWithin {d : Nat} {α β : Type}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32) (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (leaf : α → β) (leafS : α → Nat → Prop) (leafL : β → Nat → Prop)
    (hmono : ∀ out q₁ q₂, q₁ ≤ q₂ → leafL out q₁ → leafL out q₂)
    (hleaf : ∀ out q, leafS out q → leafL (leaf out) q)
    {st : SingleROStrategy X V RawPreimage α} {q : Nat}
    (h : st.PredROWithin dom.isKdf leafS q) :
    (singleToLayer2Strat dom Haux HmaskTail leaf st).KdfWithin leafL q := by
  induction h with
  | done out q hl => exact .done _ q (hleaf out q hl)
  | hash x next q _ ih => exact .hash x _ q fun v => ih v
  | roHit p next q _ _ ih =>
    classical
    unfold singleToLayer2Strat
    split_ifs
    · exact .kdfSalt _ _ _ q fun s => ih _
    · exact .kdfMask _ _ _ q fun l => ih _
    · exact .hashOut _ _ (q + 1) fun h => l2KdfWithin_mono hmono (Nat.le_succ q) (ih _)
    · exact .hashSig _ _ (q + 1) fun z => l2KdfWithin_mono hmono (Nat.le_succ q) (ih _)
    · exact l2KdfWithin_mono hmono (Nat.le_succ q) (ih _)
  | roMiss p next q hnp _ ih =>
    classical
    unfold singleToLayer2Strat
    split_ifs with h1 h2
    · exact absurd (Or.inl h1) hnp
    · exact absurd (Or.inr h2) hnp
    · exact .hashOut _ _ q fun h => ih _
    · exact .hashSig _ _ q fun z => ih _
    · exact ih _

private theorem singleToLayer2Strat_outWithin {d : Nat} {α β : Type}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32) (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (leaf : α → β) (leafS : α → Nat → Prop) (leafL : β → Nat → Prop)
    (hmono : ∀ out q₁ q₂, q₁ ≤ q₂ → leafL out q₁ → leafL out q₂)
    (hleaf : ∀ out q, leafS out q → leafL (leaf out) q)
    {st : SingleROStrategy X V RawPreimage α} {q : Nat}
    (h : st.PredROWithin dom.isOut leafS q) :
    (singleToLayer2Strat dom Haux HmaskTail leaf st).OutWithin leafL q := by
  induction h with
  | done out q hl => exact .done _ q (hleaf out q hl)
  | hash x next q _ ih => exact .hash x _ q fun v => ih v
  | roHit p next q _ _ ih =>
    classical
    unfold singleToLayer2Strat
    split_ifs
    · exact .kdfSalt _ _ _ (q + 1) fun s => l2OutWithin_mono hmono (Nat.le_succ q) (ih _)
    · exact .kdfMask _ _ _ (q + 1) fun l => l2OutWithin_mono hmono (Nat.le_succ q) (ih _)
    · exact .hashOut _ _ q fun h => ih _
    · exact .hashSig _ _ (q + 1) fun z => l2OutWithin_mono hmono (Nat.le_succ q) (ih _)
    · exact l2OutWithin_mono hmono (Nat.le_succ q) (ih _)
  | roMiss p next q hnp _ ih =>
    classical
    unfold singleToLayer2Strat
    split_ifs with h1 h2 h3
    · exact .kdfSalt _ _ _ q fun s => ih _
    · exact .kdfMask _ _ _ q fun l => ih _
    · exact absurd h3 hnp
    · exact .hashSig _ _ q fun z => ih _
    · exact ih _

private theorem singleToLayer2Strat_sigWithin {d : Nat} {α β : Type}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32) (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (leaf : α → β) (leafS : α → Nat → Prop) (leafL : β → Nat → Prop)
    (hmono : ∀ out q₁ q₂, q₁ ≤ q₂ → leafL out q₁ → leafL out q₂)
    (hleaf : ∀ out q, leafS out q → leafL (leaf out) q)
    {st : SingleROStrategy X V RawPreimage α} {q : Nat}
    (h : st.PredROWithin dom.isSig leafS q) :
    (singleToLayer2Strat dom Haux HmaskTail leaf st).SigWithin leafL q := by
  induction h with
  | done out q hl => exact .done _ q (hleaf out q hl)
  | hash x next q _ ih => exact .hash x _ q fun v => ih v
  | roHit p next q _ _ ih =>
    classical
    unfold singleToLayer2Strat
    split_ifs
    · exact .kdfSalt _ _ _ (q + 1) fun s => l2SigWithin_mono hmono (Nat.le_succ q) (ih _)
    · exact .kdfMask _ _ _ (q + 1) fun l => l2SigWithin_mono hmono (Nat.le_succ q) (ih _)
    · exact .hashOut _ _ (q + 1) fun h => l2SigWithin_mono hmono (Nat.le_succ q) (ih _)
    · exact .hashSig _ _ q fun z => ih _
    · exact l2SigWithin_mono hmono (Nat.le_succ q) (ih _)
  | roMiss p next q hnp _ ih =>
    classical
    unfold singleToLayer2Strat
    split_ifs with h1 h2 h3 h4
    · exact .kdfSalt _ _ _ q fun s => ih _
    · exact .kdfMask _ _ _ q fun l => ih _
    · exact .hashOut _ _ q fun h => ih _
    · exact absurd h4 hnp
    · exact ih _

theorem singleToLayer2Tree_budgets {d : Nat}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32) (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (a : SingleROTree X V M S L G RawPreimage) (b : Layer2Budget)
    (hH : a.HashWithin SingleROMove.HashWithin b.qH)
    (hK : a.PredROWithin dom.isKdf (SingleROMove.PredROWithin dom.isKdf) b.qKdf)
    (hO : a.PredROWithin dom.isOut (SingleROMove.PredROWithin dom.isOut) b.qOut)
    (hS : a.PredROWithin dom.isSig (SingleROMove.PredROWithin dom.isSig) b.qSig) :
    let t := singleToLayer2Tree dom Haux HmaskTail a
    t.HashWithin Layer2Move.HashWithin b.qH ∧
    t.KdfWithin Layer2Move.KdfWithin b.qKdf ∧
    t.OutWithin Layer2Move.OutWithin b.qOut ∧
    t.SigWithin Layer2Move.SigWithin b.qSig := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine singleToLayer2Strat_hashWithin dom Haux HmaskTail _ _ _ ?_ hH
    intro mv q hmv; cases mv with
    | output _ _ _ => trivial
    | request _ next =>
      intro r; exact singleToLayer2Strat_hashWithin dom Haux HmaskTail _ _ _ (fun _ _ _ => trivial) (hmv r)
  · refine singleToLayer2Strat_kdfWithin dom Haux HmaskTail _ _ _
      (fun mv q₁ q₂ hle hmv => by
        cases mv with
        | output _ _ _ => trivial
        | request _ next => intro r; exact l2KdfWithin_mono (fun _ _ _ _ _ => trivial) hle (hmv r))
      ?_ hK
    intro mv q hmv; cases mv with
    | output _ _ _ => trivial
    | request _ next =>
      intro r
      exact singleToLayer2Strat_kdfWithin dom Haux HmaskTail _ _ _
        (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (hmv r)
  · refine singleToLayer2Strat_outWithin dom Haux HmaskTail _ _ _
      (fun mv q₁ q₂ hle hmv => by
        cases mv with
        | output _ _ _ => trivial
        | request _ next => intro r; exact l2OutWithin_mono (fun _ _ _ _ _ => trivial) hle (hmv r))
      ?_ hO
    intro mv q hmv; cases mv with
    | output _ _ _ => trivial
    | request _ next =>
      intro r
      exact singleToLayer2Strat_outWithin dom Haux HmaskTail _ _ _
        (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (hmv r)
  · refine singleToLayer2Strat_sigWithin dom Haux HmaskTail _ _ _
      (fun mv q₁ q₂ hle hmv => by
        cases mv with
        | output _ _ _ => trivial
        | request _ next => intro r; exact l2SigWithin_mono (fun _ _ _ _ _ => trivial) hle (hmv r))
      ?_ hS
    intro mv q hmv; cases mv with
    | output _ _ _ => trivial
    | request _ next =>
      intro r
      exact singleToLayer2Strat_sigWithin dom Haux HmaskTail _ _ _
        (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (hmv r)

private theorem singleFreshToLayer2Strat_hashWithin {d : Nat} {α β : Type}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32)
    (leaf : α → β) (leafS : α → Nat → Prop) (leafL : β → Nat → Prop)
    (hleaf : ∀ out q, leafS out q → leafL (leaf out) q)
    {st : SingleROStrategy X V RawPreimage α} {q : Nat}
    (h : st.HashWithin leafS q) :
    (singleFreshToLayer2Strat dom Haux leaf st).HashWithin leafL q := by
  induction h with
  | done out q hl => exact .done _ q (hleaf out q hl)
  | hash x next q _ ih => exact .hash x _ q fun v => ih v
  | ro p next q _ ih =>
    classical
    unfold singleFreshToLayer2Strat
    split_ifs
    · exact .kdfSalt _ _ _ q fun s => ih _
    · exact .hashOut _ _ q fun h => ih _
    · exact .hashSig _ _ q fun z => ih _
    · exact ih _

private theorem singleFreshToLayer2Strat_kdfWithin {d : Nat} {α β : Type}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32)
    (leaf : α → β) (leafS : α → Nat → Prop) (leafL : β → Nat → Prop)
    (hmono : ∀ out q₁ q₂, q₁ ≤ q₂ → leafL out q₁ → leafL out q₂)
    (hleaf : ∀ out q, leafS out q → leafL (leaf out) q)
    {st : SingleROStrategy X V RawPreimage α} {q : Nat}
    (h : st.PredROWithin dom.isKdf leafS q) :
    (singleFreshToLayer2Strat dom Haux leaf st).KdfWithin leafL q := by
  induction h with
  | done out q hl => exact .done _ q (hleaf out q hl)
  | hash x next q _ ih => exact .hash x _ q fun v => ih v
  | roHit p next q _ _ ih =>
    classical
    unfold singleFreshToLayer2Strat
    split_ifs
    · exact .kdfSalt _ _ _ q fun s => ih _
    · exact .hashOut _ _ (q + 1) fun h => l2KdfWithin_mono hmono (Nat.le_succ q) (ih _)
    · exact .hashSig _ _ (q + 1) fun z => l2KdfWithin_mono hmono (Nat.le_succ q) (ih _)
    · exact l2KdfWithin_mono hmono (Nat.le_succ q) (ih _)
  | roMiss p next q hnp _ ih =>
    classical
    unfold singleFreshToLayer2Strat
    split_ifs with h1
    · exact absurd h1 hnp
    · exact .hashOut _ _ q fun h => ih _
    · exact .hashSig _ _ q fun z => ih _
    · exact ih _

private theorem singleFreshToLayer2Strat_outWithin {d : Nat} {α β : Type}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32)
    (leaf : α → β) (leafS : α → Nat → Prop) (leafL : β → Nat → Prop)
    (hmono : ∀ out q₁ q₂, q₁ ≤ q₂ → leafL out q₁ → leafL out q₂)
    (hleaf : ∀ out q, leafS out q → leafL (leaf out) q)
    {st : SingleROStrategy X V RawPreimage α} {q : Nat}
    (h : st.PredROWithin dom.isOut leafS q) :
    (singleFreshToLayer2Strat dom Haux leaf st).OutWithin leafL q := by
  induction h with
  | done out q hl => exact .done _ q (hleaf out q hl)
  | hash x next q _ ih => exact .hash x _ q fun v => ih v
  | roHit p next q _ _ ih =>
    classical
    unfold singleFreshToLayer2Strat
    split_ifs
    · exact .kdfSalt _ _ _ (q + 1) fun s => l2OutWithin_mono hmono (Nat.le_succ q) (ih _)
    · exact .hashOut _ _ q fun h => ih _
    · exact .hashSig _ _ (q + 1) fun z => l2OutWithin_mono hmono (Nat.le_succ q) (ih _)
    · exact l2OutWithin_mono hmono (Nat.le_succ q) (ih _)
  | roMiss p next q hnp _ ih =>
    classical
    unfold singleFreshToLayer2Strat
    split_ifs with h1 h2
    · exact .kdfSalt _ _ _ q fun s => ih _
    · exact absurd h2 hnp
    · exact .hashSig _ _ q fun z => ih _
    · exact ih _

private theorem singleFreshToLayer2Strat_sigWithin {d : Nat} {α β : Type}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32)
    (leaf : α → β) (leafS : α → Nat → Prop) (leafL : β → Nat → Prop)
    (hmono : ∀ out q₁ q₂, q₁ ≤ q₂ → leafL out q₁ → leafL out q₂)
    (hleaf : ∀ out q, leafS out q → leafL (leaf out) q)
    {st : SingleROStrategy X V RawPreimage α} {q : Nat}
    (h : st.PredROWithin dom.isSig leafS q) :
    (singleFreshToLayer2Strat dom Haux leaf st).SigWithin leafL q := by
  induction h with
  | done out q hl => exact .done _ q (hleaf out q hl)
  | hash x next q _ ih => exact .hash x _ q fun v => ih v
  | roHit p next q _ _ ih =>
    classical
    unfold singleFreshToLayer2Strat
    split_ifs
    · exact .kdfSalt _ _ _ (q + 1) fun s => l2SigWithin_mono hmono (Nat.le_succ q) (ih _)
    · exact .hashOut _ _ (q + 1) fun h => l2SigWithin_mono hmono (Nat.le_succ q) (ih _)
    · exact .hashSig _ _ q fun z => ih _
    · exact l2SigWithin_mono hmono (Nat.le_succ q) (ih _)
  | roMiss p next q hnp _ ih =>
    classical
    unfold singleFreshToLayer2Strat
    split_ifs with h1 h2 h3
    · exact .kdfSalt _ _ _ q fun s => ih _
    · exact .hashOut _ _ q fun h => ih _
    · exact absurd h3 hnp
    · exact ih _

theorem singleFreshToLayer2Tree_budgets {d : Nat}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32)
    (a : SingleROTree X V M S L G RawPreimage) (b : Layer2Budget)
    (hH : a.HashWithin SingleROMove.HashWithin b.qH)
    (hK : a.PredROWithin dom.isKdf (SingleROMove.PredROWithin dom.isKdf) b.qKdf)
    (hO : a.PredROWithin dom.isOut (SingleROMove.PredROWithin dom.isOut) b.qOut)
    (hS : a.PredROWithin dom.isSig (SingleROMove.PredROWithin dom.isSig) b.qSig) :
    let t := singleFreshToLayer2Tree dom Haux a
    t.HashWithin Layer2Move.HashWithin b.qH ∧
    t.KdfWithin Layer2Move.KdfWithin b.qKdf ∧
    t.OutWithin Layer2Move.OutWithin b.qOut ∧
    t.SigWithin Layer2Move.SigWithin b.qSig := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine singleFreshToLayer2Strat_hashWithin dom Haux _ _ _ ?_ hH
    intro mv q hmv; cases mv with
    | output _ _ _ => trivial
    | request _ next =>
      intro r; exact singleFreshToLayer2Strat_hashWithin dom Haux _ _ _ (fun _ _ _ => trivial) (hmv r)
  · refine singleFreshToLayer2Strat_kdfWithin dom Haux _ _ _
      (fun mv q₁ q₂ hle hmv => by
        cases mv with
        | output _ _ _ => trivial
        | request _ next => intro r; exact l2KdfWithin_mono (fun _ _ _ _ _ => trivial) hle (hmv r))
      ?_ hK
    intro mv q hmv; cases mv with
    | output _ _ _ => trivial
    | request _ next =>
      intro r
      exact singleFreshToLayer2Strat_kdfWithin dom Haux _ _ _
        (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (hmv r)
  · refine singleFreshToLayer2Strat_outWithin dom Haux _ _ _
      (fun mv q₁ q₂ hle hmv => by
        cases mv with
        | output _ _ _ => trivial
        | request _ next => intro r; exact l2OutWithin_mono (fun _ _ _ _ _ => trivial) hle (hmv r))
      ?_ hO
    intro mv q hmv; cases mv with
    | output _ _ _ => trivial
    | request _ next =>
      intro r
      exact singleFreshToLayer2Strat_outWithin dom Haux _ _ _
        (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (hmv r)
  · refine singleFreshToLayer2Strat_sigWithin dom Haux _ _ _
      (fun mv q₁ q₂ hle hmv => by
        cases mv with
        | output _ _ _ => trivial
        | request _ next => intro r; exact l2SigWithin_mono (fun _ _ _ _ _ => trivial) hle (hmv r))
      ?_ hS
    intro mv q hmv; cases mv with
    | output _ _ _ => trivial
    | request _ next =>
      intro r
      exact singleFreshToLayer2Strat_sigWithin dom Haux _ _ _
        (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (hmv r)

end SingleROToLayer2

/-! ## 4. Concrete Literal BIP-143 + Lygos KDF Domains & Zero Role Overlap -/

section ConcreteBip143Domains

/-- Domain tag for `two-level` epoch salts (`b"lqsb/two-level/salt"`, `spend.rs:140`, 19 bytes). -/
def twoLevelSaltTag : List UInt8 :=
  [0x6c, 0x71, 0x73, 0x62, 0x2f, 0x74, 0x77, 0x6f, 0x2d,
   0x6c, 0x65, 0x76, 0x65, 0x6c, 0x2f, 0x73, 0x61, 0x6c, 0x74]

/-- Domain tag for `two-level` epoch masks (`b"lqsb/two-level/mask"`, `spend.rs:142`, 19 bytes). -/
def twoLevelMaskTag : List UInt8 :=
  [0x6c, 0x71, 0x73, 0x62, 0x2f, 0x74, 0x77, 0x6f, 0x2d,
   0x6c, 0x65, 0x76, 0x65, 0x6c, 0x2f, 0x6d, 0x61, 0x73, 0x6b]

theorem twoLevelSaltTag_length : twoLevelSaltTag.length = 19 := rfl
theorem twoLevelMaskTag_length : twoLevelMaskTag.length = 19 := rfl

/-- Literal `two-level` epoch salt KDF preimage (`SALT_TAG || seed || LE64(epoch)`, 59 bytes). -/
def kdfSaltPreimage : Bytes32 × UInt64 → List UInt8
  | (seed, epoch) => twoLevelSaltTag ++ bytes32ToList seed ++ le64 epoch

/-- Literal `two-level` epoch mask KDF preimage (`MASK_TAG || seed || LE64(epoch)`, 59 bytes). -/
def kdfMaskPreimage : Bytes32 × UInt64 → List UInt8
  | (seed, epoch) => twoLevelMaskTag ++ bytes32ToList seed ++ le64 epoch

/-- Literal `fresh` nonce KDF preimage (`seed || LE64(k)`, 40 bytes, `spend.rs:248`). -/
def kdfFreshPreimage : Bytes32 × UInt64 → List UInt8
  | (seed, k) => bytes32ToList seed ++ le64 k

theorem kdfSaltPreimage_length (x : Bytes32 × UInt64) : (kdfSaltPreimage x).length = 59 := by
  simp [kdfSaltPreimage, twoLevelSaltTag_length, bytes32ToList_length, le64_length]

theorem kdfMaskPreimage_length (x : Bytes32 × UInt64) : (kdfMaskPreimage x).length = 59 := by
  simp [kdfMaskPreimage, twoLevelMaskTag_length, bytes32ToList_length, le64_length]

theorem kdfFreshPreimage_length (x : Bytes32 × UInt64) : (kdfFreshPreimage x).length = 40 := by
  simp [kdfFreshPreimage, bytes32ToList_length, le64_length]

theorem kdfSaltPreimage_injective : Function.Injective kdfSaltPreimage := by
  rintro ⟨s₁, e₁⟩ ⟨s₂, e₂⟩ h
  dsimp only [kdfSaltPreimage] at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  obtain ⟨hs, he⟩ := append_inj_of_len_eq h1 (by rw [bytes32ToList_length, bytes32ToList_length])
  exact Prod.ext (bytes32ToList_inj hs) (le64_inj he)

theorem kdfMaskPreimage_injective : Function.Injective kdfMaskPreimage := by
  rintro ⟨s₁, e₁⟩ ⟨s₂, e₂⟩ h
  dsimp only [kdfMaskPreimage] at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  obtain ⟨hs, he⟩ := append_inj_of_len_eq h1 (by rw [bytes32ToList_length, bytes32ToList_length])
  exact Prod.ext (bytes32ToList_inj hs) (le64_inj he)

theorem kdfFreshPreimage_injective : Function.Injective kdfFreshPreimage := by
  rintro ⟨s₁, e₁⟩ ⟨s₂, e₂⟩ h
  dsimp only [kdfFreshPreimage] at h
  obtain ⟨hs, he⟩ := append_inj_of_len_eq h (by rw [bytes32ToList_length, bytes32ToList_length])
  exact Prod.ext (bytes32ToList_inj hs) (le64_inj he)

/-- `kdfSaltPreimage` and `kdfMaskPreimage` differ at byte 15 (`'s' = 0x73` vs `'m' = 0x6d`). -/
theorem kdfSaltPreimage_ne_kdfMaskPreimage (a b : Bytes32 × UInt64) :
    kdfSaltPreimage a ≠ kdfMaskPreimage b := by
  intro heq
  have h15 : (kdfSaltPreimage a)[15]'(by rw [kdfSaltPreimage_length]; omega) =
      (kdfMaskPreimage b)[15]'(by rw [kdfMaskPreimage_length]; omega) := by
    simp [heq]
  have hL : (kdfSaltPreimage a)[15]'(by rw [kdfSaltPreimage_length]; omega) =
      twoLevelSaltTag[15]'(by rw [twoLevelSaltTag_length]; omega) := by
    simp only [kdfSaltPreimage, List.append_assoc]
    exact List.getElem_append_left (by rw [twoLevelSaltTag_length]; omega)
  have hR : (kdfMaskPreimage b)[15]'(by rw [kdfMaskPreimage_length]; omega) =
      twoLevelMaskTag[15]'(by rw [twoLevelMaskTag_length]; omega) := by
    simp only [kdfMaskPreimage, List.append_assoc]
    exact List.getElem_append_left (by rw [twoLevelMaskTag_length]; omega)
  rw [hL, hR] at h15
  exact absurd h15 (by decide)

/-- `kdfSaltPreimage` (length 59, byte 16 = `'a'`) never equals `bip143EncodeOut`
    (if length 59, byte 16 is byte 0 of `le64 0`, i.e., `0x00`). -/
theorem kdfSaltPreimage_ne_bip143EncodeOut (a : Bytes32 × UInt64) (b : List Bip143TxOut × Bytes32) :
    kdfSaltPreimage a ≠ bip143EncodeOut b := by
  intro heq
  have hlen : (bip143EncodeOut b).length = 59 := by rw [← heq, kdfSaltPreimage_length]
  have hmlen : (serializeOutputs b.1).length = 16 := by
    simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length] at hlen
    omega
  have h16 : (kdfSaltPreimage a)[16]'(by rw [kdfSaltPreimage_length]; omega) =
      (bip143EncodeOut b)[16]'(by rw [hlen]; omega) := by
    simp [heq]
  have hL : (kdfSaltPreimage a)[16]'(by rw [kdfSaltPreimage_length]; omega) = (0x61 : UInt8) := by
    simp only [kdfSaltPreimage, List.append_assoc]
    rw [List.getElem_append_left (by rw [twoLevelSaltTag_length]; omega)]
    rfl
  have hR : (bip143EncodeOut b)[16]'(by rw [hlen]; omega) = (0 : UInt8) := by
    simp only [bip143EncodeOut]
    rw [List.getElem_append_right (by omega)]
    simp only [hmlen, Nat.sub_self, serializeNonceOut, List.append_assoc, le64]
    rfl
  rw [hL, hR] at h16
  exact absurd h16 (by decide)

/-- `kdfMaskPreimage` (length 59, byte 16 = `'a'`) never equals `bip143EncodeOut`
    (if length 59, byte 16 is `0x00`). -/
theorem kdfMaskPreimage_ne_bip143EncodeOut (a : Bytes32 × UInt64) (b : List Bip143TxOut × Bytes32) :
    kdfMaskPreimage a ≠ bip143EncodeOut b := by
  intro heq
  have hlen : (bip143EncodeOut b).length = 59 := by rw [← heq, kdfMaskPreimage_length]
  have hmlen : (serializeOutputs b.1).length = 16 := by
    simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length] at hlen
    omega
  have h16 : (kdfMaskPreimage a)[16]'(by rw [kdfMaskPreimage_length]; omega) =
      (bip143EncodeOut b)[16]'(by rw [hlen]; omega) := by
    simp [heq]
  have hL : (kdfMaskPreimage a)[16]'(by rw [kdfMaskPreimage_length]; omega) = (0x61 : UInt8) := by
    simp only [kdfMaskPreimage, List.append_assoc]
    rw [List.getElem_append_left (by rw [twoLevelMaskTag_length]; omega)]
    rfl
  have hR : (bip143EncodeOut b)[16]'(by rw [hlen]; omega) = (0 : UInt8) := by
    simp only [bip143EncodeOut]
    rw [List.getElem_append_right (by omega)]
    simp only [hmlen, Nat.sub_self, serializeNonceOut, List.append_assoc, le64]
    rfl
  rw [hL, hR] at h16
  exact absurd h16 (by decide)

/-- `kdfFreshPreimage` (length 40) never equals `bip143EncodeOut` (length `≥ 43`). -/
theorem kdfFreshPreimage_ne_bip143EncodeOut (a : Bytes32 × UInt64) (b : List Bip143TxOut × Bytes32) :
    kdfFreshPreimage a ≠ bip143EncodeOut b := by
  intro heq
  have hlen := congrArg List.length heq
  rw [kdfFreshPreimage_length] at hlen
  simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length] at hlen
  omega

theorem compactSize_length_ge (n : Nat) : 1 ≤ (compactSize n).length := by
  unfold compactSize
  split_ifs <;> simp [le16_length, le32_length, le64_length]

/-- Every canonical BIP-143 sighash preimage has length `≥ 157` bytes. -/
theorem bip143EncodeSig_length_ge {d : Nat} (ctx : Bip143VaultContext d)
    (x : Fin d × Bytes32 × UInt32) : 157 ≤ (bip143EncodeSig ctx x).length := by
  rcases x with ⟨i, h, lt⟩
  have hcs := compactSize_length_ge (ctx.scriptCodes i).length
  simp only [bip143EncodeSig, List.length_append, le32_length, le64_length,
    bytes32ToList_length, bytes36ToList_length]
  omega

theorem kdfSaltPreimage_ne_bip143EncodeSig {d : Nat} (ctx : Bip143VaultContext d)
    (a : Bytes32 × UInt64) (b : Fin d × Bytes32 × UInt32) :
    kdfSaltPreimage a ≠ bip143EncodeSig ctx b := by
  intro heq
  have hlen := congrArg List.length heq
  have hge := bip143EncodeSig_length_ge ctx b
  rw [kdfSaltPreimage_length] at hlen
  omega

theorem kdfMaskPreimage_ne_bip143EncodeSig {d : Nat} (ctx : Bip143VaultContext d)
    (a : Bytes32 × UInt64) (b : Fin d × Bytes32 × UInt32) :
    kdfMaskPreimage a ≠ bip143EncodeSig ctx b := by
  intro heq
  have hlen := congrArg List.length heq
  have hge := bip143EncodeSig_length_ge ctx b
  rw [kdfMaskPreimage_length] at hlen
  omega

theorem kdfFreshPreimage_ne_bip143EncodeSig {d : Nat} (ctx : Bip143VaultContext d)
    (a : Bytes32 × UInt64) (b : Fin d × Bytes32 × UInt32) :
    kdfFreshPreimage a ≠ bip143EncodeSig ctx b := by
  intro heq
  have hlen := congrArg List.length heq
  have hge := bip143EncodeSig_length_ge ctx b
  rw [kdfFreshPreimage_length] at hlen
  omega

/-- When `ctx.sequence` has a nonzero second byte (in particular for final sequence
    `0xffffffff`, `SPEND_SEQUENCE` in `spend.rs`), `bip143EncodeOut` and `bip143EncodeSig ctx`
    are strictly disjoint: at offset `len - 43`, `bip143EncodeOut` holds byte 0 of `le64 0`
    (`0x00`), whereas `bip143EncodeSig` holds byte 1 of `le32 ctx.sequence` (`0xff`). -/
theorem bip143EncodeOut_ne_bip143EncodeSig {d : Nat} (ctx : Bip143VaultContext d)
    (hseq : (ctx.sequence.toNat / 256) % 256 ≠ 0)
    (a : List Bip143TxOut × Bytes32) (b : Fin d × Bytes32 × UInt32) :
    bip143EncodeOut a ≠ bip143EncodeSig ctx b := by
  intro heq
  rcases b with ⟨i, h, lt⟩
  let prefSig : List UInt8 :=
    le32 ctx.version ++ bytes32ToList ctx.hashPrevouts ++ bytes32ToList ctx.hashSequence ++
    bytes36ToList ctx.outpoint ++ compactSize (ctx.scriptCodes i).length ++
    ctx.scriptCodes i ++ le64 ctx.amount
  let tailSig : List UInt8 :=
    le32 ctx.sequence ++ bytes32ToList h ++ le32 lt ++ le32 ctx.hashType
  have hsigEq : bip143EncodeSig ctx (i, h, lt) = prefSig ++ tailSig := by
    simp only [bip143EncodeSig, prefSig, tailSig, List.append_assoc]
  have htailSigLen : tailSig.length = 44 := by
    simp [tailSig, le32_length, bytes32ToList_length]
  have htot : (bip143EncodeOut a).length = prefSig.length + 44 := by
    rw [heq, hsigEq, List.length_append, htailSigLen]
  have hmlen : (serializeOutputs a.1).length = prefSig.length + 1 := by
    simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length] at htot
    omega
  have hidx_lt : prefSig.length + 1 < (bip143EncodeOut a).length := by omega
  have hbyte : (bip143EncodeOut a)[prefSig.length + 1]'hidx_lt =
      (prefSig ++ tailSig)[prefSig.length + 1]'(by rw [← hsigEq, ← heq]; exact hidx_lt) := by
    simp [heq, hsigEq]
  have hL : (bip143EncodeOut a)[prefSig.length + 1]'hidx_lt = (0 : UInt8) := by
    simp only [bip143EncodeOut]
    rw [List.getElem_append_right (by omega)]
    simp only [hmlen, Nat.sub_self, serializeNonceOut, List.append_assoc, le64]
    rfl
  have hR : (prefSig ++ tailSig)[prefSig.length + 1]'(by rw [← hsigEq, ← heq]; exact hidx_lt) =
      UInt8.ofNat ((ctx.sequence.toNat / 256) % 256) := by
    rw [List.getElem_append_right (by omega)]
    have hsub : prefSig.length + 1 - prefSig.length = 1 := by omega
    simp only [hsub, tailSig, List.append_assoc, le32]
    rfl
  rw [hL, hR] at hbyte
  have hnat := congrArg UInt8.toNat hbyte
  simp only [uint8_ofNat_toNat, Nat.mod_mod] at hnat
  exact hseq hnat.symm

/-- `serializeTxOut o` NEVER equals `kdfSaltPreimage` (byte 8 of `SALT_TAG` is `0x2d = 45`,
    which as a CompactSize prefix would force `len(serializeTxOut o) = 8 + 1 + 45 = 54 ≠ 59`). -/
theorem serializeTxOut_ne_kdfSaltPreimage (o : Bip143TxOut) (x : Bytes32 × UInt64) :
    serializeTxOut o ≠ kdfSaltPreimage x := by
  intro heq
  have hlen : (serializeTxOut o).length = 59 := by rw [heq, kdfSaltPreimage_length]
  have h8 : (serializeTxOut o)[8]'(by omega) =
      (kdfSaltPreimage x)[8]'(by rw [kdfSaltPreimage_length]; omega) := by
    simp [heq]
  have hR : (kdfSaltPreimage x)[8]'(by rw [kdfSaltPreimage_length]; omega) =
      twoLevelSaltTag[8]'(by rw [twoLevelSaltTag_length]; omega) := by
    simp only [kdfSaltPreimage, List.append_assoc]
    exact List.getElem_append_left (by rw [twoLevelSaltTag_length]; omega)
  have htag8 : twoLevelSaltTag[8]'(by rw [twoLevelSaltTag_length]; omega) = (45 : UInt8) := rfl
  rw [hR, htag8] at h8
  unfold serializeTxOut at h8 hlen
  simp only [List.append_assoc] at h8
  rw [List.getElem_append_right (by rw [le64_length])] at h8
  simp only [le64_length, Nat.sub_self] at h8
  unfold compactSize at h8 hlen
  split_ifs at h8 hlen with h1 h2 h3
  · simp only [List.cons_append, List.getElem_cons_zero] at h8
    have hnat := congrArg UInt8.toNat h8
    simp only [uint8_ofNat_toNat, Nat.mod_eq_of_lt (by omega : o.scriptPubKey.length < 256)] at hnat
    simp only [List.length_append, le64_length, List.length_singleton] at hlen
    have h45 : (45 : UInt8).toNat = 45 := rfl
    omega
  · simp only [List.cons_append, List.getElem_cons_zero] at h8
    exact absurd h8 (by decide)
  · simp only [List.cons_append, List.getElem_cons_zero] at h8
    exact absurd h8 (by decide)
  · simp only [List.cons_append, List.getElem_cons_zero] at h8
    exact absurd h8 (by decide)

/-- `serializeTxOut o` NEVER equals `kdfMaskPreimage` (same byte 8 = `0x2d = 45` obstruction). -/
theorem serializeTxOut_ne_kdfMaskPreimage (o : Bip143TxOut) (x : Bytes32 × UInt64) :
    serializeTxOut o ≠ kdfMaskPreimage x := by
  intro heq
  have hlen : (serializeTxOut o).length = 59 := by rw [heq, kdfMaskPreimage_length]
  have h8 : (serializeTxOut o)[8]'(by omega) =
      (kdfMaskPreimage x)[8]'(by rw [kdfMaskPreimage_length]; omega) := by
    simp [heq]
  have hR : (kdfMaskPreimage x)[8]'(by rw [kdfMaskPreimage_length]; omega) =
      twoLevelMaskTag[8]'(by rw [twoLevelMaskTag_length]; omega) := by
    simp only [kdfMaskPreimage, List.append_assoc]
    exact List.getElem_append_left (by rw [twoLevelMaskTag_length]; omega)
  have htag8 : twoLevelMaskTag[8]'(by rw [twoLevelMaskTag_length]; omega) = (45 : UInt8) := rfl
  rw [hR, htag8] at h8
  unfold serializeTxOut at h8 hlen
  simp only [List.append_assoc] at h8
  rw [List.getElem_append_right (by rw [le64_length])] at h8
  simp only [le64_length, Nat.sub_self] at h8
  unfold compactSize at h8 hlen
  split_ifs at h8 hlen with h1 h2 h3
  · simp only [List.cons_append, List.getElem_cons_zero] at h8
    have hnat := congrArg UInt8.toNat h8
    simp only [uint8_ofNat_toNat, Nat.mod_eq_of_lt (by omega : o.scriptPubKey.length < 256)] at hnat
    simp only [List.length_append, le64_length, List.length_singleton] at hlen
    have h45 : (45 : UInt8).toNat = 45 := rfl
    omega
  · simp only [List.cons_append, List.getElem_cons_zero] at h8
    exact absurd h8 (by decide)
  · simp only [List.cons_append, List.getElem_cons_zero] at h8
    exact absurd h8 (by decide)
  · simp only [List.cons_append, List.getElem_cons_zero] at h8
    exact absurd h8 (by decide)

/-- Any output with `scriptPubKey.length ≤ 147` (covering all standard Bitcoin outputs:
    P2WPKH 22B, P2SH 23B, P2PKH 25B, P2WSH 34B, P2TR 34B, OP_RETURN ≤ 83B) has
    `(serializeTxOut o).length ≤ 156 < 157`, so it never equals any `bip143EncodeSig ctx`. -/
theorem serializeTxOut_ne_bip143EncodeSig_of_spk_le {d : Nat} (ctx : Bip143VaultContext d)
    (o : Bip143TxOut) (hspk : o.scriptPubKey.length ≤ 147) (x : Fin d × Bytes32 × UInt32) :
    serializeTxOut o ≠ bip143EncodeSig ctx x := by
  intro heq
  have hlen := congrArg List.length heq
  have hge := bip143EncodeSig_length_ge ctx x
  have hcs : (compactSize o.scriptPubKey.length).length = 1 := by
    unfold compactSize; rw [ite_eq_left (by omega)]; rfl
  simp only [serializeTxOut, List.length_append, le64_length, hcs] at hlen
  omega

/-- Any output with `scriptPubKey.length ≠ 31` has `(serializeTxOut o).length ≠ 40`,
    so it never equals any `kdfFreshPreimage`. -/
theorem serializeTxOut_ne_kdfFreshPreimage_of_spk_ne (o : Bip143TxOut)
    (hspk : o.scriptPubKey.length ≠ 31) (x : Bytes32 × UInt64) :
    serializeTxOut o ≠ kdfFreshPreimage x := by
  intro heq
  have hlen := congrArg List.length heq
  rw [kdfFreshPreimage_length] at hlen
  unfold serializeTxOut compactSize at hlen
  split_ifs at hlen with h1 h2 h3
  · simp only [List.length_append, le64_length, List.length_singleton] at hlen; omega
  · simp only [List.length_append, le64_length, List.length_cons, le16_length] at hlen; omega
  · simp only [List.length_append, le64_length, List.length_cons, le32_length] at hlen; omega
  · simp only [List.length_append, le64_length, List.length_cons, le64_length] at hlen; omega

/-- Finite bounded payment-output message type: payment lists `m` whose serialized
    `hashOutputs` preimage fits within `maxLen` bytes (`(serializeOutputs m).length + 43 ≤ maxLen`). -/
abbrev Bip143BoundedMsg (maxLen : Nat) :=
  {m : List Bip143TxOut // (serializeOutputs m).length + 43 ≤ maxLen}

theorem bip143BoundedMsg_injective (maxLen : Nat) :
    Function.Injective (fun m : Bip143BoundedMsg maxLen =>
      toBoundedBytes (maxLen := maxLen) (serializeOutputs m.1) (by have := m.2; omega)) := by
  rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ h
  exact Subtype.ext (serializeOutputs_injective (toBoundedBytes_injective _ _ h))

noncomputable instance instFintypeBip143BoundedMsg (maxLen : Nat) :
    Fintype (Bip143BoundedMsg maxLen) :=
  Fintype.ofInjective
    (fun m : Bip143BoundedMsg maxLen =>
      toBoundedBytes (maxLen := maxLen) (serializeOutputs m.1) (by have := m.2; omega))
    (bip143BoundedMsg_injective maxLen)

/-- Restrict a `SingleRODomain` to a subtype or embedded message space `f : M₁ ↪ M₂`. -/
def SingleRODomain.comapMsg {M₁ M₂ S L Seed KdfIdx RawPreimage : Type} {d : Nat}
    (dom : SingleRODomain M₂ S L Seed KdfIdx RawPreimage d) (f : M₁ ↪ M₂) :
    SingleRODomain M₁ S L Seed KdfIdx RawPreimage d where
  encKdfSalt := dom.encKdfSalt
  encKdfMask := dom.encKdfMask
  encOut ms := dom.encOut (f ms.1, ms.2)
  encSig := dom.encSig
  saltEquiv := dom.saltEquiv
  MaskTail := dom.MaskTail
  maskEquiv := dom.maskEquiv

theorem SingleRODomain.comapMsg_roleDisjoint {M₁ M₂ S L Seed KdfIdx RawPreimage : Type} {d : Nat}
    (dom : SingleRODomain M₂ S L Seed KdfIdx RawPreimage d) (f : M₁ ↪ M₂) (hd : dom.RoleDisjoint) :
    (dom.comapMsg f).RoleDisjoint := by
  refine ⟨hd.1, hd.2.1, ?_, hd.2.2.2.1, hd.2.2.2.2.1,
    fun a b => hd.2.2.2.2.2.1 a (f b.1, b.2), hd.2.2.2.2.2.2.1,
    fun a b => hd.2.2.2.2.2.2.2.1 a (f b.1, b.2), hd.2.2.2.2.2.2.2.2.1,
    fun a b => hd.2.2.2.2.2.2.2.2.2 (f a.1, a.2) b⟩
  rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ h
  have heq := hd.2.2.1 h
  exact Prod.ext (f.injective (Prod.mk.inj heq).1) (Prod.mk.inj heq).2

/-- Restrict a `SingleROFreshDomain` to a subtype or embedded message space `f : M₁ ↪ M₂`. -/
def SingleROFreshDomain.comapMsg {M₁ M₂ S L Seed KdfIdx RawPreimage : Type} {d : Nat}
    (dom : SingleROFreshDomain M₂ S L Seed KdfIdx RawPreimage d) (f : M₁ ↪ M₂) :
    SingleROFreshDomain M₁ S L Seed KdfIdx RawPreimage d where
  encKdf := dom.encKdf
  encOut ms := dom.encOut (f ms.1, ms.2)
  encSig := dom.encSig
  saltEquiv := dom.saltEquiv

theorem SingleROFreshDomain.comapMsg_roleDisjoint {M₁ M₂ S L Seed KdfIdx RawPreimage : Type} {d : Nat}
    (dom : SingleROFreshDomain M₂ S L Seed KdfIdx RawPreimage d) (f : M₁ ↪ M₂) (hd : dom.RoleDisjoint) :
    (dom.comapMsg f).RoleDisjoint := by
  refine ⟨hd.1, ?_, hd.2.2.1,
    fun a b => hd.2.2.2.1 a (f b.1, b.2), hd.2.2.2.2.1,
    fun a b => hd.2.2.2.2.2 (f a.1, a.2) b⟩
  rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ h
  have heq := hd.2.1 h
  exact Prod.ext (f.injective (Prod.mk.inj heq).1) (Prod.mk.inj heq).2

/-- Concrete single-RO domain for **Two-Level (`2×`)** on `RawPreimage = BoundedBytes maxLen`
    with `S = BitVec 256`, `L = BitVec 32`, `Seed = Bytes32`, `KdfIdx = UInt64`, matching
    `crates/lygos-qsb/src/spend.rs` and `tx.rs:141` byte-for-byte. -/
def bip143TwoLevelDomain {d maxLen : Nat} (ctx : Bip143VaultContext d)
    (hKdfBound : 59 ≤ maxLen)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxLen) :
    SingleRODomain (Bip143BoundedMsg maxLen) (BitVec 256) (BitVec 32)
      Bytes32 UInt64 (BoundedBytes maxLen) d where
  encKdfSalt x := toBoundedBytes (kdfSaltPreimage x) (by rw [kdfSaltPreimage_length]; exact hKdfBound)
  encKdfMask x := toBoundedBytes (kdfMaskPreimage x) (by rw [kdfMaskPreimage_length]; exact hKdfBound)
  encOut ms :=
    toBoundedBytes (bip143EncodeOut (ms.1.1, bytes32EquivBitVec256.symm ms.2)) (by
      have h := ms.1.2
      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]
      exact h)
  encSig x :=
    toBoundedBytes (bip143EncodeSig ctx (x.1, x.2.1, uint32EquivBitVec32.symm x.2.2)) (hSigBound _)
  saltEquiv := bytes32EquivBitVec256
  MaskTail := Fin 28 → UInt8
  maskEquiv := bytes32MaskEquiv

/-- **Kernel-checked zero role overlap (`RoleDisjoint`) for literal BIP-143 + Lygos two-level KDF**,
    requiring only final sequence `ctx.sequence = 0xffffffff` (in fact `(sequence / 256) % 256 ≠ 0`). -/
theorem bip143TwoLevelDomain_roleDisjoint {d maxLen : Nat} (ctx : Bip143VaultContext d)
    (hKdfBound : 59 ≤ maxLen)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxLen)
    (hseq : (ctx.sequence.toNat / 256) % 256 ≠ 0) :
    (bip143TwoLevelDomain ctx hKdfBound hSigBound).RoleDisjoint := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h; dsimp only [bip143TwoLevelDomain] at h
    exact kdfSaltPreimage_injective (toBoundedBytes_injective _ _ h)
  · intro a b h; dsimp only [bip143TwoLevelDomain] at h
    exact kdfMaskPreimage_injective (toBoundedBytes_injective _ _ h)
  · rintro ⟨⟨m₁, hm₁⟩, s₁⟩ ⟨⟨m₂, hm₂⟩, s₂⟩ h; dsimp only [bip143TwoLevelDomain] at h
    have heq := bip143EncodeOut_injective (toBoundedBytes_injective _ _ h)
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Subtype.ext heq.1) (bytes32EquivBitVec256.symm.injective heq.2)
  · rintro ⟨i₁, h₁, l₁⟩ ⟨i₂, h₂, l₂⟩ h; dsimp only [bip143TwoLevelDomain] at h
    have heq := bip143EncodeSig_injective ctx (toBoundedBytes_injective _ _ h)
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.1 (Prod.ext heq.2.1 (uint32EquivBitVec32.symm.injective heq.2.2))
  · intro a b h; dsimp only [bip143TwoLevelDomain] at h
    exact kdfSaltPreimage_ne_kdfMaskPreimage a b (toBoundedBytes_injective _ _ h)
  · intro a b h; dsimp only [bip143TwoLevelDomain] at h
    exact kdfSaltPreimage_ne_bip143EncodeOut a _ (toBoundedBytes_injective _ _ h)
  · intro a b h; dsimp only [bip143TwoLevelDomain] at h
    exact kdfSaltPreimage_ne_bip143EncodeSig ctx a _ (toBoundedBytes_injective _ _ h)
  · intro a b h; dsimp only [bip143TwoLevelDomain] at h
    exact kdfMaskPreimage_ne_bip143EncodeOut a _ (toBoundedBytes_injective _ _ h)
  · intro a b h; dsimp only [bip143TwoLevelDomain] at h
    exact kdfMaskPreimage_ne_bip143EncodeSig ctx a _ (toBoundedBytes_injective _ _ h)
  · intro a b h; dsimp only [bip143TwoLevelDomain] at h
    exact bip143EncodeOut_ne_bip143EncodeSig ctx hseq _ _ (toBoundedBytes_injective _ _ h)

/-- Concrete single-RO domain for **Normal (`fresh`)** on `RawPreimage = BoundedBytes maxLen`
    with `S = BitVec 256`, `L = BitVec 32`, `Seed = Bytes32`, `KdfIdx = UInt64`, matching
    `crates/lygos-qsb/src/spend.rs:248` and `tx.rs:141` byte-for-byte. -/
def bip143FreshDomain {d maxLen : Nat} (ctx : Bip143VaultContext d)
    (hKdfBound : 40 ≤ maxLen)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxLen) :
    SingleROFreshDomain (Bip143BoundedMsg maxLen) (BitVec 256) (BitVec 32)
      Bytes32 UInt64 (BoundedBytes maxLen) d where
  encKdf x := toBoundedBytes (kdfFreshPreimage x) (by rw [kdfFreshPreimage_length]; exact hKdfBound)
  encOut ms :=
    toBoundedBytes (bip143EncodeOut (ms.1.1, bytes32EquivBitVec256.symm ms.2)) (by
      have h := ms.1.2
      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]
      exact h)
  encSig x :=
    toBoundedBytes (bip143EncodeSig ctx (x.1, x.2.1, uint32EquivBitVec32.symm x.2.2)) (hSigBound _)
  saltEquiv := bytes32EquivBitVec256

/-- **Kernel-checked zero role overlap (`RoleDisjoint`) for literal BIP-143 + Lygos fresh KDF.** -/
theorem bip143FreshDomain_roleDisjoint {d maxLen : Nat} (ctx : Bip143VaultContext d)
    (hKdfBound : 40 ≤ maxLen)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxLen)
    (hseq : (ctx.sequence.toNat / 256) % 256 ≠ 0) :
    (bip143FreshDomain ctx hKdfBound hSigBound).RoleDisjoint := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h; dsimp only [bip143FreshDomain] at h
    exact kdfFreshPreimage_injective (toBoundedBytes_injective _ _ h)
  · rintro ⟨⟨m₁, hm₁⟩, s₁⟩ ⟨⟨m₂, hm₂⟩, s₂⟩ h; dsimp only [bip143FreshDomain] at h
    have heq := bip143EncodeOut_injective (toBoundedBytes_injective _ _ h)
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Subtype.ext heq.1) (bytes32EquivBitVec256.symm.injective heq.2)
  · rintro ⟨i₁, h₁, l₁⟩ ⟨i₂, h₂, l₂⟩ h; dsimp only [bip143FreshDomain] at h
    have heq := bip143EncodeSig_injective ctx (toBoundedBytes_injective _ _ h)
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.1 (Prod.ext heq.2.1 (uint32EquivBitVec32.symm.injective heq.2.2))
  · intro a b h; dsimp only [bip143FreshDomain] at h
    exact kdfFreshPreimage_ne_bip143EncodeOut a _ (toBoundedBytes_injective _ _ h)
  · intro a b h; dsimp only [bip143FreshDomain] at h
    exact kdfFreshPreimage_ne_bip143EncodeSig ctx a _ (toBoundedBytes_injective _ _ h)
  · intro a b h; dsimp only [bip143FreshDomain] at h
    exact bip143EncodeOut_ne_bip143EncodeSig ctx hseq _ _ (toBoundedBytes_injective _ _ h)

/-- All-zero 32-byte array (used for `ANYONECANPAY` / `SIGHASH_NONE` / `SIGHASH_SINGLE`
    empty slots in `bip143_preimage`, `tx.rs:149`). -/
def zeroBytes32 : Bytes32 := fun _ => 0

/-- Literal BIP-143 sighash preimage for ANY sighash byte `v : Fin 256` (`tx.rs:141`), given
    the precomputed `outputsHash : Bytes32` for that hash type. -/
def bip143GeneralPreimage {d : Nat} (ctx : Bip143VaultContext d)
    (i : Fin d) (outputsHash : Bytes32) (lt : UInt32) (v : Fin 256) : List UInt8 :=
  let base := v.val % 32
  let acp := (v.val / 128) % 2 = 1
  let prevouts := if acp then zeroBytes32 else ctx.hashPrevouts
  let sequences := if acp ∨ base = 2 ∨ base = 3 then zeroBytes32 else ctx.hashSequence
  le32 ctx.version ++
  bytes32ToList prevouts ++
  bytes32ToList sequences ++
  bytes36ToList ctx.outpoint ++
  compactSize (ctx.scriptCodes i).length ++
  ctx.scriptCodes i ++
  le64 ctx.amount ++
  le32 ctx.sequence ++
  bytes32ToList outputsHash ++
  le32 lt ++
  le32 (UInt32.ofNat v.val)

theorem bip143GeneralPreimage_length {d : Nat} (ctx : Bip143VaultContext d)
    (i : Fin d) (outputsHash : Bytes32) (lt : UInt32) (v : Fin 256) :
    (bip143GeneralPreimage ctx i outputsHash lt v).length =
      (bip143EncodeSig ctx (i, outputsHash, lt)).length := by
  simp only [bip143GeneralPreimage, bip143EncodeSig, List.length_append,
    le32_length, le64_length, bytes32ToList_length, bytes36ToList_length]

/-- Every non-`SIGHASH_ALL` BIP-143 preimage (`v.val ≠ ctx.hashType.toNat`) with final
    sequence is strictly disjoint from all canonical two-level and fresh roles (`KdfSalt`,
    `KdfMask`, `KdfFresh`, `Out`, and canonical `Sig`). -/
theorem bip143GeneralPreimage_nonAll_disjoint {d : Nat} (ctx : Bip143VaultContext d)
    (hseq : (ctx.sequence.toNat / 256) % 256 ≠ 0)
    (i : Fin d) (outputsHash : Bytes32) (lt : UInt32) (v : Fin 256)
    (hne : UInt32.ofNat v.val ≠ ctx.hashType) :
    (∀ a, bip143GeneralPreimage ctx i outputsHash lt v ≠ kdfSaltPreimage a) ∧
    (∀ a, bip143GeneralPreimage ctx i outputsHash lt v ≠ kdfMaskPreimage a) ∧
    (∀ a, bip143GeneralPreimage ctx i outputsHash lt v ≠ kdfFreshPreimage a) ∧
    (∀ a, bip143GeneralPreimage ctx i outputsHash lt v ≠ bip143EncodeOut a) ∧
    (∀ a, bip143GeneralPreimage ctx i outputsHash lt v ≠ bip143EncodeSig ctx a) := by
  have hlen_ge : 157 ≤ (bip143GeneralPreimage ctx i outputsHash lt v).length := by
    rw [bip143GeneralPreimage_length]; exact bip143EncodeSig_length_ge ctx (i, outputsHash, lt)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a h; have := congrArg List.length h; rw [kdfSaltPreimage_length] at this; omega
  · intro a h; have := congrArg List.length h; rw [kdfMaskPreimage_length] at this; omega
  · intro a h; have := congrArg List.length h; rw [kdfFreshPreimage_length] at this; omega
  · intro a h
    -- Same byte `len - 43` argument as `bip143EncodeOut_ne_bip143EncodeSig`.
    let base := v.val % 32
    let acp := (v.val / 128) % 2 = 1
    let prevouts := if acp then zeroBytes32 else ctx.hashPrevouts
    let sequences := if acp ∨ base = 2 ∨ base = 3 then zeroBytes32 else ctx.hashSequence
    let pref : List UInt8 :=
      le32 ctx.version ++ bytes32ToList prevouts ++ bytes32ToList sequences ++
      bytes36ToList ctx.outpoint ++ compactSize (ctx.scriptCodes i).length ++
      ctx.scriptCodes i ++ le64 ctx.amount
    let tail : List UInt8 :=
      le32 ctx.sequence ++ bytes32ToList outputsHash ++ le32 lt ++ le32 (UInt32.ofNat v.val)
    have hgEq : bip143GeneralPreimage ctx i outputsHash lt v = pref ++ tail := by
      simp only [bip143GeneralPreimage, pref, tail, base, acp, prevouts, sequences, List.append_assoc]
    have htailLen : tail.length = 44 := by simp [tail, le32_length, bytes32ToList_length]
    have htot : (bip143EncodeOut a).length = pref.length + 44 := by
      rw [← h, hgEq, List.length_append, htailLen]
    have hmlen : (serializeOutputs a.1).length = pref.length + 1 := by
      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length] at htot; omega
    have hidx : pref.length + 1 < (bip143EncodeOut a).length := by omega
    have hbyte : (bip143EncodeOut a)[pref.length + 1]'hidx =
        (pref ++ tail)[pref.length + 1]'(by rw [← hgEq, h]; exact hidx) := by
      simp [← h, hgEq]
    have hL : (bip143EncodeOut a)[pref.length + 1]'hidx = (0 : UInt8) := by
      simp only [bip143EncodeOut]
      rw [List.getElem_append_right (by omega)]
      simp only [hmlen, Nat.sub_self, serializeNonceOut, List.append_assoc, le64]; rfl
    have hR : (pref ++ tail)[pref.length + 1]'(by rw [← hgEq, h]; exact hidx) =
        UInt8.ofNat ((ctx.sequence.toNat / 256) % 256) := by
      rw [List.getElem_append_right (by omega)]
      have hsub : pref.length + 1 - pref.length = 1 := by omega
      simp only [hsub, tail, List.append_assoc, le32]; rfl
    rw [hL, hR] at hbyte
    have hnat := congrArg UInt8.toNat hbyte
    simp only [uint8_ofNat_toNat, Nat.mod_mod] at hnat
    exact hseq hnat.symm
  · intro a h
    exact (bip143EncodeSig_nonAll_disjoint ctx _ (UInt32.ofNat v.val) hne a) h.symm

/-- Literal BIP-143 `hashOutputs` slot for any sighash byte `v : Fin 256` (`tx.rs:163`),
    evaluated against the single public oracle `RO` given raw 32-byte salt `sBytes`. -/
def bip143GeneralOutputsHashBytes {maxLen : Nat}
    (RO : BoundedBytes maxLen → Bytes32)
    (m : Bip143BoundedMsg maxLen) (sBytes : Bytes32) (v : Fin 256) : Bytes32 :=
  let base := v.val % 32
  if base ≠ 2 ∧ base ≠ 3 then
    RO (toBoundedBytes (bip143EncodeOut (m.1, sBytes)) (by
      have h := m.2
      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h))
  else if base = 3 then
    match hlist : m.1 with
    | [] =>
      RO (toBoundedBytes (bip143EncodeOut ([], sBytes)) (by
        have h := m.2
        simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length,
          serializeOutputs, List.flatMap_nil, List.length_nil, zero_add]
        omega))
    | o₀ :: _ =>
      RO (toBoundedBytes (serializeTxOut o₀) (by
        have h := m.2
        rw [hlist] at h
        simp only [serializeOutputs, List.flatMap_cons, List.length_append] at h
        omega))
  else
    zeroBytes32

/-- Literal BIP-143 `hashOutputs` slot for any sighash byte `v : Fin 256` (`tx.rs:163`),
    evaluated against the single public oracle `RO`. -/
def bip143GeneralOutputsHash {maxLen : Nat}
    (RO : BoundedBytes maxLen → Bytes32)
    (m : Bip143BoundedMsg maxLen) (s : BitVec 256) (v : Fin 256) : Bytes32 :=
  bip143GeneralOutputsHashBytes RO m (bytes32EquivBitVec256.symm s) v

/-- Literal BIP-143 non-`SIGHASH_ALL` digest evaluated from the single public oracle `RO`
    (`crates/lygos-qsb/src/tx.rs:141`), returning `Fin (2 ^ 256)` for any suffix `i : Fin d`
    and sighash byte `v : Fin 256`. -/
def bip143NonAllRawDigest {d maxLen : Nat} (ctx : Bip143VaultContext d)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxLen)
    (RO : BoundedBytes maxLen → Bytes32)
    (m : Bip143BoundedMsg maxLen) (s : BitVec 256) (lt : BitVec 32)
    (i : Fin d) (v : Fin 256) : Fin (2 ^ 256) :=
  let outputsHash := bip143GeneralOutputsHash RO m s v
  let pre := bip143GeneralPreimage ctx i outputsHash (uint32EquivBitVec32.symm lt) v
  bytes32EquivFin256 (RO (toBoundedBytes pre (by
    rw [bip143GeneralPreimage_length]; exact hSigBound _)))

theorem toBoundedBytes_proof_irrel {maxLen : Nat} (xs : List UInt8)
    (h₁ h₂ : xs.length ≤ maxLen) :
    toBoundedBytes xs h₁ = toBoundedBytes xs h₂ := rfl

/-- Under `glueRO` (two-level), `bip143NonAllRawDigest` for every `v ≠ 1` depends ONLY on
    `(Hout, Haux)` and NEVER on `Hsig`, `HkdfSalt`, or `HkdfMask`, whenever every payment
    output satisfies `serializeTxOut o ∉ Set.range (bip143EncodeSig ctx)` (e.g., every
    output has `scriptPubKey.length ≤ 147`). -/
theorem bip143NonAllRawDigest_glueRO_indep {d maxLen : Nat} (ctx : Bip143VaultContext d)
    (hKdfBound : 59 ≤ maxLen)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxLen)
    (hseq : (ctx.sequence.toNat / 256) % 256 ≠ 0)
    (hht : ctx.hashType = 1)
    (m : Bip143BoundedMsg maxLen)
    (hmSig : ∀ o ∈ m.1, ∀ x, serializeTxOut o ≠ bip143EncodeSig ctx x)
    (s : BitVec 256) (lt : BitVec 32) (i : Fin d) (v : Fin 256) (hv : v ≠ 1)
    (HkdfSalt₁ HkdfSalt₂ : Bytes32 × UInt64 → BitVec 256)
    (HkdfMask₁ HkdfMask₂ : Bytes32 × UInt64 → BitVec 32)
    (HmaskTail₁ HmaskTail₂ : Bytes32 × UInt64 → Fin 28 → UInt8)
    (Hout : BoundedBytes maxLen → Bytes32)
    (Hsig₁ Hsig₂ : BoundedBytes maxLen → Fin (2 ^ 256))
    (Haux : BoundedBytes maxLen → Bytes32) :
    let dom := bip143TwoLevelDomain ctx hKdfBound hSigBound
    bip143NonAllRawDigest ctx hSigBound
      (glueRO dom HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux) m s lt i v =
    bip143NonAllRawDigest ctx hSigBound
      (glueRO dom HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux) m s lt i v := by
  intro dom
  have hd : dom.RoleDisjoint := bip143TwoLevelDomain_roleDisjoint ctx hKdfBound hSigBound hseq
  have hvne : UInt32.ofNat v.val ≠ ctx.hashType := by
    rw [hht]; intro h
    have hnat := congrArg UInt32.toNat h
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : v.val < 2 ^ 32)] at hnat
    have h1 : (1 : UInt32).toNat = 1 := rfl
    exact hv (Fin.ext (by omega))
  have hglueOut : ∀ (ms : Bip143BoundedMsg maxLen) (sb : Bytes32)
      (hb₁ hb₂ : (bip143EncodeOut (ms.1, sb)).length ≤ maxLen),
      glueRO dom HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux (toBoundedBytes (bip143EncodeOut (ms.1, sb)) hb₁) =
      glueRO dom HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux (toBoundedBytes (bip143EncodeOut (ms.1, sb)) hb₂) := by
    intro ms sb hb₁ hb₂
    rw [toBoundedBytes_proof_irrel _ hb₁ hb₂]
    have hEq : toBoundedBytes (bip143EncodeOut (ms.1, sb)) hb₂ = dom.encOut (ms, bytes32EquivBitVec256 sb) := by
      unfold dom bip143TwoLevelDomain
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
      bip143GeneralOutputsHashBytes (glueRO dom HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux) m sb v =
      bip143GeneralOutputsHashBytes (glueRO dom HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux) m sb v := by
    intro sb
    rcases m with ⟨ms, hms⟩
    unfold bip143GeneralOutputsHashBytes
    dsimp only
    split_ifs with hb1 hb2
    · exact hglueOut ⟨ms, hms⟩ sb _ _
    · cases ms with
      | nil =>
        let m0 : Bip143BoundedMsg maxLen := ⟨[], by simp [serializeOutputs] at hms ⊢; exact hms⟩
        exact hglueOut m0 sb _ _
      | cons o₀ rest =>
        dsimp only
        have hlen_o₀ : (serializeTxOut o₀).length ≤ maxLen := by
          simp only [serializeOutputs, List.flatMap_cons, List.length_append] at hms; omega
        let p0 : BoundedBytes maxLen := toBoundedBytes (serializeTxOut o₀) hlen_o₀
        have hn1 : ¬ dom.isKdfSalt p0 := by
          rintro ⟨x, hx⟩; dsimp only [dom, bip143TwoLevelDomain, p0] at hx
          exact serializeTxOut_ne_kdfSaltPreimage o₀ x (toBoundedBytes_injective _ _ hx).symm
        have hn2 : ¬ dom.isKdfMask p0 := by
          rintro ⟨x, hx⟩; dsimp only [dom, bip143TwoLevelDomain, p0] at hx
          exact serializeTxOut_ne_kdfMaskPreimage o₀ x (toBoundedBytes_injective _ _ hx).symm
        have hn4 : ¬ dom.isSig p0 := by
          rintro ⟨x, hx⟩; dsimp only [dom, bip143TwoLevelDomain, p0] at hx
          exact hmSig o₀ (by simp) _ (toBoundedBytes_injective _ _ hx).symm
        by_cases h3 : dom.isOut p0
        · obtain ⟨x, hx⟩ := h3
          exact (hx ▸ glueRO_encOut dom hd HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux x).trans
            (hx ▸ glueRO_encOut dom hd HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux x).symm
        · exact (glueRO_other dom HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux p0 hn1 hn2 h3 hn4).trans
            (glueRO_other dom HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux p0 hn1 hn2 h3 hn4).symm
    · rfl
  have houtEq :
      bip143GeneralOutputsHash (glueRO dom HkdfSalt₁ HkdfMask₁ HmaskTail₁ Hout Hsig₁ Haux) m s v =
      bip143GeneralOutputsHash (glueRO dom HkdfSalt₂ HkdfMask₂ HmaskTail₂ Hout Hsig₂ Haux) m s v :=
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
      rintro ⟨x, hx⟩; dsimp only [dom, bip143TwoLevelDomain, pPre] at hx
      exact hdisj.1 x (toBoundedBytes_injective _ _ hx).symm
    have hn2 : ¬ dom.isKdfMask pPre := by
      rintro ⟨x, hx⟩; dsimp only [dom, bip143TwoLevelDomain, pPre] at hx
      exact hdisj.2.1 x (toBoundedBytes_injective _ _ hx).symm
    have hn3 : ¬ dom.isOut pPre := by
      rintro ⟨x, hx⟩; dsimp only [dom, bip143TwoLevelDomain, pPre] at hx
      exact hdisj.2.2.2.1 _ (toBoundedBytes_injective _ _ hx).symm
    have hn4 : ¬ dom.isSig pPre := by
      rintro ⟨x, hx⟩; dsimp only [dom, bip143TwoLevelDomain, pPre] at hx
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

/-- Parallel independence lemma for Normal (`fresh`) mode under `glueROFresh`: whenever every
    payment output avoids `bip143EncodeSig ctx` and `kdfFreshPreimage` (e.g.,
    `o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31`), `bip143NonAllRawDigest`
    for `v ≠ 1` depends ONLY on `(Hout, Haux)` and NEVER on `Hsig` or `Hkdf`. -/
theorem bip143NonAllRawDigest_glueROFresh_indep {d maxLen : Nat} (ctx : Bip143VaultContext d)
    (hKdfBound : 40 ≤ maxLen)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxLen)
    (hseq : (ctx.sequence.toNat / 256) % 256 ≠ 0)
    (hht : ctx.hashType = 1)
    (m : Bip143BoundedMsg maxLen)
    (hmSig : ∀ o ∈ m.1, ∀ x, serializeTxOut o ≠ bip143EncodeSig ctx x)
    (hmKdf : ∀ o ∈ m.1, ∀ x, serializeTxOut o ≠ kdfFreshPreimage x)
    (s : BitVec 256) (lt : BitVec 32) (i : Fin d) (v : Fin 256) (hv : v ≠ 1)
    (Hkdf₁ Hkdf₂ : Bytes32 × UInt64 → BitVec 256)
    (Hout : BoundedBytes maxLen → Bytes32)
    (Hsig₁ Hsig₂ : BoundedBytes maxLen → Fin (2 ^ 256))
    (Haux : BoundedBytes maxLen → Bytes32) :
    let dom := bip143FreshDomain ctx hKdfBound hSigBound
    bip143NonAllRawDigest ctx hSigBound (glueROFresh dom Hkdf₁ Hout Hsig₁ Haux) m s lt i v =
    bip143NonAllRawDigest ctx hSigBound (glueROFresh dom Hkdf₂ Hout Hsig₂ Haux) m s lt i v := by
  intro dom
  have hd : dom.RoleDisjoint := bip143FreshDomain_roleDisjoint ctx hKdfBound hSigBound hseq
  have hvne : UInt32.ofNat v.val ≠ ctx.hashType := by
    rw [hht]; intro h
    have hnat := congrArg UInt32.toNat h
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : v.val < 2 ^ 32)] at hnat
    have h1 : (1 : UInt32).toNat = 1 := rfl
    exact hv (Fin.ext (by omega))
  have hglueOut : ∀ (ms : Bip143BoundedMsg maxLen) (sb : Bytes32)
      (hb₁ hb₂ : (bip143EncodeOut (ms.1, sb)).length ≤ maxLen),
      glueROFresh dom Hkdf₁ Hout Hsig₁ Haux (toBoundedBytes (bip143EncodeOut (ms.1, sb)) hb₁) =
      glueROFresh dom Hkdf₂ Hout Hsig₂ Haux (toBoundedBytes (bip143EncodeOut (ms.1, sb)) hb₂) := by
    intro ms sb hb₁ hb₂
    rw [toBoundedBytes_proof_irrel _ hb₁ hb₂]
    have hEq : toBoundedBytes (bip143EncodeOut (ms.1, sb)) hb₂ = dom.encOut (ms, bytes32EquivBitVec256 sb) := by
      unfold dom bip143FreshDomain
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
      bip143GeneralOutputsHashBytes (glueROFresh dom Hkdf₁ Hout Hsig₁ Haux) m sb v =
      bip143GeneralOutputsHashBytes (glueROFresh dom Hkdf₂ Hout Hsig₂ Haux) m sb v := by
    intro sb
    rcases m with ⟨ms, hms⟩
    unfold bip143GeneralOutputsHashBytes
    dsimp only
    split_ifs with hb1 hb2
    · exact hglueOut ⟨ms, hms⟩ sb _ _
    · cases ms with
      | nil =>
        let m0 : Bip143BoundedMsg maxLen := ⟨[], by simp [serializeOutputs] at hms ⊢; exact hms⟩
        exact hglueOut m0 sb _ _
      | cons o₀ rest =>
        dsimp only
        have hlen_o₀ : (serializeTxOut o₀).length ≤ maxLen := by
          simp only [serializeOutputs, List.flatMap_cons, List.length_append] at hms; omega
        let p0 : BoundedBytes maxLen := toBoundedBytes (serializeTxOut o₀) hlen_o₀
        have hn1 : ¬ dom.isKdf p0 := by
          rintro ⟨x, hx⟩; dsimp only [dom, bip143FreshDomain, p0] at hx
          exact hmKdf o₀ (by simp) x (toBoundedBytes_injective _ _ hx).symm
        have hn3 : ¬ dom.isSig p0 := by
          rintro ⟨x, hx⟩; dsimp only [dom, bip143FreshDomain, p0] at hx
          exact hmSig o₀ (by simp) _ (toBoundedBytes_injective _ _ hx).symm
        by_cases h2 : dom.isOut p0
        · obtain ⟨x, hx⟩ := h2
          exact (hx ▸ glueROFresh_encOut dom hd Hkdf₁ Hout Hsig₁ Haux x).trans
            (hx ▸ glueROFresh_encOut dom hd Hkdf₂ Hout Hsig₂ Haux x).symm
        · exact (glueROFresh_other dom Hkdf₁ Hout Hsig₁ Haux p0 hn1 h2 hn3).trans
            (glueROFresh_other dom Hkdf₂ Hout Hsig₂ Haux p0 hn1 h2 hn3).symm
    · rfl
  have houtEq :
      bip143GeneralOutputsHash (glueROFresh dom Hkdf₁ Hout Hsig₁ Haux) m s v =
      bip143GeneralOutputsHash (glueROFresh dom Hkdf₂ Hout Hsig₂ Haux) m s v :=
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
      rintro ⟨x, hx⟩; dsimp only [dom, bip143FreshDomain, pPre] at hx
      exact hdisj.2.2.1 x (toBoundedBytes_injective _ _ hx).symm
    have hn2 : ¬ dom.isOut pPre := by
      rintro ⟨x, hx⟩; dsimp only [dom, bip143FreshDomain, pPre] at hx
      exact hdisj.2.2.2.1 _ (toBoundedBytes_injective _ _ hx).symm
    have hn3 : ¬ dom.isSig pPre := by
      rintro ⟨x, hx⟩; dsimp only [dom, bip143FreshDomain, pPre] at hx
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

end ConcreteBip143Domains

/-! ## 5. Label-Dependent Layer-1 Bounds & Full Single-RO Composition Theorems -/

section LabelDependentLayer1

variable {X V K P N S_sig M S L W G : Type} {t : Nat}

/-- Per-label variant-forgery bound on generated keys for a label-dependent check
    `checkL : P → M × R → W → G → Bool`. -/
def ForgerBoundLOnKeygen [SampleableType W] {R : Type}
    (c : Construction X V K P N S_sig t W G)
    (checkL : P → M × R → W → G → Bool) (α : ℝ≥0∞) : Prop :=
  ∀ H k, GeneratedKey c H k → ∀ (l : M × R) g₀, (∃ w, c.search H k w = some g₀) →
    Pr{let w ← $ᵗ W}[∃ g, checkL (c.base.pk k) l w g = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
      c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full g₀)] ≤ α

private theorem verifyWith_congr {R : Type} (c : Construction X V K P N S_sig t W G)
    (checkL : P → M × R → W → G → Bool)
    (H : X → V) (chal₁ chal₂ : M × R → W) (p : P) (m : M) (ρ : R) (g : G)
    (h : chal₁ (m, ρ) = chal₂ (m, ρ)) :
    verifyWith c checkL H chal₁ p m ρ g = verifyWith c checkL H chal₂ p m ρ g := by
  simp only [verifyWith, h]

/-- Fixed-`(H, k, a)` Step 1 + cover + Step 3 decomposition for two-level signing with any
    label-dependent check `checkL`. Reuses `Step1.exchangeEpoch`, `Step1.badSalt_bound`, and
    `Step3.programEpoch` directly; the `badHEpoch` term does not mention `checkL`. -/
theorem twoLevel_fixed_step1_step3_checkL
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (checkL : P → M × (S × L) → W → G → Bool)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (α : ℝ≥0∞) (hα : ForgerBoundLOnKeygen c checkL α)
    (H : X → V) (k : K) (hk : GeneratedKey c H k)
    (a : Tree X V M (S × L) W G) (Qc : Nat) (ha : a.Within Qc) :
    Pr{let chal ← $ᵗ (M × (S × L) → W)
       let ss ← $ᵗ (Fin E → S)
       let μs ← $ᵗ (Fin E → L)}[
      match a.run H chal with
      | .output m ρ g => verifyWith c checkL H chal (c.base.pk k) m ρ g = true
      | .request m next =>
        let rep := signTwoLevel c act sched H chal k m ss μs
        let out := (next rep).run H chal
        out.1 ≠ m ∧ verifyWith c checkL H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true] ≤
    Pr{let chal ← $ᵗ (M × (S × L) → W)
       let ss ← $ᵗ (Fin E → S)
       let μs ← $ᵗ (Fin E → L)
       let rows ← $ᵗ (Fin E → L → W)}[
      let r := idealEpochs c act sched H k ss μs rows
      badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r] +
    saltError Qc E (Fintype.card S) + (Qc + 1) * α := by
  classical
  let realWinL (chal : M × (S × L) → W) (ss : Fin E → S) (μs : Fin E → L) : Prop :=
    match a.run H chal with
    | .output m ρ g => verifyWith c checkL H chal (c.base.pk k) m ρ g = true
    | .request m next =>
      let rep := signTwoLevel c act sched H chal k m ss μs
      let out := (next rep).run H chal
      out.1 ≠ m ∧ verifyWith c checkL H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true
  let idealWinL (chal : M × (S × L) → W) (r : Option (EpochWin S L W G sched)) : Prop :=
    match a.run H chal with
    | .output m ρ g => verifyWith c checkL H chal (c.base.pk k) m ρ g = true
    | .request m next =>
      let chal' := patchEpoch chal m r
      let out := (next (EpochWin.pub r)).run H chal'
      out.1 ≠ m ∧ verifyWith c checkL H chal' (c.base.pk k) out.1 out.2.1 out.2.2 = true
  let varWinL (chal : M × (S × L) → W) (r : Option (EpochWin S L W G sched)) : Prop :=
    match a.run H chal with
    | .output _ _ _ => False
    | .request m next =>
      let out := (next (EpochWin.pub r)).run H (patchEpoch chal m r)
      out.1 ≠ m ∧
      checkL (c.base.pk k) (out.1, out.2.1) (chal (out.1, out.2.1)) out.2.2 = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
      c.baseOf out.2.2 ∈ c.base.mall H (c.base.pk k) (releasedEpoch c r)
  -- Step 1: Exchange coupling (identical to `Step1.realWin_exchange`, using `verifyWith_congr`).
  have hexch : ∀ (ss : Fin E → S) (μs : Fin E → L) (chal : M × (S × L) → W) (rows : Fin E → L → W),
      realWinL (exchangeEpoch H Move.reqMsg a ss (chal, rows)).1 ss μs →
      (let r := idealEpochs c act sched H k ss μs rows
       idealWinL chal r ∧ outcomeSaltFresh H chal a r) ∨
      badSalt c act sched H chal k a ss μs rows := by
    intro ss μs chal rows h
    cases hp : a.run H chal with
    | output m ρ g =>
      have e : exchangeEpoch H Move.reqMsg a ss (chal, rows) = (chal, rows) := by
        simp only [exchangeEpoch, hp, Move.reqMsg]
      rw [e] at h
      left
      dsimp only [realWinL] at h
      dsimp only [idealWinL, outcomeSaltFresh]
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
        dsimp only [realWinL] at h
        simp only [hrun, hp, hsign] at h
        obtain ⟨hne, hv⟩ := h
        by_cases hb : ∃ l ∈ (next (EpochWin.pub r)).labels H (patchEpoch chal m r),
            l.1 = m ∧ (∃ e : Fin E, l.2.1 = ss e) ∧
            ∀ w : EpochWin S L W G sched, r = some w → l.2.1 ≠ w.salt
        · right
          unfold badSalt; simp only [hp]; exact Or.inr (Or.inr hb)
        · left
          have hpost : ∀ l ∈ (next (EpochWin.pub r)).labels H (patchEpoch chal m r),
              chal' l = patchEpoch chal m r l := fun l hl =>
            spliceRows_eq_patchEpoch_of_not_hidden c act sched H k chal m ss hg.1 μs rows l
              fun hbad => hb ⟨l, hl, hbad⟩
          obtain ⟨hrun', -⟩ := Strategy.run_congr H (patchEpoch chal m r) chal' _ hpost
          rw [hrun'] at hne hv
          refine ⟨?_, ?_⟩
          · dsimp only [idealWinL]; simp only [hp]
            refine ⟨hne, ?_⟩
            rw [← hv]
            exact verifyWith_congr c checkL H _ _ _ _ _ _
              (spliceRows_eq_patchEpoch_of_not_hidden c act sched H k chal m ss hg.1 μs rows _
                fun hbad => hne hbad.1).symm
          · unfold outcomeSaltFresh; simp only [hp]
            cases hw : r with
            | none => trivial
            | some w =>
              obtain ⟨hwsalt, _, _, _, _⟩ :=
                (idealEpochs_eq_some_iff c act sched H k ss μs rows w).mp (hr ▸ hw)
              intro l hl hm; rw [hwsalt]; exact hg.2 l hl hm w.epoch
      · right
        unfold badSalt; simp only [hp]
        by_cases hinj : Function.Injective ss
        · left; by_contra hcon; exact hg ⟨hinj, fun l hl hm e he => hcon ⟨l, hl, hm, e, he⟩⟩
        · exact Or.inr (Or.inl hinj)
  have hstep1 :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)}[
        realWinL chal ss μs] ≤
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        idealWinL chal r ∧ outcomeSaltFresh H chal a r] +
      saltError Qc E (Fintype.card S) :=
    step1_fixed_lift H Move.reqMsg a realWinL
      (fun chal ss μs rows =>
        let r := idealEpochs c act sched H k ss μs rows
        idealWinL chal r ∧ outcomeSaltFresh H chal a r)
      (fun chal ss μs rows => badSalt c act sched H chal k a ss μs rows)
      (saltError Qc E (Fintype.card S)) hexch
      (fun chal μs rows => badSalt_bound c act sched H k a chal μs rows Qc ha)
  -- Cover: `idealWinL ∧ outcomeSaltFresh → (badHEpoch ∧ outcomeSaltFresh) ∨ varWinL`.
  have hcover : ∀ chal r, idealWinL chal r → outcomeSaltFresh H chal a r →
      (badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r) ∨ varWinL chal r := by
    intro chal r hw hf
    dsimp only [idealWinL, varWinL] at hw ⊢
    unfold badHEpoch
    cases hp : a.run H chal with
    | output m ρ g =>
      simp only [hp, verifyWith, Bool.and_eq_true] at hw
      exact Or.inl ⟨hw.1, hf⟩
    | request m next =>
      simp only [hp, verifyWith, Bool.and_eq_true] at hw
      obtain ⟨hne, hv, hc⟩ := hw
      rw [patchEpoch_of_ne chal m r (_, _) hne] at hc
      by_cases hm : c.baseOf ((next (EpochWin.pub r)).run H (patchEpoch chal m r)).2.2 ∈
          c.base.mall H (c.base.pk k) (releasedEpoch c r)
      · exact Or.inr ⟨hne, hc, hv, hm⟩
      · exact Or.inl ⟨⟨hv, hm⟩, hf⟩
  -- Step 3: Variant forgery bound `≤ (Qc + 1) * α` using `ForgerBoundLOnKeygen`.
  have hstep3_fixed (r : Option (EpochWin S L W G sched))
      (hr : HonestEpochOutcome c act sched H k r) :
      Pr{let chal ← $ᵗ (M × (S × L) → W)}[varWinL chal r] ≤ (Qc + 1) * α := by
    rcases r with _ | w
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun chal h => ?_) zero_le
      dsimp only [varWinL] at h
      cases hp : a.run H chal with
      | output _ _ _ => simp [hp] at h
      | request m next =>
        simp only [hp, releasedEpoch] at h
        rw [c.base.mall_empty] at h
        exact h.2.2.2
    · let bad (l : M × (S × L)) (chal : M × (S × L) → W) : Prop :=
        ∃ g, checkL (c.base.pk k) l (chal l) g = true ∧
          c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
          c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full w.payload)
      have hbad (l : M × (S × L)) (chal : M × (S × L) → W) :
          Pr{let u ← $ᵗ W}[bad l (Function.update chal l u)] ≤ α := by
        simpa only [bad, Function.update_self] using hα H k hk l w.payload ⟨w.challenge, hr.2.2.1⟩
      have upper := prEvent_tableQueryLog_bad_le (R := fun _ : M × (S × L) => W)
        (programEpoch H (some w) a) (Qc + 1) (programEpoch_budget H _ a Qc ha) bad α hbad
      refine le_trans ?_ (by simpa only [Nat.cast_add, Nat.cast_one] using upper)
      apply prEvent_mono
      intro chal h
      dsimp only [varWinL] at h
      cases hp : a.run H chal with
      | output _ _ _ => simp [hp] at h
      | request m next =>
        simp only [hp, releasedEpoch] at h
        exact ⟨_, programEpoch_log H (some w) a chal m next hp, _, h.2.1, h.2.2.1, h.2.2.2⟩
  have hstep3 :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → W)}[
        varWinL chal (idealEpochs c act sched H k ss μs rows)] ≤ (Qc + 1) * α := by
    have hmove :
        Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
           let rows ← $ᵗ (Fin E → L → W)}[
          varWinL chal (idealEpochs c act sched H k ss μs rows)] =
        Pr{let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
           let chal ← $ᵗ (M × (S × L) → W)}[
          varWinL chal (idealEpochs c act sched H k ss μs rows)] := by
      have h := prEvent_swap ($ᵗ (M × (S × L) → W))
        (do let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
            pure (ss, μs, rows))
        (fun chal z => pure (varWinL chal (idealEpochs c act sched H k z.1 z.2.1 z.2.2)))
      simpa only [prEvent_norm] using h
    rw [hmove]
    exact prEvent_bind_le' _ _ _ fun ss _ =>
      prEvent_bind_le' _ _ _ fun μs _ =>
      prEvent_bind_le' _ _ _ fun rows _ =>
      hstep3_fixed _ (idealEpochs_honest c act sched H k ss μs rows)
  have hor :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        idealWinL chal r ∧ outcomeSaltFresh H chal a r] ≤
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r] +
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → W)}[
        varWinL chal (idealEpochs c act sched H k ss μs rows)] := by
    let samp : ProbComp ((M × (S × L) → W) × (Fin E → S) × (Fin E → L) × (Fin E → L → W)) := do
      let chal ← $ᵗ (M × (S × L) → W)
      let ss ← $ᵗ (Fin E → S)
      let μs ← $ᵗ (Fin E → L)
      let rows ← $ᵗ (Fin E → L → W)
      pure (chal, ss, μs, rows)
    have h1 := prEvent_or_le samp
      (fun z => let r := idealEpochs c act sched H k z.2.1 z.2.2.1 z.2.2.2
                badHEpoch c H z.1 k a r ∧ outcomeSaltFresh H z.1 a r)
      (fun z => varWinL z.1 (idealEpochs c act sched H k z.2.1 z.2.2.1 z.2.2.2))
    have h2 :
        Pr{let z ← samp}[
          let r := idealEpochs c act sched H k z.2.1 z.2.2.1 z.2.2.2
          idealWinL z.1 r ∧ outcomeSaltFresh H z.1 a r] ≤
        Pr{let z ← samp}[
          (let r := idealEpochs c act sched H k z.2.1 z.2.2.1 z.2.2.2
           badHEpoch c H z.1 k a r ∧ outcomeSaltFresh H z.1 a r) ∨
          varWinL z.1 (idealEpochs c act sched H k z.2.1 z.2.2.1 z.2.2.2)] :=
      prEvent_mono samp _ _ fun z ⟨hw, hf⟩ => hcover z.1 _ hw hf
    simpa only [samp, prEvent_norm] using h2.trans h1
  calc _ ≤ _ + saltError Qc E (Fintype.card S) := hstep1
    _ ≤ (_ + (Qc + 1) * α) + saltError Qc E (Fintype.card S) := by gcongr; exact hor.trans (add_le_add le_rfl hstep3)
    _ = _ := by ac_rfl

/-- Fixed-`(H, k, a)` Step 1 + Step 2 + Step 3 bound for embedded `fresh` with any
    label-dependent check `checkL`. Reuses `Fresh.bad_bound_via`, `Fresh.step2_via`, and
    `Script.Step3.program` directly. -/
theorem fresh_fixed_bound_checkL
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S]
    (c : Construction X V K P N S_sig t W G)
    (checkL : P → M × (S × L) → W → G → Bool)
    (ι : S ↪ S × L) (sim : Simulator X V P N S_sig t G W) (α Γ : ℝ≥0∞)
    (hα : ForgerBoundLOnKeygen c checkL α) (hΓ : SimulatableOnKeygen c sim Γ)
    (T Qc : Nat) (H : X → V) (k : K) (hk : GeneratedKey c H k)
    (a : Tree X V M (S × L) W G) (ha : a.Within Qc) :
    Pr{let chal ← $ᵗ (M × (S × L) → W)
       let ρs ← $ᵗ (Fin T → S)}[
      match a.run H chal with
      | .output m ρ g => verifyWith c checkL H chal (c.base.pk k) m ρ g = true
      | .request m next =>
        let rep := c.sign H chal k m (fun j => ι (ρs j))
        let out := (next rep).run H chal
        out.1 ≠ m ∧ verifyWith c checkL H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true] ≤
    Γ * Pr{let chal ← $ᵗ (M × (S × L) → W); let r₀ ← $ᵗ S; let s ← sim (c.base.pk k)}[
      Malleable.wins c.base H k (c.simTree chal (ι r₀) s a)] +
    Pr{let chal ← $ᵗ (M × (S × L) → W)}[Malleable.wins c.base H k (c.botTree chal a)] +
    saltError Qc T (Fintype.card S) + (Qc + 1) * α := by
  classical
  let winsL (chal : M × (S × L) → W) (ρs : Fin T → S × L) : Prop :=
    match a.run H chal with
    | .output m ρ g => verifyWith c checkL H chal (c.base.pk k) m ρ g = true
    | .request m next =>
      let rep := c.sign H chal k m ρs
      let out := (next rep).run H chal
      out.1 ≠ m ∧ verifyWith c checkL H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true
  let idealWinL (chal : M × (S × L) → W) (r : Option ((S × L) × G × W)) : Prop :=
    match a.run H chal with
    | .output m ρ g => verifyWith c checkL H chal (c.base.pk k) m ρ g = true
    | .request m next =>
      let chal' := patch chal m r
      let out := (next (pub r)).run H chal'
      out.1 ≠ m ∧ verifyWith c checkL H chal' (c.base.pk k) out.1 out.2.1 out.2.2 = true
  let varWinL (chal : M × (S × L) → W) (r : Option ((S × L) × G × W)) : Prop :=
    match a.run H chal with
    | .output _ _ _ => False
    | .request m next =>
      let out := (next (pub r)).run H (patch chal m r)
      out.1 ≠ m ∧
      checkL (c.base.pk k) (out.1, out.2.1) (chal (out.1, out.2.1)) out.2.2 = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
      c.baseOf out.2.2 ∈ c.base.mall H (c.base.pk k) (c.released r)
  let rOf (ρs : Fin T → S) (ws : Fin T → W) : Option ((S × L) × G × W) :=
    c.rounds H k (List.ofFn fun j => (ι (ρs j), ws j))
  -- Step 1 exchange coupling for `winsL`.
  have hexch : ∀ (ρs : Fin T → S × L) (chal : M × (S × L) → W) (ws : Fin T → W),
      winsL (exchange H a ρs (chal, ws)).1 ρs →
      idealWinL chal (c.rounds H k (List.ofFn fun j => (ρs j, ws j))) ∨
      c.bad H chal k a ρs ws := by
    intro ρs chal ws h
    cases hp : a.run H chal with
    | output m ρ g =>
      have e : exchange H a ρs (chal, ws) = (chal, ws) := by simp [exchange, hp]
      rw [e] at h
      left; dsimp only [winsL] at h; dsimp only [idealWinL]; simp only [hp] at h ⊢; exact h
    | request m next =>
      by_cases hg : Function.Injective ρs ∧ ∀ l ∈ a.labels H chal, ∀ j, l ≠ (m, ρs j)
      · have e : exchange H a ρs (chal, ws) =
            (Function.extend (fun j => (m, ρs j)) ws chal, fun j => chal (m, ρs j)) := by
          simp only [exchange, hp, ite_eq_left hg]
        rw [e] at h
        set chal' := Function.extend (fun j => (m, ρs j)) ws chal with hchal'
        have hagree : ∀ l ∈ a.labels H chal, chal' l = chal l := fun l hl =>
          Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hg.2 l hl j hj.symm)
        obtain ⟨hrun, -⟩ := Strategy.run_congr H chal chal' a hagree
        have hinj : Function.Injective (fun j => (m, ρs j)) :=
          fun i j hij => hg.1 (Prod.mk.inj hij).2
        have hat (j : Fin T) : chal' (m, ρs j) = ws j := hinj.extend_apply _ _ j
        have hout (l : M × (S × L)) (hl : ¬ ∃ j, (m, ρs j) = l) : chal' l = chal l :=
          Function.extend_apply' _ _ _ hl
        set r := c.rounds H k (List.ofFn fun j => (ρs j, ws j)) with hr
        have hsign : c.sign H chal' k m ρs = pub r := by
          unfold Construction.sign pub
          simp only [hat, hr]
        dsimp only [winsL] at h
        simp only [hrun, hp, hsign] at h
        obtain ⟨hne, hv⟩ := h
        by_cases hb : ∃ l ∈ (next (pub r)).labels H (patch chal m r),
            (∃ j, l = (m, ρs j)) ∧ ∀ ρ g w, r = some (ρ, g, w) → l ≠ (m, ρ)
        · right; unfold Construction.bad; simp only [hp]; exact Or.inr (Or.inr hb)
        · left
          have hpost : ∀ l ∈ (next (pub r)).labels H (patch chal m r), chal' l = patch chal m r l := by
            intro l hl
            by_cases hmem : ∃ j, l = (m, ρs j)
            · by_cases hw : ∃ ρ g w, r = some (ρ, g, w) ∧ l = (m, ρ)
              · obtain ⟨ρ, g, w, hrw, rfl⟩ := hw
                obtain ⟨j, hj⟩ := hmem
                have hρ : ρ = ρs j := (Prod.mk.inj hj).2
                subst hρ
                have hmem_l : (ρs j, w) ∈ List.ofFn (fun j => (ρs j, ws j)) :=
                  c.rounds_mem H k _ (ρs j) g w (hr ▸ hrw)
                rw [List.mem_ofFn] at hmem_l
                obtain ⟨j', hj'⟩ := hmem_l
                have hjeq : j' = j := hg.1 (Prod.mk.inj hj').1
                rw [hjeq] at hj'
                have hw' : w = ws j := (Prod.mk.inj hj').2.symm
                subst hw'
                simp [hat j, patch, hrw]
              · push Not at hw
                exact absurd ⟨l, hl, hmem, hw⟩ hb
            · have hs1 : chal' l = chal l := hout l fun ⟨j, hj⟩ => hmem ⟨j, hj.symm⟩
              have hs2 : patch chal m r l = chal l := by
                cases hrw : r with
                | none => rfl
                | some x =>
                  rcases x with ⟨ρ, g, w⟩
                  have hne_l : l ≠ (m, ρ) := by
                    intro heql
                    have hmem_l := c.rounds_mem H k _ ρ g w (hr ▸ hrw)
                    rw [List.mem_ofFn] at hmem_l
                    obtain ⟨j, hj⟩ := hmem_l
                    exact hmem ⟨j, heql.trans (congrArg (Prod.mk m) (Prod.mk.inj hj).1.symm)⟩
                  simp [patch, Function.update_of_ne hne_l]
              rw [hs1, hs2]
          obtain ⟨hrun', -⟩ := Strategy.run_congr H (patch chal m r) chal' _ hpost
          rw [hrun'] at hne hv
          dsimp only [idealWinL]; simp only [hp]
          refine ⟨hne, ?_⟩
          rw [← hv]
          refine verifyWith_congr c checkL H _ _ _ _ _ _ ?_
          have h1 : chal' (((next (pub r)).run H (patch chal m r)).1,
              ((next (pub r)).run H (patch chal m r)).2.1) =
              chal (((next (pub r)).run H (patch chal m r)).1,
                ((next (pub r)).run H (patch chal m r)).2.1) :=
            hout _ fun ⟨_, hj⟩ => hne (Prod.mk.inj hj).1.symm
          have h2 : patch chal m r (((next (pub r)).run H (patch chal m r)).1,
              ((next (pub r)).run H (patch chal m r)).2.1) =
              chal (((next (pub r)).run H (patch chal m r)).1,
                ((next (pub r)).run H (patch chal m r)).2.1) := by
            cases hrw : r with
            | none => rfl
            | some x =>
              rw [hrw] at hne
              simp only [patch] at hne ⊢
              exact Function.update_of_ne (fun h => hne (Prod.mk.inj h).1) _ _
          rw [h1, h2]
      · right; unfold Construction.bad; simp only [hp]
        by_cases hinj : Function.Injective ρs
        · left; by_contra hcon; exact hg ⟨hinj, fun l hl j hj => hcon ⟨l, hl, j, hj⟩⟩
        · exact Or.inr (Or.inl hinj)
  have hstep1 :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S)}[
        winsL chal (fun j => ι (ρs j))] ≤
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)}[
        idealWinL chal (rOf ρs ws)] +
      saltError Qc T (Fintype.card S) := by
    calc _ = Pr{let ρs ← $ᵗ (Fin T → S); let chal ← $ᵗ (M × (S × L) → W)}[
              winsL chal (fun j => ι (ρs j))] := pr_swap _ _ _
      _ = Pr{let ρs ← $ᵗ (Fin T → S); let chal ← $ᵗ (M × (S × L) → W); let ws ← $ᵗ (Fin T → W)}[
            winsL (exchange H a (fun j => ι (ρs j)) (chal, ws)).1 (fun j => ι (ρs j))] := by
          refine prEvent_bind_congr' _ _ _ fun ρs => ?_
          have hb : Function.Bijective (Function.uncurry fun (chal : M × (S × L) → W)
              (ws : Fin T → W) => exchange H a (fun j => ι (ρs j)) (chal, ws)) :=
            exchange_bijective H a (fun j => ι (ρs j))
          rw [← SampleableType.prEvent_uniformSample_fst (β := Fin T → W)
            (fun chal => winsL chal (fun j => ι (ρs j)))]
          exact (SampleableType.prEvent_uniformSample_pair_of_bijective hb
            (fun z => winsL z.1 (fun j => ι (ρs j)))).symm
      _ ≤ Pr{let ρs ← $ᵗ (Fin T → S); let chal ← $ᵗ (M × (S × L) → W); let ws ← $ᵗ (Fin T → W)}[
            idealWinL chal (rOf ρs ws) ∨ c.bad H chal k a (fun j => ι (ρs j)) ws] :=
          prEvent_bind_mono' _ _ _ fun ρs _ => prEvent_bind_mono' _ _ _ fun chal _ =>
            prEvent_mono _ _ _ fun ws h => hexch (fun j => ι (ρs j)) chal ws h
      _ ≤ Pr{let ρs ← $ᵗ (Fin T → S); let chal ← $ᵗ (M × (S × L) → W); let ws ← $ᵗ (Fin T → W)}[
            idealWinL chal (rOf ρs ws)] +
          Pr{let ρs ← $ᵗ (Fin T → S); let chal ← $ᵗ (M × (S × L) → W); let ws ← $ᵗ (Fin T → W)}[
            c.bad H chal k a (fun j => ι (ρs j)) ws] := by
          have h := prEvent_or_le
            (do let ρs ← $ᵗ (Fin T → S); let chal ← $ᵗ (M × (S × L) → W); let ws ← $ᵗ (Fin T → W)
                pure (ρs, chal, ws) : ProbComp _)
            (fun z => idealWinL z.2.1 (rOf z.1 z.2.2))
            (fun z => c.bad H z.2.1 k a (fun j => ι (z.1 j)) z.2.2)
          simpa only [prEvent_norm] using h
      _ = Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)}[
            idealWinL chal (rOf ρs ws)] +
          Pr{let chal ← $ᵗ (M × (S × L) → W); let ws ← $ᵗ (Fin T → W); let ρs ← $ᵗ (Fin T → S)}[
            c.bad H chal k a (fun j => ι (ρs j)) ws] := by
          congr 1
          · exact prEvent_swap ($ᵗ (Fin T → S)) ($ᵗ (M × (S × L) → W))
              (fun ρs chal => (fun ws => idealWinL chal (rOf ρs ws)) <$> ($ᵗ (Fin T → W)))
          · exact (pr_rotate ($ᵗ (Fin T → S)) ($ᵗ (M × (S × L) → W)) ($ᵗ (Fin T → W))
              (fun ρs chal ws => c.bad H chal k a (fun j => ι (ρs j)) ws))
      _ ≤ _ := add_le_add le_rfl (prEvent_bind_le' _ _ _ fun chal _ =>
          prEvent_bind_le' _ _ _ fun ws _ => bad_bound_via c ι H k a chal ws Qc ha)
  -- Cover: `idealWinL → c.badH ∨ varWinL`.
  have hcover : ∀ chal r, idealWinL chal r → c.badH H chal k a r ∨ varWinL chal r := by
    intro chal r hw
    dsimp only [idealWinL, varWinL] at hw ⊢
    unfold Construction.badH
    cases hp : a.run H chal with
    | output m ρ g =>
      simp only [hp, verifyWith, Bool.and_eq_true] at hw
      exact Or.inl hw.1
    | request m next =>
      simp only [hp, verifyWith, Bool.and_eq_true] at hw
      obtain ⟨hne, hv, hc⟩ := hw
      have hpatch : patch chal m r (((next (pub r)).run H (patch chal m r)).1,
          ((next (pub r)).run H (patch chal m r)).2.1) =
          chal (((next (pub r)).run H (patch chal m r)).1,
            ((next (pub r)).run H (patch chal m r)).2.1) := by
        cases r with
        | none => rfl
        | some x =>
          simp only [patch] at hne ⊢
          exact Function.update_of_ne (fun h => hne (Prod.mk.inj h).1) _ _
      rw [hpatch] at hc
      by_cases hm : c.baseOf ((next (pub r)).run H (patch chal m r)).2.2 ∈
          c.base.mall H (c.base.pk k) (c.released r)
      · exact Or.inr ⟨hne, hc, hv, hm⟩
      · exact Or.inl ⟨hv, hm⟩
  -- Step 3 for `varWinL`.
  have hstep3_fixed (r : Option ((S × L) × G × W))
      (hr : ∀ ρ g w, r = some (ρ, g, w) → c.search H k w = some g) :
      Pr{let chal ← $ᵗ (M × (S × L) → W)}[varWinL chal r] ≤ (Qc + 1) * α := by
    rcases r with _ | ⟨ρ, g₀, w₀⟩
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun chal h => ?_) zero_le
      dsimp only [varWinL] at h
      cases hp : a.run H chal with
      | output _ _ _ => simp [hp] at h
      | request m next =>
        simp only [hp, Construction.released] at h
        rw [c.base.mall_empty] at h
        exact h.2.2.2
    · let bad (l : M × (S × L)) (chal : M × (S × L) → W) : Prop :=
        ∃ g, checkL (c.base.pk k) l (chal l) g = true ∧
          c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
          c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full g₀)
      have hbad (l : M × (S × L)) (chal : M × (S × L) → W) :
          Pr{let u ← $ᵗ W}[bad l (Function.update chal l u)] ≤ α := by
        simpa only [bad, Function.update_self] using hα H k hk l g₀ ⟨w₀, hr ρ g₀ w₀ rfl⟩
      have upper := prEvent_tableQueryLog_bad_le (R := fun _ : M × (S × L) => W)
        (program H (some (ρ, g₀, w₀)) a) (Qc + 1) (program_budget H _ a Qc ha) bad α hbad
      refine le_trans ?_ (by simpa only [Nat.cast_add, Nat.cast_one] using upper)
      apply prEvent_mono
      intro chal h
      dsimp only [varWinL] at h
      cases hp : a.run H chal with
      | output _ _ _ => simp [hp] at h
      | request m next =>
        simp only [hp, Construction.released] at h
        exact ⟨_, program_log H _ a chal m next hp, _, h.2.1, h.2.2.1, h.2.2.2⟩
  have hstep3 :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)}[
        varWinL chal (rOf ρs ws)] ≤ (Qc + 1) * α := by
    rw [pr_rotate ($ᵗ (M × (S × L) → W)) ($ᵗ (Fin T → S)) ($ᵗ (Fin T → W))
      fun chal ρs ws => varWinL chal (rOf ρs ws)]
    exact prEvent_bind_le' _ _ _ fun ρs _ => prEvent_bind_le' _ _ _ fun ws _ =>
      hstep3_fixed (rOf ρs ws) fun ρ g w h => c.rounds_search H k _ ρ g w h
  -- Step 2 via `Fresh.step2_via` (independent of `checkL`!).
  have hstep2 :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)}[
        c.badH H chal k a (rOf ρs ws)] ≤
      Γ * Pr{let chal ← $ᵗ (M × (S × L) → W); let r₀ ← $ᵗ S; let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal (ι r₀) s a)] +
      Pr{let chal ← $ᵗ (M × (S × L) → W)}[Malleable.wins c.base H k (c.botTree chal a)] := by
    have hb : Function.Bijective (Function.uncurry fun (ρs : Fin T → S) (ws : Fin T → W) =>
        (fun j => (ρs j, ws j) : Fin T → S × W)) :=
      ⟨fun x y h => Prod.ext (funext fun j => (Prod.mk.inj (congrFun h j)).1)
        (funext fun j => (Prod.mk.inj (congrFun h j)).2),
       fun rs => ⟨(fun j => (rs j).1, fun j => (rs j).2), rfl⟩⟩
    have key := prEvent_bind_le_combo ($ᵗ (M × (S × L) → W))
      (fun chal => do let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W); pure (c.badH H chal k a (rOf ρs ws)))
      (fun chal => do let r₀ ← $ᵗ S; let s ← sim (c.base.pk k)
                      pure (Malleable.wins c.base H k (c.simTree chal (ι r₀) s a)))
      (fun chal => pure (Malleable.wins c.base H k (c.botTree chal a))) Γ 0
      (fun chal _ => by
        have h := step2_via c ι sim Γ hΓ H k hk a chal T
        rw [← SampleableType.prEvent_uniformSample_pair_of_bijective hb
          (fun rs => c.badH H chal k a (c.rounds H k (List.ofFn fun j => (ι (rs j).1, (rs j).2))))] at h
        simpa only [prEvent_norm, add_zero] using h)
    simpa only [prEvent_norm, add_zero] using key
  have hor :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)}[
        idealWinL chal (rOf ρs ws)] ≤
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)}[
        c.badH H chal k a (rOf ρs ws)] +
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)}[
        varWinL chal (rOf ρs ws)] := by
    have h := prEvent_or_le
      (do let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)
          pure (chal, ρs, ws) : ProbComp _)
      (fun z => c.badH H z.1 k a (rOf z.2.1 z.2.2))
      (fun z => varWinL z.1 (rOf z.2.1 z.2.2))
    refine le_trans ?_ (by simpa only [prEvent_norm] using h)
    exact prEvent_bind_mono' _ _ _ fun chal _ => prEvent_bind_mono' _ _ _ fun ρs _ =>
      prEvent_mono _ _ _ fun ws hw => hcover chal _ hw
  calc _ ≤ _ + saltError Qc T (Fintype.card S) := hstep1
    _ ≤ (_ + (Qc + 1) * α) + saltError Qc T (Fintype.card S) := by
        gcongr; exact hor.trans (add_le_add hstep2 hstep3)
    _ = _ := by ac_rfl

/-- Generalization of `twoLevel_fixed_bound_checkL` allowing `checkL` to depend on `chal`
    (on queried labels) and `rep`, with a Step-3 check `checkStep3` invariant under updating
    the single target coordinate `l`. Used in `Sha256RO.lean` for P2SH 32-byte `SIGHASH_SINGLE`
    outputs whose serialization can coincide with an earlier adversary stage-1 inner digest. -/
theorem twoLevel_fixed_bound_checkChal
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t W G)
    (checkL : (M × (S × L) → W) → Option ((S × L) × G) →
      P → M × (S × L) → W → G → Bool)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E)
    (checkStep3 : Option (EpochWin S L W G sched) → (M × (S × L) → W) →
      P → M × (S × L) → W → G → Bool)
    (α : ℝ≥0∞)
    (H : X → V) (k : K)
    (a : Tree X V M (S × L) W G) (Qc : Nat) (ha : a.Within Qc)
    (hcongr : ∀ (chal₁ chal₂ : M × (S × L) → W) (rep : Option ((S × L) × G)) m next,
      a.run H chal₁ = .request m next →
      (∀ l ∈ a.labels H chal₁, chal₁ l = chal₂ l) →
      (∀ l ∈ (next rep).labels H chal₂, chal₁ l = chal₂ l) →
      let out := (next rep).run H chal₂
      checkL chal₁ rep (c.base.pk k) (out.1, out.2.1) (chal₂ (out.1, out.2.1)) out.2.2 =
      checkL chal₂ rep (c.base.pk k) (out.1, out.2.1) (chal₂ (out.1, out.2.1)) out.2.2)
    (hmatch3 : ∀ (w : EpochWin S L W G sched) (chal : M × (S × L) → W) m next,
      a.run H chal = .request m next →
      outcomeSaltFresh H chal a (some w) →
      let out := (next (EpochWin.pub (some w))).run H (patchEpoch chal m (some w))
      out.1 ≠ m →
      checkL (patchEpoch chal m (some w)) (EpochWin.pub (some w)) (c.base.pk k)
        (out.1, out.2.1) (chal (out.1, out.2.1)) out.2.2 = true →
      checkStep3 (some w) chal (c.base.pk k)
        (out.1, out.2.1) (chal (out.1, out.2.1)) out.2.2 = true)
    (hα3 : ∀ (w : EpochWin S L W G sched) (l : M × (S × L)) (chal : M × (S × L) → W),
      (∃ u₀, c.search H k u₀ = some w.payload) →
      Pr{let u ← $ᵗ W}[
        ∃ g, checkStep3 (some w) (Function.update chal l u) (c.base.pk k) l u g = true ∧
          c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
          c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full w.payload)] ≤ α) :
    Pr{let chal ← $ᵗ (M × (S × L) → W)
       let ss ← $ᵗ (Fin E → S)
       let μs ← $ᵗ (Fin E → L)}[
      match a.run H chal with
      | .output m ρ g => verifyWith c (checkL chal none) H chal (c.base.pk k) m ρ g = true
      | .request m next =>
        let rep := signTwoLevel c act sched H chal k m ss μs
        let out := (next rep).run H chal
        out.1 ≠ m ∧ verifyWith c (checkL chal rep) H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true] ≤
    Pr{let chal ← $ᵗ (M × (S × L) → W)
       let ss ← $ᵗ (Fin E → S)
       let μs ← $ᵗ (Fin E → L)
       let rows ← $ᵗ (Fin E → L → W)}[
      let r := idealEpochs c act sched H k ss μs rows
      badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r] +
    saltError Qc E (Fintype.card S) + (Qc + 1) * α := by
  classical
  let realWinL (chal : M × (S × L) → W) (ss : Fin E → S) (μs : Fin E → L) : Prop :=
    match a.run H chal with
    | .output m ρ g => verifyWith c (checkL chal none) H chal (c.base.pk k) m ρ g = true
    | .request m next =>
      let rep := signTwoLevel c act sched H chal k m ss μs
      let out := (next rep).run H chal
      out.1 ≠ m ∧ verifyWith c (checkL chal rep) H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true
  let idealWinL (chal : M × (S × L) → W) (r : Option (EpochWin S L W G sched)) : Prop :=
    match a.run H chal with
    | .output m ρ g => verifyWith c (checkL chal none) H chal (c.base.pk k) m ρ g = true
    | .request m next =>
      let chal' := patchEpoch chal m r
      let out := (next (EpochWin.pub r)).run H chal'
      out.1 ≠ m ∧ verifyWith c (checkL chal' (EpochWin.pub r)) H chal' (c.base.pk k) out.1 out.2.1 out.2.2 = true
  let varWinL (chal : M × (S × L) → W) (r : Option (EpochWin S L W G sched)) : Prop :=
    outcomeSaltFresh H chal a r ∧
    match a.run H chal with
    | .output _ _ _ => False
    | .request m next =>
      let chal' := patchEpoch chal m r
      let out := (next (EpochWin.pub r)).run H chal'
      out.1 ≠ m ∧
      checkL chal' (EpochWin.pub r) (c.base.pk k) (out.1, out.2.1) (chal (out.1, out.2.1)) out.2.2 = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
      c.baseOf out.2.2 ∈ c.base.mall H (c.base.pk k) (releasedEpoch c r)
  have hexch : ∀ (ss : Fin E → S) (μs : Fin E → L) (chal : M × (S × L) → W) (rows : Fin E → L → W),
      realWinL (exchangeEpoch H Move.reqMsg a ss (chal, rows)).1 ss μs →
      (let r := idealEpochs c act sched H k ss μs rows
       idealWinL chal r ∧ outcomeSaltFresh H chal a r) ∨
      badSalt c act sched H chal k a ss μs rows := by
    intro ss μs chal rows h
    cases hp : a.run H chal with
    | output m ρ g =>
      have e : exchangeEpoch H Move.reqMsg a ss (chal, rows) = (chal, rows) := by
        simp only [exchangeEpoch, hp, Move.reqMsg]
      rw [e] at h
      left
      dsimp only [realWinL] at h
      dsimp only [idealWinL, outcomeSaltFresh]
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
        obtain ⟨hrun, hlbls⟩ := Strategy.run_congr H chal chal' a hagree
        set r := idealEpochs c act sched H k ss μs rows with hr
        have hsign : signTwoLevel c act sched H chal' k m ss μs = EpochWin.pub r := by
          unfold signTwoLevel
          have hrows : (fun e lt => chal' (m, (ss e, lt))) = rows :=
            funext fun e => funext fun lt => spliceRows_apply_epoch chal m ss hg.1 rows e lt
          rw [hrows, ← hr]
        dsimp only [realWinL] at h
        simp only [hrun, hp, hsign] at h
        obtain ⟨hne, hv⟩ := h
        by_cases hb : ∃ l ∈ (next (EpochWin.pub r)).labels H (patchEpoch chal m r),
            l.1 = m ∧ (∃ e : Fin E, l.2.1 = ss e) ∧
            ∀ w : EpochWin S L W G sched, r = some w → l.2.1 ≠ w.salt
        · right
          unfold badSalt; simp only [hp]; exact Or.inr (Or.inr hb)
        · left
          have hpost : ∀ l ∈ (next (EpochWin.pub r)).labels H (patchEpoch chal m r),
              chal' l = patchEpoch chal m r l := fun l hl =>
            spliceRows_eq_patchEpoch_of_not_hidden c act sched H k chal m ss hg.1 μs rows l
              fun hbad => hb ⟨l, hl, hbad⟩
          obtain ⟨hrun', -⟩ := Strategy.run_congr H (patchEpoch chal m r) chal' _ hpost
          rw [hrun'] at hne hv
          have hagree_patch : ∀ l ∈ a.labels H chal', chal' l = patchEpoch chal m r l := by
            intro l hl
            rw [hlbls] at hl
            have h1 := hagree l hl
            have h2 : patchEpoch chal m r l = chal l := by
              cases hrw : r with
              | none => rfl
              | some w =>
                obtain ⟨hwsalt, _, _, _, _⟩ :=
                  (idealEpochs_eq_some_iff c act sched H k ss μs rows w).mp (hr ▸ hrw)
                unfold patchEpoch
                dsimp only
                split_ifs with hcond
                · exfalso
                  exact hg.2 l hl hcond.1 w.epoch (hwsalt ▸ hcond.2)
                · rfl
            rw [h1, h2]
          have hout_chal : chal' (((next (EpochWin.pub r)).run H (patchEpoch chal m r)).1,
              ((next (EpochWin.pub r)).run H (patchEpoch chal m r)).2.1) =
              patchEpoch chal m r (((next (EpochWin.pub r)).run H (patchEpoch chal m r)).1,
                ((next (EpochWin.pub r)).run H (patchEpoch chal m r)).2.1) :=
            spliceRows_eq_patchEpoch_of_not_hidden c act sched H k chal m ss hg.1 μs rows _
              fun hbad => hne hbad.1
          have hchk_eq := hcongr chal' (patchEpoch chal m r) (EpochWin.pub r) m next
            (hrun.trans hp) hagree_patch hpost
          refine ⟨?_, ?_⟩
          · dsimp only [idealWinL]; simp only [hp]
            refine ⟨hne, ?_⟩
            unfold verifyWith at hv ⊢
            rw [hout_chal] at hv
            rw [← hchk_eq]
            exact hv
          · unfold outcomeSaltFresh; simp only [hp]
            cases hw : r with
            | none => trivial
            | some w =>
              obtain ⟨hwsalt, _, _, _, _⟩ :=
                (idealEpochs_eq_some_iff c act sched H k ss μs rows w).mp (hr ▸ hw)
              intro l hl hm; rw [hwsalt]; exact hg.2 l hl hm w.epoch
      · right
        unfold badSalt; simp only [hp]
        by_cases hinj : Function.Injective ss
        · left; by_contra hcon; exact hg ⟨hinj, fun l hl hm e he => hcon ⟨l, hl, hm, e, he⟩⟩
        · exact Or.inr (Or.inl hinj)
  have hstep1 :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)}[
        realWinL chal ss μs] ≤
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        idealWinL chal r ∧ outcomeSaltFresh H chal a r] +
      saltError Qc E (Fintype.card S) :=
    step1_fixed_lift H Move.reqMsg a realWinL
      (fun chal ss μs rows =>
        let r := idealEpochs c act sched H k ss μs rows
        idealWinL chal r ∧ outcomeSaltFresh H chal a r)
      (fun chal ss μs rows => badSalt c act sched H chal k a ss μs rows)
      (saltError Qc E (Fintype.card S)) hexch
      (fun chal μs rows => badSalt_bound c act sched H k a chal μs rows Qc ha)
  have hcover : ∀ chal r, idealWinL chal r → outcomeSaltFresh H chal a r →
      (badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r) ∨ varWinL chal r := by
    intro chal r hw hf
    dsimp only [idealWinL, varWinL] at hw ⊢
    unfold badHEpoch
    cases hp : a.run H chal with
    | output m ρ g =>
      simp only [hp, verifyWith, Bool.and_eq_true] at hw
      exact Or.inl ⟨hw.1, hf⟩
    | request m next =>
      simp only [hp, verifyWith, Bool.and_eq_true] at hw
      obtain ⟨hne, hv, hc⟩ := hw
      rw [patchEpoch_of_ne chal m r (_, _) hne] at hc
      by_cases hm : c.baseOf ((next (EpochWin.pub r)).run H (patchEpoch chal m r)).2.2 ∈
          c.base.mall H (c.base.pk k) (releasedEpoch c r)
      · exact Or.inr ⟨hf, hne, hc, hv, hm⟩
      · exact Or.inl ⟨⟨hv, hm⟩, hf⟩
  have hstep3_fixed (r : Option (EpochWin S L W G sched))
      (hr : HonestEpochOutcome c act sched H k r) :
      Pr{let chal ← $ᵗ (M × (S × L) → W)}[varWinL chal r] ≤ (Qc + 1) * α := by
    rcases r with _ | w
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun chal h => ?_) zero_le
      dsimp only [varWinL] at h
      cases hp : a.run H chal with
      | output _ _ _ => simp [hp] at h
      | request m next =>
        simp only [hp, releasedEpoch] at h
        rw [c.base.mall_empty] at h
        exact h.2.2.2.2
    · let bad (l : M × (S × L)) (chal : M × (S × L) → W) : Prop :=
        ∃ g, checkStep3 (some w) chal (c.base.pk k) l (chal l) g = true ∧
          c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
          c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full w.payload)
      have hbad (l : M × (S × L)) (chal : M × (S × L) → W) :
          Pr{let u ← $ᵗ W}[bad l (Function.update chal l u)] ≤ α := by
        simpa only [bad, Function.update_self] using
          hα3 w l chal ⟨w.challenge, hr.2.2.1⟩
      have upper := prEvent_tableQueryLog_bad_le (R := fun _ : M × (S × L) => W)
        (programEpoch H (some w) a) (Qc + 1) (programEpoch_budget H _ a Qc ha) bad α hbad
      refine le_trans ?_ (by simpa only [Nat.cast_add, Nat.cast_one] using upper)
      apply prEvent_mono
      intro chal h
      dsimp only [varWinL] at h
      obtain ⟨hf, hrest⟩ := h
      cases hp : a.run H chal with
      | output _ _ _ => simp [hp] at hrest
      | request m next =>
        simp only [hp, releasedEpoch] at hrest
        exact ⟨_, programEpoch_log H (some w) a chal m next hp, _,
          hmatch3 w chal m next hp hf hrest.1 hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩
  have hstep3 :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → W)}[
        varWinL chal (idealEpochs c act sched H k ss μs rows)] ≤ (Qc + 1) * α := by
    have hmove :
        Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
           let rows ← $ᵗ (Fin E → L → W)}[
          varWinL chal (idealEpochs c act sched H k ss μs rows)] =
        Pr{let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
           let chal ← $ᵗ (M × (S × L) → W)}[
          varWinL chal (idealEpochs c act sched H k ss μs rows)] := by
      have h := prEvent_swap ($ᵗ (M × (S × L) → W))
        (do let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L); let rows ← $ᵗ (Fin E → L → W)
            pure (ss, μs, rows))
        (fun chal z => pure (varWinL chal (idealEpochs c act sched H k z.1 z.2.1 z.2.2)))
      simpa only [prEvent_norm] using h
    rw [hmove]
    exact prEvent_bind_le' _ _ _ fun ss _ =>
      prEvent_bind_le' _ _ _ fun μs _ =>
      prEvent_bind_le' _ _ _ fun rows _ =>
      hstep3_fixed _ (idealEpochs_honest c act sched H k ss μs rows)
  have hor :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        idealWinL chal r ∧ outcomeSaltFresh H chal a r] ≤
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → W)}[
        let r := idealEpochs c act sched H k ss μs rows
        badHEpoch c H chal k a r ∧ outcomeSaltFresh H chal a r] +
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → W)}[
        varWinL chal (idealEpochs c act sched H k ss μs rows)] := by
    let samp : ProbComp ((M × (S × L) → W) × (Fin E → S) × (Fin E → L) × (Fin E → L → W)) := do
      let chal ← $ᵗ (M × (S × L) → W)
      let ss ← $ᵗ (Fin E → S)
      let μs ← $ᵗ (Fin E → L)
      let rows ← $ᵗ (Fin E → L → W)
      pure (chal, ss, μs, rows)
    have h1 := prEvent_or_le samp
      (fun z => let r := idealEpochs c act sched H k z.2.1 z.2.2.1 z.2.2.2
                badHEpoch c H z.1 k a r ∧ outcomeSaltFresh H z.1 a r)
      (fun z => varWinL z.1 (idealEpochs c act sched H k z.2.1 z.2.2.1 z.2.2.2))
    have h2 :
        Pr{let z ← samp}[
          let r := idealEpochs c act sched H k z.2.1 z.2.2.1 z.2.2.2
          idealWinL z.1 r ∧ outcomeSaltFresh H z.1 a r] ≤
        Pr{let z ← samp}[
          (let r := idealEpochs c act sched H k z.2.1 z.2.2.1 z.2.2.2
           badHEpoch c H z.1 k a r ∧ outcomeSaltFresh H z.1 a r) ∨
          varWinL z.1 (idealEpochs c act sched H k z.2.1 z.2.2.1 z.2.2.2)] :=
      prEvent_mono samp _ _ fun z ⟨hw, hf⟩ => hcover z.1 _ hw hf
    simpa only [samp, prEvent_norm] using h2.trans h1
  calc _ ≤ _ + saltError Qc E (Fintype.card S) := hstep1
    _ ≤ (_ + (Qc + 1) * α) + saltError Qc E (Fintype.card S) := by gcongr; exact hor.trans (add_le_add le_rfl hstep3)
    _ = _ := by ac_rfl

/-- Fresh-mode analogue of `twoLevel_fixed_bound_checkChal`, allowing `checkL` to depend on
    queried `chal` entries and `rep`. -/
theorem fresh_fixed_bound_checkChal
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [SampleableType W] [SampleableType S]
    (c : Construction X V K P N S_sig t W G)
    (checkL : (M × (S × L) → W) → Option ((S × L) × G) →
      P → M × (S × L) → W → G → Bool)
    (checkStep3 : Option ((S × L) × G × W) → (M × (S × L) → W) →
      P → M × (S × L) → W → G → Bool)
    (ι : S ↪ S × L) (sim : Simulator X V P N S_sig t G W) (α Γ : ℝ≥0∞)
    (hΓ : SimulatableOnKeygen c sim Γ)
    (T Qc : Nat) (H : X → V) (k : K) (hk : GeneratedKey c H k)
    (a : Tree X V M (S × L) W G) (ha : a.Within Qc)
    (hcongr : ∀ (chal₁ chal₂ : M × (S × L) → W) (rep : Option ((S × L) × G)) m next,
      a.run H chal₁ = .request m next →
      (∀ l ∈ a.labels H chal₁, chal₁ l = chal₂ l) →
      (∀ l ∈ (next rep).labels H chal₂, chal₁ l = chal₂ l) →
      let out := (next rep).run H chal₂
      checkL chal₁ rep (c.base.pk k) (out.1, out.2.1) (chal₂ (out.1, out.2.1)) out.2.2 =
      checkL chal₂ rep (c.base.pk k) (out.1, out.2.1) (chal₂ (out.1, out.2.1)) out.2.2)
    (hmatch3 : ∀ (ρ : S × L) (g₀ : G) (w₀ : W) (chal : M × (S × L) → W) m next,
      a.run H chal = .request m next →
      (∀ l ∈ a.labels H chal, l ≠ (m, ρ)) →
      let r : Option ((S × L) × G × W) := some (ρ, g₀, w₀)
      let out := (next (pub r)).run H (patch chal m r)
      out.1 ≠ m →
      checkL (patch chal m r) (pub r) (c.base.pk k)
        (out.1, out.2.1) (chal (out.1, out.2.1)) out.2.2 = true →
      checkStep3 r chal (c.base.pk k)
        (out.1, out.2.1) (chal (out.1, out.2.1)) out.2.2 = true)
    (hα3 : ∀ (ρ : S × L) (g₀ : G) (w₀ : W) (l : M × (S × L)) (chal : M × (S × L) → W),
      (∃ u₀, c.search H k u₀ = some g₀) →
      Pr{let u ← $ᵗ W}[
        ∃ g, checkStep3 (some (ρ, g₀, w₀)) (Function.update chal l u) (c.base.pk k) l u g = true ∧
          c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
          c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full g₀)] ≤ α) :
    Pr{let chal ← $ᵗ (M × (S × L) → W)
       let ρs ← $ᵗ (Fin T → S)}[
      match a.run H chal with
      | .output m ρ g => verifyWith c (checkL chal none) H chal (c.base.pk k) m ρ g = true
      | .request m next =>
        let rep := c.sign H chal k m (fun j => ι (ρs j))
        let out := (next rep).run H chal
        out.1 ≠ m ∧ verifyWith c (checkL chal rep) H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true] ≤
    Γ * Pr{let chal ← $ᵗ (M × (S × L) → W); let r₀ ← $ᵗ S; let s ← sim (c.base.pk k)}[
      Malleable.wins c.base H k (c.simTree chal (ι r₀) s a)] +
    Pr{let chal ← $ᵗ (M × (S × L) → W)}[Malleable.wins c.base H k (c.botTree chal a)] +
    saltError Qc T (Fintype.card S) + (Qc + 1) * α := by
  classical
  let winsL (chal : M × (S × L) → W) (ρs : Fin T → S × L) : Prop :=
    match a.run H chal with
    | .output m ρ g => verifyWith c (checkL chal none) H chal (c.base.pk k) m ρ g = true
    | .request m next =>
      let rep := c.sign H chal k m ρs
      let out := (next rep).run H chal
      out.1 ≠ m ∧ verifyWith c (checkL chal rep) H chal (c.base.pk k) out.1 out.2.1 out.2.2 = true
  let freshOutcomeFresh (chal : M × (S × L) → W) (r : Option ((S × L) × G × W)) : Prop :=
    match a.run H chal, r with
    | .request m _, some (ρ, _, _) => ∀ l ∈ a.labels H chal, l ≠ (m, ρ)
    | _, _ => True
  let idealWinL (chal : M × (S × L) → W) (r : Option ((S × L) × G × W)) : Prop :=
    freshOutcomeFresh chal r ∧
    match a.run H chal with
    | .output m ρ g => verifyWith c (checkL chal none) H chal (c.base.pk k) m ρ g = true
    | .request m next =>
      let chal' := patch chal m r
      let out := (next (pub r)).run H chal'
      out.1 ≠ m ∧ verifyWith c (checkL chal' (pub r)) H chal' (c.base.pk k) out.1 out.2.1 out.2.2 = true
  let varWinL (chal : M × (S × L) → W) (r : Option ((S × L) × G × W)) : Prop :=
    freshOutcomeFresh chal r ∧
    match a.run H chal with
    | .output _ _ _ => False
    | .request m next =>
      let chal' := patch chal m r
      let out := (next (pub r)).run H chal'
      out.1 ≠ m ∧
      checkL chal' (pub r) (c.base.pk k) (out.1, out.2.1) (chal (out.1, out.2.1)) out.2.2 = true ∧
      c.base.verify H (c.base.pk k) (c.baseOf out.2.2).1 (c.baseOf out.2.2).2 = true ∧
      c.baseOf out.2.2 ∈ c.base.mall H (c.base.pk k) (c.released r)
  let rOf (ρs : Fin T → S) (ws : Fin T → W) : Option ((S × L) × G × W) :=
    c.rounds H k (List.ofFn fun j => (ι (ρs j), ws j))
  have hexch : ∀ (ρs : Fin T → S × L) (chal : M × (S × L) → W) (ws : Fin T → W),
      winsL (exchange H a ρs (chal, ws)).1 ρs →
      idealWinL chal (c.rounds H k (List.ofFn fun j => (ρs j, ws j))) ∨
      c.bad H chal k a ρs ws := by
    intro ρs chal ws h
    cases hp : a.run H chal with
    | output m ρ g =>
      have e : exchange H a ρs (chal, ws) = (chal, ws) := by simp [exchange, hp]
      rw [e] at h
      left; dsimp only [winsL] at h; dsimp only [idealWinL, freshOutcomeFresh]; simp only [hp] at h ⊢; exact ⟨trivial, h⟩
    | request m next =>
      by_cases hg : Function.Injective ρs ∧ ∀ l ∈ a.labels H chal, ∀ j, l ≠ (m, ρs j)
      · have e : exchange H a ρs (chal, ws) =
            (Function.extend (fun j => (m, ρs j)) ws chal, fun j => chal (m, ρs j)) := by
          simp only [exchange, hp, ite_eq_left hg]
        rw [e] at h
        set chal' := Function.extend (fun j => (m, ρs j)) ws chal with hchal'
        have hagree : ∀ l ∈ a.labels H chal, chal' l = chal l := fun l hl =>
          Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hg.2 l hl j hj.symm)
        obtain ⟨hrun, hlbls⟩ := Strategy.run_congr H chal chal' a hagree
        have hinj : Function.Injective (fun j => (m, ρs j)) :=
          fun i j hij => hg.1 (Prod.mk.inj hij).2
        have hat (j : Fin T) : chal' (m, ρs j) = ws j := hinj.extend_apply _ _ j
        have hout (l : M × (S × L)) (hl : ¬ ∃ j, (m, ρs j) = l) : chal' l = chal l :=
          Function.extend_apply' _ _ _ hl
        set r := c.rounds H k (List.ofFn fun j => (ρs j, ws j)) with hr
        have hsign : c.sign H chal' k m ρs = pub r := by
          unfold Construction.sign pub
          simp only [hat, hr]
        dsimp only [winsL] at h
        simp only [hrun, hp, hsign] at h
        obtain ⟨hne, hv⟩ := h
        by_cases hb : ∃ l ∈ (next (pub r)).labels H (patch chal m r),
            (∃ j, l = (m, ρs j)) ∧ ∀ ρ g w, r = some (ρ, g, w) → l ≠ (m, ρ)
        · right; unfold Construction.bad; simp only [hp]; exact Or.inr (Or.inr hb)
        · left
          have hpost : ∀ l ∈ (next (pub r)).labels H (patch chal m r), chal' l = patch chal m r l := by
            intro l hl
            by_cases hmem : ∃ j, l = (m, ρs j)
            · by_cases hw : ∃ ρ g w, r = some (ρ, g, w) ∧ l = (m, ρ)
              · obtain ⟨ρ, g, w, hrw, rfl⟩ := hw
                obtain ⟨j, hj⟩ := hmem
                have hρ : ρ = ρs j := (Prod.mk.inj hj).2
                subst hρ
                have hmem_l : (ρs j, w) ∈ List.ofFn (fun j => (ρs j, ws j)) :=
                  c.rounds_mem H k _ (ρs j) g w (hr ▸ hrw)
                rw [List.mem_ofFn] at hmem_l
                obtain ⟨j', hj'⟩ := hmem_l
                have hjeq : j' = j := hg.1 (Prod.mk.inj hj').1
                rw [hjeq] at hj'
                have hw' : w = ws j := (Prod.mk.inj hj').2.symm
                subst hw'
                simp [hat j, patch, hrw]
              · push Not at hw
                exact absurd ⟨l, hl, hmem, hw⟩ hb
            · have hs1 : chal' l = chal l := hout l fun ⟨j, hj⟩ => hmem ⟨j, hj.symm⟩
              have hs2 : patch chal m r l = chal l := by
                cases hrw : r with
                | none => rfl
                | some x =>
                  rcases x with ⟨ρ, g, w⟩
                  have hne_l : l ≠ (m, ρ) := by
                    intro heql
                    have hmem_l := c.rounds_mem H k _ ρ g w (hr ▸ hrw)
                    rw [List.mem_ofFn] at hmem_l
                    obtain ⟨j, hj⟩ := hmem_l
                    exact hmem ⟨j, heql.trans (congrArg (Prod.mk m) (Prod.mk.inj hj).1.symm)⟩
                  simp [patch, Function.update_of_ne hne_l]
              rw [hs1, hs2]
          obtain ⟨hrun', -⟩ := Strategy.run_congr H (patch chal m r) chal' _ hpost
          rw [hrun'] at hne hv
          have hfresh : freshOutcomeFresh chal r := by
            dsimp only [freshOutcomeFresh]; simp only [hp]
            cases hrw : r with
            | none => trivial
            | some x =>
              rcases x with ⟨ρ, g, w⟩
              intro l hl
              have hmem_l := c.rounds_mem H k _ ρ g w (hr ▸ hrw)
              rw [List.mem_ofFn] at hmem_l
              obtain ⟨j, hj⟩ := hmem_l
              have hρ : ρ = ρs j := (Prod.mk.inj hj).1.symm
              rw [hρ]; exact hg.2 l hl j
          have hagree_patch : ∀ l ∈ a.labels H chal', chal' l = patch chal m r l := by
            intro l hl
            rw [hlbls] at hl
            have h1 := hagree l hl
            have h2 : patch chal m r l = chal l := by
              cases hrw : r with
              | none => rfl
              | some x =>
                rcases x with ⟨ρ, g, w⟩
                have hne_l : l ≠ (m, ρ) := by
                  dsimp only [freshOutcomeFresh] at hfresh
                  simp only [hp, hrw] at hfresh
                  exact hfresh l hl
                simp [patch, Function.update_of_ne hne_l]
            rw [h1, h2]
          have h1 : chal' (((next (pub r)).run H (patch chal m r)).1,
              ((next (pub r)).run H (patch chal m r)).2.1) =
              chal (((next (pub r)).run H (patch chal m r)).1,
                ((next (pub r)).run H (patch chal m r)).2.1) :=
            hout _ fun ⟨_, hj⟩ => hne (Prod.mk.inj hj).1.symm
          have h2 : patch chal m r (((next (pub r)).run H (patch chal m r)).1,
              ((next (pub r)).run H (patch chal m r)).2.1) =
              chal (((next (pub r)).run H (patch chal m r)).1,
                ((next (pub r)).run H (patch chal m r)).2.1) := by
            cases hrw : r with
            | none => rfl
            | some x =>
              rw [hrw] at hne
              simp only [patch] at hne ⊢
              exact Function.update_of_ne (fun h => hne (Prod.mk.inj h).1) _ _
          have hchk_eq := hcongr chal' (patch chal m r) (pub r) m next
            (hrun.trans hp) hagree_patch hpost
          dsimp only [idealWinL]; simp only [hp]
          refine ⟨hfresh, hne, ?_⟩
          unfold verifyWith at hv ⊢
          rw [h1, ← h2] at hv
          rw [← hchk_eq]
          exact hv
      · right; unfold Construction.bad; simp only [hp]
        by_cases hinj : Function.Injective ρs
        · left; by_contra hcon; exact hg ⟨hinj, fun l hl j hj => hcon ⟨l, hl, j, hj⟩⟩
        · exact Or.inr (Or.inl hinj)
  have hstep1 :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S)}[
        winsL chal (fun j => ι (ρs j))] ≤
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)}[
        idealWinL chal (rOf ρs ws)] +
      saltError Qc T (Fintype.card S) := by
    calc _ = Pr{let ρs ← $ᵗ (Fin T → S); let chal ← $ᵗ (M × (S × L) → W)}[
              winsL chal (fun j => ι (ρs j))] := pr_swap _ _ _
      _ = Pr{let ρs ← $ᵗ (Fin T → S); let chal ← $ᵗ (M × (S × L) → W); let ws ← $ᵗ (Fin T → W)}[
            winsL (exchange H a (fun j => ι (ρs j)) (chal, ws)).1 (fun j => ι (ρs j))] := by
          refine prEvent_bind_congr' _ _ _ fun ρs => ?_
          have hb : Function.Bijective (Function.uncurry fun (chal : M × (S × L) → W)
              (ws : Fin T → W) => exchange H a (fun j => ι (ρs j)) (chal, ws)) :=
            exchange_bijective H a (fun j => ι (ρs j))
          rw [← SampleableType.prEvent_uniformSample_fst (β := Fin T → W)
            (fun chal => winsL chal (fun j => ι (ρs j)))]
          exact (SampleableType.prEvent_uniformSample_pair_of_bijective hb
            (fun z => winsL z.1 (fun j => ι (ρs j)))).symm
      _ ≤ Pr{let ρs ← $ᵗ (Fin T → S); let chal ← $ᵗ (M × (S × L) → W); let ws ← $ᵗ (Fin T → W)}[
            idealWinL chal (rOf ρs ws) ∨ c.bad H chal k a (fun j => ι (ρs j)) ws] :=
          prEvent_bind_mono' _ _ _ fun ρs _ => prEvent_bind_mono' _ _ _ fun chal _ =>
            prEvent_mono _ _ _ fun ws h => hexch (fun j => ι (ρs j)) chal ws h
      _ ≤ Pr{let ρs ← $ᵗ (Fin T → S); let chal ← $ᵗ (M × (S × L) → W); let ws ← $ᵗ (Fin T → W)}[
            idealWinL chal (rOf ρs ws)] +
          Pr{let ρs ← $ᵗ (Fin T → S); let chal ← $ᵗ (M × (S × L) → W); let ws ← $ᵗ (Fin T → W)}[
            c.bad H chal k a (fun j => ι (ρs j)) ws] := by
          have h := prEvent_or_le
            (do let ρs ← $ᵗ (Fin T → S); let chal ← $ᵗ (M × (S × L) → W); let ws ← $ᵗ (Fin T → W)
                pure (ρs, chal, ws) : ProbComp _)
            (fun z => idealWinL z.2.1 (rOf z.1 z.2.2))
            (fun z => c.bad H z.2.1 k a (fun j => ι (z.1 j)) z.2.2)
          simpa only [prEvent_norm] using h
      _ = Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)}[
            idealWinL chal (rOf ρs ws)] +
          Pr{let chal ← $ᵗ (M × (S × L) → W); let ws ← $ᵗ (Fin T → W); let ρs ← $ᵗ (Fin T → S)}[
            c.bad H chal k a (fun j => ι (ρs j)) ws] := by
          congr 1
          · exact prEvent_swap ($ᵗ (Fin T → S)) ($ᵗ (M × (S × L) → W))
              (fun ρs chal => (fun ws => idealWinL chal (rOf ρs ws)) <$> ($ᵗ (Fin T → W)))
          · exact (pr_rotate ($ᵗ (Fin T → S)) ($ᵗ (M × (S × L) → W)) ($ᵗ (Fin T → W))
              (fun ρs chal ws => c.bad H chal k a (fun j => ι (ρs j)) ws))
      _ ≤ _ := add_le_add le_rfl (prEvent_bind_le' _ _ _ fun chal _ =>
          prEvent_bind_le' _ _ _ fun ws _ => bad_bound_via c ι H k a chal ws Qc ha)
  have hcover : ∀ chal r, idealWinL chal r → c.badH H chal k a r ∨ varWinL chal r := by
    intro chal r ⟨hf, hw⟩
    dsimp only [varWinL]
    unfold Construction.badH
    cases hp : a.run H chal with
    | output m ρ g =>
      simp only [hp, verifyWith, Bool.and_eq_true] at hw
      exact Or.inl hw.1
    | request m next =>
      simp only [hp, verifyWith, Bool.and_eq_true] at hw
      obtain ⟨hne, hv, hc⟩ := hw
      have hpatch : patch chal m r (((next (pub r)).run H (patch chal m r)).1,
          ((next (pub r)).run H (patch chal m r)).2.1) =
          chal (((next (pub r)).run H (patch chal m r)).1,
            ((next (pub r)).run H (patch chal m r)).2.1) := by
        cases r with
        | none => rfl
        | some x =>
          simp only [patch] at hne ⊢
          exact Function.update_of_ne (fun h => hne (Prod.mk.inj h).1) _ _
      rw [hpatch] at hc
      by_cases hm : c.baseOf ((next (pub r)).run H (patch chal m r)).2.2 ∈
          c.base.mall H (c.base.pk k) (c.released r)
      · exact Or.inr ⟨hf, hne, hc, hv, hm⟩
      · exact Or.inl ⟨hv, hm⟩
  have hstep3_fixed (r : Option ((S × L) × G × W))
      (hr : ∀ ρ g w, r = some (ρ, g, w) → c.search H k w = some g) :
      Pr{let chal ← $ᵗ (M × (S × L) → W)}[varWinL chal r] ≤ (Qc + 1) * α := by
    rcases r with _ | ⟨ρ, g₀, w₀⟩
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun chal h => ?_) zero_le
      dsimp only [varWinL] at h
      cases hp : a.run H chal with
      | output _ _ _ => simp [hp] at h
      | request m next =>
        simp only [hp, Construction.released] at h
        rw [c.base.mall_empty] at h
        exact h.2.2.2.2
    · let bad (l : M × (S × L)) (chal : M × (S × L) → W) : Prop :=
        ∃ g, checkStep3 (some (ρ, g₀, w₀)) chal (c.base.pk k) l (chal l) g = true ∧
          c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
          c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full g₀)
      have hbad (l : M × (S × L)) (chal : M × (S × L) → W) :
          Pr{let u ← $ᵗ W}[bad l (Function.update chal l u)] ≤ α := by
        simpa only [bad, Function.update_self] using
          hα3 ρ g₀ w₀ l chal ⟨w₀, hr ρ g₀ w₀ rfl⟩
      have upper := prEvent_tableQueryLog_bad_le (R := fun _ : M × (S × L) => W)
        (program H (some (ρ, g₀, w₀)) a) (Qc + 1) (program_budget H _ a Qc ha) bad α hbad
      refine le_trans ?_ (by simpa only [Nat.cast_add, Nat.cast_one] using upper)
      apply prEvent_mono
      intro chal h
      dsimp only [varWinL] at h
      obtain ⟨hf, hrest⟩ := h
      cases hp : a.run H chal with
      | output _ _ _ => simp [hp] at hrest
      | request m next =>
        dsimp only [freshOutcomeFresh] at hf
        simp only [hp] at hf
        simp only [hp, Construction.released] at hrest
        exact ⟨_, program_log H _ a chal m next hp, _,
          hmatch3 ρ g₀ w₀ chal m next hp hf hrest.1 hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩
  have hstep3 :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)}[
        varWinL chal (rOf ρs ws)] ≤ (Qc + 1) * α := by
    rw [pr_rotate ($ᵗ (M × (S × L) → W)) ($ᵗ (Fin T → S)) ($ᵗ (Fin T → W))
      fun chal ρs ws => varWinL chal (rOf ρs ws)]
    exact prEvent_bind_le' _ _ _ fun ρs _ => prEvent_bind_le' _ _ _ fun ws _ =>
      hstep3_fixed (rOf ρs ws) fun ρ g w h => c.rounds_search H k _ ρ g w h
  have hstep2 :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)}[
        c.badH H chal k a (rOf ρs ws)] ≤
      Γ * Pr{let chal ← $ᵗ (M × (S × L) → W); let r₀ ← $ᵗ S; let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal (ι r₀) s a)] +
      Pr{let chal ← $ᵗ (M × (S × L) → W)}[Malleable.wins c.base H k (c.botTree chal a)] := by
    have hb : Function.Bijective (Function.uncurry fun (ρs : Fin T → S) (ws : Fin T → W) =>
        (fun j => (ρs j, ws j) : Fin T → S × W)) :=
      ⟨fun x y h => Prod.ext (funext fun j => (Prod.mk.inj (congrFun h j)).1)
        (funext fun j => (Prod.mk.inj (congrFun h j)).2),
       fun rs => ⟨(fun j => (rs j).1, fun j => (rs j).2), rfl⟩⟩
    have key := prEvent_bind_le_combo ($ᵗ (M × (S × L) → W))
      (fun chal => do let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W); pure (c.badH H chal k a (rOf ρs ws)))
      (fun chal => do let r₀ ← $ᵗ S; let s ← sim (c.base.pk k)
                      pure (Malleable.wins c.base H k (c.simTree chal (ι r₀) s a)))
      (fun chal => pure (Malleable.wins c.base H k (c.botTree chal a))) Γ 0
      (fun chal _ => by
        have h := step2_via c ι sim Γ hΓ H k hk a chal T
        rw [← SampleableType.prEvent_uniformSample_pair_of_bijective hb
          (fun rs => c.badH H chal k a (c.rounds H k (List.ofFn fun j => (ι (rs j).1, (rs j).2))))] at h
        simpa only [prEvent_norm, add_zero] using h)
    simpa only [prEvent_norm, add_zero] using key
  have hor :
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)}[
        idealWinL chal (rOf ρs ws)] ≤
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)}[
        c.badH H chal k a (rOf ρs ws)] +
      Pr{let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)}[
        varWinL chal (rOf ρs ws)] := by
    have h := prEvent_or_le
      (do let chal ← $ᵗ (M × (S × L) → W); let ρs ← $ᵗ (Fin T → S); let ws ← $ᵗ (Fin T → W)
          pure (chal, ρs, ws) : ProbComp _)
      (fun z => c.badH H z.1 k a (rOf z.2.1 z.2.2))
      (fun z => varWinL z.1 (rOf z.2.1 z.2.2))
    refine le_trans ?_ (by simpa only [prEvent_norm] using h)
    exact prEvent_bind_mono' _ _ _ fun chal _ => prEvent_bind_mono' _ _ _ fun ρs _ =>
      prEvent_mono _ _ _ fun ws hw => hcover chal _ hw
  calc _ ≤ _ + saltError Qc T (Fintype.card S) := hstep1
    _ ≤ (_ + (Qc + 1) * α) + saltError Qc T (Fintype.card S) := by
        gcongr; exact hor.trans (add_le_add hstep2 hstep3)
    _ = _ := by ac_rfl

end LabelDependentLayer1

/-! ## 6. Master End-to-End Single-RO Composition Theorems (Two-Level `2×` and Normal `fresh`) -/

section MasterSingleROTheorems

variable {X V K P N S_sig M S L G Seed KdfIdx RawPreimage Scalar : Type} {t : Nat}

/-- Translated Layer-1 adversary constructed from a key-dependent Single-RO two-level adversary:
    samples `a ← adv pk`, `Haux`, `HmaskTail`, `HkdfSalt`, `HkdfMask`, `Hout`, `Hfib`, `HsigS`,
    and returns `translateTree (dom pk).toLayer2Encoding red ... (singleToLayer2Tree (dom pk) Haux HmaskTail a)`. -/
noncomputable def singleROToLayer1Adv {d : Nat}
    [Fintype Seed] [DecidableEq Seed] [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype RawPreimage] [DecidableEq RawPreimage]
    [SampleableType Scalar] [SampleableType S] [SampleableType L]
    (dom : P → SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (adv : SingleROAdversary X V P M S L G RawPreimage) :
    Adversary X V P M (S × L) (Fin d → Scalar) G := fun pk => do
  let a ← adv pk
  let Haux ← $ᵗ (RawPreimage → Bytes32)
  let HmaskTail ← $ᵗ (Seed × KdfIdx → (dom pk).MaskTail)
  let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
  let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
  let Hout ← $ᵗ (RawPreimage → Bytes32)
  let Hfib ← $ᵗ (RawPreimage → red.Fiber)
  let HsigS ← $ᵗ (RawPreimage → Scalar)
  return translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
    (singleToLayer2Tree (dom pk) Haux HmaskTail a)

/-- Translated Layer-1 adversary constructed from a key-dependent Single-RO Normal (`fresh`)
    adversary. -/
noncomputable def singleROFreshToLayer1Adv {d : Nat}
    [Fintype Seed] [DecidableEq Seed] [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype RawPreimage] [DecidableEq RawPreimage]
    [SampleableType Scalar] [SampleableType S] [SampleableType L]
    (dom : P → SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (adv : SingleROAdversary X V P M S L G RawPreimage) :
    Adversary X V P M (S × L) (Fin d → Scalar) G := fun pk => do
  let a ← adv pk
  let Haux ← $ᵗ (RawPreimage → Bytes32)
  let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
  let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
  let Hout ← $ᵗ (RawPreimage → Bytes32)
  let Hfib ← $ᵗ (RawPreimage → red.Fiber)
  let HsigS ← $ᵗ (RawPreimage → Scalar)
  return translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
    (singleFreshToLayer2Tree (dom pk) Haux a)

theorem singleROToLayer1Adv_budgets {d : Nat}
    [Fintype Seed] [DecidableEq Seed] [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype RawPreimage] [DecidableEq RawPreimage]
    [SampleableType Scalar] [SampleableType S] [SampleableType L]
    (dom : P → SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (budget : Layer2Budget)
    (adv : SingleROAdversary X V P M S L G RawPreimage)
    (hb : SingleROBudgetOK dom adv budget) :
    ChalBudget (singleROToLayer1Adv dom red adv) budget.qSig ∧
    HashBudget (singleROToLayer1Adv dom red adv) budget.qH := by
  constructor
  · intro pk t ht
    simp only [singleROToLayer1Adv, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨a, ha, Haux, -, HmaskTail, -, HkdfSalt, -, HkdfMask, -, Hout, -, Hfib, -, HsigS, -, rfl⟩ := ht
    obtain ⟨hH, hK, hO, hS⟩ := hb pk a ha
    have hL2 := singleToLayer2Tree_budgets (dom pk) Haux HmaskTail a budget hH hK hO hS
    exact translateTree_within _ _ _ _ _ _ _ _ _ hL2.2.2.2
  · intro pk t ht
    simp only [singleROToLayer1Adv, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨a, ha, Haux, -, HmaskTail, -, HkdfSalt, -, HkdfMask, -, Hout, -, Hfib, -, HsigS, -, rfl⟩ := ht
    obtain ⟨hH, hK, hO, hS⟩ := hb pk a ha
    have hL2 := singleToLayer2Tree_budgets (dom pk) Haux HmaskTail a budget hH hK hO hS
    exact translateTree_hashWithin _ _ _ _ _ _ _ _ _ hL2.1

theorem singleROFreshToLayer1Adv_budgets {d : Nat}
    [Fintype Seed] [DecidableEq Seed] [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype RawPreimage] [DecidableEq RawPreimage]
    [SampleableType Scalar] [SampleableType S] [SampleableType L]
    (dom : P → SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (budget : Layer2Budget)
    (adv : SingleROAdversary X V P M S L G RawPreimage)
    (hb : SingleROFreshBudgetOK dom adv budget) :
    ChalBudget (singleROFreshToLayer1Adv dom red adv) budget.qSig ∧
    HashBudget (singleROFreshToLayer1Adv dom red adv) budget.qH := by
  constructor
  · intro pk t ht
    simp only [singleROFreshToLayer1Adv, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨a, ha, Haux, -, HkdfSalt, -, HkdfMask, -, Hout, -, Hfib, -, HsigS, -, rfl⟩ := ht
    obtain ⟨hH, hK, hO, hS⟩ := hb pk a ha
    have hL2 := singleFreshToLayer2Tree_budgets (dom pk) Haux a budget hH hK hO hS
    exact translateTree_within _ _ _ _ _ _ _ _ _ hL2.2.2.2
  · intro pk t ht
    simp only [singleROFreshToLayer1Adv, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨a, ha, Haux, -, HkdfSalt, -, HkdfMask, -, Hout, -, Hfib, -, HsigS, -, rfl⟩ := ht
    obtain ⟨hH, hK, hO, hS⟩ := hb pk a ha
    have hL2 := singleFreshToLayer2Tree_budgets (dom pk) Haux a budget hH hK hO hS
    exact translateTree_hashWithin _ _ _ _ _ _ _ _ _ hL2.1

/-- **End-to-End Single-RO Theorem for Two-Level (`2×`) Signing.**
    SHA-256d (and the KDF's tagged SHA-256) is modelled as a single classical public
    random oracle over byte strings.

    Composes the exact cross-role partition reduction (`SingleRO → Layer2`), `layer2_fixed_bound_gen`
    (with proved scalar-reduction hybrid `red`), and the label-dependent Layer-1 two-level
    security theorem (`Step1`, `Step2`, `Step3`) in the joint `(H, k, RO, a, seed)` experiment
    with key-dependent vault context `dom (c.base.pk k)` and `RO`-derived non-`SIGHASH_ALL`
    check `checkRO RO` (factored via `checkPart Haux Hout`, independent of `Hsig`).
    Any domain overlap between roles is charged explicitly as `prRoleOverlap c dom`. -/
theorem unforgeable_twoLevel_singleRO {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype RawPreimage] [DecidableEq RawPreimage]
    [SampleableType Scalar] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (dom : P → SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (checkRO : (RawPreimage → Bytes32) → P → M × (S × L) → (Fin d → Scalar) → G → Bool)
    (checkPart : (RawPreimage → Bytes32) → (RawPreimage → Bytes32) →
      P → M × (S × L) → (Fin d → Scalar) → G → Bool)
    (hcheck : ∀ pk, (dom pk).RoleDisjoint →
      ∀ HkdfSalt HkdfMask HmaskTail Hout Hsig Haux l w g,
        checkRO (glueRO (dom pk) HkdfSalt HkdfMask HmaskTail Hout Hsig Haux) pk l w g =
        checkPart Haux Hout pk l w g)
    (act : L → L → L) {E : Nat} (sched : EpochSchedule L E) (B : Nat)
    (embedIdx : Fin E ↪ KdfIdx)
    (sim : Simulator X V P N S_sig t G (Fin d → Scalar)) (α Γ C : ℝ≥0∞)
    (baseBound : Nat → ℝ≥0∞) (Qs : Nat) (budget : Layer2Budget)
    (adv : SingleROAdversary X V P M S L G RawPreimage)
    (hact : IsMaskAction act)
    (hsize : ∀ e, sched.size e ≤ B)
    (hα : ∀ Haux Hout, ForgerBoundLOnKeygen c (checkPart Haux Hout) α)
    (hΓ : SimulatableOnKeygen c sim Γ)
    (hratio : EpochRatioBound c B C)
    (hbase : ∀ q (B_adv : Malleable.Adversary X V P N S_sig t),
      (∀ p, ∀ b ∈ support (B_adv p), b.Within q) →
      Malleable.advantage c.base B_adv ≤ baseBound q)
    (hsimQ : SimBudget sim Qs)
    (hb : SingleROBudgetOK dom adv budget) :
    let nOut := budget.qOut + E + 1
    let nSig := budget.qSig + d * sched.totalTries + d
    advSingleROTwoLevel c dom red checkRO changedMessageRule act sched embedIdx adv ≤
      C * Γ * baseBound (budget.qH + Qs) + baseBound budget.qH +
      saltError budget.qSig E (Fintype.card S) + (budget.qSig + 1) * α +
      (budget.qKdf : ℝ≥0∞) / Fintype.card Seed +
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * red.bias +
      prRoleOverlap c dom := by
  dsimp only
  let A₁ := singleROToLayer1Adv dom red adv
  obtain ⟨hA₁Qc, hA₁Qh⟩ := singleROToLayer1Adv_budgets dom red budget adv hb
  let nOut := budget.qOut + E + 1
  let eL2 : ℝ≥0∞ :=
    (budget.qKdf : ℝ≥0∞) / Fintype.card Seed +
    ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / Fintype.card Bytes32 +
    ((budget.qSig + d * sched.totalTries + d : ℕ) : ℝ≥0∞) * red.bias
  let eL1 : ℝ≥0∞ := saltError budget.qSig E (Fintype.card S) + (budget.qSig + 1) * α
  -- Step 1: Split off `prRoleOverlap` and bound fixed `(H, k)` via SingleRO → Layer2 → Layer1.
  have hreorder :
      advSingleROTwoLevel c dom red checkRO changedMessageRule act sched embedIdx adv =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let RO ← $ᵗ (RawPreimage → Bytes32)
         let seed ← $ᵗ Seed}[
        let pk := c.base.pk k
        let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
        match a.run H RO with
        | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
        | .request m next =>
          let ss : Fin E → S := fun e => (dom pk).saltEquiv (RO ((dom pk).encKdfSalt (seed, embedIdx e)))
          let μs : Fin E → L := fun e => (dom pk).maskProj (RO ((dom pk).encKdfMask (seed, embedIdx e)))
          let rep := signTwoLevel c act sched H chal k m ss μs
          let out := (next rep).run H RO
          out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true] := by
    unfold advSingleROTwoLevel changedMessageRule
    refine prEvent_bind_congr' _ _ _ fun H =>
      prEvent_bind_congr' _ _ _ fun k => ?_
    exact prEvent_swap ($ᵗ (RawPreimage → Bytes32)) (adv (c.base.pk k)) _
  -- Bound the badH integral of `A₁` directly by `step2_twoLevel` + `hbase`.
  have hstep2_A₁ :
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a₁ ← A₁ (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
         let ss ← $ᵗ (Fin E → S)
         let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → (Fin d → Scalar))}[
        let r := idealEpochs c act sched H k ss μs rows
        badHEpoch c H chal k a₁ r ∧ outcomeSaltFresh H chal a₁ r] ≤
      C * Γ * baseBound (budget.qH + Qs) + baseBound budget.qH := by
    have hsw :
        Pr{let H ← $ᵗ (X → V)
           let k ← c.base.keygen H
           let a₁ ← A₁ (c.base.pk k)
           let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
           let ss ← $ᵗ (Fin E → S)
           let μs ← $ᵗ (Fin E → L)
           let rows ← $ᵗ (Fin E → L → (Fin d → Scalar))}[
          let r := idealEpochs c act sched H k ss μs rows
          badHEpoch c H chal k a₁ r ∧ outcomeSaltFresh H chal a₁ r] =
        Pr{let H ← $ᵗ (X → V)
           let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
           let k ← c.base.keygen H
           let a₁ ← A₁ (c.base.pk k)
           let ss ← $ᵗ (Fin E → S)
           let μs ← $ᵗ (Fin E → L)
           let rows ← $ᵗ (Fin E → L → (Fin d → Scalar))}[
          let r := idealEpochs c act sched H k ss μs rows
          badHEpoch c H chal k a₁ r ∧ outcomeSaltFresh H chal a₁ r] := by
      refine prEvent_bind_congr' _ _ _ fun H => ?_
      symm
      have h := prEvent_swap ($ᵗ (M × (S × L) → (Fin d → Scalar)))
        (do let k ← c.base.keygen H; let a₁ ← A₁ (c.base.pk k); pure (k, a₁))
        (fun chal ka => do
          let ss ← $ᵗ (Fin E → S); let μs ← $ᵗ (Fin E → L)
          let rows ← $ᵗ (Fin E → L → (Fin d → Scalar))
          let r := idealEpochs c act sched H ka.1 ss μs rows
          pure (badHEpoch c H chal ka.1 ka.2 r ∧ outcomeSaltFresh H chal ka.2 r))
      simpa only [prEvent_norm] using h
    rw [hsw]
    have h2 := step2_twoLevel c act sched B sim Γ C A₁ hact hsize hΓ hratio
    have hB1 := hbase (budget.qH + Qs) (c.simReduction sim A₁)
      (c.simReduction_within sim A₁ budget.qH Qs hA₁Qh hsimQ)
    have hB2 := hbase budget.qH (c.botReduction A₁) (c.botReduction_within A₁ budget.qH hA₁Qh)
    exact h2.trans (by gcongr)
  -- Pointwise bound for every fixed `(H, k)` with `GeneratedKey c H k`.
  have hfixed : ∀ H (k : K), GeneratedKey c H k →
      Pr{let a ← adv (c.base.pk k)
         let RO ← $ᵗ (RawPreimage → Bytes32)
         let seed ← $ᵗ Seed}[
        let pk := c.base.pk k
        let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
        match a.run H RO with
        | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
        | .request m next =>
          let ss : Fin E → S := fun e => (dom pk).saltEquiv (RO ((dom pk).encKdfSalt (seed, embedIdx e)))
          let μs : Fin E → L := fun e => (dom pk).maskProj (RO ((dom pk).encKdfMask (seed, embedIdx e)))
          let rep := signTwoLevel c act sched H chal k m ss μs
          let out := (next rep).run H RO
          out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true] ≤
      Pr{let a₁ ← A₁ (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
         let ss ← $ᵗ (Fin E → S)
         let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → (Fin d → Scalar))}[
        let r := idealEpochs c act sched H k ss μs rows
        badHEpoch c H chal k a₁ r ∧ outcomeSaltFresh H chal a₁ r] +
      prEvent (pure (¬ (dom (c.base.pk k)).RoleDisjoint) : ProbComp Prop) +
      (eL1 + eL2) := by
    intro H k hk
    set pk := c.base.pk k
    by_cases hd : (dom pk).RoleDisjoint
    · have h0 : prEvent (pure (¬ (dom pk).RoleDisjoint) : ProbComp Prop) = 0 := by simp [hd]
      rw [h0, add_zero]
      -- Expand `A₁ pk` so `a ← adv pk` is outside on both sides.
      have hA1_exp :
          Pr{let a₁ ← A₁ pk
             let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
             let ss ← $ᵗ (Fin E → S)
             let μs ← $ᵗ (Fin E → L)
             let rows ← $ᵗ (Fin E → L → (Fin d → Scalar))}[
            let r := idealEpochs c act sched H k ss μs rows
            badHEpoch c H chal k a₁ r ∧ outcomeSaltFresh H chal a₁ r] =
          Pr{let a ← adv pk
             let Haux ← $ᵗ (RawPreimage → Bytes32)
             let HmaskTail ← $ᵗ (Seed × KdfIdx → (dom pk).MaskTail)
             let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
             let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
             let Hout ← $ᵗ (RawPreimage → Bytes32)
             let Hfib ← $ᵗ (RawPreimage → red.Fiber)
             let HsigS ← $ᵗ (RawPreimage → Scalar)
             let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
             let ss ← $ᵗ (Fin E → S)
             let μs ← $ᵗ (Fin E → L)
             let rows ← $ᵗ (Fin E → L → (Fin d → Scalar))}[
            let a₁ := translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleToLayer2Tree (dom pk) Haux HmaskTail a)
            let r := idealEpochs c act sched H k ss μs rows
            badHEpoch c H chal k a₁ r ∧ outcomeSaltFresh H chal a₁ r] := by
        simp only [A₁, singleROToLayer1Adv, prEvent_norm]
      rw [hA1_exp]
      refine prEvent_bind_le_add (adv pk) _ _ (eL1 + eL2) fun a ha => ?_
      -- Step A: Partition `RO` via `prEvent_singleRO_eq_glueRO`.
      have hpart :
          Pr{let RO ← $ᵗ (RawPreimage → Bytes32)
             let seed ← $ᵗ Seed}[
            let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
            match a.run H RO with
            | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
            | .request m next =>
              let ss : Fin E → S := fun e => (dom pk).saltEquiv (RO ((dom pk).encKdfSalt (seed, embedIdx e)))
              let μs : Fin E → L := fun e => (dom pk).maskProj (RO ((dom pk).encKdfMask (seed, embedIdx e)))
              let rep := signTwoLevel c act sched H chal k m ss μs
              let out := (next rep).run H RO
              out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true] =
          Pr{let Haux ← $ᵗ (RawPreimage → Bytes32)
             let HmaskTail ← $ᵗ (Seed × KdfIdx → (dom pk).MaskTail)
             let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                            (RawPreimage → Bytes32) × (RawPreimage → Fin (2 ^ 256)) × Seed)}[
            let o : Layer2Oracles X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L :=
              { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1, Hsig := rest.2.2.2.1 }
            let aL2 := singleToLayer2Tree (dom pk) Haux HmaskTail a
            let chal := layer2Chal (dom pk).toLayer2Encoding red o.Hout o.Hsig
            match aL2.run o with
            | .output m ρ g => verifyWith c (checkPart Haux o.Hout) o.H chal pk m ρ g = true
            | .request m next =>
              let ss : Fin E → S := fun e => o.HkdfSalt (rest.2.2.2.2, embedIdx e)
              let μs : Fin E → L := fun e => o.HkdfMask (rest.2.2.2.2, embedIdx e)
              let rep := (twoLevelSpec c act sched).sign o.H chal k m ss μs
              let out := (next rep).run o
              changedMessageRule m rep out ∧
                verifyWith c (checkPart Haux o.Hout) o.H chal pk out.1 out.2.1 out.2.2 = true] := by
        rw [pr_swap ($ᵗ (RawPreimage → Bytes32)) ($ᵗ Seed)]
        have h1 : ∀ seed : Seed,
            Pr{let RO ← $ᵗ (RawPreimage → Bytes32)}[
              let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
              match a.run H RO with
              | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
              | .request m next =>
                let ss : Fin E → S := fun e => (dom pk).saltEquiv (RO ((dom pk).encKdfSalt (seed, embedIdx e)))
                let μs : Fin E → L := fun e => (dom pk).maskProj (RO ((dom pk).encKdfMask (seed, embedIdx e)))
                let rep := signTwoLevel c act sched H chal k m ss μs
                let out := (next rep).run H RO
                out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true] =
            Pr{let Haux ← $ᵗ (RawPreimage → Bytes32)
               let HmaskTail ← $ᵗ (Seed × KdfIdx → (dom pk).MaskTail)
               let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
               let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
               let Hout ← $ᵗ (RawPreimage → Bytes32)
               let Hsig ← $ᵗ (RawPreimage → Fin (2 ^ 256))}[
              let o : Layer2Oracles X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L :=
                { H, HkdfSalt, HkdfMask, Hout, Hsig }
              let aL2 := singleToLayer2Tree (dom pk) Haux HmaskTail a
              let chal := layer2Chal (dom pk).toLayer2Encoding red o.Hout o.Hsig
              match aL2.run o with
              | .output m ρ g => verifyWith c (checkPart Haux o.Hout) o.H chal pk m ρ g = true
              | .request m next =>
                let ss : Fin E → S := fun e => o.HkdfSalt (seed, embedIdx e)
                let μs : Fin E → L := fun e => o.HkdfMask (seed, embedIdx e)
                let rep := (twoLevelSpec c act sched).sign o.H chal k m ss μs
                let out := (next rep).run o
                changedMessageRule m rep out ∧
                  verifyWith c (checkPart Haux o.Hout) o.H chal pk out.1 out.2.1 out.2.2 = true] := by
          intro seed
          rw [prEvent_singleRO_eq_glueRO (dom pk) hd]
          refine prEvent_bind_congr' _ _ _ fun Haux =>
            prEvent_bind_congr' _ _ _ fun HmaskTail =>
            prEvent_bind_congr' _ _ _ fun HkdfSalt =>
            prEvent_bind_congr' _ _ _ fun HkdfMask =>
            prEvent_bind_congr' _ _ _ fun Hout =>
            prEvent_iff _ _ _ fun Hsig => ?_
          set RO := glueRO (dom pk) HkdfSalt HkdfMask HmaskTail Hout Hsig Haux
          set o : Layer2Oracles X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L :=
            { H, HkdfSalt, HkdfMask, Hout, Hsig }
          have hchal_eq : singleROChal (dom pk).encOut (dom pk).encSig red RO =
              layer2Chal (dom pk).toLayer2Encoding red Hout Hsig := by
            funext l i
            simp only [singleROChal, layer2Chal, SingleRODomain.toLayer2Encoding, RO]
            rw [glueRO_encOut (dom pk) hd, glueRO_encSig (dom pk) hd]
            simp
          have hss_eq : (fun e => (dom pk).saltEquiv (RO ((dom pk).encKdfSalt (seed, embedIdx e)))) =
              fun e => HkdfSalt (seed, embedIdx e) := by
            funext e; simp only [RO]; rw [glueRO_encKdfSalt (dom pk) hd]; simp
          have hμs_eq : (fun e => (dom pk).maskProj (RO ((dom pk).encKdfMask (seed, embedIdx e)))) =
              fun e => HkdfMask (seed, embedIdx e) := by
            funext e; simp only [RO, SingleRODomain.maskProj]; rw [glueRO_encKdfMask (dom pk) hd]; simp
          have hrun1 : (singleToLayer2Tree (dom pk) Haux HmaskTail a).run o =
              match a.run H RO with
              | .output m ρ g => .output m ρ g
              | .request m next =>
                .request m fun rep => singleToLayer2Strat (dom pk) Haux HmaskTail id (next rep) :=
            singleToLayer2Strat_run (dom pk) H HkdfSalt HkdfMask HmaskTail Hout Hsig Haux _ a
          have hver : ∀ m ρ g,
              verifyWith c (checkRO RO) H (layer2Chal (dom pk).toLayer2Encoding red Hout Hsig) pk m ρ g =
              verifyWith c (checkPart Haux Hout) H (layer2Chal (dom pk).toLayer2Encoding red Hout Hsig) pk m ρ g := by
            intro m ρ g
            unfold verifyWith
            rw [hcheck pk hd HkdfSalt HkdfMask HmaskTail Hout Hsig Haux]
          dsimp only [twoLevelSpec, changedMessageRule]
          rw [hchal_eq, hrun1]
          cases hmv : a.run H RO with
          | output m ρ g =>
            dsimp only
            rw [hver]
          | request m next =>
            dsimp only
            simp only [hss_eq, hμs_eq]
            have hrun2 := singleToLayer2Strat_run (dom pk) H HkdfSalt HkdfMask HmaskTail Hout Hsig Haux id
              (next (signTwoLevel c act sched H (layer2Chal (dom pk).toLayer2Encoding red Hout Hsig) k m
                (fun e => HkdfSalt (seed, embedIdx e)) (fun e => HkdfMask (seed, embedIdx e))))
            dsimp only [id] at hrun2
            rw [hrun2]
            exact and_congr_right fun _ => by rw [hver]
        rw [prEvent_bind_congr' ($ᵗ Seed) _ _ h1]
        rw [prEvent_swap ($ᵗ Seed) ($ᵗ (RawPreimage → Bytes32))]
        refine prEvent_bind_congr' _ _ _ fun Haux => ?_
        rw [prEvent_swap ($ᵗ Seed) ($ᵗ (Seed × KdfIdx → (dom pk).MaskTail))]
        refine prEvent_bind_congr' _ _ _ fun HmaskTail => ?_
        rw [prEvent_swap ($ᵗ Seed) ($ᵗ (Seed × KdfIdx → S))]
        symm
        rw [SampleableType.prEvent_uniformSample_prod]
        refine prEvent_bind_congr' _ _ _ fun HkdfSalt => ?_
        symm
        rw [prEvent_swap ($ᵗ Seed) ($ᵗ (Seed × KdfIdx → L))]
        symm
        rw [SampleableType.prEvent_uniformSample_prod]
        refine prEvent_bind_congr' _ _ _ fun HkdfMask => ?_
        symm
        rw [prEvent_swap ($ᵗ Seed) ($ᵗ (RawPreimage → Bytes32))]
        symm
        rw [SampleableType.prEvent_uniformSample_prod]
        refine prEvent_bind_congr' _ _ _ fun Hout => ?_
        symm
        rw [pr_swap ($ᵗ Seed) ($ᵗ (RawPreimage → Fin (2 ^ 256)))]
        symm
        rw [SampleableType.prEvent_uniformSample_prod]
      rw [hpart]
      refine prEvent_bind_le_add ($ᵗ (RawPreimage → Bytes32)) _ _ (eL1 + eL2) fun Haux _ => ?_
      refine prEvent_bind_le_add ($ᵗ (Seed × KdfIdx → (dom pk).MaskTail)) _ _ (eL1 + eL2) fun HmaskTail _ => ?_
      obtain ⟨hH, hK, hO, hS⟩ := hb pk a ha
      have hL2b := singleToLayer2Tree_budgets (dom pk) Haux HmaskTail a budget hH hK hO hS
      -- Step B: Apply `layer2_fixed_bound_gen` at fixed `enc = (dom pk).toLayer2Encoding` and `checkPart Haux`.
      have hstepB := layer2_fixed_bound_gen c (dom pk).toLayer2Encoding red hd.2.2.1 hd.2.2.2.1
        (checkPart Haux) changedMessageRule (twoLevelSpec c act sched) embedIdx budget H k
        (singleToLayer2Tree (dom pk) Haux HmaskTail a) hL2b.2.1 hL2b.2.2.1 hL2b.2.2.2
      -- Step C: Apply `twoLevel_fixed_step1_step3_checkL` for each fixed `(HkdfSalt, HkdfMask, Hout, Hfib, HsigS)`.
      have hstepC :
          Pr{let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
             let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
             let Hout ← $ᵗ (RawPreimage → Bytes32)
             let Hfib ← $ᵗ (RawPreimage → red.Fiber)
             let HsigS ← $ᵗ (RawPreimage → Scalar)
             let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
             let ss ← $ᵗ (Fin E → S)
             let μs ← $ᵗ (Fin E → L)}[
            let t := translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleToLayer2Tree (dom pk) Haux HmaskTail a)
            match t.run H chal with
            | .output m ρ g => verifyWith c (checkPart Haux Hout) H chal pk m ρ g = true
            | .request m next =>
              let rep := (twoLevelSpec c act sched).sign H chal k m ss μs
              let out := (next rep).run H chal
              changedMessageRule m rep out ∧
                verifyWith c (checkPart Haux Hout) H chal pk out.1 out.2.1 out.2.2 = true] ≤
          Pr{let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
             let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
             let Hout ← $ᵗ (RawPreimage → Bytes32)
             let Hfib ← $ᵗ (RawPreimage → red.Fiber)
             let HsigS ← $ᵗ (RawPreimage → Scalar)
             let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
             let ss ← $ᵗ (Fin E → S)
             let μs ← $ᵗ (Fin E → L)
             let rows ← $ᵗ (Fin E → L → (Fin d → Scalar))}[
            let t := translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleToLayer2Tree (dom pk) Haux HmaskTail a)
            let r := idealEpochs c act sched H k ss μs rows
            badHEpoch c H chal k t r ∧ outcomeSaltFresh H chal t r] + eL1 := by
        refine prEvent_bind_le_add _ _ _ eL1 fun HkdfSalt _ =>
          prEvent_bind_le_add _ _ _ eL1 fun HkdfMask _ =>
          prEvent_bind_le_add _ _ _ eL1 fun Hout _ =>
          prEvent_bind_le_add _ _ _ eL1 fun Hfib _ =>
          prEvent_bind_le_add _ _ _ eL1 fun HsigS _ => ?_
        have hwithin :
            (translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleToLayer2Tree (dom pk) Haux HmaskTail a)).Within budget.qSig :=
          translateTree_within _ _ _ _ _ _ _ _ _ hL2b.2.2.2
        have h13 := twoLevel_fixed_step1_step3_checkL c (checkPart Haux Hout) act sched α
          (hα Haux Hout) H k hk _ budget.qSig hwithin
        refine (le_of_eq ?_).trans (h13.trans (le_of_eq ?_))
        · exact prEvent_bind_congr' _ _ _ fun chal =>
            prEvent_bind_congr' _ _ _ fun ss =>
            prEvent_iff _ _ _ fun μs => by
              dsimp only [twoLevelSpec, changedMessageRule, pk]
              cases Strategy.run H chal _ <;> rfl
        · dsimp only [eL1]; rw [add_assoc]
      have hstepB' :
          Pr{let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                            (RawPreimage → Bytes32) × (RawPreimage → Fin (2 ^ 256)) × Seed)}[
            let o : Layer2Oracles X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L :=
              { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1, Hsig := rest.2.2.2.1 }
            let chal := layer2Chal (dom pk).toLayer2Encoding red o.Hout o.Hsig
            match (singleToLayer2Tree (dom pk) Haux HmaskTail a).run o with
            | .output m ρ g => verifyWith c (checkPart Haux o.Hout) o.H chal pk m ρ g = true
            | .request m next =>
              let ss : Fin E → S := fun e => o.HkdfSalt (rest.2.2.2.2, embedIdx e)
              let μs : Fin E → L := fun e => o.HkdfMask (rest.2.2.2.2, embedIdx e)
              let rep := (twoLevelSpec c act sched).sign o.H chal k m ss μs
              let out := (next rep).run o
              changedMessageRule m rep out ∧
                verifyWith c (checkPart Haux o.Hout) o.H chal pk out.1 out.2.1 out.2.2 = true] ≤
          Pr{let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
             let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
             let Hout ← $ᵗ (RawPreimage → Bytes32)
             let Hfib ← $ᵗ (RawPreimage → red.Fiber)
             let HsigS ← $ᵗ (RawPreimage → Scalar)
             let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
             let ss ← $ᵗ (Fin E → S)
             let μs ← $ᵗ (Fin E → L)}[
            let t := translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleToLayer2Tree (dom pk) Haux HmaskTail a)
            match t.run H chal with
            | .output m ρ g => verifyWith c (checkPart Haux Hout) H chal pk m ρ g = true
            | .request m next =>
              let rep := (twoLevelSpec c act sched).sign H chal k m ss μs
              let out := (next rep).run H chal
              changedMessageRule m rep out ∧
                verifyWith c (checkPart Haux Hout) H chal pk out.1 out.2.1 out.2.2 = true] + eL2 := by
        refine (le_of_eq ?_).trans (hstepB.trans (le_of_eq ?_))
        · exact prEvent_iff _ _ _ fun _ => by dsimp only [pk]; cases Layer2Strategy.run _ _ <;> rfl
        · dsimp only [twoLevelSpec, eL2, nOut]
          rw [add_assoc, add_assoc]
          refine congrArg₂ (· + ·) ?_ (by ac_rfl)
          exact prEvent_bind_congr' _ _ _ fun _ =>
            prEvent_bind_congr' _ _ _ fun _ =>
            prEvent_bind_congr' _ _ _ fun _ =>
            prEvent_bind_congr' _ _ _ fun _ =>
            prEvent_bind_congr' _ _ _ fun _ =>
            prEvent_bind_congr' _ _ _ fun chal =>
            prEvent_bind_congr' _ _ _ fun _ =>
            prEvent_iff _ _ _ fun _ => by cases Strategy.run H chal _ <;> rfl
      exact hstepB'.trans (by
        calc _ ≤ (_ + eL1) + eL2 := add_le_add hstepC le_rfl
          _ = _ + (eL1 + eL2) := by rw [add_assoc])
    · have h1 : prEvent (pure (¬ (dom pk).RoleDisjoint) : ProbComp Prop) = 1 := by simp [hd]
      rw [h1]
      exact (prEvent_le_one _).trans (le_trans le_add_self le_self_add)
  -- Average `hfixed` over `(H, k)` and plug in `hstep2_A₁`.
  rw [hreorder]
  have havg :
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let RO ← $ᵗ (RawPreimage → Bytes32)
         let seed ← $ᵗ Seed}[
        let pk := c.base.pk k
        let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
        match a.run H RO with
        | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
        | .request m next =>
          let ss : Fin E → S := fun e => (dom pk).saltEquiv (RO ((dom pk).encKdfSalt (seed, embedIdx e)))
          let μs : Fin E → L := fun e => (dom pk).maskProj (RO ((dom pk).encKdfMask (seed, embedIdx e)))
          let rep := signTwoLevel c act sched H chal k m ss μs
          let out := (next rep).run H RO
          out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true] ≤
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a₁ ← A₁ (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
         let ss ← $ᵗ (Fin E → S)
         let μs ← $ᵗ (Fin E → L)
         let rows ← $ᵗ (Fin E → L → (Fin d → Scalar))}[
        let r := idealEpochs c act sched H k ss μs rows
        badHEpoch c H chal k a₁ r ∧ outcomeSaltFresh H chal a₁ r] +
      prRoleOverlap c dom + (eL1 + eL2) := by
    have hcombo := prEvent_bind_le_combo ($ᵗ (X → V))
      (fun H => do
        let k ← c.base.keygen H
        let a ← adv (c.base.pk k)
        let RO ← $ᵗ (RawPreimage → Bytes32)
        let seed ← $ᵗ Seed
        let pk := c.base.pk k
        let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
        pure (match a.run H RO with
          | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
          | .request m next =>
            let ss : Fin E → S := fun e => (dom pk).saltEquiv (RO ((dom pk).encKdfSalt (seed, embedIdx e)))
            let μs : Fin E → L := fun e => (dom pk).maskProj (RO ((dom pk).encKdfMask (seed, embedIdx e)))
            let rep := signTwoLevel c act sched H chal k m ss μs
            let out := (next rep).run H RO
            out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true))
      (fun H => do
        let k ← c.base.keygen H
        let a₁ ← A₁ (c.base.pk k)
        let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
        let ss ← $ᵗ (Fin E → S)
        let μs ← $ᵗ (Fin E → L)
        let rows ← $ᵗ (Fin E → L → (Fin d → Scalar))
        let r := idealEpochs c act sched H k ss μs rows
        pure (badHEpoch c H chal k a₁ r ∧ outcomeSaltFresh H chal a₁ r))
      (fun H => do
        let k ← c.base.keygen H
        pure (¬ (dom (c.base.pk k)).RoleDisjoint))
      1 (eL1 + eL2)
      (fun H _ => by
        simp only [one_mul]
        have hk := prEvent_bind_le_combo (c.base.keygen H)
          (fun k => do
            let a ← adv (c.base.pk k)
            let RO ← $ᵗ (RawPreimage → Bytes32)
            let seed ← $ᵗ Seed
            let pk := c.base.pk k
            let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
            pure (match a.run H RO with
              | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
              | .request m next =>
                let ss : Fin E → S := fun e => (dom pk).saltEquiv (RO ((dom pk).encKdfSalt (seed, embedIdx e)))
                let μs : Fin E → L := fun e => (dom pk).maskProj (RO ((dom pk).encKdfMask (seed, embedIdx e)))
                let rep := signTwoLevel c act sched H chal k m ss μs
                let out := (next rep).run H RO
                out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true))
          (fun k => do
            let a₁ ← A₁ (c.base.pk k)
            let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
            let ss ← $ᵗ (Fin E → S)
            let μs ← $ᵗ (Fin E → L)
            let rows ← $ᵗ (Fin E → L → (Fin d → Scalar))
            let r := idealEpochs c act sched H k ss μs rows
            pure (badHEpoch c H chal k a₁ r ∧ outcomeSaltFresh H chal a₁ r))
          (fun k => pure (¬ (dom (c.base.pk k)).RoleDisjoint))
          1 (eL1 + eL2)
          (fun k hk => by simpa only [one_mul, prEvent_norm] using hfixed H k hk)
        simpa only [one_mul, prEvent_norm] using hk)
    simpa only [one_mul, prRoleOverlap, prEvent_norm] using hcombo
  have hfin := havg.trans (add_le_add (add_le_add hstep2_A₁ le_rfl) le_rfl)
  simp only [eL1, eL2, card_bytes32, nOut] at hfin
  calc _ ≤ _ := hfin
    _ = _ := by ac_rfl

/-- **End-to-End Single-RO Theorem for Normal (`fresh`) Signing.**
    SHA-256d (and the KDF's SHA-256) is modelled as a single classical public random oracle
    over byte strings — the exact same oracle model as `unforgeable_twoLevel_singleRO`.

    Composes the exact 3-role partition reduction (`SingleRO → Layer2`), `layer2_fixed_bound_gen`
    (with `freshSpec`), and the label-dependent Layer-1 embedded `fresh` theorem in the joint
    `(H, k, RO, a, seed)` experiment with key-dependent vault context and `RO`-derived
    non-`SIGHASH_ALL` check. -/
theorem unforgeable_fresh_singleRO {d : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [Fintype S] [Fintype L]
    [DecidableEq M] [DecidableEq S] [DecidableEq L]
    [Fintype Seed] [DecidableEq Seed] [SampleableType Seed]
    [Fintype KdfIdx] [DecidableEq KdfIdx]
    [Fintype RawPreimage] [DecidableEq RawPreimage]
    [SampleableType Scalar] [SampleableType S] [SampleableType L]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (dom : P → SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (checkRO : (RawPreimage → Bytes32) → P → M × (S × L) → (Fin d → Scalar) → G → Bool)
    (checkPart : (RawPreimage → Bytes32) → (RawPreimage → Bytes32) →
      P → M × (S × L) → (Fin d → Scalar) → G → Bool)
    (hcheck : ∀ pk, (dom pk).RoleDisjoint →
      ∀ Hkdf Hout Hsig Haux l w g,
        checkRO (glueROFresh (dom pk) Hkdf Hout Hsig Haux) pk l w g =
        checkPart Haux Hout pk l w g)
    (ι : S ↪ S × L) {T : Nat} (embedIdx : Fin T ↪ KdfIdx)
    (sim : Simulator X V P N S_sig t G (Fin d → Scalar)) (α Γ : ℝ≥0∞)
    (baseBound : Nat → ℝ≥0∞) (Qs : Nat) (budget : Layer2Budget)
    (adv : SingleROAdversary X V P M S L G RawPreimage)
    (hα : ∀ Haux Hout, ForgerBoundLOnKeygen c (checkPart Haux Hout) α)
    (hΓ : SimulatableOnKeygen c sim Γ)
    (hbase : ∀ q (B_adv : Malleable.Adversary X V P N S_sig t),
      (∀ p, ∀ b ∈ support (B_adv p), b.Within q) →
      Malleable.advantage c.base B_adv ≤ baseBound q)
    (hsimQ : SimBudget sim Qs)
    (hb : SingleROFreshBudgetOK dom adv budget) :
    let nOut := budget.qOut + T + 1
    let nSig := budget.qSig + d * T + d
    advSingleROFresh c dom red checkRO changedMessageRule ι embedIdx adv ≤
      Γ * baseBound (budget.qH + Qs) + baseBound budget.qH +
      saltError budget.qSig T (Fintype.card S) + (budget.qSig + 1) * α +
      (budget.qKdf : ℝ≥0∞) / Fintype.card Seed +
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * red.bias +
      prFreshRoleOverlap c dom := by
  dsimp only
  let A₁ := singleROFreshToLayer1Adv dom red adv
  obtain ⟨hA₁Qc, hA₁Qh⟩ := singleROFreshToLayer1Adv_budgets dom red budget adv hb
  let nOut := budget.qOut + T + 1
  let eL2 : ℝ≥0∞ :=
    (budget.qKdf : ℝ≥0∞) / Fintype.card Seed +
    ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / Fintype.card Bytes32 +
    ((budget.qSig + d * T + d : ℕ) : ℝ≥0∞) * red.bias
  let eL1 : ℝ≥0∞ := saltError budget.qSig T (Fintype.card S) + (budget.qSig + 1) * α
  have hreorder :
      advSingleROFresh c dom red checkRO changedMessageRule ι embedIdx adv =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let RO ← $ᵗ (RawPreimage → Bytes32)
         let seed ← $ᵗ Seed}[
        let pk := c.base.pk k
        let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
        match a.run H RO with
        | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
        | .request m next =>
          let ρs : Fin T → S × L := fun j => ι ((dom pk).saltEquiv (RO ((dom pk).encKdf (seed, embedIdx j))))
          let rep := c.sign H chal k m ρs
          let out := (next rep).run H RO
          out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true] := by
    unfold advSingleROFresh changedMessageRule
    refine prEvent_bind_congr' _ _ _ fun H =>
      prEvent_bind_congr' _ _ _ fun k => ?_
    exact prEvent_swap ($ᵗ (RawPreimage → Bytes32)) (adv (c.base.pk k)) _
  -- Base bounds for `A₁`.
  have hQ := fresh_embedded_queries c ι sim A₁ budget.qH Qs hA₁Qh hsimQ
  have hB1 : Malleable.advantage c.base (simReductionVia c ι sim A₁) ≤ baseBound (budget.qH + Qs) :=
    hbase (budget.qH + Qs) _ hQ.1
  have hB2 : Malleable.advantage c.base (c.botReduction A₁) ≤ baseBound budget.qH :=
    hbase budget.qH _ hQ.2
  have hsim_eq : Malleable.advantage c.base (simReductionVia c ι sim A₁) =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a₁ ← A₁ (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
         let r₀ ← $ᵗ S
         let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal (ι r₀) s a₁)] := by
    simp only [Malleable.advantage, Malleable.experiment, simReductionVia, prEvent_norm]
  have hbot_eq : Malleable.advantage c.base (c.botReduction A₁) =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a₁ ← A₁ (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))}[
        Malleable.wins c.base H k (c.botTree chal a₁)] := by
    simp only [Malleable.advantage, Malleable.experiment, Construction.botReduction, prEvent_norm]
  -- Pointwise bound for fixed `(H, k)`.
  have hfixed : ∀ H (k : K), GeneratedKey c H k →
      Pr{let a ← adv (c.base.pk k)
         let RO ← $ᵗ (RawPreimage → Bytes32)
         let seed ← $ᵗ Seed}[
        let pk := c.base.pk k
        let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
        match a.run H RO with
        | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
        | .request m next =>
          let ρs : Fin T → S × L := fun j => ι ((dom pk).saltEquiv (RO ((dom pk).encKdf (seed, embedIdx j))))
          let rep := c.sign H chal k m ρs
          let out := (next rep).run H RO
          out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true] ≤
      Γ * Pr{let a₁ ← A₁ (c.base.pk k)
             let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
             let r₀ ← $ᵗ S
             let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal (ι r₀) s a₁)] +
      Pr{let a₁ ← A₁ (c.base.pk k)
         let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))}[
        Malleable.wins c.base H k (c.botTree chal a₁)] +
      prEvent (pure (¬ (dom (c.base.pk k)).RoleDisjoint) : ProbComp Prop) +
      (eL1 + eL2) := by
    intro H k hk
    set pk := c.base.pk k
    by_cases hd : (dom pk).RoleDisjoint
    · have h0 : prEvent (pure (¬ (dom pk).RoleDisjoint) : ProbComp Prop) = 0 := by simp [hd]
      rw [h0, add_zero]
      have hSimExp :
          Pr{let a₁ ← A₁ pk; let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar)); let r₀ ← $ᵗ S; let s ← sim pk}[
            Malleable.wins c.base H k (c.simTree chal (ι r₀) s a₁)] =
          Pr{let a ← adv pk
             let Haux ← $ᵗ (RawPreimage → Bytes32)
             let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
             let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
             let Hout ← $ᵗ (RawPreimage → Bytes32)
             let Hfib ← $ᵗ (RawPreimage → red.Fiber)
             let HsigS ← $ᵗ (RawPreimage → Scalar)
             let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
             let r₀ ← $ᵗ S
             let s ← sim pk}[
            let a₁ := translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleFreshToLayer2Tree (dom pk) Haux a)
            Malleable.wins c.base H k (c.simTree chal (ι r₀) s a₁)] := by
        simp only [A₁, singleROFreshToLayer1Adv, prEvent_norm]
      have hBotExp :
          Pr{let a₁ ← A₁ pk; let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))}[
            Malleable.wins c.base H k (c.botTree chal a₁)] =
          Pr{let a ← adv pk
             let Haux ← $ᵗ (RawPreimage → Bytes32)
             let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
             let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
             let Hout ← $ᵗ (RawPreimage → Bytes32)
             let Hfib ← $ᵗ (RawPreimage → red.Fiber)
             let HsigS ← $ᵗ (RawPreimage → Scalar)
             let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))}[
            let a₁ := translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleFreshToLayer2Tree (dom pk) Haux a)
            Malleable.wins c.base H k (c.botTree chal a₁)] := by
        simp only [A₁, singleROFreshToLayer1Adv, prEvent_norm]
      rw [hSimExp, hBotExp]
      refine prEvent_bind_le_combo (adv pk) _ _ _ Γ (eL1 + eL2) fun a ha => ?_
      -- Step A: Partition `RO` via `prEvent_singleRO_eq_glueROFresh` (adding unused `HkdfMask`).
      have hpart :
          Pr{let RO ← $ᵗ (RawPreimage → Bytes32)
             let seed ← $ᵗ Seed}[
            let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
            match a.run H RO with
            | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
            | .request m next =>
              let ρs : Fin T → S × L := fun j => ι ((dom pk).saltEquiv (RO ((dom pk).encKdf (seed, embedIdx j))))
              let rep := c.sign H chal k m ρs
              let out := (next rep).run H RO
              out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true] =
          Pr{let Haux ← $ᵗ (RawPreimage → Bytes32)
             let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                            (RawPreimage → Bytes32) × (RawPreimage → Fin (2 ^ 256)) × Seed)}[
            let o : Layer2Oracles X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L :=
              { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1, Hsig := rest.2.2.2.1 }
            let aL2 := singleFreshToLayer2Tree (dom pk) Haux a
            let chal := layer2Chal (dom pk).toLayer2Encoding red o.Hout o.Hsig
            match aL2.run o with
            | .output m ρ g => verifyWith c (checkPart Haux o.Hout) o.H chal pk m ρ g = true
            | .request m next =>
              let ss : Fin T → S := fun e => o.HkdfSalt (rest.2.2.2.2, embedIdx e)
              let μs : Fin T → L := fun e => o.HkdfMask (rest.2.2.2.2, embedIdx e)
              let rep := (freshSpec c ι T).sign o.H chal k m ss μs
              let out := (next rep).run o
              changedMessageRule m rep out ∧
                verifyWith c (checkPart Haux o.Hout) o.H chal pk out.1 out.2.1 out.2.2 = true] := by
        rw [pr_swap ($ᵗ (RawPreimage → Bytes32)) ($ᵗ Seed)]
        have h1 : ∀ seed : Seed,
            Pr{let RO ← $ᵗ (RawPreimage → Bytes32)}[
              let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
              match a.run H RO with
              | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
              | .request m next =>
                let ρs : Fin T → S × L := fun j => ι ((dom pk).saltEquiv (RO ((dom pk).encKdf (seed, embedIdx j))))
                let rep := c.sign H chal k m ρs
                let out := (next rep).run H RO
                out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true] =
            Pr{let Haux ← $ᵗ (RawPreimage → Bytes32)
               let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
               let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
               let Hout ← $ᵗ (RawPreimage → Bytes32)
               let Hsig ← $ᵗ (RawPreimage → Fin (2 ^ 256))}[
              let o : Layer2Oracles X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L :=
                { H, HkdfSalt, HkdfMask, Hout, Hsig }
              let aL2 := singleFreshToLayer2Tree (dom pk) Haux a
              let chal := layer2Chal (dom pk).toLayer2Encoding red o.Hout o.Hsig
              match aL2.run o with
              | .output m ρ g => verifyWith c (checkPart Haux o.Hout) o.H chal pk m ρ g = true
              | .request m next =>
                let ss : Fin T → S := fun e => o.HkdfSalt (seed, embedIdx e)
                let μs : Fin T → L := fun e => o.HkdfMask (seed, embedIdx e)
                let rep := (freshSpec c ι T).sign o.H chal k m ss μs
                let out := (next rep).run o
                changedMessageRule m rep out ∧
                  verifyWith c (checkPart Haux o.Hout) o.H chal pk out.1 out.2.1 out.2.2 = true] := by
          intro seed
          rw [prEvent_singleRO_eq_glueROFresh (dom pk) hd]
          refine prEvent_bind_congr' _ _ _ fun Haux =>
            prEvent_bind_congr' _ _ _ fun HkdfSalt => ?_
          symm
          rw [prEvent_swap ($ᵗ (Seed × KdfIdx → L)) ($ᵗ (RawPreimage → Bytes32))]
          refine prEvent_bind_congr' _ _ _ fun Hout => ?_
          rw [pr_swap ($ᵗ (Seed × KdfIdx → L)) ($ᵗ (RawPreimage → Fin (2 ^ 256)))]
          have hconst : ∀ (Hsig : RawPreimage → Fin (2 ^ 256)) (HkdfMask : Seed × KdfIdx → L),
              (let o : Layer2Oracles X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L :=
                { H, HkdfSalt, HkdfMask, Hout, Hsig }
               let aL2 := singleFreshToLayer2Tree (dom pk) Haux a
               let chal := layer2Chal (dom pk).toLayer2Encoding red o.Hout o.Hsig
               match aL2.run o with
               | .output m ρ g => verifyWith c (checkPart Haux o.Hout) o.H chal pk m ρ g = true
               | .request m next =>
                 let ss : Fin T → S := fun e => o.HkdfSalt (seed, embedIdx e)
                 let μs : Fin T → L := fun e => o.HkdfMask (seed, embedIdx e)
                 let rep := (freshSpec c ι T).sign o.H chal k m ss μs
                 let out := (next rep).run o
                 changedMessageRule m rep out ∧
                   verifyWith c (checkPart Haux o.Hout) o.H chal pk out.1 out.2.1 out.2.2 = true) ↔
              (let RO := glueROFresh (dom pk) HkdfSalt Hout Hsig Haux
               let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
               match a.run H RO with
               | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
               | .request m next =>
                 let ρs : Fin T → S × L := fun j => ι ((dom pk).saltEquiv (RO ((dom pk).encKdf (seed, embedIdx j))))
                 let rep := c.sign H chal k m ρs
                 let out := (next rep).run H RO
                 out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true) := by
            intro Hsig HkdfMask
            set RO := glueROFresh (dom pk) HkdfSalt Hout Hsig Haux
            set o : Layer2Oracles X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L :=
              { H, HkdfSalt, HkdfMask, Hout, Hsig }
            have hchal_eq : singleROChal (dom pk).encOut (dom pk).encSig red RO =
                layer2Chal (dom pk).toLayer2Encoding red Hout Hsig := by
              funext l i
              simp only [singleROChal, layer2Chal, SingleROFreshDomain.toLayer2Encoding, RO]
              rw [glueROFresh_encOut (dom pk) hd, glueROFresh_encSig (dom pk) hd]
              simp
            have hss_eq : (fun j => ι ((dom pk).saltEquiv (RO ((dom pk).encKdf (seed, embedIdx j))))) =
                fun j => ι (HkdfSalt (seed, embedIdx j)) := by
              funext j; simp only [RO]; rw [glueROFresh_encKdf (dom pk) hd]; simp
            have hrun1 : (singleFreshToLayer2Tree (dom pk) Haux a).run o =
                match a.run H RO with
                | .output m ρ g => .output m ρ g
                | .request m next =>
                  .request m fun rep => singleFreshToLayer2Strat (dom pk) Haux id (next rep) :=
              singleFreshToLayer2Strat_run (dom pk) H HkdfSalt HkdfMask Hout Hsig Haux _ a
            have hver : ∀ m ρ g,
                verifyWith c (checkRO RO) H (layer2Chal (dom pk).toLayer2Encoding red Hout Hsig) pk m ρ g =
                verifyWith c (checkPart Haux Hout) H (layer2Chal (dom pk).toLayer2Encoding red Hout Hsig) pk m ρ g := by
              intro m ρ g; unfold verifyWith
              rw [hcheck pk hd HkdfSalt Hout Hsig Haux]
            dsimp only [freshSpec, changedMessageRule]
            rw [hchal_eq, hrun1]
            cases hmv : a.run H RO with
            | output m ρ g =>
              dsimp only
              rw [hver]
            | request m next =>
              dsimp only
              simp only [hss_eq]
              have hrun2 := singleFreshToLayer2Strat_run (dom pk) H HkdfSalt HkdfMask Hout Hsig Haux id
                (next (c.sign H (layer2Chal (dom pk).toLayer2Encoding red Hout Hsig) k m
                  (fun j => ι (HkdfSalt (seed, embedIdx j)))))
              dsimp only [id] at hrun2
              rw [hrun2]
              exact and_congr_right fun _ => by rw [hver]
          calc _ = Pr{let Hsig ← $ᵗ (RawPreimage → Fin (2 ^ 256))
                      let _ ← $ᵗ (Seed × KdfIdx → L)}[
                     let RO := glueROFresh (dom pk) HkdfSalt Hout Hsig Haux
                     let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
                     match a.run H RO with
                     | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
                     | .request m next =>
                       let ρs : Fin T → S × L := fun j => ι ((dom pk).saltEquiv (RO ((dom pk).encKdf (seed, embedIdx j))))
                       let rep := c.sign H chal k m ρs
                       let out := (next rep).run H RO
                       out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true] :=
                prEvent_bind_congr' _ _ _ fun Hsig => prEvent_iff _ _ _ (hconst Hsig)
            _ = _ := pr_add_unused ($ᵗ (RawPreimage → Fin (2 ^ 256))) _
        rw [prEvent_bind_congr' ($ᵗ Seed) _ _ h1]
        rw [prEvent_swap ($ᵗ Seed) ($ᵗ (RawPreimage → Bytes32))]
        refine prEvent_bind_congr' _ _ _ fun Haux => ?_
        rw [prEvent_swap ($ᵗ Seed) ($ᵗ (Seed × KdfIdx → S))]
        symm
        rw [SampleableType.prEvent_uniformSample_prod]
        refine prEvent_bind_congr' _ _ _ fun HkdfSalt => ?_
        symm
        rw [prEvent_swap ($ᵗ Seed) ($ᵗ (Seed × KdfIdx → L))]
        symm
        rw [SampleableType.prEvent_uniformSample_prod]
        refine prEvent_bind_congr' _ _ _ fun HkdfMask => ?_
        symm
        rw [prEvent_swap ($ᵗ Seed) ($ᵗ (RawPreimage → Bytes32))]
        symm
        rw [SampleableType.prEvent_uniformSample_prod]
        refine prEvent_bind_congr' _ _ _ fun Hout => ?_
        symm
        rw [pr_swap ($ᵗ Seed) ($ᵗ (RawPreimage → Fin (2 ^ 256)))]
        symm
        rw [SampleableType.prEvent_uniformSample_prod]
      rw [hpart]
      refine prEvent_bind_le_combo ($ᵗ (RawPreimage → Bytes32)) _ _ _ Γ (eL1 + eL2) fun Haux _ => ?_
      obtain ⟨hH, hK, hO, hS⟩ := hb pk a ha
      have hL2b := singleFreshToLayer2Tree_budgets (dom pk) Haux a budget hH hK hO hS
      -- Step B: Apply `layer2_fixed_bound_gen` with `freshSpec c ι T`.
      have hstepB := layer2_fixed_bound_gen c (dom pk).toLayer2Encoding red hd.2.1 hd.2.2.1
        (checkPart Haux) changedMessageRule (freshSpec c ι T) embedIdx budget H k
        (singleFreshToLayer2Tree (dom pk) Haux a) hL2b.2.1 hL2b.2.2.1 hL2b.2.2.2
      -- Step C: Apply `fresh_fixed_bound_checkL` for each fixed `(HkdfSalt, HkdfMask, Hout, Hfib, HsigS)`.
      have hstepC :
          Pr{let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
             let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
             let Hout ← $ᵗ (RawPreimage → Bytes32)
             let Hfib ← $ᵗ (RawPreimage → red.Fiber)
             let HsigS ← $ᵗ (RawPreimage → Scalar)
             let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
             let ss ← $ᵗ (Fin T → S)
             let μs ← $ᵗ (Fin T → L)}[
            let t := translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleFreshToLayer2Tree (dom pk) Haux a)
            match t.run H chal with
            | .output m ρ g => verifyWith c (checkPart Haux Hout) H chal pk m ρ g = true
            | .request m next =>
              let rep := (freshSpec c ι T).sign H chal k m ss μs
              let out := (next rep).run H chal
              changedMessageRule m rep out ∧
                verifyWith c (checkPart Haux Hout) H chal pk out.1 out.2.1 out.2.2 = true] ≤
          Γ * Pr{let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
                 let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
                 let Hout ← $ᵗ (RawPreimage → Bytes32)
                 let Hfib ← $ᵗ (RawPreimage → red.Fiber)
                 let HsigS ← $ᵗ (RawPreimage → Scalar)
                 let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
                 let r₀ ← $ᵗ S
                 let s ← sim pk}[
            let t := translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleFreshToLayer2Tree (dom pk) Haux a)
            Malleable.wins c.base H k (c.simTree chal (ι r₀) s t)] +
          Pr{let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
             let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
             let Hout ← $ᵗ (RawPreimage → Bytes32)
             let Hfib ← $ᵗ (RawPreimage → red.Fiber)
             let HsigS ← $ᵗ (RawPreimage → Scalar)
             let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))}[
            let t := translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleFreshToLayer2Tree (dom pk) Haux a)
            Malleable.wins c.base H k (c.botTree chal t)] + eL1 := by
        refine prEvent_bind_le_combo _ _ _ _ Γ eL1 fun HkdfSalt _ =>
          prEvent_bind_le_combo _ _ _ _ Γ eL1 fun HkdfMask _ =>
          prEvent_bind_le_combo _ _ _ _ Γ eL1 fun Hout _ =>
          prEvent_bind_le_combo _ _ _ _ Γ eL1 fun Hfib _ =>
          prEvent_bind_le_combo _ _ _ _ Γ eL1 fun HsigS _ => ?_
        have hdrop :
            Pr{let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar)); let ss ← $ᵗ (Fin T → S); let μs ← $ᵗ (Fin T → L)}[
              let t := translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
                (singleFreshToLayer2Tree (dom pk) Haux a)
              match t.run H chal with
              | .output m ρ g => verifyWith c (checkPart Haux Hout) H chal pk m ρ g = true
              | .request m next =>
                let rep := (freshSpec c ι T).sign H chal k m ss μs
                let out := (next rep).run H chal
                changedMessageRule m rep out ∧
                  verifyWith c (checkPart Haux Hout) H chal pk out.1 out.2.1 out.2.2 = true] =
            Pr{let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar)); let ss ← $ᵗ (Fin T → S)}[
              let t := translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
                (singleFreshToLayer2Tree (dom pk) Haux a)
              match t.run H chal with
              | .output m ρ g => verifyWith c (checkPart Haux Hout) H chal pk m ρ g = true
              | .request m next =>
                let rep := c.sign H chal k m (fun j => ι (ss j))
                let out := (next rep).run H chal
                out.1 ≠ m ∧ verifyWith c (checkPart Haux Hout) H chal pk out.1 out.2.1 out.2.2 = true] := by
          refine prEvent_bind_congr' _ _ _ fun chal => ?_
          dsimp only [freshSpec, changedMessageRule]
          exact pr_add_unused ($ᵗ (Fin T → S)) _
        rw [hdrop]
        have hwithin :
            (translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleFreshToLayer2Tree (dom pk) Haux a)).Within budget.qSig :=
          translateTree_within _ _ _ _ _ _ _ _ _ hL2b.2.2.2
        have hf := fresh_fixed_bound_checkL c (checkPart Haux Hout) ι sim α Γ
          (hα Haux Hout) hΓ T budget.qSig H k hk _ hwithin
        refine (le_of_eq ?_).trans (hf.trans (le_of_eq ?_))
        · exact prEvent_bind_congr' _ _ _ fun chal =>
            prEvent_iff _ _ _ fun _ => by dsimp only [pk]; cases Strategy.run H chal _ <;> rfl
        · dsimp only [eL1, pk]; rw [add_assoc]
      have hstepB' :
          Pr{let rest ← $ᵗ ((Seed × KdfIdx → S) × (Seed × KdfIdx → L) ×
                            (RawPreimage → Bytes32) × (RawPreimage → Fin (2 ^ 256)) × Seed)}[
            let o : Layer2Oracles X V Seed KdfIdx RawPreimage Bytes32 RawPreimage (Fin (2 ^ 256)) S L :=
              { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1, Hsig := rest.2.2.2.1 }
            let aL2 := singleFreshToLayer2Tree (dom pk) Haux a
            let chal := layer2Chal (dom pk).toLayer2Encoding red o.Hout o.Hsig
            match aL2.run o with
            | .output m ρ g => verifyWith c (checkPart Haux o.Hout) o.H chal pk m ρ g = true
            | .request m next =>
              let ss : Fin T → S := fun e => o.HkdfSalt (rest.2.2.2.2, embedIdx e)
              let μs : Fin T → L := fun e => o.HkdfMask (rest.2.2.2.2, embedIdx e)
              let rep := (freshSpec c ι T).sign o.H chal k m ss μs
              let out := (next rep).run o
              changedMessageRule m rep out ∧
                verifyWith c (checkPart Haux o.Hout) o.H chal pk out.1 out.2.1 out.2.2 = true] ≤
          Pr{let HkdfSalt ← $ᵗ (Seed × KdfIdx → S)
             let HkdfMask ← $ᵗ (Seed × KdfIdx → L)
             let Hout ← $ᵗ (RawPreimage → Bytes32)
             let Hfib ← $ᵗ (RawPreimage → red.Fiber)
             let HsigS ← $ᵗ (RawPreimage → Scalar)
             let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
             let ss ← $ᵗ (Fin T → S)
             let μs ← $ᵗ (Fin T → L)}[
            let t := translateTree (dom pk).toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleFreshToLayer2Tree (dom pk) Haux a)
            match t.run H chal with
            | .output m ρ g => verifyWith c (checkPart Haux Hout) H chal pk m ρ g = true
            | .request m next =>
              let rep := (freshSpec c ι T).sign H chal k m ss μs
              let out := (next rep).run H chal
              changedMessageRule m rep out ∧
                verifyWith c (checkPart Haux Hout) H chal pk out.1 out.2.1 out.2.2 = true] + eL2 := by
        refine (le_of_eq ?_).trans (hstepB.trans (le_of_eq ?_))
        · exact prEvent_iff _ _ _ fun _ => by dsimp only [pk]; cases Layer2Strategy.run _ _ <;> rfl
        · dsimp only [freshSpec, eL2, nOut]
          rw [add_assoc, add_assoc]
          refine congrArg₂ (· + ·) ?_ (by ac_rfl)
          exact prEvent_bind_congr' _ _ _ fun _ =>
            prEvent_bind_congr' _ _ _ fun _ =>
            prEvent_bind_congr' _ _ _ fun _ =>
            prEvent_bind_congr' _ _ _ fun _ =>
            prEvent_bind_congr' _ _ _ fun _ =>
            prEvent_bind_congr' _ _ _ fun chal =>
            prEvent_bind_congr' _ _ _ fun _ =>
            prEvent_iff _ _ _ fun _ => by cases Strategy.run H chal _ <;> rfl
      calc _ ≤ _ + eL2 := hstepB'
        _ ≤ (_ + eL1) + eL2 := add_le_add hstepC le_rfl
        _ = _ + (eL1 + eL2) := by rw [add_assoc]
    · have h1 : prEvent (pure (¬ (dom pk).RoleDisjoint) : ProbComp Prop) = 1 := by simp [hd]
      rw [h1]
      exact (prEvent_le_one _).trans (le_trans le_add_self le_self_add)
  -- Average `hfixed` over `(H, k)` and plug in `hB1`, `hB2`.
  rw [hreorder]
  have havg :
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let RO ← $ᵗ (RawPreimage → Bytes32)
         let seed ← $ᵗ Seed}[
        let pk := c.base.pk k
        let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
        match a.run H RO with
        | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
        | .request m next =>
          let ρs : Fin T → S × L := fun j => ι ((dom pk).saltEquiv (RO ((dom pk).encKdf (seed, embedIdx j))))
          let rep := c.sign H chal k m ρs
          let out := (next rep).run H RO
          out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true] ≤
      Γ * Malleable.advantage c.base (simReductionVia c ι sim A₁) +
      Malleable.advantage c.base (c.botReduction A₁) +
      prFreshRoleOverlap c dom + (eL1 + eL2) := by
    rw [hsim_eq, hbot_eq]
    have h1 := prEvent_bind_le_combo ($ᵗ (X → V))
      (fun H => do
        let k ← c.base.keygen H
        let a ← adv (c.base.pk k)
        let RO ← $ᵗ (RawPreimage → Bytes32)
        let seed ← $ᵗ Seed
        let pk := c.base.pk k
        let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
        pure (match a.run H RO with
          | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
          | .request m next =>
            let ρs : Fin T → S × L := fun j => ι ((dom pk).saltEquiv (RO ((dom pk).encKdf (seed, embedIdx j))))
            let rep := c.sign H chal k m ρs
            let out := (next rep).run H RO
            out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true))
      (fun H => do
        let k ← c.base.keygen H
        let a₁ ← A₁ (c.base.pk k)
        let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
        let r₀ ← $ᵗ S
        let s ← sim (c.base.pk k)
        pure (Malleable.wins c.base H k (c.simTree chal (ι r₀) s a₁)))
      (fun H => do
        let k ← c.base.keygen H
        let a₁ ← A₁ (c.base.pk k)
        let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
        pure (Malleable.wins c.base H k (c.botTree chal a₁) ∨ ¬ (dom (c.base.pk k)).RoleDisjoint))
      Γ (eL1 + eL2)
      (fun H _ => by
        have hk := prEvent_bind_le_combo (c.base.keygen H)
          (fun k => do
            let a ← adv (c.base.pk k)
            let RO ← $ᵗ (RawPreimage → Bytes32)
            let seed ← $ᵗ Seed
            let pk := c.base.pk k
            let chal := singleROChal (dom pk).encOut (dom pk).encSig red RO
            pure (match a.run H RO with
              | .output m ρ g => verifyWith c (checkRO RO) H chal pk m ρ g = true
              | .request m next =>
                let ρs : Fin T → S × L := fun j => ι ((dom pk).saltEquiv (RO ((dom pk).encKdf (seed, embedIdx j))))
                let rep := c.sign H chal k m ρs
                let out := (next rep).run H RO
                out.1 ≠ m ∧ verifyWith c (checkRO RO) H chal pk out.1 out.2.1 out.2.2 = true))
          (fun k => do
            let a₁ ← A₁ (c.base.pk k)
            let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
            let r₀ ← $ᵗ S
            let s ← sim (c.base.pk k)
            pure (Malleable.wins c.base H k (c.simTree chal (ι r₀) s a₁)))
          (fun k => do
            let a₁ ← A₁ (c.base.pk k)
            let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
            pure (Malleable.wins c.base H k (c.botTree chal a₁) ∨ ¬ (dom (c.base.pk k)).RoleDisjoint))
          Γ (eL1 + eL2)
          (fun k hk => by
            have hf := hfixed H k hk
            by_cases hd : (dom (c.base.pk k)).RoleDisjoint
            · have h0 : prEvent (pure (¬ (dom (c.base.pk k)).RoleDisjoint) : ProbComp Prop) = 0 := by simp [hd]
              rw [h0, add_zero] at hf
              have heq :
                  Pr{let a₁ ← A₁ (c.base.pk k); let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))}[
                    Malleable.wins c.base H k (c.botTree chal a₁) ∨ ¬ (dom (c.base.pk k)).RoleDisjoint] =
                  Pr{let a₁ ← A₁ (c.base.pk k); let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))}[
                    Malleable.wins c.base H k (c.botTree chal a₁)] := by
                simp only [hd, not_true_eq_false, or_false]
              simpa only [prEvent_norm, heq] using hf
            · have h1 : prEvent (do
                  let a₁ ← A₁ (c.base.pk k)
                  let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
                  pure (Malleable.wins c.base H k (c.botTree chal a₁) ∨ ¬ (dom (c.base.pk k)).RoleDisjoint)) = 1 := by
                simp only [hd, not_false_eq_true, or_true]
                have hstep : prEvent (do
                    let a₁ ← A₁ (c.base.pk k)
                    let _ ← $ᵗ (M × (S × L) → (Fin d → Scalar))
                    pure True) =
                    prEvent (do let _ ← A₁ (c.base.pk k); pure True) :=
                  prEvent_bind_congr' (A₁ (c.base.pk k)) _ _ fun _ =>
                    OracleComp.prEvent_bind_const ($ᵗ (M × (S × L) → (Fin d → Scalar))) (pure True)
                rw [hstep, OracleComp.prEvent_bind_const]; simp
              rw [h1]
              exact (prEvent_le_one _).trans (le_trans le_add_self le_self_add))
        simpa only [prEvent_norm] using hk)
    have hsplit :
        Pr{let H ← $ᵗ (X → V)
           let k ← c.base.keygen H
           let a₁ ← A₁ (c.base.pk k)
           let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))}[
          Malleable.wins c.base H k (c.botTree chal a₁) ∨ ¬ (dom (c.base.pk k)).RoleDisjoint] ≤
        Pr{let H ← $ᵗ (X → V)
           let k ← c.base.keygen H
           let a₁ ← A₁ (c.base.pk k)
           let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))}[
          Malleable.wins c.base H k (c.botTree chal a₁)] +
        prFreshRoleOverlap c dom := by
      let samp : ProbComp ((X → V) × K × Tree X V M (S × L) (Fin d → Scalar) G × (M × (S × L) → (Fin d → Scalar))) := do
        let H ← $ᵗ (X → V)
        let k ← c.base.keygen H
        let a₁ ← A₁ (c.base.pk k)
        let chal ← $ᵗ (M × (S × L) → (Fin d → Scalar))
        pure (H, k, a₁, chal)
      have hor := prEvent_or_le samp
        (fun z => Malleable.wins c.base z.1 z.2.1 (c.botTree z.2.2.2 z.2.2.1))
        (fun z => ¬ (dom (c.base.pk z.2.1)).RoleDisjoint)
      have hdrop :
          Pr{let z ← samp}[¬ (dom (c.base.pk z.2.1)).RoleDisjoint] = prFreshRoleOverlap c dom := by
        simp only [samp, prFreshRoleOverlap, prEvent_norm]
        refine prEvent_bind_congr' ($ᵗ (X → V)) _ _ fun H => ?_
        rw [map_eq_bind_pure_comp]
        refine prEvent_bind_congr' (c.base.keygen H) _ _ fun k => ?_
        have hch :
            Pr{let _ ← A₁ (c.base.pk k); let _ ← $ᵗ (M × (S × L) → (Fin d → Scalar))}[¬ (dom (c.base.pk k)).RoleDisjoint] =
            prEvent (do let _ ← A₁ (c.base.pk k); pure (¬ (dom (c.base.pk k)).RoleDisjoint)) :=
          prEvent_bind_congr' (A₁ (c.base.pk k)) _ _ fun _ => by
            rw [map_eq_bind_pure_comp]
            exact OracleComp.prEvent_bind_const ($ᵗ (M × (S × L) → (Fin d → Scalar))) _
        rw [hch, OracleComp.prEvent_bind_const]
        rfl
      rw [hdrop] at hor
      simpa only [samp, prEvent_norm] using hor
    calc _ ≤ _ + _ + (eL1 + eL2) := by simpa only [prEvent_norm] using h1
      _ ≤ _ + (_ + prFreshRoleOverlap c dom) + (eL1 + eL2) := by gcongr
      _ = _ := by ac_rfl
  have hfin : _ ≤
      Γ * baseBound (budget.qH + Qs) + baseBound budget.qH +
      prFreshRoleOverlap c dom + (eL1 + eL2) :=
    havg.trans (by gcongr)
  simp only [eL1, eL2, card_bytes32, nOut] at hfin
  calc _ ≤ _ := hfin
    _ = _ := by ac_rfl

end MasterSingleROTheorems

end Introspection.Script.TwoLevel
