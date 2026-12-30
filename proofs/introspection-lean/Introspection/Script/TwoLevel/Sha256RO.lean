import Introspection.Script.TwoLevel.SingleRO

/-! Public SHA-256 random-oracle model (`R : BoundedBytes maxLen → Bytes32`), derived BIP-143
    double-SHA-256 (`sha256d R p = R (embed32 (R p))`) vs single-SHA-256 KDF (`R p`),
    derived `hashPrevouts` and `hashSequence` from the same table `R`, exact stage-1/stage-2
    reduction to the Single-RO / Layer-2 / Layer-1 pipeline, and end-to-end master theorems
    for both two-level (`2×`) and Normal (`fresh`) signing modes.

    ## Primitive Model (Identical for Normal and `2×`)
    The sole public hash primitive is **SHA-256 itself**, modelled as one classical random
    oracle `R : BoundedBytes maxLen → Bytes32` over bounded byte strings (alongside the base
    `HASH160` commitment oracle `H : X → V`):
    - **KDF** (single SHA-256, `crates/lygos-qsb/src/spend.rs:144,232`):
      - Two-level salt: `R ("lqsb/two-level/salt" || seed || LE64(epoch))` (59 bytes).
      - Two-level mask: first 4 LE bytes of `R ("lqsb/two-level/mask" || seed || LE64(epoch))` (59 bytes).
      - Fresh nonce: `R (seed || LE64(k))` (40 bytes).
    - **Every BIP-143 hash** (double SHA-256, `crates/lygos-qsb/src/sha256.rs:790`, `tx.rs:150-205`):
      - `hashPrevouts = R (embed32 (R outpoint))` (36-byte inner input, 32-byte outer input).
      - `hashSequence = R (embed32 (R sequence))` (4-byte inner input, 32-byte outer input).
      - `hashOutputs = R (embed32 (R outputs_bytes))` (≥ 43-byte inner input for ALL; or `serializeTxOut o₀` for SINGLE).
      - Final sighash (ALL and non-ALL) `= R (embed32 (R bip143_preimage))` (≥ 157-byte inner input).
    - **Adversary access**: the adversary queries the exact same public table `R` on arbitrary
      byte strings (including 32-byte stage-2 inputs, inner preimages, KDF inputs, and adaptive
      combinations across roles), subject to one explicit total primitive-query budget `qR`
      (plus `qH` queries to `H`).

    ## Explicitly Charged Cryptographic Events
    1. **Inner-digest collisions** across all `N_in` stage-1 SHA-256 evaluations (`prevouts`,
       `sequence`, adversary stage-1 queries, honest signer `Out` and `Sig`, verifier canonical
       and non-ALL): `choose(N_in, 2) / 2^256`.
    2. **Unrevealed 32-byte outer pre-queries & P2SH 32-byte cross-role hits**:
       adversary querying a 32-byte outer digest before its stage-1 preimage is revealed, or an
       honest/adversarial inner digest coinciding with a 32-byte P2SH `CTxOut` serialization or
       its outer hash: `((2 * qR + 2) * N_in) / 2^256`.
    3. **Non-32-byte role disjointness**: proved `0` by byte-length separation (KDF 59/40B,
       `prevouts` 36B, `sequence` 4B, `hashOutputs` ≥ 43B, sighash ≥ 157B, all ≠ 32B).
    4. **P2SH 32-byte `SIGHASH_SINGLE` outputs (`scriptPubKey.length = 23`)**: handled without
       excluding P2SH via exact 2-step lookup in the pre-target stage-1 query cache (`runUntilL`),
       preserving non-ALL independence of the target `SIGHASH_ALL` challenge `chal l*`. -/

namespace Introspection.Script.TwoLevel
open OracleComp OracleSpec Malleable Introspection.Script
open scoped ENNReal

/-! ## 1. Public SHA-256 Primitive (`embed32`, `sha256d`, 3-Way Table Partition) -/

section Sha256Primitive

/-- Predicate identifying 32-byte inputs (the outer-stage domain of `sha256d`). -/
def is32 {maxLen : Nat} (p : BoundedBytes maxLen) : Prop := p.1.val = 32

instance instDecidablePredIs32 {maxLen : Nat} : DecidablePred (@is32 maxLen) :=
  fun p => inferInstanceAs (Decidable (p.1.val = 32))

/-- Canonical embedding of a 32-byte digest into `BoundedBytes maxLen`. -/
def embed32 {maxLen : Nat} (h32 : 32 ≤ maxLen) (d : Bytes32) : BoundedBytes maxLen :=
  toBoundedBytes (bytes32ToList d) (by rw [bytes32ToList_length]; exact h32)

/-- Extract `Bytes32` from a `BoundedBytes maxLen` whose length is 32. -/
def asBytes32 {maxLen : Nat} (p : BoundedBytes maxLen) (h : p.1.val = 32) : Bytes32 :=
  fun i => p.2 ⟨i.val, by omega⟩

theorem embed32_len {maxLen : Nat} (h32 : 32 ≤ maxLen) (d : Bytes32) :
    (embed32 h32 d).1.val = 32 := by
  simp [embed32, toBoundedBytes, bytes32ToList_length]

theorem asBytes32_embed32 {maxLen : Nat} (h32 : 32 ≤ maxLen) (d : Bytes32) :
    asBytes32 (embed32 h32 d) (embed32_len h32 d) = d := by
  funext i
  fin_cases i <;> rfl

theorem embed32_asBytes32 {maxLen : Nat} (h32 : 32 ≤ maxLen) (p : BoundedBytes maxLen)
    (h : p.1.val = 32) :
    embed32 h32 (asBytes32 p h) = p := by
  rcases p with ⟨⟨n, hn⟩, f⟩
  dsimp only at h
  subst h
  have hfn : (embed32 h32 (asBytes32 ⟨⟨32, hn⟩, f⟩ rfl)).2 = f := by
    funext i
    fin_cases i <;> rfl
  exact Sigma.ext (Fin.ext (by simp [embed32, toBoundedBytes, bytes32ToList_length]))
    (heq_of_eq hfn)

theorem embed32_injective {maxLen : Nat} (h32 : 32 ≤ maxLen) :
    Function.Injective (embed32 h32) := by
  intro a b h
  have h1 := toBoundedBytes_injective _ _ h
  funext i
  have h2 := congrArg (fun l : List UInt8 => l[i.val]?) h1
  fin_cases i <;> simpa [bytes32ToList] using h2

/-- Double SHA-256 evaluated on a single public SHA-256 random oracle `R`:
    `sha256d h32 R p = R (embed32 h32 (R p))`, matching `crates/lygos-qsb/src/sha256.rs:790`. -/
def sha256d {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (R : BoundedBytes maxLen → Bytes32) (p : BoundedBytes maxLen) : Bytes32 :=
  R (embed32 h32 (R p))

/-- Three-way partition of a public SHA-256 table `R : BoundedBytes maxLen → Bytes32` into:
    - `R_out : Bytes32 → Bytes32` on 32-byte inputs (`is32 p`),
    - `R_kdf : BoundedBytes maxLen → Bytes32` on KDF inputs (`isKdf p`, disjoint from `is32`),
    - `R_in : BoundedBytes maxLen → Bytes32` on all remaining stage-1 inputs (`¬ is32 p ∧ ¬ isKdf p`). -/
def combine3 {maxLen : Nat} (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (R_kdf R_in : BoundedBytes maxLen → Bytes32) (R_out : Bytes32 → Bytes32) :
    BoundedBytes maxLen → Bytes32 :=
  fun p =>
    if h : p.1.val = 32 then R_out (asBytes32 p h)
    else if isKdf p then R_kdf p
    else R_in p

theorem combine3_embed32 {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (R_kdf R_in : BoundedBytes maxLen → Bytes32) (R_out : Bytes32 → Bytes32) (u : Bytes32) :
    combine3 isKdf R_kdf R_in R_out (embed32 h32 u) = R_out u := by
  unfold combine3
  rw [dite_eq_left (embed32_len h32 u), asBytes32_embed32]

theorem combine3_kdf {maxLen : Nat}
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (R_kdf R_in : BoundedBytes maxLen → Bytes32) (R_out : Bytes32 → Bytes32)
    (p : BoundedBytes maxLen) (hn32 : p.1.val ≠ 32) (hk : isKdf p) :
    combine3 isKdf R_kdf R_in R_out p = R_kdf p := by
  unfold combine3
  rw [dite_eq_right hn32, ite_eq_left hk]

theorem combine3_stage1 {maxLen : Nat}
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (R_kdf R_in : BoundedBytes maxLen → Bytes32) (R_out : Bytes32 → Bytes32)
    (p : BoundedBytes maxLen) (hn32 : p.1.val ≠ 32) (hnk : ¬ isKdf p) :
    combine3 isKdf R_kdf R_in R_out p = R_in p := by
  unfold combine3
  rw [dite_eq_right hn32, ite_eq_right hnk]

theorem sha256d_combine3_stage1 {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (R_kdf R_in : BoundedBytes maxLen → Bytes32) (R_out : Bytes32 → Bytes32)
    (p : BoundedBytes maxLen) (hn32 : p.1.val ≠ 32) (hnk : ¬ isKdf p) :
    sha256d h32 (combine3 isKdf R_kdf R_in R_out) p = R_out (R_in p) := by
  unfold sha256d
  rw [combine3_stage1 isKdf R_kdf R_in R_out p hn32 hnk,
      combine3_embed32 h32 isKdf R_kdf R_in R_out]

theorem sha256d_combine3_is32 {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (R_kdf R_in : BoundedBytes maxLen → Bytes32) (R_out : Bytes32 → Bytes32)
    (p : BoundedBytes maxLen) (h : p.1.val = 32) :
    sha256d h32 (combine3 isKdf R_kdf R_in R_out) p = R_out (R_out (asBytes32 p h)) := by
  unfold sha256d
  have h1 : combine3 isKdf R_kdf R_in R_out p = R_out (asBytes32 p h) := by
    unfold combine3; rw [dite_eq_left h]
  rw [h1, combine3_embed32 h32 isKdf R_kdf R_in R_out]

/-- Exact measure-preserving 3-way partition identity: sampling a single uniform table
    `R ← $ᵗ (BoundedBytes maxLen → Bytes32)` induces the exact same distribution as sampling
    three independent uniform tables `(R_kdf, R_in, R_out)` and combining them via `combine3`. -/
theorem prEvent_combine3 {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (E : (BoundedBytes maxLen → Bytes32) → Prop) :
    Pr{let R ← $ᵗ (BoundedBytes maxLen → Bytes32)}[E R] =
    Pr{let R_kdf ← $ᵗ (BoundedBytes maxLen → Bytes32)
       let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
       let R_out ← $ᵗ (Bytes32 → Bytes32)}[
      E (combine3 isKdf R_kdf R_in R_out)] := by
  classical
  let Raw := BoundedBytes maxLen
  let UKdf := {p : Raw // p.1.val = 32 ∨ ¬ isKdf p} → Bytes32
  let UIn := {p : Raw // p.1.val = 32 ∨ isKdf p} → Bytes32
  let Ω₃ := (Raw → Bytes32) × (Raw → Bytes32) × (Bytes32 → Bytes32)
  let e : Ω₃ ≃ (Raw → Bytes32) × (UKdf × UIn) :=
    { toFun := fun x =>
        (combine3 isKdf x.1 x.2.1 x.2.2,
         (fun p => x.1 p.1, fun p => x.2.1 p.1))
      invFun := fun y =>
        (fun p => if h : p.1.val = 32 ∨ ¬ isKdf p then y.2.1 ⟨p, h⟩ else y.1 p,
         fun p => if h : p.1.val = 32 ∨ isKdf p then y.2.2 ⟨p, h⟩ else y.1 p,
         fun u => y.1 (embed32 h32 u))
      left_inv := fun ⟨R_kdf, R_in, R_out⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext p
          dsimp only
          by_cases h : p.1.val = 32 ∨ ¬ isKdf p
          · rw [dite_eq_left h]
          · rw [dite_eq_right h]
            push Not at h
            exact combine3_kdf isKdf R_kdf R_in R_out p h.1 h.2
        · funext p
          dsimp only
          by_cases h : p.1.val = 32 ∨ isKdf p
          · rw [dite_eq_left h]
          · rw [dite_eq_right h]
            push Not at h
            exact combine3_stage1 isKdf R_kdf R_in R_out p h.1 h.2
        · funext u
          dsimp only
          exact combine3_embed32 h32 isKdf R_kdf R_in R_out u
      right_inv := fun ⟨R, ⟨uk, ui⟩⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext p
          dsimp only [combine3]
          by_cases h1 : p.1.val = 32
          · rw [dite_eq_left h1, embed32_asBytes32 h32 p h1]
          · rw [dite_eq_right h1]
            by_cases h2 : isKdf p
            · rw [ite_eq_left h2]
              have hnot : ¬ (p.1.val = 32 ∨ ¬ isKdf p) := fun h => by
                rcases h with h | h; exact h1 h; exact h h2
              rw [dite_eq_right hnot]
            · rw [ite_eq_right h2]
              have hnot : ¬ (p.1.val = 32 ∨ isKdf p) := fun h => by
                rcases h with h | h; exact h1 h; exact h2 h
              rw [dite_eq_right hnot]
        · funext ⟨p, hp⟩
          dsimp only
          rw [dite_eq_left hp]
        · funext ⟨p, hp⟩
          dsimp only
          rw [dite_eq_left hp] }
  have h1 := SampleableType.prEvent_uniformSample_equiv e (fun y => E y.1)
  have h2 := SampleableType.prEvent_uniformSample_fst (α := Raw → Bytes32) (β := UKdf × UIn) E
  have h3 :
      Pr{let x ← $ᵗ Ω₃}[E (combine3 isKdf x.1 x.2.1 x.2.2)] =
      Pr{let R_kdf ← $ᵗ (Raw → Bytes32)
         let R_in ← $ᵗ (Raw → Bytes32)
         let R_out ← $ᵗ (Bytes32 → Bytes32)}[E (combine3 isKdf R_kdf R_in R_out)] := by
    rw [SampleableType.prEvent_uniformSample_prod]
    refine prEvent_bind_congr' _ _ _ fun _ => ?_
    rw [SampleableType.prEvent_uniformSample_prod]
  exact h2.symm.trans (h1.symm.trans h3)

end Sha256Primitive

/-! ## 2. Vault Specification with Derived `hashPrevouts` and `hashSequence` -/

section VaultSpec

/-- Single-input BIP-143 vault specification with **no** pre-supplied `hashPrevouts` or
    `hashSequence`: both are derived directly from the public SHA-256 random oracle `R` as
    `sha256d R (bytes36ToList outpoint)` and `sha256d R (le32 sequence)`
    (matching `crates/lygos-qsb/src/tx.rs:150-162` on a single-input spend `spend.rs:568`). -/
structure Bip143VaultSpec (d : Nat) where
  version : UInt32
  outpoint : Bytes36
  scriptCodes : Fin d → List UInt8
  scriptCodes_lt : ∀ i, (scriptCodes i).length < 2 ^ 64
  scriptCodes_inj : Function.Injective scriptCodes
  amount : UInt64
  sequence : UInt32
  hashType : UInt32

/-- 36-byte BIP-143 `prevouts` serialization for a single-input vault spend. -/
def prevoutsPre {d maxLen : Nat} (spec : Bip143VaultSpec d) (h36 : 36 ≤ maxLen) :
    BoundedBytes maxLen :=
  toBoundedBytes (bytes36ToList spec.outpoint) (by rw [bytes36ToList_length]; exact h36)

/-- 4-byte BIP-143 `sequence` serialization for a single-input vault spend. -/
def sequencePre {d maxLen : Nat} (spec : Bip143VaultSpec d) (h4 : 4 ≤ maxLen) :
    BoundedBytes maxLen :=
  toBoundedBytes (le32 spec.sequence) (by rw [le32_length]; exact h4)

theorem prevoutsPre_len {d maxLen : Nat} (spec : Bip143VaultSpec d) (h36 : 36 ≤ maxLen) :
    (prevoutsPre spec h36).1.val = 36 := by
  simp [prevoutsPre, toBoundedBytes, bytes36ToList_length]

theorem sequencePre_len {d maxLen : Nat} (spec : Bip143VaultSpec d) (h4 : 4 ≤ maxLen) :
    (sequencePre spec h4).1.val = 4 := by
  simp [sequencePre, toBoundedBytes, le32_length]

theorem prevoutsPre_ne_sequencePre {d maxLen : Nat} (spec : Bip143VaultSpec d)
    (h36 : 36 ≤ maxLen) (h4 : 4 ≤ maxLen) :
    prevoutsPre spec h36 ≠ sequencePre spec h4 := by
  intro h
  have hl := congrArg (fun p : BoundedBytes maxLen => p.1.val) h
  rw [prevoutsPre_len, sequencePre_len] at hl
  omega

attribute [irreducible] prevoutsPre sequencePre

/-- Instantiate a `Bip143VaultContext d` from `spec` and explicit `(hPrev, hSeq)` digests. -/
def Bip143VaultSpec.toContext {d : Nat} (spec : Bip143VaultSpec d)
    (hPrev hSeq : Bytes32) : Bip143VaultContext d where
  version := spec.version
  hashPrevouts := hPrev
  hashSequence := hSeq
  outpoint := spec.outpoint
  scriptCodes := spec.scriptCodes
  scriptCodes_lt := spec.scriptCodes_lt
  scriptCodes_inj := spec.scriptCodes_inj
  amount := spec.amount
  sequence := spec.sequence
  hashType := spec.hashType

/-- Instantiate a `Bip143VaultContext d` from `spec` by deriving `hashPrevouts` and
    `hashSequence` from the public SHA-256 random oracle `R` via `sha256d`. -/
def Bip143VaultSpec.toContextWithR {d maxLen : Nat} (spec : Bip143VaultSpec d)
    (h36 : 36 ≤ maxLen) (R : BoundedBytes maxLen → Bytes32) : Bip143VaultContext d :=
  spec.toContext
    (sha256d (by omega) R (prevoutsPre spec h36))
    (sha256d (by omega) R (sequencePre spec (by omega)))

/-- The byte length of `bip143EncodeSig (spec.toContext hPrev hSeq) x` is independent of
    `hPrev` and `hSeq`. -/
theorem bip143EncodeSig_toContext_length {d : Nat} (spec : Bip143VaultSpec d)
    (hPrev₁ hSeq₁ hPrev₂ hSeq₂ : Bytes32) (x : Fin d × Bytes32 × UInt32) :
    (bip143EncodeSig (spec.toContext hPrev₁ hSeq₁) x).length =
    (bip143EncodeSig (spec.toContext hPrev₂ hSeq₂) x).length := by
  rcases x with ⟨i, oh, lt⟩
  simp only [bip143EncodeSig, Bip143VaultSpec.toContext, List.length_append,
    le32_length, le64_length, bytes32ToList_length, bytes36ToList_length]

/-- Length of `bip143EncodeSig (spec.toContext hPrev hSeq) x` for any `(hPrev, hSeq)` given
    a bound on `spec.toContext zeroBytes32 zeroBytes32`. -/
theorem bip143EncodeSig_toContext_le {d maxLen : Nat} (spec : Bip143VaultSpec d)
    (hBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (hPrev hSeq : Bytes32) (x : Fin d × Bytes32 × UInt32) :
    (bip143EncodeSig (spec.toContext hPrev hSeq) x).length ≤ maxLen := by
  rw [bip143EncodeSig_toContext_length spec hPrev hSeq zeroBytes32 zeroBytes32 x]
  exact hBound x

end VaultSpec

/-! ## 3. Real Public SHA-256 ROM Definitions (`advSha256TwoLevel` & `advSha256Fresh`) -/

section RealSha256Experiments

variable {X V K P N S_sig M G Scalar : Type} {t : Nat}

/-- Fixed KDF byte-string predicate for two-level (`2×`) mode: 59-byte tagged salt or mask
    preimages (`"lqsb/two-level/salt" || seed || LE64(epoch)` or `"lqsb/two-level/mask" || ...`). -/
def isKdfTwoLevel {maxLen : Nat} (hKdf : 59 ≤ maxLen) (p : BoundedBytes maxLen) : Prop :=
  (∃ x : Bytes32 × UInt64,
    toBoundedBytes (kdfSaltPreimage x) (by rw [kdfSaltPreimage_length]; exact hKdf) = p) ∨
  (∃ x : Bytes32 × UInt64,
    toBoundedBytes (kdfMaskPreimage x) (by rw [kdfMaskPreimage_length]; exact hKdf) = p)

/-- Fixed KDF byte-string predicate for Normal (`fresh`) mode: 40-byte untagged nonce
    preimages (`seed || LE64(k)`). -/
def isKdfFresh {maxLen : Nat} (hKdf : 40 ≤ maxLen) (p : BoundedBytes maxLen) : Prop :=
  ∃ x : Bytes32 × UInt64,
    toBoundedBytes (kdfFreshPreimage x) (by rw [kdfFreshPreimage_length]; exact hKdf) = p

theorem isKdfTwoLevel_len {maxLen : Nat} (hKdf : 59 ≤ maxLen) {p : BoundedBytes maxLen}
    (h : isKdfTwoLevel hKdf p) : p.1.val = 59 := by
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · simp [toBoundedBytes, kdfSaltPreimage_length]
  · simp [toBoundedBytes, kdfMaskPreimage_length]

theorem isKdfFresh_len {maxLen : Nat} (hKdf : 40 ≤ maxLen) {p : BoundedBytes maxLen}
    (h : isKdfFresh hKdf p) : p.1.val = 40 := by
  rcases h with ⟨x, rfl⟩
  simp [toBoundedBytes, kdfFreshPreimage_length]

/-- Literal BIP-143 `hashOutputs` evaluated using double SHA-256 (`sha256d R`) for any sighash
    byte `v : Fin 256` (`crates/lygos-qsb/src/tx.rs:163-174`). -/
def bip143GeneralOutputsSha256d {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (R : BoundedBytes maxLen → Bytes32)
    (m : Bip143BoundedMsg maxLen) (sBytes : Bytes32) (v : Fin 256) : Bytes32 :=
  let base := v.val % 32
  if base ≠ 2 ∧ base ≠ 3 then
    sha256d h32 R (toBoundedBytes (bip143EncodeOut (m.1, sBytes)) (by
      have h := m.2
      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h))
  else if base = 3 then
    match hlist : m.1 with
    | [] =>
      sha256d h32 R (toBoundedBytes (bip143EncodeOut ([], sBytes)) (by
        have h := m.2
        simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length,
          serializeOutputs, List.flatMap_nil, List.length_nil, zero_add]
        omega))
    | o₀ :: _ =>
      sha256d h32 R (toBoundedBytes (serializeTxOut o₀) (by
        have h := m.2
        rw [hlist] at h
        simp only [serializeOutputs, List.flatMap_cons, List.length_append] at h
        omega))
  else
    zeroBytes32

/-- Literal BIP-143 sighash digest evaluated using double SHA-256 (`sha256d R`) on the vault
    context `ctx` (`crates/lygos-qsb/src/tx.rs:141-205`), for any suffix `i : Fin d` and
    sighash byte `v : Fin 256`. -/
def bip143NonAllSha256dDigest {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    (ctx : Bip143VaultContext d)
    (hSigBound : ∀ x, (bip143EncodeSig ctx x).length ≤ maxLen)
    (R : BoundedBytes maxLen → Bytes32)
    (m : Bip143BoundedMsg maxLen) (s : BitVec 256) (lt : BitVec 32)
    (i : Fin d) (v : Fin 256) : Fin (2 ^ 256) :=
  let outputsHash := bip143GeneralOutputsSha256d h32 R m (bytes32EquivBitVec256.symm s) v
  let pre := bip143GeneralPreimage ctx i outputsHash (uint32EquivBitVec32.symm lt) v
  bytes32EquivFin256 (sha256d h32 R (toBoundedBytes pre (by
    rw [bip143GeneralPreimage_length]; exact hSigBound _)))

/-- Canonical `d`-suffix `SIGHASH_ALL` challenge vector derived from the public SHA-256 random
    oracle `R` via double SHA-256 (`sha256d R`) for `hashPrevouts`, `hashSequence`, `hashOutputs`,
    and each of the `d` sighash preimages. -/
def sha256dChal {d maxLen : Nat} [SampleableType Scalar]
    (h36 : 36 ≤ maxLen) (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (R : BoundedBytes maxLen → Bytes32) :
    M × (BitVec 256 × BitVec 32) → (Fin d → Scalar) :=
  let ctx := spec.toContextWithR h36 R
  fun l i =>
    let sBytes := bytes32EquivBitVec256.symm l.2.1
    let pOut := toBoundedBytes (bip143EncodeOut ((toMsg l.1).1, sBytes)) (by
      have h := (toMsg l.1).2
      simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)
    let hOut := sha256d (by omega) R pOut
    let pSig := toBoundedBytes (bip143EncodeSig ctx (i, hOut, uint32EquivBitVec32.symm l.2.2))
      (bip143EncodeSig_toContext_le spec hSigBound _ _ _)
    red.reduce (bytes32EquivFin256 (sha256d (by omega) R pSig))

/-- Real public-SHA-256 non-`SIGHASH_ALL` verifier check derived from `checkOfNonAll`:
    evaluates every `(i, v)` digest literally via `bip143NonAllSha256dDigest` from the same
    public SHA-256 table `R` (with `hashPrevouts` and `hashSequence` derived from `R`). -/
def checkOfNonAllSha256 {d maxLen : Nat}
    (h36 : 36 ≤ maxLen) (specOfPk : P → Bip143VaultSpec d)
    (hSigBound : ∀ pk x, (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → Scalar) → G → Bool)
    (R : BoundedBytes maxLen → Bytes32)
    (pk : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
  let ctx := (specOfPk pk).toContextWithR h36 R
  checkOfNonAll
    (fun i v => bip143NonAllSha256dDigest (by omega) ctx
      (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
      R (toMsg l.1) l.2.1 l.2.2 i v)
    pk z g

/-- **Real Public SHA-256 ROM Advantage for Two-Level (`2×`) Signing.**
    - KDF salt & mask: single `R(p)` (`spend.rs:144`).
    - `hashPrevouts`, `hashSequence`, `hashOutputs`, ALL & non-ALL sighashes: `R(embed32(R(p)))`
      (`sha256.rs:790`, `tx.rs:150-205`).
    - Adversary has direct, consistent adaptive query access to `(H, R)`. -/
noncomputable def advSha256TwoLevel {d maxLen : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V] [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hSigBound : ∀ pk x, (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → Scalar) → G → Bool)
    (rule : WinRule M (BitVec 256 × BitVec 32) G)
    (act : BitVec 32 → BitVec 32 → BitVec 32) {E : Nat} (sched : EpochSchedule (BitVec 32) E)
    (embedIdx : Fin E ↪ UInt64)
    (adv : SingleROAdversary X V P M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen)) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → V)
     let k ← c.base.keygen H
     let R ← $ᵗ (BoundedBytes maxLen → Bytes32)
     let a ← adv (c.base.pk k)
     let seed ← $ᵗ Bytes32}[
    let pk := c.base.pk k
    let chal := sha256dChal (by omega) (specOfPk pk) (hSigBound pk) toMsg red R
    let chk := checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R
    match a.run H R with
    | .output m ρ g => verifyWith c chk H chal pk m ρ g = true
    | .request m next =>
      let ss : Fin E → BitVec 256 := fun e =>
        bytes32EquivBitVec256 (R (toBoundedBytes (kdfSaltPreimage (seed, embedIdx e))
          (by rw [kdfSaltPreimage_length]; exact hKdfBound)))
      let μs : Fin E → BitVec 32 := fun e =>
        (bytes32MaskEquiv (R (toBoundedBytes (kdfMaskPreimage (seed, embedIdx e))
          (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1
      let rep := signTwoLevel c act sched H chal k m ss μs
      let out := (next rep).run H R
      rule m rep out ∧ verifyWith c chk H chal pk out.1 out.2.1 out.2.2 = true]

/-- **Real Public SHA-256 ROM Advantage for Normal (`fresh`) Signing.**
    Rests on the **identical** public SHA-256 random oracle `R : BoundedBytes maxLen → Bytes32`:
    - KDF nonce: single `R(seed || LE64(k))` (`spend.rs:232`).
    - `hashPrevouts`, `hashSequence`, `hashOutputs`, ALL & non-ALL sighashes: `R(embed32(R(p)))`.
    - Adversary has direct, consistent adaptive query access to `(H, R)`. -/
noncomputable def advSha256Fresh {d maxLen : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V] [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hSigBound : ∀ pk x, (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → Scalar) → G → Bool)
    (rule : WinRule M (BitVec 256 × BitVec 32) G)
    (ι : BitVec 256 ↪ BitVec 256 × BitVec 32) {T : Nat} (embedIdx : Fin T ↪ UInt64)
    (adv : SingleROAdversary X V P M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen)) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → V)
     let k ← c.base.keygen H
     let R ← $ᵗ (BoundedBytes maxLen → Bytes32)
     let a ← adv (c.base.pk k)
     let seed ← $ᵗ Bytes32}[
    let pk := c.base.pk k
    let chal := sha256dChal (by omega) (specOfPk pk) (hSigBound pk) toMsg red R
    let chk := checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R
    match a.run H R with
    | .output m ρ g => verifyWith c chk H chal pk m ρ g = true
    | .request m next =>
      let ρs : Fin T → BitVec 256 × BitVec 32 := fun j =>
        ι (bytes32EquivBitVec256 (R (toBoundedBytes (kdfFreshPreimage (seed, embedIdx j))
          (by rw [kdfFreshPreimage_length]; exact hKdfBound))))
      let rep := c.sign H chal k m ρs
      let out := (next rep).run H R
      rule m rep out ∧ verifyWith c chk H chal pk out.1 out.2.1 out.2.2 = true]

end RealSha256Experiments

/-! ## 4. Adaptive Stage-1 Collision/Pre-Query Tree & Exact `swapOuter` Involution -/

section Stage1ReductionPrimitives

/-- Adaptive non-repeating query tree over a uniform table `R_in : D → A` with explicit
    bad-value sets `badSet : List A` at each node (parallel to `Layer2.OutTree`). -/
inductive Sha256OutTree (D A : Type) where
  | done
  | query (p : D) (badSet : List A) (next : A → Sha256OutTree D A)

namespace Sha256OutTree

def hits {D A : Type} (R_in : D → A) : Sha256OutTree D A → Prop
  | .done => False
  | .query p badSet next => R_in p ∈ badSet ∨ (next (R_in p)).hits R_in

def Fresh {D A : Type} : List D → Sha256OutTree D A → Prop
  | _, .done => True
  | avoid, .query p _ next => p ∉ avoid ∧ ∀ u, (next u).Fresh (p :: avoid)

def Bounded {D A : Type} : Nat → Nat → Nat → Sha256OutTree D A → Prop
  | _, _, _, .done => True
  | prev, rem, extra, .query _ badSet next =>
    0 < rem ∧ badSet.length ≤ prev + extra ∧ ∀ u, (next u).Bounded (prev + 1) (rem - 1) extra

theorem bounded_mono {D A : Type} {t : Sha256OutTree D A}
    {prev rem₁ rem₂ extra : Nat} (hle : rem₁ ≤ rem₂) (hb : t.Bounded prev rem₁ extra) :
    t.Bounded prev rem₂ extra := by
  induction t generalizing prev rem₁ rem₂ with
  | done => trivial
  | query p badSet next ih =>
    obtain ⟨hpos, hlen, hnext⟩ := hb
    exact ⟨by omega, hlen, fun u => ih u (by omega) (hnext u)⟩

theorem hits_update_of_fresh {D A : Type} [DecidableEq D]
    (t : Sha256OutTree D A) (avoid : List D) (hfresh : t.Fresh avoid)
    (R_in : D → A) (p₀ : D) (hp₀ : p₀ ∈ avoid) (u : A) :
    t.hits (Function.update R_in p₀ u) ↔ t.hits R_in := by
  induction t generalizing avoid with
  | done => rfl
  | query p badSet next ih =>
    obtain ⟨hp_not, hnext⟩ := hfresh
    have hne : p ≠ p₀ := fun h => hp_not (h ▸ hp₀)
    simp only [hits, Function.update_of_ne hne]
    exact or_congr_right (ih (R_in p) (p :: avoid) (hnext (R_in p)) (List.mem_cons_of_mem p hp₀))

theorem hits_le {D A : Type}
    [Finite D] [DecidableEq D] [Fintype A] [SampleableType A] [SampleableType (D → A)]
    (t : Sha256OutTree D A) (avoid : List D) (prev rem extra : Nat)
    (hfresh : t.Fresh avoid) (hb : t.Bounded prev rem extra) :
    Pr{let R_in ← $ᵗ (D → A)}[t.hits R_in] ≤
      ((∑ k ∈ Finset.range rem, (prev + k + extra) : ℕ) : ℝ≥0∞) / Fintype.card A := by
  induction t generalizing avoid prev rem with
  | done => simp [hits]
  | query p badSet next ih =>
    obtain ⟨hp_not, hfresh_next⟩ := hfresh
    obtain ⟨hpos, hlen, hb_next⟩ := hb
    obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
    rw [prEvent_uniformTable_update (R := fun _ => A) p]
    have hiff : ∀ (u : A) (R_in : D → A),
        (Sha256OutTree.query p badSet next).hits (Function.update R_in p u) ↔
          u ∈ badSet ∨ (next u).hits R_in := by
      intro u R_in
      simp only [hits, Function.update_self]
      exact or_congr_right (hits_update_of_fresh (next u) (p :: avoid)
        (hfresh_next u) R_in p List.mem_cons_self u)
    have heq :
        Pr{let u ← $ᵗ A; let R_in ← $ᵗ (D → A)}[
          (Sha256OutTree.query p badSet next).hits (Function.update R_in p u)] =
        Pr{let u ← $ᵗ A; let R_in ← $ᵗ (D → A)}[u ∈ badSet ∨ (next u).hits R_in] :=
      prEvent_bind_congr' ($ᵗ A) _ _ fun u => prEvent_iff _ _ _ (hiff u)
    rw [heq]
    have hor :
        Pr{let u ← $ᵗ A; let R_in ← $ᵗ (D → A)}[u ∈ badSet ∨ (next u).hits R_in] ≤
        Pr{let u ← $ᵗ A}[u ∈ badSet] +
        Pr{let u ← $ᵗ A; let R_in ← $ᵗ (D → A)}[(next u).hits R_in] := by
      have h := prEvent_or_le (do let u ← $ᵗ A; let R_in ← $ᵗ (D → A); pure (u, R_in) : ProbComp _)
        (fun z => z.1 ∈ badSet) (fun z => (next z.1).hits z.2)
      simpa only [prEvent_norm, pr_add_unused] using h
    have h1 : Pr{let u ← $ᵗ A}[u ∈ badSet] ≤ ((prev + extra : ℕ) : ℝ≥0∞) / Fintype.card A :=
      (SampleableType.prEvent_uniformSample_mem_le badSet).trans (by gcongr)
    have h2 : Pr{let u ← $ᵗ A; let R_in ← $ᵗ (D → A)}[(next u).hits R_in] ≤
        ((∑ k ∈ Finset.range r, (prev + 1 + k + extra) : ℕ) : ℝ≥0∞) / Fintype.card A :=
      prEvent_bind_le' ($ᵗ A) _ _ fun u _ => ih u (p :: avoid) (prev + 1) r (hfresh_next u) (hb_next u)
    refine hor.trans ((add_le_add h1 h2).trans ?_)
    rw [← ENNReal.add_div]
    have hsum : (prev + extra) + ∑ k ∈ Finset.range r, (prev + 1 + k + extra) =
        ∑ k ∈ Finset.range (r + 1), (prev + k + extra) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by omega
    exact le_of_eq (by rw [← Nat.cast_add, hsum])

theorem sum_range_add_eq (n extra : Nat) :
    ∑ k ∈ Finset.range n, (0 + k + extra) = n.choose 2 + extra * n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

end Sha256OutTree

/-- Exact involution swapping `R_out (R_in p)` with `hPrev` (at `p = p_prev`), `hSeq`
    (at `p = p_seq`), and `RO_s1 p` (at all other `p ∈ S`), whenever `R_in` is injective on `S`
    and `p_prev, p_seq ∈ S` are distinct. -/
noncomputable def swapOuter {Raw : Type} [DecidableEq Raw]
    (R_in : Raw → Bytes32) (p_prev p_seq : Raw) (S : List Raw)
    (x : (Bytes32 → Bytes32) × (Raw → Bytes32) × Bytes32 × Bytes32) :
    (Bytes32 → Bytes32) × (Raw → Bytes32) × Bytes32 × Bytes32 :=
  open Classical in
  let (R_out, RO_s1, hPrev, hSeq) := x
  (fun u =>
     if u = R_in p_prev then hPrev
     else if u = R_in p_seq then hSeq
     else if h : ∃ p ∈ S, p ≠ p_prev ∧ p ≠ p_seq ∧ R_in p = u then RO_s1 h.choose
     else R_out u,
   fun p =>
     if p ∈ S ∧ p ≠ p_prev ∧ p ≠ p_seq then R_out (R_in p)
     else RO_s1 p,
   R_out (R_in p_prev),
   R_out (R_in p_seq))

theorem swapOuter_involutive {Raw : Type} [DecidableEq Raw]
    (R_in : Raw → Bytes32) (p_prev p_seq : Raw) (S : List Raw)
    (hp_prev : p_prev ∈ S) (hp_seq : p_seq ∈ S) (hp_ne : p_prev ≠ p_seq)
    (hinj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, R_in p₁ = R_in p₂ → p₁ = p₂)
    (x : (Bytes32 → Bytes32) × (Raw → Bytes32) × Bytes32 × Bytes32) :
    swapOuter R_in p_prev p_seq S (swapOuter R_in p_prev p_seq S x) = x := by
  classical
  rcases x with ⟨R_out, RO_s1, hPrev, hSeq⟩
  have hne_u : R_in p_prev ≠ R_in p_seq := fun h => hp_ne (hinj p_prev hp_prev p_seq hp_seq h)
  refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun p => ?_) (Prod.ext ?_ ?_))
  · dsimp only [swapOuter]
    by_cases h1 : u = R_in p_prev
    · rw [ite_eq_left h1, h1]
    · rw [ite_eq_right h1]
      by_cases h2 : u = R_in p_seq
      · rw [ite_eq_left h2, h2]
      · rw [ite_eq_right h2]
        by_cases h3 : ∃ p ∈ S, p ≠ p_prev ∧ p ≠ p_seq ∧ R_in p = u
        · rw [dite_eq_left h3]
          obtain ⟨hpS, hnp, hns, hru⟩ := h3.choose_spec
          have hcond : h3.choose ∈ S ∧ h3.choose ≠ p_prev ∧ h3.choose ≠ p_seq := ⟨hpS, hnp, hns⟩
          rw [ite_eq_left hcond, hru]
        · rw [dite_eq_right h3, ite_eq_right h1, ite_eq_right h2, dite_eq_right h3]
  · dsimp only [swapOuter]
    by_cases hcond : p ∈ S ∧ p ≠ p_prev ∧ p ≠ p_seq
    · rw [ite_eq_left hcond]
      obtain ⟨hpS, hnp, hns⟩ := hcond
      have h1 : R_in p ≠ R_in p_prev := fun h => hnp (hinj p hpS p_prev hp_prev h)
      have h2 : R_in p ≠ R_in p_seq := fun h => hns (hinj p hpS p_seq hp_seq h)
      have hex : ∃ q ∈ S, q ≠ p_prev ∧ q ≠ p_seq ∧ R_in q = R_in p := ⟨p, hpS, hnp, hns, rfl⟩
      rw [ite_eq_right h1, ite_eq_right h2, dite_eq_left hex]
      have hqeq : hex.choose = p := hinj hex.choose hex.choose_spec.1 p hpS hex.choose_spec.2.2.2
      rw [hqeq]
    · rw [ite_eq_right hcond, ite_eq_right hcond]
  · dsimp only [swapOuter]
    simp only [↓reduceIte]
  · dsimp only [swapOuter]
    rw [ite_eq_right hne_u.symm, ite_eq_left rfl]

/-- On any finite uniform `SampleableType Ω`, if `fwd : {ω // ¬ B₁ ω} → {ω' // ¬ B₂ ω'}` has
    a two-sided inverse `bwd : {ω' // ¬ B₂ ω'} → {ω // ¬ B₁ ω}` and preserves winning
    (`W₁ ω → W₂ (fwd ω)` on `¬ B₁ ω`), then `Pr[W₁] ≤ Pr[W₂] + Pr[B₂]`. -/
theorem prEvent_uniform_le_of_good_bij {Ω : Type} [SampleableType Ω]
    (W₁ B₁ W₂ B₂ : Ω → Prop)
    (fwd bwd : Ω → Ω)
    (hfwd : ∀ ω, ¬ B₁ ω → ¬ B₂ (fwd ω) ∧ bwd (fwd ω) = ω ∧ (W₁ ω → W₂ (fwd ω)))
    (hbwd : ∀ ω', ¬ B₂ ω' → ¬ B₁ (bwd ω') ∧ fwd (bwd ω') = ω') :
    Pr{let ω ← $ᵗ Ω}[W₁ ω] ≤ Pr{let ω ← $ᵗ Ω}[W₂ ω] + Pr{let ω ← $ᵗ Ω}[B₂ ω] := by
  classical
  let : Fintype Ω := Fintype.ofFinite Ω
  -- 1. `Pr[W₁ ∧ ¬ B₁] ≤ Pr[W₂]` via injection `fwd` on `{ω // W₁ ω ∧ ¬ B₁ ω} → {ω' // W₂ ω'}`.
  have hgood_win : Pr{let ω ← $ᵗ Ω}[W₁ ω ∧ ¬ B₁ ω] ≤ Pr{let ω ← $ᵗ Ω}[W₂ ω] := by
    rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
    have hcard : (Finset.univ.filter (fun ω => W₁ ω ∧ ¬ B₁ ω)).card ≤
        (Finset.univ.filter W₂).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      refine Fintype.card_le_of_injective
        (fun x : {ω : Ω // W₁ ω ∧ ¬ B₁ ω} => ⟨fwd x.1, (hfwd x.1 x.2.2).2.2 x.2.1⟩) ?_
      intro x y hxy
      apply Subtype.ext
      have hval : fwd x.1 = fwd y.1 := congrArg Subtype.val hxy
      calc x.1 = bwd (fwd x.1) := (hfwd x.1 x.2.2).2.1.symm
        _ = bwd (fwd y.1) := congrArg bwd hval
        _ = y.1 := (hfwd y.1 y.2.2).2.1
    gcongr
  -- 2. `Pr[B₁] = Pr[B₂]` via bijection `{ω // ¬ B₁ ω} ≃ {ω' // ¬ B₂ ω'}`.
  have hbad_eq : Pr{let ω ← $ᵗ Ω}[B₁ ω] = Pr{let ω ← $ᵗ Ω}[B₂ ω] := by
    rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
    have hnot_eq : (Finset.univ.filter (fun ω => ¬ B₁ ω)).card =
        (Finset.univ.filter (fun ω' => ¬ B₂ ω')).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr
        { toFun := fun x => ⟨fwd x.1, (hfwd x.1 x.2).1⟩
          invFun := fun y => ⟨bwd y.1, (hbwd y.1 y.2).1⟩
          left_inv := fun x => Subtype.ext (hfwd x.1 x.2).2.1
          right_inv := fun y => Subtype.ext (hbwd y.1 y.2).2 }
    have htot1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) B₁
    have htot2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) B₂
    have hcard_eq : (Finset.univ.filter B₁).card = (Finset.univ.filter B₂).card := by omega
    rw [hcard_eq]
  -- 3. Combine via `Pr[W₁] ≤ Pr[B₁] + Pr[W₁ ∧ ¬ B₁]`.
  have hsplit := prEvent_le_prEvent_add_prEvent_and_not ($ᵗ Ω) W₁ B₁
  calc Pr{let ω ← $ᵗ Ω}[W₁ ω]
      ≤ Pr{let ω ← $ᵗ Ω}[B₁ ω] + Pr{let ω ← $ᵗ Ω}[W₁ ω ∧ ¬ B₁ ω] := hsplit
    _ = Pr{let ω ← $ᵗ Ω}[W₁ ω ∧ ¬ B₁ ω] + Pr{let ω ← $ᵗ Ω}[B₂ ω] := by rw [hbad_eq, add_comm]
    _ ≤ Pr{let ω ← $ᵗ Ω}[W₂ ω] + Pr{let ω ← $ᵗ Ω}[B₂ ω] := add_le_add hgood_win le_rfl

end Stage1ReductionPrimitives

/-! ## 5. Unified Stage-1 / Stage-2 Reduction (`Sha256RO → SingleRO`) -/

section Sha256ToSingleRO

variable {X V K P N S_sig M G Scalar : Type} {t : Nat}

/-- Canonical `hashOutputs` preimage in `BoundedBytes maxLen` for `(m, s)`. -/
def encOutB {maxLen : Nat} (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M) (s : BitVec 256) : BoundedBytes maxLen :=
  toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm s)) (by
    have h := (toMsg m).2
    simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)

theorem encOutB_len_ge {maxLen : Nat} (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M) (s : BitVec 256) : 43 ≤ (encOutB toMsg m s).1.val := by
  simp only [encOutB, toBoundedBytes, bip143EncodeOut, List.length_append, serializeNonceOut_length]
  omega

theorem encOutB_injective {maxLen : Nat} (toMsg : M ↪ Bip143BoundedMsg maxLen) :
    Function.Injective (fun p : M × BitVec 256 => encOutB toMsg p.1 p.2) := by
  rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ h
  have h1 := bip143EncodeOut_injective (toBoundedBytes_injective _ _ h)
  simp only [Prod.mk.injEq] at h1
  exact Prod.ext (toMsg.injective (Subtype.ext h1.1)) (bytes32EquivBitVec256.symm.injective h1.2)

/-- Canonical `SIGHASH_ALL` preimage in `BoundedBytes maxLen`. -/
def encSigB {d maxLen : Nat} (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (hPrev hSeq : Bytes32) (i : Fin d) (oh : Bytes32) (lt : BitVec 32) : BoundedBytes maxLen :=
  toBoundedBytes
    (bip143EncodeSig (spec.toContext hPrev hSeq) (i, oh, uint32EquivBitVec32.symm lt))
    (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)

theorem encSigB_len_ge {d maxLen : Nat} (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (hPrev hSeq : Bytes32) (i : Fin d) (oh : Bytes32) (lt : BitVec 32) :
    157 ≤ (encSigB spec hSigBound hPrev hSeq i oh lt).1.val := by
  simpa only [encSigB, toBoundedBytes] using
    bip143EncodeSig_length_ge (spec.toContext hPrev hSeq) (i, oh, uint32EquivBitVec32.symm lt)

/-- General BIP-143 sighash preimage (for any `v : Fin 256`) in `BoundedBytes maxLen`. -/
def generalSigB {d maxLen : Nat} (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (hPrev hSeq : Bytes32) (i : Fin d) (oh : Bytes32) (lt : BitVec 32) (v : Fin 256) :
    BoundedBytes maxLen :=
  toBoundedBytes
    (bip143GeneralPreimage (spec.toContext hPrev hSeq) i oh (uint32EquivBitVec32.symm lt) v)
    (by
      rw [bip143GeneralPreimage_length]
      exact bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)

theorem generalSigB_len_ge {d maxLen : Nat} (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (hPrev hSeq : Bytes32) (i : Fin d) (oh : Bytes32) (lt : BitVec 32) (v : Fin 256) :
    157 ≤ (generalSigB spec hSigBound hPrev hSeq i oh lt v).1.val := by
  simp only [generalSigB, toBoundedBytes, bip143GeneralPreimage_length]
  exact bip143EncodeSig_length_ge (spec.toContext hPrev hSeq) (i, oh, uint32EquivBitVec32.symm lt)

/-- Extract the 32-byte serialization of the first payment output `o₀` of `m` when
    `(serializeTxOut o₀).length = 32` (i.e., P2SH with `scriptPubKey.length = 23`), or `none`
    otherwise. -/
def p2shFirstOut? {maxLen : Nat} (toMsg : M ↪ Bip143BoundedMsg maxLen) (m : M) : Option Bytes32 :=
  match (toMsg m).1 with
  | [] => none
  | o₀ :: _ =>
    let bs := serializeTxOut o₀
    if h : bs.length = 32 then some (fun i => bs[i.val]'(by omega)) else none

/-- Given a raw byte string `p`, if `p = encOutB toMsg m s` for some `(m, s)`, return
    `p2shFirstOut? toMsg m`; otherwise `none`. -/
noncomputable def p2shOfOutPre? {maxLen : Nat} (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p : BoundedBytes maxLen) : Option Bytes32 :=
  open Classical in
  if h : ∃ ms : M × BitVec 256, encOutB toMsg ms.1 ms.2 = p then
    p2shFirstOut? toMsg h.choose.1
  else none

theorem p2shOfOutPre?_encOutB {maxLen : Nat} (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M) (s : BitVec 256) :
    p2shOfOutPre? toMsg (encOutB toMsg m s) = p2shFirstOut? toMsg m := by
  classical
  unfold p2shOfOutPre?
  have hex : ∃ ms : M × BitVec 256, encOutB toMsg ms.1 ms.2 = encOutB toMsg m s := ⟨(m, s), rfl⟩
  rw [dite_eq_left hex]
  have heq : hex.choose = (m, s) := encOutB_injective toMsg hex.choose_spec
  have hf : hex.choose.1 = m := congrArg Prod.fst heq
  rw [hf]

/-- Simulated 32-byte lookup against `(p_prev, p_seq, R_in, RO, hPrev, hSeq, cache)`:
    returns `hPrev` on `R_in p_prev`, `hSeq` on `R_in p_seq`, `RO p` on any `(u, p)` in `cache`,
    and `RO (embed32 h32 u)` otherwise. -/
def resolve32 {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (R_in RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u : Bytes32) : Bytes32 :=
  if u = R_in p_prev then hPrev
  else if u = R_in p_seq then hSeq
  else match cache.lookup u with
    | some p => RO p
    | none => RO (embed32 h32 u)

/-- Strategy-level version of `resolve32`, issuing 0 or 1 `.ro` query. -/
def resolve32Strat {α : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u : Bytes32)
    (cont : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) α) :
    SingleROStrategy X V (BoundedBytes maxLen) α :=
  if u = R_in p_prev then cont hPrev
  else if u = R_in p_seq then cont hSeq
  else match cache.lookup u with
    | some p => .ro p cont
    | none => .ro (embed32 h32 u) cont

theorem resolve32Strat_run {α : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_in RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u : Bytes32)
    (cont : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) α) :
    (resolve32Strat h32 p_prev p_seq R_in hPrev hSeq cache u cont).run H RO =
      (cont (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq cache u)).run H RO := by
  unfold resolve32Strat resolve32
  split_ifs
  · rfl
  · rfl
  · cases cache.lookup u <;> rfl

/-- Return the sub-cache collected strictly before the first occurrence of `p_target`
    (given a reverse-chronological `cache : List (Bytes32 × Raw)` where newer entries are at the head).
    If `p_target` never appears in `cache`, returns all of `cache`. -/
def cacheBefore {Raw : Type} [DecidableEq Raw] (p_target : Raw) :
    List (Bytes32 × Raw) → List (Bytes32 × Raw)
  | [] => []
  | (u, p) :: rest =>
    if p_target ∈ rest.map Prod.snd then cacheBefore p_target rest
    else if p = p_target then rest
    else (u, p) :: rest

theorem cacheBefore_of_not_mem {Raw : Type} [DecidableEq Raw] (p_target : Raw)
    (cache : List (Bytes32 × Raw)) (h : p_target ∉ cache.map Prod.snd) :
    cacheBefore p_target cache = cache := by
  induction cache with
  | nil => rfl
  | cons hd rest _ =>
    rcases hd with ⟨u, p⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold cacheBefore
    rw [ite_eq_right h.2, ite_eq_right (Ne.symm h.1)]

theorem cacheBefore_cons_of_mem {Raw : Type} [DecidableEq Raw] (p_target : Raw)
    (u : Bytes32) (p : Raw) (rest : List (Bytes32 × Raw))
    (h : p_target ∈ rest.map Prod.snd) :
    cacheBefore p_target ((u, p) :: rest) = cacheBefore p_target rest := by
  conv_lhs => unfold cacheBefore
  rw [ite_eq_left h]

theorem cacheBefore_cons_self {Raw : Type} [DecidableEq Raw] (p_target : Raw)
    (u : Bytes32) (rest : List (Bytes32 × Raw))
    (h : p_target ∉ rest.map Prod.snd) :
    cacheBefore p_target ((u, p_target) :: rest) = rest := by
  unfold cacheBefore
  rw [ite_eq_right h, ite_eq_left rfl]

theorem cacheBefore_subset {Raw : Type} [DecidableEq Raw] (p_target : Raw) :
    ∀ (cache : List (Bytes32 × Raw)) x, x ∈ cacheBefore p_target cache → x ∈ cache
  | [], _, hx => hx
  | (u, p) :: rest, x, hx => by
    unfold cacheBefore at hx
    split_ifs at hx with h1 h2
    · exact List.mem_cons_of_mem _ (cacheBefore_subset p_target rest x hx)
    · exact List.mem_cons_of_mem _ hx
    · exact hx

theorem cacheBefore_not_mem {Raw : Type} [DecidableEq Raw] (p_target : Raw) :
    ∀ (cache : List (Bytes32 × Raw)), p_target ∉ (cacheBefore p_target cache).map Prod.snd
  | [] => by simp [cacheBefore]
  | (u, p) :: rest => by
    unfold cacheBefore
    split_ifs with h1 h2
    · exact cacheBefore_not_mem p_target rest
    · exact h1
    · intro hmem
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact h2 rfl
      · exact h1 hmem'

/-- Translate a public-SHA-256 strategy (querying `R`) into a Single-RO strategy (querying `RO`)
    using local stage-1 table `R_in` and fixed context hashes `(hPrev, hSeq)`.
    Whenever a stage-1 preimage `p` belongs to `isSig` (canonical `SIGHASH_ALL` sighashes), we
    eagerly issue `.ro p` (discarding its answer) so that every `Sig`-role entry in `cache` is
    already logged in the Layer-2 `allSig` transcript at the exact moment it enters `cache`. -/
def simSha256Strat {α β : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (p_prev p_seq : BoundedBytes maxLen)
    (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → SingleROStrategy X V (BoundedBytes maxLen) β)
    (cache : List (Bytes32 × BoundedBytes maxLen)) :
    SingleROStrategy X V (BoundedBytes maxLen) α →
    SingleROStrategy X V (BoundedBytes maxLen) β
  | .done out => leaf out cache
  | .hash x next =>
    .hash x fun v => simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (next v)
  | .ro p next =>
    if h32p : p.1.val = 32 then
      resolve32Strat h32 p_prev p_seq R_in hPrev hSeq cache (asBytes32 p h32p) fun d =>
        simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (next d)
    else if isKdf p then
      .ro p fun d => simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (next d)
    else if isSig p then
      let u := R_in p
      .ro p fun _ =>
        simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf ((u, p) :: cache) (next u)
    else
      let u := R_in p
      simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf ((u, p) :: cache) (next u)

/-- Translate a full two-phase public-SHA-256 adversary tree into a Single-RO tree. -/
def simSha256Tree {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (p_prev p_seq : BoundedBytes maxLen)
    (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen)) :
    SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen) :=
  simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
    (fun mv cache1 =>
      match mv with
      | .output m ρ g => .done (.output m ρ g)
      | .request m next =>
        .done (.request m fun rep =>
          simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
            (fun out _ => .done out) cache1 (next rep)))
    [] a

/-! ### Budget Preservation for `simSha256Tree` -/

private theorem resolve32Strat_hashWithin {α : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u : Bytes32)
    (leaf : α → Nat → Prop) (q : Nat)
    (cont : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) α)
    (hcont : ∀ d, (cont d).HashWithin leaf q) :
    (resolve32Strat h32 p_prev p_seq R_in hPrev hSeq cache u cont).HashWithin leaf q := by
  unfold resolve32Strat
  split_ifs
  · exact hcont hPrev
  · exact hcont hSeq
  · cases cache.lookup u with
    | none => exact .ro _ _ _ hcont
    | some p => exact .ro _ _ _ hcont

theorem mem_of_lookup_eq_some {α β : Type} [DecidableEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (x, y) :: rest, a, b, h => by
    simp only [List.lookup_cons] at h
    by_cases hax : a = x
    · subst hax
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have hbeq : (a == x) = false := beq_false_of_ne hax
      rw [hbeq] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

theorem not_mem_fst_of_lookup_eq_none {α β : Type} [DecidableEq α] :
    ∀ {l : List (α × β)} {a : α}, l.lookup a = none → a ∉ l.map Prod.fst
  | [], _, _, h => by simp at h
  | (x, y) :: rest, a, h, hmem => by
    simp only [List.lookup_cons] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp at h
    · by_cases hax : a = x
      · subst hax; simp at h
      · have hbeq : (a == x) = false := beq_false_of_ne hax
        rw [hbeq] at h
        exact not_mem_fst_of_lookup_eq_none h hmem'

private theorem resolve32Strat_predROWithin_miss {α : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (pred : BoundedBytes maxLen → Prop)
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u : Bytes32)
    (hnot32 : ¬ pred (embed32 h32 u))
    (hcache : ∀ x ∈ cache, ¬ pred x.2)
    (leaf : α → Nat → Prop) (q : Nat)
    (cont : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) α)
    (hcont : ∀ d, (cont d).PredROWithin pred leaf q) :
    (resolve32Strat h32 p_prev p_seq R_in hPrev hSeq cache u cont).PredROWithin pred leaf q := by
  unfold resolve32Strat
  split_ifs
  · exact hcont hPrev
  · exact hcont hSeq
  · cases hlu : cache.lookup u with
    | none => exact .roMiss _ _ _ hnot32 hcont
    | some p =>
      have hmem : (u, p) ∈ cache := mem_of_lookup_eq_some hlu
      exact .roMiss _ _ _ (hcache (u, p) hmem) hcont

private theorem resolve32Strat_predROWithin_one {α : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (pred : BoundedBytes maxLen → Prop)
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u : Bytes32)
    (leaf : α → Nat → Prop)
    (hleafMono : ∀ out q₁ q₂, q₁ ≤ q₂ → leaf out q₁ → leaf out q₂)
    (q : Nat)
    (cont : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) α)
    (hcont : ∀ d, (cont d).PredROWithin pred leaf q) :
    (resolve32Strat h32 p_prev p_seq R_in hPrev hSeq cache u cont).PredROWithin pred leaf (q + 1) := by
  unfold resolve32Strat
  split_ifs
  · exact SingleROStrategy.predROWithin_mono (fun _ h => h) hleafMono (Nat.le_succ q) (hcont hPrev)
  · exact SingleROStrategy.predROWithin_mono (fun _ h => h) hleafMono (Nat.le_succ q) (hcont hSeq)
  · cases cache.lookup u with
    | none =>
      by_cases hp : pred (embed32 h32 u)
      · exact .roHit _ _ _ hp hcont
      · exact .roMiss _ _ _ hp fun d =>
          SingleROStrategy.predROWithin_mono (fun _ h => h) hleafMono (Nat.le_succ q) (hcont d)
    | some p =>
      by_cases hp : pred p
      · exact .roHit _ _ _ hp hcont
      · exact .roMiss _ _ _ hp fun d =>
          SingleROStrategy.predROWithin_mono (fun _ h => h) hleafMono (Nat.le_succ q) (hcont d)

private theorem simSha256Strat_hashWithin {α β : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → SingleROStrategy X V (BoundedBytes maxLen) β)
    (leafA : α → Nat → Prop) (leafB : β → Nat → Prop)
    (hleaf : ∀ out cache q, leafA out q → (leaf out cache).HashWithin leafB q)
    {st : SingleROStrategy X V (BoundedBytes maxLen) α} {q : Nat}
    (cache : List (Bytes32 × BoundedBytes maxLen))
    (h : st.HashWithin leafA q) :
    (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache st).HashWithin leafB q := by
  induction h generalizing cache with
  | done out q hl => exact hleaf out cache q hl
  | hash x next q _ ih => exact .hash x _ q fun v => ih v cache
  | ro p next q _ ih =>
    unfold simSha256Strat
    split_ifs
    · exact resolve32Strat_hashWithin h32 p_prev p_seq R_in hPrev hSeq cache _ leafB q _ fun d => ih d cache
    · exact .ro p _ q fun d => ih d cache
    · exact .ro p _ q fun _ => ih (R_in p) ((R_in p, p) :: cache)
    · exact ih (R_in p) ((R_in p, p) :: cache)

private theorem simSha256Strat_kdfWithin {α β : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (hKdfNot32 : ∀ p, isKdf p → p.1.val ≠ 32)
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → SingleROStrategy X V (BoundedBytes maxLen) β)
    (leafA : α → Nat → Prop) (leafB : β → Nat → Prop)
    (hleafMono : ∀ out q₁ q₂, q₁ ≤ q₂ → leafB out q₁ → leafB out q₂)
    (hleaf : ∀ out cache q, (∀ x ∈ cache, ¬ isKdf x.2) → leafA out q →
      (leaf out cache).PredROWithin isKdf leafB q)
    {st : SingleROStrategy X V (BoundedBytes maxLen) α} {q : Nat}
    (cache : List (Bytes32 × BoundedBytes maxLen))
    (hcache : ∀ x ∈ cache, ¬ isKdf x.2)
    (h : st.PredROWithin (fun _ => True) leafA q) :
    (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache st).PredROWithin isKdf leafB q := by
  induction h generalizing cache with
  | done out q hl => exact hleaf out cache q hcache hl
  | hash x next q _ ih => exact .hash x _ q fun v => ih v cache hcache
  | roHit p next q _ _ ih =>
    unfold simSha256Strat
    by_cases h32p : p.1.val = 32
    · rw [dite_eq_left h32p]
      refine resolve32Strat_predROWithin_miss h32 isKdf p_prev p_seq R_in hPrev hSeq cache _
        (fun hk => hKdfNot32 _ hk (embed32_len h32 _)) hcache leafB (q + 1) _ fun d => ?_
      exact SingleROStrategy.predROWithin_mono (fun _ h => h) hleafMono (Nat.le_succ q) (ih d cache hcache)
    · rw [dite_eq_right h32p]
      by_cases hk : isKdf p
      · rw [ite_eq_left hk]
        exact .roHit p _ q hk fun d => ih d cache hcache
      · rw [ite_eq_right hk]
        have hcache' : ∀ x ∈ (R_in p, p) :: cache, ¬ isKdf x.2 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hk
          · exact hcache x hx'
        by_cases hsig : isSig p
        · rw [ite_eq_left hsig]
          exact .roMiss p _ (q + 1) hk fun _ =>
            SingleROStrategy.predROWithin_mono (fun _ h => h) hleafMono (Nat.le_succ q)
              (ih (R_in p) ((R_in p, p) :: cache) hcache')
        · rw [ite_eq_right hsig]
          exact SingleROStrategy.predROWithin_mono (fun _ h => h) hleafMono (Nat.le_succ q)
            (ih (R_in p) ((R_in p, p) :: cache) hcache')
  | roMiss p next q hnp _ _ => exact absurd trivial hnp

private theorem simSha256Strat_predROWithin {α β : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (pred : BoundedBytes maxLen → Prop)
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → SingleROStrategy X V (BoundedBytes maxLen) β)
    (leafA : α → Nat → Prop) (leafB : β → Nat → Prop)
    (hleafMono : ∀ out q₁ q₂, q₁ ≤ q₂ → leafB out q₁ → leafB out q₂)
    (hleaf : ∀ out cache q, leafA out q → (leaf out cache).PredROWithin pred leafB q)
    {st : SingleROStrategy X V (BoundedBytes maxLen) α} {q : Nat}
    (cache : List (Bytes32 × BoundedBytes maxLen))
    (h : st.PredROWithin (fun _ => True) leafA q) :
    (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache st).PredROWithin pred leafB q := by
  induction h generalizing cache with
  | done out q hl => exact hleaf out cache q hl
  | hash x next q _ ih => exact .hash x _ q fun v => ih v cache
  | roHit p next q _ _ ih =>
    unfold simSha256Strat
    by_cases h32p : p.1.val = 32
    · rw [dite_eq_left h32p]
      exact resolve32Strat_predROWithin_one h32 pred p_prev p_seq R_in hPrev hSeq cache _
        leafB hleafMono q _ fun d => ih d cache
    · rw [dite_eq_right h32p]
      by_cases hk : isKdf p
      · rw [ite_eq_left hk]
        by_cases hp : pred p
        · exact .roHit p _ q hp fun d => ih d cache
        · exact .roMiss p _ (q + 1) hp fun d =>
            SingleROStrategy.predROWithin_mono (fun _ h => h) hleafMono (Nat.le_succ q) (ih d cache)
      · rw [ite_eq_right hk]
        by_cases hsig : isSig p
        · rw [ite_eq_left hsig]
          by_cases hp : pred p
          · exact .roHit p _ q hp fun _ => ih (R_in p) ((R_in p, p) :: cache)
          · exact .roMiss p _ (q + 1) hp fun _ =>
              SingleROStrategy.predROWithin_mono (fun _ h => h) hleafMono (Nat.le_succ q)
                (ih (R_in p) ((R_in p, p) :: cache))
        · rw [ite_eq_right hsig]
          exact SingleROStrategy.predROWithin_mono (fun _ h => h) hleafMono (Nat.le_succ q)
            (ih (R_in p) ((R_in p, p) :: cache))
  | roMiss p next q hnp _ _ => exact absurd trivial hnp

/-- `simSha256Tree` preserves the exact `H`-query budget `qH` and maps total SHA-256 query
    budget `qR` into Single-RO role budgets `(qH, qR, qR, qR)` with zero overhead. -/
theorem simSha256Tree_budgets {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (hKdfNot32 : ∀ p, isKdf p → p.1.val ≠ 32)
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (qH qR : Nat)
    (hH : a.HashWithin SingleROMove.HashWithin qH)
    (hR : a.PredROWithin (fun _ => True) (SingleROMove.PredROWithin (fun _ => True)) qR)
    (pred : BoundedBytes maxLen → Prop) :
    let t := simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a
    t.HashWithin SingleROMove.HashWithin qH ∧
    t.PredROWithin isKdf (SingleROMove.PredROWithin isKdf) qR ∧
    t.PredROWithin pred (SingleROMove.PredROWithin pred) qR := by
  have hmvMono : ∀ (p : BoundedBytes maxLen → Prop)
      (mv : SingleROMove X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen)) q₁ q₂, q₁ ≤ q₂ →
      SingleROMove.PredROWithin p mv q₁ → SingleROMove.PredROWithin p mv q₂ := by
    intro p mv q₁ q₂ hle hmv
    cases mv with
    | output _ _ _ => trivial
    | request _ next =>
      intro r
      exact SingleROStrategy.predROWithin_mono (fun _ h => h) (fun _ _ _ _ _ => trivial) hle (hmv r)
  refine ⟨?_, ?_, ?_⟩
  · refine simSha256Strat_hashWithin h32 isKdf isSig p_prev p_seq R_in hPrev hSeq _ _ _ ?_ [] hH
    intro mv cache q hmv
    cases mv with
    | output m ρ g => exact .done _ _ trivial
    | request m next =>
      refine .done _ _ fun rep => ?_
      exact simSha256Strat_hashWithin h32 isKdf isSig p_prev p_seq R_in hPrev hSeq _ _ _
        (fun _ _ _ _ => .done _ _ trivial) cache (hmv rep)
  · refine simSha256Strat_kdfWithin h32 isKdf isSig hKdfNot32 p_prev p_seq R_in hPrev hSeq _ _ _
      (hmvMono isKdf) ?_ [] (fun _ h => by simp at h) hR
    intro mv cache q hcache hmv
    cases mv with
    | output m ρ g => exact .done _ _ trivial
    | request m next =>
      refine .done _ _ fun rep => ?_
      exact simSha256Strat_kdfWithin h32 isKdf isSig hKdfNot32 p_prev p_seq R_in hPrev hSeq _ _ _
        (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => .done _ _ trivial) cache hcache (hmv rep)
  · refine simSha256Strat_predROWithin h32 isKdf isSig pred p_prev p_seq R_in hPrev hSeq _ _ _
      (hmvMono pred) ?_ [] hR
    intro mv cache q hmv
    cases mv with
    | output m ρ g => exact .done _ _ trivial
    | request m next =>
      refine .done _ _ fun rep => ?_
      exact simSha256Strat_predROWithin h32 isKdf isSig pred p_prev p_seq R_in hPrev hSeq _ _ _
        (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => .done _ _ trivial) cache (hmv rep)

/-! ### Unified Stage-1/Stage-2 Trace -/

/-- Unified trace of a public-SHA-256 strategy against an abstract 32-byte answerer `ans32`
    (instantiated with `fun _ u => R_out u` in the real SHA-256 game and with `resolve32`
    in the simulated Single-RO game). Collects `(result, cache, u32s)` simultaneously. -/
noncomputable def traceSha256Strat {α : Type} {maxLen : Nat}
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_kdf R_in : BoundedBytes maxLen → Bytes32)
    (ans32 : List (Bytes32 × BoundedBytes maxLen) → Bytes32 → Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen))
    (u32s : List Bytes32) :
    SingleROStrategy X V (BoundedBytes maxLen) α →
    α × List (Bytes32 × BoundedBytes maxLen) × List Bytes32
  | .done out => (out, cache, u32s)
  | .hash x next =>
    traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 cache u32s (next (H x))
  | .ro p next =>
    if h32p : p.1.val = 32 then
      let u := asBytes32 p h32p
      let u32s' :=
        if u = R_in p_prev ∨ u = R_in p_seq ∨ (cache.lookup u).isSome then u32s else u :: u32s
      traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 cache u32s' (next (ans32 cache u))
    else if isKdf p then
      traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 cache u32s (next (R_kdf p))
    else
      let u32s' :=
        match p2shOfOutPre? toMsg p with
        | none => u32s
        | some u₁ =>
          let u32s1 :=
            if u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome then u32s else u₁ :: u32s
          let u₂ := ans32 cache u₁
          if u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cache.lookup u₂).isSome then u32s1 else u₂ :: u32s1
      let u := R_in p
      traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 ((u, p) :: cache) u32s' (next u)

/-- Append up to 2 direct 32-byte targets `(u₁, u₂)` for a P2SH final message `m*` if they are
    not already present in `{R_in p_prev, R_in p_seq} ∪ cache`. -/
def p2shExtraU32 {maxLen : Nat} (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32)
    (ans32 : List (Bytes32 × BoundedBytes maxLen) → Bytes32 → Bytes32)
    (m : M) (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32) : List Bytes32 :=
  match p2shFirstOut? toMsg m with
  | none => u32s
  | some u₁ =>
    let u32s1 :=
      if u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome then u32s else u₁ :: u32s
    let u₂ := ans32 cache u₁
    if u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cache.lookup u₂).isSome then u32s1 else u₂ :: u32s1

theorem p2shExtraU32_length_le {maxLen : Nat} (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32)
    (ans32 : List (Bytes32 × BoundedBytes maxLen) → Bytes32 → Bytes32)
    (m : M) (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32) :
    (p2shExtraU32 toMsg p_prev p_seq R_in ans32 m cache u32s).length ≤ u32s.length + 2 := by
  unfold p2shExtraU32
  cases p2shFirstOut? toMsg m with
  | none => dsimp only; omega
  | some u₁ =>
    dsimp only
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-- When `ans32 = fun _ u => R_out u`, `traceSha256Strat` computes `st.run H (combine3 ...)`. -/
theorem traceSha256Strat_real_fst {α : Type} {maxLen : Nat}
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_kdf R_in : BoundedBytes maxLen → Bytes32) (R_out : Bytes32 → Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32)
    (st : SingleROStrategy X V (BoundedBytes maxLen) α) :
    (traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in (fun _ u => R_out u) cache u32s st).1 =
      st.run H (combine3 isKdf R_kdf R_in R_out) := by
  induction st generalizing cache u32s with
  | done out => rfl
  | hash x next ih => exact ih (H x) cache u32s
  | ro p next ih =>
    unfold traceSha256Strat SingleROStrategy.run combine3
    split_ifs with h32p hk
    · exact ih _ cache _
    · exact ih _ cache u32s
    · exact ih _ ((R_in p, p) :: cache) _

/-- When `ans32 = resolve32 ...`, `traceSha256Strat` matches `simSha256Strat.run H RO`. -/
theorem traceSha256Strat_sim_run {α β : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_kdf R_in RO_s1 : BoundedBytes maxLen → Bytes32)
    (R_out : Bytes32 → Bytes32) (hPrev hSeq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → SingleROStrategy X V (BoundedBytes maxLen) β)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32)
    (st : SingleROStrategy X V (BoundedBytes maxLen) α) :
    let RO := combine3 isKdf R_kdf RO_s1 R_out
    let tr := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
      (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) cache u32s st
    (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache st).run H RO =
      (leaf tr.1 tr.2.1).run H RO := by
  induction st generalizing cache u32s with
  | done out => rfl
  | hash x next ih => exact ih (H x) cache u32s
  | ro p next ih =>
    dsimp only [simSha256Strat, traceSha256Strat]
    by_cases h32p : p.1.val = 32
    · rw [dite_eq_left h32p, dite_eq_left h32p]
      rw [resolve32Strat_run]
      exact ih _ cache _
    · rw [dite_eq_right h32p, dite_eq_right h32p]
      by_cases hk : isKdf p
      · rw [ite_eq_left hk, ite_eq_left hk]
        simp only [SingleROStrategy.run]
        rw [combine3_kdf isKdf R_kdf RO_s1 R_out p h32p hk]
        exact ih _ cache u32s
      · rw [ite_eq_right hk, ite_eq_right hk]
        by_cases hsig : isSig p
        · rw [ite_eq_left hsig]
          simp only [SingleROStrategy.run]
          exact ih (R_in p) ((R_in p, p) :: cache) _
        · rw [ite_eq_right hsig]
          exact ih (R_in p) ((R_in p, p) :: cache) _

/-- Every entry `(u, p)` added to `cache` by `traceSha256Strat` satisfies `u = R_in p` and
    `p.1.val ≠ 32 ∧ ¬ isKdf p`. -/
theorem traceSha256Strat_cache_inv {α : Type} {maxLen : Nat}
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_kdf R_in : BoundedBytes maxLen → Bytes32)
    (ans32 : List (Bytes32 × BoundedBytes maxLen) → Bytes32 → Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32)
    (st : SingleROStrategy X V (BoundedBytes maxLen) α)
    (hinv : ∀ x ∈ cache, x.1 = R_in x.2 ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2) :
    let tr := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 cache u32s st
    (∀ x ∈ cache, x ∈ tr.2.1) ∧
    (∀ x ∈ tr.2.1, x.1 = R_in x.2 ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2) ∧
    (∀ u ∈ u32s, u ∈ tr.2.2) := by
  induction st generalizing cache u32s with
  | done out => exact ⟨fun _ h => h, hinv, fun _ h => h⟩
  | hash x next ih => exact ih (H x) cache u32s hinv
  | ro p next ih =>
    unfold traceSha256Strat
    by_cases h32p : p.1.val = 32
    · rw [dite_eq_left h32p]
      obtain ⟨h1, h2, h3⟩ := ih _ cache _ hinv
      refine ⟨h1, h2, fun u hu => h3 u ?_⟩
      split_ifs
      · exact hu
      · exact List.mem_cons_of_mem _ hu
    · rw [dite_eq_right h32p]
      by_cases hk : isKdf p
      · rw [ite_eq_left hk]
        exact ih _ cache u32s hinv
      · rw [ite_eq_right hk]
        have hinv' : ∀ x ∈ (R_in p, p) :: cache, x.1 = R_in x.2 ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨rfl, h32p, hk⟩
          · exact hinv x hx'
        obtain ⟨h1, h2, h3⟩ := ih (R_in p) ((R_in p, p) :: cache) _ hinv'
        refine ⟨fun x hx => h1 x (List.mem_cons_of_mem _ hx), h2, fun u hu => h3 u ?_⟩
        cases p2shOfOutPre? toMsg p with
        | none => exact hu
        | some u₁ =>
          dsimp only
          split_ifs
          · exact hu
          · exact List.mem_cons_of_mem _ hu
          · exact List.mem_cons_of_mem _ hu
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)

/-- Congruence of `traceSha256Strat` under two 32-byte answerers `ans32₁, ans32₂` that agree
    whenever `u` is in `{R_in p_prev, R_in p_seq}`, in `cache`, or in the final `U32` set. -/
theorem traceSha256Strat_congr {α : Type} {maxLen : Nat}
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_kdf R_in : BoundedBytes maxLen → Bytes32)
    (ans32₁ ans32₂ : List (Bytes32 × BoundedBytes maxLen) → Bytes32 → Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32)
    (st : SingleROStrategy X V (BoundedBytes maxLen) α)
    (S_all : List (BoundedBytes maxLen)) (U_all : List Bytes32)
    (hS : ∀ x ∈ (traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32₁ cache u32s st).2.1,
      x.2 ∈ S_all)
    (hU : ∀ u ∈ (traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32₁ cache u32s st).2.2,
      u ∈ U_all)
    (hinv : ∀ x ∈ cache, x.1 = R_in x.2 ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2)
    (hagree : ∀ c (u : Bytes32),
      (∀ x ∈ c, x.1 = R_in x.2 ∧ x.2 ∈ S_all ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2) →
      (u = R_in p_prev ∨ u = R_in p_seq ∨ (c.lookup u).isSome ∨ u ∈ U_all) →
      ans32₁ c u = ans32₂ c u) :
    traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32₁ cache u32s st =
    traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32₂ cache u32s st := by
  induction st generalizing cache u32s with
  | done out => rfl
  | hash x next ih => exact ih (H x) cache u32s hS hU hinv
  | ro p next ih =>
    unfold traceSha256Strat at hS hU ⊢
    by_cases h32p : p.1.val = 32
    · simp only [dite_eq_left h32p] at hS hU ⊢
      let u := asBytes32 p h32p
      let u32s' :=
        if u = R_in p_prev ∨ u = R_in p_seq ∨ (cache.lookup u).isSome then u32s else u :: u32s
      have htr_inv := traceSha256Strat_cache_inv isKdf toMsg p_prev p_seq H R_kdf R_in ans32₁
        cache u32s' (next (ans32₁ cache u)) hinv
      have hcacheS : ∀ x ∈ cache, x.1 = R_in x.2 ∧ x.2 ∈ S_all ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2 := fun x hx =>
        ⟨(hinv x hx).1, hS x (htr_inv.1 x hx), (hinv x hx).2.1, (hinv x hx).2.2⟩
      have hu_cond : u = R_in p_prev ∨ u = R_in p_seq ∨ (cache.lookup u).isSome ∨ u ∈ U_all := by
        by_cases hc : u = R_in p_prev ∨ u = R_in p_seq ∨ (cache.lookup u).isSome
        · rcases hc with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · have hmem : u ∈ u32s' := by
            dsimp only [u32s']; rw [ite_eq_right hc]; exact List.mem_cons_self
          exact Or.inr (Or.inr (Or.inr (hU u (htr_inv.2.2 u hmem))))
      have heq : ans32₁ cache u = ans32₂ cache u := hagree cache u hcacheS hu_cond
      change traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32₁ cache u32s' (next (ans32₁ cache u)) =
        traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32₂ cache u32s' (next (ans32₂ cache u))
      rw [← heq]
      exact ih (ans32₁ cache u) cache u32s' hS hU hinv
    · simp only [dite_eq_right h32p] at hS hU ⊢
      by_cases hk : isKdf p
      · simp only [ite_eq_left hk] at hS hU ⊢
        exact ih (R_kdf p) cache u32s hS hU hinv
      · simp only [ite_eq_right hk] at hS hU ⊢
        have hinv' : ∀ x ∈ (R_in p, p) :: cache, x.1 = R_in x.2 ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨rfl, h32p, hk⟩
          · exact hinv x hx'
        cases hp2 : p2shOfOutPre? toMsg p with
        | none =>
          simp only [hp2] at hS hU ⊢
          exact ih (R_in p) ((R_in p, p) :: cache) u32s hS hU hinv'
        | some u₁ =>
          simp only [hp2] at hS hU ⊢
          let u32s1 :=
            if u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome then u32s else u₁ :: u32s
          let u₂₁ := ans32₁ cache u₁
          let u32s'₁ :=
            if u₂₁ = R_in p_prev ∨ u₂₁ = R_in p_seq ∨ (cache.lookup u₂₁).isSome then u32s1 else u₂₁ :: u32s1
          have htr_inv := traceSha256Strat_cache_inv isKdf toMsg p_prev p_seq H R_kdf R_in ans32₁
            ((R_in p, p) :: cache) u32s'₁ (next (R_in p)) hinv'
          have hcacheS : ∀ x ∈ cache, x.1 = R_in x.2 ∧ x.2 ∈ S_all ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2 := fun x hx =>
            ⟨(hinv x hx).1, hS x (htr_inv.1 x (List.mem_cons_of_mem _ hx)), (hinv x hx).2.1, (hinv x hx).2.2⟩
          have hu1_cond : u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome ∨ u₁ ∈ U_all := by
            by_cases hc : u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome
            · rcases hc with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
            · have hmem1 : u₁ ∈ u32s1 := by
                dsimp only [u32s1]; rw [ite_eq_right hc]; exact List.mem_cons_self
              have hmem' : u₁ ∈ u32s'₁ := by
                dsimp only [u32s'₁]; split_ifs
                · exact hmem1
                · exact List.mem_cons_of_mem _ hmem1
              exact Or.inr (Or.inr (Or.inr (hU u₁ (htr_inv.2.2 u₁ hmem'))))
          have heq : ans32₁ cache u₁ = ans32₂ cache u₁ := hagree cache u₁ hcacheS hu1_cond
          change traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32₁ ((R_in p, p) :: cache) u32s'₁ (next (R_in p)) =
            traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32₂ ((R_in p, p) :: cache)
              (if ans32₂ cache u₁ = R_in p_prev ∨ ans32₂ cache u₁ = R_in p_seq ∨ (cache.lookup (ans32₂ cache u₁)).isSome
               then u32s1 else ans32₂ cache u₁ :: u32s1) (next (R_in p))
          rw [← heq]
          exact ih (R_in p) ((R_in p, p) :: cache) u32s'₁ hS hU hinv'

/-- Simulated `bip143GeneralOutputs` evaluated using `RO` on non-32-byte inputs and `resolve32`
    (on `cache`) for P2SH 32-byte `serializeTxOut o₀`, plus `hPrev` if `serializeTxOut o₀`
    happens to equal `prevoutsPre` (36 bytes). -/
def bip143GeneralOutputsSim {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (R_in RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen))
    (m : M) (toMsg : M ↪ Bip143BoundedMsg maxLen) (s : BitVec 256) (v : Fin 256) : Bytes32 :=
  let base := v.val % 32
  if base ≠ 2 ∧ base ≠ 3 then
    RO (encOutB toMsg m s)
  else if base = 3 then
    match hlist : (toMsg m).1 with
    | [] =>
      RO (encOutB toMsg m s)
    | o₀ :: _ =>
      let p₀ := toBoundedBytes (serializeTxOut o₀) (by
        have h := (toMsg m).2
        rw [hlist] at h
        simp only [serializeOutputs, List.flatMap_cons, List.length_append] at h
        omega)
      if h32p : p₀.1.val = 32 then
        let u₁ := asBytes32 p₀ h32p
        let u₂ := resolve32 h32 p_prev p_seq R_in RO hPrev hSeq cache u₁
        resolve32 h32 p_prev p_seq R_in RO hPrev hSeq cache u₂
      else if p₀ = p_prev then hPrev
      else if p₀ = p_seq then hSeq
      else RO p₀
  else
    zeroBytes32

/-- Simulated non-`SIGHASH_ALL` digest evaluated from `(R_in, RO, hPrev, hSeq, cache)`. -/
def bip143NonAllSimDigest {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (R_in RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen))
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M) (s : BitVec 256) (lt : BitVec 32) (i : Fin d) (v : Fin 256) : Fin (2 ^ 256) :=
  let oh := bip143GeneralOutputsSim h32 p_prev p_seq R_in RO hPrev hSeq cache m toMsg s v
  bytes32EquivFin256 (RO (generalSigB spec hSigBound hPrev hSeq i oh lt v))

/-- Stage-1 preimages evaluated by the honest signer for `(m, ss, μs)`. -/
def honestStage1Preimages {d E maxLen : Nat}
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hPrev hSeq : Bytes32)
    (outHashOf : BoundedBytes maxLen → Bytes32)
    (hspec : HonestSignSpec X V K M (BitVec 256) (BitVec 32) (Fin d → Scalar) G E)
    (m : M) (ss : Fin E → BitVec 256) (μs : Fin E → BitVec 32) : List (BoundedBytes maxLen) :=
  let outPres := List.ofFn (fun e : Fin E => encOutB toMsg m (hspec.saltOf ss e))
  let sigPres := (hspec.labelsOf ss μs).flatMap fun ρ =>
    List.ofFn (fun i : Fin d =>
      encSigB spec hSigBound hPrev hSeq i (outHashOf (encOutB toMsg m ρ.1)) ρ.2)
  outPres ++ sigPres

theorem honestStage1Preimages_length {d E maxLen : Nat}
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hPrev hSeq : Bytes32)
    (outHashOf : BoundedBytes maxLen → Bytes32)
    (hspec : HonestSignSpec X V K M (BitVec 256) (BitVec 32) (Fin d → Scalar) G E)
    (m : M) (ss : Fin E → BitVec 256) (μs : Fin E → BitVec 32) :
    (honestStage1Preimages spec hSigBound toMsg hPrev hSeq outHashOf hspec m ss μs).length =
      E + d * hspec.tries := by
  unfold honestStage1Preimages
  rw [List.length_append, List.length_ofFn, List.length_flatMap]
  have hmap : ∀ l : List (BitVec 256 × BitVec 32), (l.map fun _ => d).sum = d * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  simp only [List.length_ofFn]
  rw [hmap, hspec.labelsOf_length]

/-- Non-32-byte first payment output serialization (for `SIGHASH_SINGLE` stage-1 preimage tracking). -/
def singlePreOf {maxLen : Nat} (mB : Bip143BoundedMsg maxLen) : List (BoundedBytes maxLen) :=
  match hlist : mB.1 with
  | [] => []
  | o₀ :: _ =>
    let p₀ := toBoundedBytes (serializeTxOut o₀) (by
      have h := mB.2
      rw [hlist] at h
      simp only [serializeOutputs, List.flatMap_cons, List.length_append] at h
      omega)
    if p₀.1.val = 32 then [] else [p₀]

theorem singlePreOf_length_le {maxLen : Nat} (mB : Bip143BoundedMsg maxLen) :
    (singlePreOf mB).length ≤ 1 := by
  rcases mB with ⟨ms, hms⟩
  cases ms with
  | nil => simp [singlePreOf]
  | cons o₀ rest =>
    unfold singlePreOf
    dsimp only
    split_ifs <;> simp

/-- The 255 non-`SIGHASH_ALL` sighash type bytes (`Fin 256 \ {1}`), kept irreducible after its
    length and membership lemmas so Lean never expands the 256-element list during unification. -/
def nonAllHashTypes : List (Fin 256) :=
  (List.finRange 256).filter (fun v => decide (v ≠ 1))

theorem nonAllHashTypes_length_le : nonAllHashTypes.length ≤ 255 := by
  have hlt : nonAllHashTypes.length < (List.finRange 256).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨1, List.mem_finRange 1, by simp⟩
  rw [List.length_finRange] at hlt
  omega

theorem mem_nonAllHashTypes {v : Fin 256} (hv : v ≠ 1) : v ∈ nonAllHashTypes := by
  unfold nonAllHashTypes
  rw [List.mem_filter]
  exact ⟨List.mem_finRange v, decide_eq_true hv⟩

attribute [irreducible] nonAllHashTypes

/-- Stage-1 preimages evaluated by final verification (canonical `Out`, canonical `d` `Sig`,
    non-32-byte `SIGHASH_SINGLE` `serializeTxOut o₀`, and all `255 * d` non-ALL sighashes). -/
def verifyStage1Preimages {d maxLen : Nat}
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hPrev hSeq : Bytes32)
    (outHashOf : BoundedBytes maxLen → Bytes32)
    (genOutHashOf : M → BitVec 256 → Fin 256 → Bytes32)
    (m : M) (s : BitVec 256) (lt : BitVec 32) : List (BoundedBytes maxLen) :=
  let pOut := encOutB toMsg m s
  let hOut := outHashOf pOut
  let sigCan := List.ofFn (fun i : Fin d => encSigB spec hSigBound hPrev hSeq i hOut lt)
  let nonAllPres := nonAllHashTypes.flatMap fun v =>
    List.ofFn (fun i : Fin d =>
      generalSigB spec hSigBound hPrev hSeq i (genOutHashOf m s v) lt v)
  [pOut] ++ sigCan ++ singlePreOf (toMsg m) ++ nonAllPres

theorem verifyStage1Preimages_length_le {d maxLen : Nat}
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hPrev hSeq : Bytes32)
    (outHashOf : BoundedBytes maxLen → Bytes32)
    (genOutHashOf : M → BitVec 256 → Fin 256 → Bytes32)
    (m : M) (s : BitVec 256) (lt : BitVec 32) :
    (verifyStage1Preimages spec hSigBound toMsg hPrev hSeq outHashOf genOutHashOf m s lt).length ≤
      256 * d + 2 := by
  unfold verifyStage1Preimages
  simp only [List.length_append, List.length_singleton, List.length_ofFn, List.length_flatMap]
  have hsingle := singlePreOf_length_le (toMsg m)
  have hflat : ∀ l : List (Fin 256), (l.map (fun _ => d)).sum = d * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  rw [hflat]
  have hmul : d * nonAllHashTypes.length ≤ d * 255 :=
    Nat.mul_le_mul_left d nonAllHashTypes_length_le
  omega

/-- The bad stage-1 event: either an inner-digest collision among distinct stage-1 preimages
    in `S_used`, or some stage-1 inner digest `R_in p` hits a direct 32-byte target `u ∈ U_32`. -/
def badSha256 {Raw : Type} (R_in : Raw → Bytes32) (S_used : List Raw) (U_32 : List Bytes32) : Prop :=
  (∃ p₁ ∈ S_used, ∃ p₂ ∈ S_used, p₁ ≠ p₂ ∧ R_in p₁ = R_in p₂) ∨
  (∃ p ∈ S_used, ∃ u ∈ U_32, R_in p = u)

/-! ### Section 5c: Coupling (`Sha256RO → SingleRO`) & Adaptive Stage-1 `OutTree` Bound -/

theorem cacheBefore_append_of_mem {Raw : Type} [DecidableEq Raw] (p_target : Raw)
    (pre cache : List (Bytes32 × Raw)) (h : p_target ∈ cache.map Prod.snd) :
    cacheBefore p_target (pre ++ cache) = cacheBefore p_target cache := by
  induction pre with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨u, p⟩
    rw [List.cons_append, cacheBefore_cons_of_mem]
    · exact ih
    · rw [List.map_append, List.mem_append]; exact Or.inr h

theorem traceSha256Strat_cache_suffix {α : Type} {maxLen : Nat}
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_kdf R_in : BoundedBytes maxLen → Bytes32)
    (ans32 : List (Bytes32 × BoundedBytes maxLen) → Bytes32 → Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32)
    (st : SingleROStrategy X V (BoundedBytes maxLen) α) :
    ∃ pre, (traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 cache u32s st).2.1 =
      pre ++ cache := by
  induction st generalizing cache u32s with
  | done out => exact ⟨[], rfl⟩
  | hash x next ih => exact ih (H x) cache u32s
  | ro p next ih =>
    unfold traceSha256Strat
    by_cases h32p : p.1.val = 32
    · rw [dite_eq_left h32p]; exact ih _ cache _
    · rw [dite_eq_right h32p]
      by_cases hk : isKdf p
      · rw [ite_eq_left hk]; exact ih _ cache u32s
      · rw [ite_eq_right hk]
        obtain ⟨pre, hpre⟩ := ih (R_in p) ((R_in p, p) :: cache) _
        exact ⟨pre ++ [(R_in p, p)], by simpa [List.append_assoc] using hpre⟩

theorem traceSha256Strat_p2sh_recorded {α : Type} {maxLen : Nat}
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_kdf R_in : BoundedBytes maxLen → Bytes32)
    (ans32 : List (Bytes32 × BoundedBytes maxLen) → Bytes32 → Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32)
    (st : SingleROStrategy X V (BoundedBytes maxLen) α)
    (hinv : ∀ x ∈ cache, x.1 = R_in x.2 ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2)
    (m : M) (s : BitVec 256) (u₁ : Bytes32)
    (hp2sh : p2shFirstOut? toMsg m = some u₁)
    (hnot : encOutB toMsg m s ∉ cache.map Prod.snd)
    (hmem : encOutB toMsg m s ∈
      (traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 cache u32s st).2.1.map Prod.snd) :
    let tr := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 cache u32s st
    let cPre := cacheBefore (encOutB toMsg m s) tr.2.1
    (u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cPre.lookup u₁).isSome ∨ u₁ ∈ tr.2.2) ∧
    (let u₂ := ans32 cPre u₁
     u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cPre.lookup u₂).isSome ∨ u₂ ∈ tr.2.2) := by
  induction st generalizing cache u32s with
  | done out => exact absurd hmem hnot
  | hash x next ih => exact ih (H x) cache u32s hinv hnot hmem
  | ro p next ih =>
    unfold traceSha256Strat at hmem ⊢
    by_cases h32p : p.1.val = 32
    · simp only [dite_eq_left h32p] at hmem ⊢
      exact ih _ cache _ hinv hnot hmem
    · simp only [dite_eq_right h32p] at hmem ⊢
      by_cases hk : isKdf p
      · simp only [ite_eq_left hk] at hmem ⊢
        exact ih _ cache u32s hinv hnot hmem
      · simp only [ite_eq_right hk] at hmem ⊢
        have hinv' : ∀ x ∈ (R_in p, p) :: cache, x.1 = R_in x.2 ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨rfl, h32p, hk⟩
          · exact hinv x hx'
        by_cases hpeq : p = encOutB toMsg m s
        · subst hpeq
          simp only [p2shOfOutPre?_encOutB, hp2sh]
          let u32s1 :=
            if u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome then u32s else u₁ :: u32s
          let u₂ := ans32 cache u₁
          let u32s' :=
            if u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cache.lookup u₂).isSome then u32s1 else u₂ :: u32s1
          set tr' := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32
            ((R_in (encOutB toMsg m s), encOutB toMsg m s) :: cache) u32s'
            (next (R_in (encOutB toMsg m s)))
          obtain ⟨pre, hpre⟩ := traceSha256Strat_cache_suffix isKdf toMsg p_prev p_seq H R_kdf R_in ans32
            ((R_in (encOutB toMsg m s), encOutB toMsg m s) :: cache) u32s'
            (next (R_in (encOutB toMsg m s)))
          have hcPre : cacheBefore (encOutB toMsg m s) tr'.2.1 = cache := by
            rw [hpre, cacheBefore_append_of_mem _ pre _ (by simp), cacheBefore_cons_self _ _ _ hnot]
          have hmono := (traceSha256Strat_cache_inv isKdf toMsg p_prev p_seq H R_kdf R_in ans32
            ((R_in (encOutB toMsg m s), encOutB toMsg m s) :: cache) u32s'
            (next (R_in (encOutB toMsg m s))) hinv').2.2
          change (u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨
            ((cacheBefore (encOutB toMsg m s) tr'.2.1).lookup u₁).isSome ∨ u₁ ∈ tr'.2.2) ∧
            (let u₂' := ans32 (cacheBefore (encOutB toMsg m s) tr'.2.1) u₁
             u₂' = R_in p_prev ∨ u₂' = R_in p_seq ∨
               ((cacheBefore (encOutB toMsg m s) tr'.2.1).lookup u₂').isSome ∨ u₂' ∈ tr'.2.2)
          rw [hcPre]
          constructor
          · by_cases hc1 : u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome
            · rcases hc1 with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
            · have hm1 : u₁ ∈ u32s1 := by dsimp only [u32s1]; rw [ite_eq_right hc1]; exact List.mem_cons_self
              have hm' : u₁ ∈ u32s' := by
                dsimp only [u32s']; split_ifs
                · exact hm1
                · exact List.mem_cons_of_mem _ hm1
              exact Or.inr (Or.inr (Or.inr (hmono u₁ hm')))
          · by_cases hc2 : u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cache.lookup u₂).isSome
            · rcases hc2 with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
            · have hm' : u₂ ∈ u32s' := by dsimp only [u32s']; rw [ite_eq_right hc2]; exact List.mem_cons_self
              exact Or.inr (Or.inr (Or.inr (hmono u₂ hm')))
        · have hnot' : encOutB toMsg m s ∉ ((R_in p, p) :: cache).map Prod.snd := by
            simp only [List.map_cons, List.mem_cons, not_or]
            exact ⟨fun h => hpeq h.symm, hnot⟩
          exact ih (R_in p) ((R_in p, p) :: cache) _ hinv' hnot' hmem

/-- Core agreement under `swapOuter` outside `badSha256`: `hPrev'`, `hSeq'`, stage-1 `RO'`,
    and `resolve32` all match `R_out` exactly. -/
theorem resolve32_eq_of_swapOuter {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (p_prev p_seq : BoundedBytes maxLen)
    (R_kdf R_in RO_s1 : BoundedBytes maxLen → Bytes32)
    (R_out : Bytes32 → Bytes32) (hPrev hSeq : Bytes32)
    (S : List (BoundedBytes maxLen)) (U : List Bytes32)
    (hnb : ¬ badSha256 R_in S U) :
    let ω' := swapOuter R_in p_prev p_seq S (R_out, RO_s1, hPrev, hSeq)
    let RO' := combine3 isKdf R_kdf ω'.2.1 ω'.1
    ω'.2.2.1 = R_out (R_in p_prev) ∧
    ω'.2.2.2 = R_out (R_in p_seq) ∧
    (∀ p ∈ S, p ≠ p_prev → p ≠ p_seq → p.1.val ≠ 32 → ¬ isKdf p → RO' p = R_out (R_in p)) ∧
    (∀ c (u : Bytes32),
      (∀ x ∈ c, x.1 = R_in x.2 ∧ x.2 ∈ S ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2) →
      (u = R_in p_prev ∨ u = R_in p_seq ∨ (c.lookup u).isSome ∨ u ∈ U) →
      resolve32 h32 p_prev p_seq R_in RO' ω'.2.2.1 ω'.2.2.2 c u = R_out u) := by
  classical
  have hnoHit : ∀ p ∈ S, ∀ u ∈ U, R_in p ≠ u := fun p hp u hu heq =>
    hnb (Or.inr ⟨p, hp, u, hu, heq⟩)
  dsimp only
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro p hpS hnp hns h32p hk
    rw [combine3_stage1 isKdf _ _ _ p h32p hk]
    dsimp only [swapOuter]
    rw [ite_eq_left ⟨hpS, hnp, hns⟩]
  · intro c u hc hu
    unfold resolve32
    by_cases h1 : u = R_in p_prev
    · rw [ite_eq_left h1, h1]; rfl
    · rw [ite_eq_right h1]
      by_cases h2 : u = R_in p_seq
      · rw [ite_eq_left h2, h2]; rfl
      · rw [ite_eq_right h2]
        cases hlu : c.lookup u with
        | some p =>
          dsimp only
          have hmem : (u, p) ∈ c := mem_of_lookup_eq_some hlu
          obtain ⟨hu_eq, hpS, h32p, hk⟩ := hc (u, p) hmem
          have hnp : p ≠ p_prev := fun h => h1 (hu_eq.trans (congrArg R_in h))
          have hns : p ≠ p_seq := fun h => h2 (hu_eq.trans (congrArg R_in h))
          rw [combine3_stage1 isKdf _ _ _ p h32p hk]
          dsimp only [swapOuter]
          rw [ite_eq_left ⟨hpS, hnp, hns⟩, ← hu_eq]
        | none =>
          dsimp only
          have huU : u ∈ U := by
            rcases hu with h | h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · simp [hlu] at h
            · exact h
          rw [combine3_embed32 h32 isKdf _ _ _ u]
          dsimp only [swapOuter]
          rw [ite_eq_right h1, ite_eq_right h2]
          have hno : ¬ ∃ p ∈ S, p ≠ p_prev ∧ p ≠ p_seq ∧ R_in p = u := by
            rintro ⟨p, hpS, _, _, hru⟩
            exact hnoHit p hpS u huU hru
          rw [dite_eq_right hno]

/-- Agreement of `bip143GeneralOutputsSim` and `bip143GeneralOutputsSha256d` under `swapOuter`
    outside `badSha256`. -/
theorem bip143GeneralOutputsSim_eq_sha256d {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (hPrev32 : p_prev.1.val ≠ 32) (hSeq32 : p_seq.1.val ≠ 32)
    (hPrevNotKdf : ¬ isKdf p_prev) (hSeqNotKdf : ¬ isKdf p_seq)
    (hOutNotKdf : ∀ m s, ¬ isKdf (encOutB toMsg m s))
    (hSingleNotKdf : ∀ m p, p ∈ singlePreOf (toMsg m) → ¬ isKdf p)
    (R_kdf R_in RO_s1 : BoundedBytes maxLen → Bytes32)
    (R_out : Bytes32 → Bytes32) (hPrev hSeq : Bytes32)
    (S : List (BoundedBytes maxLen)) (U : List Bytes32)
    (hp_prev_len : p_prev.1.val = 36) (hp_seq_len : p_seq.1.val = 4)
    (hnb : ¬ badSha256 R_in S U)
    (m : M) (s : BitVec 256) (cPre : List (Bytes32 × BoundedBytes maxLen))
    (hcPre : ∀ x ∈ cPre, x.1 = R_in x.2 ∧ x.2 ∈ S ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2)
    (hOutS : encOutB toMsg m s ∈ S)
    (hSingleS : ∀ p ∈ singlePreOf (toMsg m), p ∈ S)
    (hp2shCov : ∀ u₁, p2shFirstOut? toMsg m = some u₁ →
      (u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cPre.lookup u₁).isSome ∨ u₁ ∈ U) ∧
      (R_out u₁ = R_in p_prev ∨ R_out u₁ = R_in p_seq ∨ (cPre.lookup (R_out u₁)).isSome ∨ R_out u₁ ∈ U))
    (v : Fin 256) :
    let ω' := swapOuter R_in p_prev p_seq S (R_out, RO_s1, hPrev, hSeq)
    let RO' := combine3 isKdf R_kdf ω'.2.1 ω'.1
    let R := combine3 isKdf R_kdf R_in R_out
    bip143GeneralOutputsSim h32 p_prev p_seq R_in RO' ω'.2.2.1 ω'.2.2.2 cPre m toMsg s v =
      bip143GeneralOutputsSha256d h32 R (toMsg m) (bytes32EquivBitVec256.symm s) v := by
  dsimp only
  obtain ⟨hhPrev, hhSeq, hROstage1, hres32⟩ :=
    resolve32_eq_of_swapOuter h32 isKdf p_prev p_seq R_kdf R_in RO_s1 R_out hPrev hSeq S U hnb
  have hout_eq : combine3 isKdf R_kdf (swapOuter R_in p_prev p_seq S (R_out, RO_s1, hPrev, hSeq)).2.1
      (swapOuter R_in p_prev p_seq S (R_out, RO_s1, hPrev, hSeq)).1 (encOutB toMsg m s) =
      sha256d h32 (combine3 isKdf R_kdf R_in R_out) (encOutB toMsg m s) := by
    have hlen := encOutB_len_ge toMsg m s
    have h32o : (encOutB toMsg m s).1.val ≠ 32 := by omega
    have hnp : encOutB toMsg m s ≠ p_prev := fun h => by rw [h] at hlen; omega
    have hns : encOutB toMsg m s ≠ p_seq := fun h => by rw [h] at hlen; omega
    rw [hROstage1 _ hOutS hnp hns h32o (hOutNotKdf m s),
        sha256d_combine3_stage1 h32 isKdf R_kdf R_in R_out _ h32o (hOutNotKdf m s)]
  unfold bip143GeneralOutputsSim bip143GeneralOutputsSha256d
  dsimp only
  split_ifs with hbase h3
  · exact hout_eq
  · split
    · rename_i htm
      have htb_congr : ∀ {bs₁ bs₂ : List UInt8} (h₁ : bs₁.length ≤ maxLen) (h₂ : bs₂.length ≤ maxLen),
          bs₁ = bs₂ → toBoundedBytes bs₁ h₁ = toBoundedBytes bs₂ h₂ := by
        rintro _ _ _ _ rfl; rfl
      have heq_out : toBoundedBytes (bip143EncodeOut ([], bytes32EquivBitVec256.symm s)) (by
          have h := (toMsg m).2; rw [htm] at h
          simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h) =
          encOutB toMsg m s :=
        htb_congr _ _ (by simp [htm])
      exact hout_eq.trans (congrArg (sha256d h32 (combine3 isKdf R_kdf R_in R_out)) heq_out.symm)
    · rename_i o₀ rest htm
      let p₀ : BoundedBytes maxLen := toBoundedBytes (serializeTxOut o₀) (by
        have h := (toMsg m).2
        rw [htm] at h
        simp only [serializeOutputs, List.flatMap_cons, List.length_append] at h
        omega)
      change (if h32p : p₀.1.val = 32 then
          let u₁ := asBytes32 p₀ h32p
          let u₂ := resolve32 h32 p_prev p_seq R_in _ _ _ cPre u₁
          resolve32 h32 p_prev p_seq R_in _ _ _ cPre u₂
        else if p₀ = p_prev then _
        else if p₀ = p_seq then _
        else _) = sha256d h32 (combine3 isKdf R_kdf R_in R_out) p₀
      by_cases h32p : p₀.1.val = 32
      · rw [dite_eq_left h32p]
        have hp2sh : p2shFirstOut? toMsg m = some (asBytes32 p₀ h32p) := by
          unfold p2shFirstOut?
          rw [htm]
          dsimp only
          have hblen : (serializeTxOut o₀).length = 32 := h32p
          rw [dite_eq_left hblen]
          rfl
        obtain ⟨hu1, hu2⟩ := hp2shCov (asBytes32 p₀ h32p) hp2sh
        dsimp only
        have hr1 : resolve32 h32 p_prev p_seq R_in
            (combine3 isKdf R_kdf (swapOuter R_in p_prev p_seq S (R_out, RO_s1, hPrev, hSeq)).2.1
              (swapOuter R_in p_prev p_seq S (R_out, RO_s1, hPrev, hSeq)).1)
            (swapOuter R_in p_prev p_seq S (R_out, RO_s1, hPrev, hSeq)).2.2.1
            (swapOuter R_in p_prev p_seq S (R_out, RO_s1, hPrev, hSeq)).2.2.2 cPre (asBytes32 p₀ h32p) =
            R_out (asBytes32 p₀ h32p) :=
          hres32 cPre (asBytes32 p₀ h32p) hcPre hu1
        rw [hr1]
        have hr2 := hres32 cPre (R_out (asBytes32 p₀ h32p)) hcPre hu2
        rw [hr2]
        have h32val : combine3 isKdf R_kdf R_in R_out p₀ = R_out (asBytes32 p₀ h32p) := by
          unfold combine3; rw [dite_eq_left h32p]
        unfold sha256d
        rw [h32val, combine3_embed32 h32 isKdf R_kdf R_in R_out]
      · rw [dite_eq_right h32p]
        by_cases hp1 : p₀ = p_prev
        · rw [ite_eq_left hp1, hhPrev, hp1,
              sha256d_combine3_stage1 h32 isKdf R_kdf R_in R_out p_prev hPrev32 hPrevNotKdf]
        · rw [ite_eq_right hp1]
          by_cases hp2 : p₀ = p_seq
          · rw [ite_eq_left hp2, hhSeq, hp2,
                sha256d_combine3_stage1 h32 isKdf R_kdf R_in R_out p_seq hSeq32 hSeqNotKdf]
          · rw [ite_eq_right hp2]
            have hp0_mem : p₀ ∈ singlePreOf (toMsg m) := by
              unfold singlePreOf
              split
              · rename_i hnil; rw [htm] at hnil; cases hnil
              · rename_i o'' rest'' hcons'
                have ho' : o'' = o₀ := by rw [htm] at hcons'; exact (List.cons.inj hcons').1.symm
                subst ho'
                dsimp only
                rw [ite_eq_right h32p]
                exact List.mem_cons_self
            rw [hROstage1 p₀ (hSingleS p₀ hp0_mem) hp1 hp2 h32p (hSingleNotKdf m p₀ hp0_mem),
                sha256d_combine3_stage1 h32 isKdf R_kdf R_in R_out p₀ h32p (hSingleNotKdf m p₀ hp0_mem)]
  · rfl

/-! ### Adaptive Stage-1 `Sha256OutTree` Bound on `badSha256` -/

/-- Local 32-byte resolver used inside `buildStratOutTree` (parameterized by `u_prev, u_seq`
    instead of `R_in`). Matches `resolve32` definitionally when `u_prev = R_in p_prev` and
    `u_seq = R_in p_seq`. -/
def resolve32Local {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq u_prev u_seq : Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u : Bytes32) : Bytes32 :=
  if u = u_prev then hPrev
  else if u = u_seq then hSeq
  else match cache.lookup u with
    | some p => RO p
    | none => RO (embed32 h32 u)

/-- Non-repeating `Sha256OutTree` querying a fixed list `ps` of stage-1 preimages, checking each
    fresh output against `seenVals ++ u32s`. -/
def queryInList {D A : Type} [DecidableEq D]
    (u32s : List A) (seen : List D) (seenVals : List A) :
    List D → Sha256OutTree D A
  | [] => .done
  | p :: rest =>
    if p ∈ seen then queryInList u32s seen seenVals rest
    else .query p (seenVals ++ u32s) fun u =>
      queryInList u32s (p :: seen) (u :: seenVals) rest

theorem queryInList_fresh {D A : Type} [DecidableEq D]
    (u32s : List A) (seen : List D) (seenVals : List A) (ps : List D) :
    (queryInList u32s seen seenVals ps).Fresh seen := by
  induction ps generalizing seen seenVals with
  | nil => trivial
  | cons p rest ih =>
    unfold queryInList
    split_ifs with h
    · exact ih seen seenVals
    · exact ⟨h, fun u => ih (p :: seen) (u :: seenVals)⟩

theorem queryInList_bounded {D A : Type} [DecidableEq D]
    (u32s : List A) (seen : List D) (seenVals : List A) (ps : List D)
    (extra : Nat) (hprev : seenVals.length = seen.length) (hu : u32s.length ≤ extra) :
    (queryInList u32s seen seenVals ps).Bounded seen.length ps.length extra := by
  induction ps generalizing seen seenVals with
  | nil => trivial
  | cons p rest ih =>
    unfold queryInList
    split_ifs with h
    · exact Sha256OutTree.bounded_mono (Nat.le_succ _) (ih seen seenVals hprev)
    · refine ⟨Nat.succ_pos _, ?_, fun u => ?_⟩
      · rw [List.length_append, hprev]; omega
      · simpa only [List.length_cons, Nat.add_sub_cancel] using
          ih (p :: seen) (u :: seenVals) (by simp [hprev])

/-- Pairwise collision predicate on an association list `seenMap : List (D × A)`. -/
def hasCollMap {D A : Type} (seenMap : List (D × A)) : Prop :=
  ∃ x ∈ seenMap, ∃ y ∈ seenMap, x.1 ≠ y.1 ∧ x.2 = y.2

theorem queryInList_hits_of_bad {D : Type} [DecidableEq D]
    (R_in : D → Bytes32) (u32s : List Bytes32)
    (seenMap : List (D × Bytes32)) (ps : List D)
    (hmap : ∀ x ∈ seenMap, x.2 = R_in x.1)
    (huDisj : ∀ u ∈ u32s, ∀ x ∈ seenMap, x.2 ≠ u)
    (hbad : badSha256 R_in (seenMap.map Prod.fst ++ ps) u32s) :
    hasCollMap seenMap ∨ (queryInList u32s (seenMap.map Prod.fst) (seenMap.map Prod.snd) ps).hits R_in := by
  induction ps generalizing seenMap with
  | nil =>
    rw [List.append_nil] at hbad
    rcases hbad with ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩ | ⟨p, hp, u, hu, heq⟩
    · left
      obtain ⟨⟨a₁, b₁⟩, hm₁, rfl⟩ := List.mem_map.mp hp₁
      obtain ⟨⟨a₂, b₂⟩, hm₂, rfl⟩ := List.mem_map.mp hp₂
      exact ⟨(a₁, b₁), hm₁, (a₂, b₂), hm₂, hne, by rw [hmap _ hm₁, hmap _ hm₂, heq]⟩
    · obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp hp
      exact absurd ((hmap _ hm).trans heq) (huDisj u hu _ hm)
  | cons p rest ih =>
    unfold queryInList
    by_cases hp : p ∈ seenMap.map Prod.fst
    · rw [ite_eq_left hp]
      have hbad' : badSha256 R_in (seenMap.map Prod.fst ++ rest) u32s := by
        have hsub : ∀ q ∈ seenMap.map Prod.fst ++ p :: rest, q ∈ seenMap.map Prod.fst ++ rest := by
          intro q hq
          rw [List.mem_append, List.mem_cons] at hq
          rw [List.mem_append]
          rcases hq with h | rfl | h
          · exact Or.inl h
          · exact Or.inl hp
          · exact Or.inr h
        rcases hbad with ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩ | ⟨q, hq, u, hu, heq⟩
        · exact Or.inl ⟨p₁, hsub p₁ hp₁, p₂, hsub p₂ hp₂, hne, heq⟩
        · exact Or.inr ⟨q, hsub q hq, u, hu, heq⟩
      exact ih seenMap hmap huDisj hbad'
    · rw [ite_eq_right hp]
      by_cases hhit : R_in p ∈ seenMap.map Prod.snd ++ u32s
      · exact Or.inr (Or.inl hhit)
      · rw [List.mem_append, not_or] at hhit
        have hmap' : ∀ x ∈ (p, R_in p) :: seenMap, x.2 = R_in x.1 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · exact hmap x hx'
        have huDisj' : ∀ u ∈ u32s, ∀ x ∈ (p, R_in p) :: seenMap, x.2 ≠ u := by
          intro u hu x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · intro heq; dsimp only at heq; exact hhit.2 (heq ▸ hu)
          · exact huDisj u hu x hx'
        have hbad' : badSha256 R_in (((p, R_in p) :: seenMap).map Prod.fst ++ rest) u32s := by
          have hsub : ∀ q ∈ seenMap.map Prod.fst ++ p :: rest,
              q ∈ ((p, R_in p) :: seenMap).map Prod.fst ++ rest := by
            intro q hq
            simp only [List.map_cons, List.mem_append, List.mem_cons] at hq ⊢
            rcases hq with h | rfl | h
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr h
          rcases hbad with ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩ | ⟨q, hq, u, hu, heq⟩
          · exact Or.inl ⟨p₁, hsub p₁ hp₁, p₂, hsub p₂ hp₂, hne, heq⟩
          · exact Or.inr ⟨q, hsub q hq, u, hu, heq⟩
        rcases ih ((p, R_in p) :: seenMap) hmap' huDisj' hbad' with hcoll | hnext
        · rcases hcoll with ⟨x, hx, y, hy, hne, heq⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact absurd rfl hne
            · exfalso; dsimp only at heq; exact hhit.1 (heq ▸ List.mem_map_of_mem (f := Prod.snd) hy')
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exfalso; dsimp only at heq; exact hhit.1 (heq.symm ▸ List.mem_map_of_mem (f := Prod.snd) hx')
            · exact Or.inl ⟨x, hx', y, hy', hne, heq⟩
        · exact Or.inr (Or.inr hnext)

/-- Adaptive `Sha256OutTree` simulating `traceSha256Strat` against `(RO, hPrev, hSeq)` without
    access to `R_in` (querying `R_in` lazily on each fresh stage-1 preimage `p`). -/
noncomputable def buildStratOutTree {α : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (H : X → V) (R_kdf RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq u_prev u_seq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → List Bytes32 →
      List (BoundedBytes maxLen × Bytes32) → Sha256OutTree (BoundedBytes maxLen) Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen))
    (u32s : List Bytes32)
    (seenMap : List (BoundedBytes maxLen × Bytes32)) :
    SingleROStrategy X V (BoundedBytes maxLen) α →
    Sha256OutTree (BoundedBytes maxLen) Bytes32
  | .done out => leaf out cache u32s seenMap
  | .hash x next =>
    buildStratOutTree h32 isKdf toMsg H R_kdf RO hPrev hSeq u_prev u_seq leaf
      cache u32s seenMap (next (H x))
  | .ro p next =>
    if h32p : p.1.val = 32 then
      let u := asBytes32 p h32p
      let u32s' :=
        if u = u_prev ∨ u = u_seq ∨ (cache.lookup u).isSome then u32s else u :: u32s
      let d := resolve32Local h32 RO hPrev hSeq u_prev u_seq cache u
      buildStratOutTree h32 isKdf toMsg H R_kdf RO hPrev hSeq u_prev u_seq leaf
        cache u32s' seenMap (next d)
    else if isKdf p then
      buildStratOutTree h32 isKdf toMsg H R_kdf RO hPrev hSeq u_prev u_seq leaf
        cache u32s seenMap (next (R_kdf p))
    else
      let u32s' :=
        match p2shOfOutPre? toMsg p with
        | none => u32s
        | some u₁ =>
          let u32s1 :=
            if u₁ = u_prev ∨ u₁ = u_seq ∨ (cache.lookup u₁).isSome then u32s else u₁ :: u32s
          let u₂ := resolve32Local h32 RO hPrev hSeq u_prev u_seq cache u₁
          if u₂ = u_prev ∨ u₂ = u_seq ∨ (cache.lookup u₂).isSome then u32s1 else u₂ :: u32s1
      match seenMap.lookup p with
      | some u =>
        buildStratOutTree h32 isKdf toMsg H R_kdf RO hPrev hSeq u_prev u_seq leaf
          ((u, p) :: cache) u32s' seenMap (next u)
      | none =>
        .query p (seenMap.map Prod.snd ++ u32s') fun u =>
          buildStratOutTree h32 isKdf toMsg H R_kdf RO hPrev hSeq u_prev u_seq leaf
            ((u, p) :: cache) u32s' ((p, u) :: seenMap) (next u)

theorem buildStratOutTree_fresh {α : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (H : X → V) (R_kdf RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq u_prev u_seq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → List Bytes32 →
      List (BoundedBytes maxLen × Bytes32) → Sha256OutTree (BoundedBytes maxLen) Bytes32)
    (hleaf : ∀ out cache u32s seenMap, (leaf out cache u32s seenMap).Fresh (seenMap.map Prod.fst))
    (cache : List (Bytes32 × BoundedBytes maxLen))
    (u32s : List Bytes32)
    (seenMap : List (BoundedBytes maxLen × Bytes32))
    (st : SingleROStrategy X V (BoundedBytes maxLen) α) :
    (buildStratOutTree h32 isKdf toMsg H R_kdf RO hPrev hSeq u_prev u_seq leaf
      cache u32s seenMap st).Fresh (seenMap.map Prod.fst) := by
  induction st generalizing cache u32s seenMap with
  | done out => exact hleaf out cache u32s seenMap
  | hash x next ih => exact ih (H x) cache u32s seenMap
  | ro p next ih =>
    unfold buildStratOutTree
    split_ifs with h32p hk
    · exact ih _ cache _ seenMap
    · exact ih _ cache u32s seenMap
    · dsimp only
      cases hlu : seenMap.lookup p with
      | some u => exact ih u ((u, p) :: cache) _ seenMap
      | none =>
        refine ⟨not_mem_fst_of_lookup_eq_none hlu, fun u => ?_⟩
        simpa only [List.map_cons] using ih u ((u, p) :: cache) _ ((p, u) :: seenMap)

theorem buildStratOutTree_bounded {α : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (H : X → V) (R_kdf RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq u_prev u_seq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → List Bytes32 →
      List (BoundedBytes maxLen × Bytes32) → Sha256OutTree (BoundedBytes maxLen) Bytes32)
    (leafQ : α → Nat → Prop) (remTail extra : Nat)
    (hleaf : ∀ out cache u32s seenMap q, leafQ out q → u32s.length + 2 * q + 2 ≤ extra →
      (leaf out cache u32s seenMap).Bounded seenMap.length (q + remTail) extra)
    {st : SingleROStrategy X V (BoundedBytes maxLen) α} {q : Nat}
    (hbud : st.PredROWithin (fun _ => True) leafQ q)
    (cache : List (Bytes32 × BoundedBytes maxLen))
    (u32s : List Bytes32)
    (seenMap : List (BoundedBytes maxLen × Bytes32))
    (hu : u32s.length + 2 * q + 2 ≤ extra) :
    (buildStratOutTree h32 isKdf toMsg H R_kdf RO hPrev hSeq u_prev u_seq leaf
      cache u32s seenMap st).Bounded seenMap.length (q + remTail) extra := by
  induction hbud generalizing cache u32s seenMap with
  | done out q hl => exact hleaf out cache u32s seenMap q hl hu
  | hash x next q _ ih => exact ih (H x) cache u32s seenMap hu
  | roHit p next q _ _ ih =>
    unfold buildStratOutTree
    by_cases h32p : p.1.val = 32
    · rw [dite_eq_left h32p]
      dsimp only
      have hu' : (if asBytes32 p h32p = u_prev ∨ asBytes32 p h32p = u_seq ∨
            (cache.lookup (asBytes32 p h32p)).isSome then u32s else asBytes32 p h32p :: u32s).length +
            2 * q + 2 ≤ extra := by
        split_ifs <;> (try simp only [List.length_cons]) <;> omega
      exact Sha256OutTree.bounded_mono (by omega) (ih _ cache _ seenMap hu')
    · rw [dite_eq_right h32p]
      by_cases hk : isKdf p
      · rw [ite_eq_left hk]
        exact Sha256OutTree.bounded_mono (by omega) (ih _ cache u32s seenMap (by omega))
      · rw [ite_eq_right hk]
        dsimp only
        let u32s' :=
          match p2shOfOutPre? toMsg p with
          | none => u32s
          | some u₁ =>
            let u32s1 :=
              if u₁ = u_prev ∨ u₁ = u_seq ∨ (cache.lookup u₁).isSome then u32s else u₁ :: u32s
            let u₂ := resolve32Local h32 RO hPrev hSeq u_prev u_seq cache u₁
            if u₂ = u_prev ∨ u₂ = u_seq ∨ (cache.lookup u₂).isSome then u32s1 else u₂ :: u32s1
        have hu' : u32s'.length + 2 * q + 2 ≤ extra := by
          dsimp only [u32s']
          cases hp2 : p2shOfOutPre? toMsg p with
          | none => dsimp only; omega
          | some u₁ =>
            dsimp only
            split_ifs <;> (try simp only [List.length_cons]) <;> omega
        cases seenMap.lookup p with
        | some u =>
          exact Sha256OutTree.bounded_mono (by omega) (ih u ((u, p) :: cache) u32s' seenMap hu')
        | none =>
          refine ⟨by omega, ?_, fun u => ?_⟩
          · change (List.map Prod.snd seenMap ++ u32s').length ≤ seenMap.length + extra
            rw [List.length_append, List.length_map]; omega
          · have hsub : q + 1 + remTail - 1 = q + remTail := by omega
            rw [hsub]
            simpa only [List.length_cons] using ih u ((u, p) :: cache) u32s' ((p, u) :: seenMap) hu'
  | roMiss _ _ _ hnp _ _ => exact absurd trivial hnp

theorem buildStratOutTree_hits {α : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_kdf R_in RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → List Bytes32 →
      List (BoundedBytes maxLen × Bytes32) → Sha256OutTree (BoundedBytes maxLen) Bytes32)
    (P_leaf : α → List (Bytes32 × BoundedBytes maxLen) → List Bytes32 → Prop)
    (hleaf : ∀ out cache u32s seenMap,
      (∀ x ∈ seenMap, x.2 = R_in x.1) →
      (∀ u ∈ u32s, ∀ x ∈ seenMap, x.2 ≠ u) →
      (∀ x ∈ cache, x.2 ∈ seenMap.map Prod.fst ∧ x.1 = R_in x.2) →
      (∀ x ∈ seenMap, x.1 = p_prev ∨ x.1 = p_seq ∨ x.1 ∈ cache.map Prod.snd) →
      p_prev ∈ seenMap.map Prod.fst → p_seq ∈ seenMap.map Prod.fst →
      P_leaf out cache u32s →
      hasCollMap seenMap ∨ (leaf out cache u32s seenMap).hits R_in)
    (cache : List (Bytes32 × BoundedBytes maxLen))
    (u32s : List Bytes32)
    (seenMap : List (BoundedBytes maxLen × Bytes32))
    (st : SingleROStrategy X V (BoundedBytes maxLen) α)
    (hmap : ∀ x ∈ seenMap, x.2 = R_in x.1)
    (huDisj : ∀ u ∈ u32s, ∀ x ∈ seenMap, x.2 ≠ u)
    (hcIn : ∀ x ∈ cache, x.2 ∈ seenMap.map Prod.fst ∧ x.1 = R_in x.2)
    (hseenSub : ∀ x ∈ seenMap, x.1 = p_prev ∨ x.1 = p_seq ∨ x.1 ∈ cache.map Prod.snd)
    (hpPrev : p_prev ∈ seenMap.map Prod.fst) (hpSeq : p_seq ∈ seenMap.map Prod.fst)
    (hP : let tr := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
            (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) cache u32s st
          P_leaf tr.1 tr.2.1 tr.2.2) :
    hasCollMap seenMap ∨
      (buildStratOutTree h32 isKdf toMsg H R_kdf RO hPrev hSeq (R_in p_prev) (R_in p_seq) leaf
        cache u32s seenMap st).hits R_in := by
  induction st generalizing cache u32s seenMap with
  | done out => exact hleaf out cache u32s seenMap hmap huDisj hcIn hseenSub hpPrev hpSeq hP
  | hash x next ih => exact ih (H x) cache u32s seenMap hmap huDisj hcIn hseenSub hpPrev hpSeq hP
  | ro p next ih =>
    -- Helper: if `u ≠ R_in p_prev`, `u ≠ R_in p_seq`, and `(cache.lookup u).isSome = false`,
    -- then `u` is disjoint from `seenMap.map Prod.snd`.
    have hdisj_of_miss : ∀ u : Bytes32,
        ¬ (u = R_in p_prev ∨ u = R_in p_seq ∨ (cache.lookup u).isSome) →
        ∀ x ∈ seenMap, x.2 ≠ u := by
      intro u hmiss x hx heq
      have h1 : u ≠ R_in p_prev := fun h => hmiss (Or.inl h)
      have h2 : u ≠ R_in p_seq := fun h => hmiss (Or.inr (Or.inl h))
      have h3 : cache.lookup u = none := by
        cases hlu : cache.lookup u with
        | none => rfl
        | some _ => exfalso; exact hmiss (Or.inr (Or.inr (by simp [hlu])))
      have hnfst := not_mem_fst_of_lookup_eq_none h3
      have hrx : R_in x.1 = u := (hmap x hx).symm.trans heq
      rcases hseenSub x hx with hxp | hxs | hxc
      · exact h1 (by rw [← hrx, hxp])
      · exact h2 (by rw [← hrx, hxs])
      · obtain ⟨⟨u', p'⟩, hmem, hp'⟩ := List.mem_map.mp hxc
        dsimp only at hp'
        have hu' : u' = u := (hcIn _ hmem).2.trans (by rw [hp', hrx])
        exact hnfst (hu' ▸ List.mem_map_of_mem (f := Prod.fst) hmem)
    have hresEq : ∀ c u, resolve32Local h32 RO hPrev hSeq (R_in p_prev) (R_in p_seq) c u =
        resolve32 h32 p_prev p_seq R_in RO hPrev hSeq c u := fun _ _ => rfl
    unfold buildStratOutTree
    unfold traceSha256Strat at hP
    by_cases h32p : p.1.val = 32
    · rw [dite_eq_left h32p]
      simp only [dite_eq_left h32p] at hP
      dsimp only
      let u := asBytes32 p h32p
      let u32s' := if u = R_in p_prev ∨ u = R_in p_seq ∨ (cache.lookup u).isSome then u32s else u :: u32s
      have huDisj' : ∀ v ∈ u32s', ∀ x ∈ seenMap, x.2 ≠ v := by
        intro v hv x hx
        dsimp only [u32s'] at hv
        by_cases hc : u = R_in p_prev ∨ u = R_in p_seq ∨ (cache.lookup u).isSome
        · rw [ite_eq_left hc] at hv; exact huDisj v hv x hx
        · rw [ite_eq_right hc] at hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact hdisj_of_miss u hc x hx
          · exact huDisj v hv' x hx
      rw [hresEq]
      exact ih _ cache u32s' seenMap hmap huDisj' hcIn hseenSub hpPrev hpSeq hP
    · rw [dite_eq_right h32p]
      simp only [dite_eq_right h32p] at hP
      by_cases hk : isKdf p
      · rw [ite_eq_left hk]
        simp only [ite_eq_left hk] at hP
        exact ih _ cache u32s seenMap hmap huDisj hcIn hseenSub hpPrev hpSeq hP
      · rw [ite_eq_right hk]
        simp only [ite_eq_right hk] at hP
        dsimp only
        let u32s' :=
          match p2shOfOutPre? toMsg p with
          | none => u32s
          | some u₁ =>
            let u32s1 :=
              if u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome then u32s else u₁ :: u32s
            let u₂ := resolve32 h32 p_prev p_seq R_in RO hPrev hSeq cache u₁
            if u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cache.lookup u₂).isSome then u32s1 else u₂ :: u32s1
        have huDisj' : ∀ v ∈ u32s', ∀ x ∈ seenMap, x.2 ≠ v := by
          intro v hv x hx
          dsimp only [u32s'] at hv
          cases hp2 : p2shOfOutPre? toMsg p with
          | none => rw [hp2] at hv; exact huDisj v hv x hx
          | some u₁ =>
            rw [hp2] at hv
            dsimp only at hv
            let u32s1 :=
              if u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome then u32s else u₁ :: u32s
            have huDisj1 : ∀ w ∈ u32s1, ∀ y ∈ seenMap, y.2 ≠ w := by
              intro w hw y hy
              dsimp only [u32s1] at hw
              by_cases hc1 : u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome
              · rw [ite_eq_left hc1] at hw; exact huDisj w hw y hy
              · rw [ite_eq_right hc1] at hw
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact hdisj_of_miss w hc1 y hy
                · exact huDisj w hw' y hy
            let u₂ := resolve32 h32 p_prev p_seq R_in RO hPrev hSeq cache u₁
            by_cases hc2 : u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cache.lookup u₂).isSome
            · rw [ite_eq_left hc2] at hv; exact huDisj1 v hv x hx
            · rw [ite_eq_right hc2] at hv
              rcases List.mem_cons.mp hv with hEq | hv'
              · rw [hEq]; exact hdisj_of_miss u₂ hc2 x hx
              · exact huDisj1 v hv' x hx
        cases hlu : seenMap.lookup p with
        | some u =>
          have hmem : (p, u) ∈ seenMap := mem_of_lookup_eq_some hlu
          have hu_eq : u = R_in p := hmap (p, u) hmem
          subst hu_eq
          have hcIn' : ∀ x ∈ (R_in p, p) :: cache, x.2 ∈ seenMap.map Prod.fst ∧ x.1 = R_in x.2 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨List.mem_map_of_mem (f := Prod.fst) hmem, rfl⟩
            · exact hcIn x hx'
          have hseenSub' : ∀ x ∈ seenMap, x.1 = p_prev ∨ x.1 = p_seq ∨
              x.1 ∈ ((R_in p, p) :: cache).map Prod.snd := by
            intro x hx
            rcases hseenSub x hx with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h))
          exact ih (R_in p) ((R_in p, p) :: cache) u32s' seenMap hmap huDisj' hcIn' hseenSub'
            hpPrev hpSeq hP
        | none =>
          by_cases hhit : R_in p ∈ seenMap.map Prod.snd ++ u32s'
          · exact Or.inr (Or.inl hhit)
          · rw [List.mem_append, not_or] at hhit
            have hmap' : ∀ x ∈ (p, R_in p) :: seenMap, x.2 = R_in x.1 := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · rfl
              · exact hmap x hx'
            have huDisj'' : ∀ v ∈ u32s', ∀ x ∈ (p, R_in p) :: seenMap, x.2 ≠ v := by
              intro v hv x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · intro heq; dsimp only at heq; exact hhit.2 (heq ▸ hv)
              · exact huDisj' v hv x hx'
            have hcIn' : ∀ x ∈ (R_in p, p) :: cache,
                x.2 ∈ ((p, R_in p) :: seenMap).map Prod.fst ∧ x.1 = R_in x.2 := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨by simp, rfl⟩
              · exact ⟨List.mem_cons_of_mem _ (hcIn x hx').1, (hcIn x hx').2⟩
            have hseenSub' : ∀ x ∈ (p, R_in p) :: seenMap,
                x.1 = p_prev ∨ x.1 = p_seq ∨ x.1 ∈ ((R_in p, p) :: cache).map Prod.snd := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact Or.inr (Or.inr (by simp))
              · rcases hseenSub x hx' with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h))
            have hrec := ih (R_in p) ((R_in p, p) :: cache) u32s' ((p, R_in p) :: seenMap)
              hmap' huDisj'' hcIn' hseenSub'
              (List.mem_cons_of_mem _ hpPrev) (List.mem_cons_of_mem _ hpSeq) hP
            rcases hrec with hcoll | hnext
            · rcases hcoll with ⟨x, hx, y, hy, hne, heq⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · rcases List.mem_cons.mp hy with rfl | hy'
                · exact absurd rfl hne
                · exfalso; dsimp only at heq; exact hhit.1 (heq ▸ List.mem_map_of_mem (f := Prod.snd) hy')
              · rcases List.mem_cons.mp hy with rfl | hy'
                · exfalso; dsimp only at heq; exact hhit.1 (heq.symm ▸ List.mem_map_of_mem (f := Prod.snd) hx')
                · exact Or.inl ⟨x, hx', y, hy', hne, heq⟩
            · exact Or.inr (Or.inr hnext)

/-- Full simulated execution trace for a two-phase public-SHA-256 adversary, returning
    `(S_used, U_used)`. -/
noncomputable def fullSha256Trace {d E maxLen : Nat}
    [SampleableType Scalar]
    (hspec : HonestSignSpec X V K M (BitVec 256) (BitVec 32) (Fin d → Scalar) G E)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (k : K)
    (R_kdf R_in : BoundedBytes maxLen → Bytes32)
    (ans32 : List (Bytes32 × BoundedBytes maxLen) → Bytes32 → Bytes32)
    (hPrev hSeq : Bytes32)
    (outHashOf : BoundedBytes maxLen → Bytes32)
    (genOutHashOf : List (Bytes32 × BoundedBytes maxLen) → M → BitVec 256 → Fin 256 → Bytes32)
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (ss : Fin E → BitVec 256) (μs : Fin E → BitVec 32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen)) :
    List (BoundedBytes maxLen) × List Bytes32 :=
  let tr1 := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 [] [] a
  match tr1.1 with
  | .output m ρ _ =>
    let cacheF := tr1.2.1
    let u32sF := tr1.2.2
    let u32sAll :=
      if encOutB toMsg m ρ.1 ∈ cacheF.map Prod.snd then u32sF
      else p2shExtraU32 toMsg p_prev p_seq R_in ans32 m cacheF u32sF
    let cPre := cacheBefore (encOutB toMsg m ρ.1) cacheF
    let sVer := verifyStage1Preimages spec hSigBound toMsg hPrev hSeq outHashOf
      (genOutHashOf cPre) m ρ.1 ρ.2
    ([p_prev, p_seq] ++ cacheF.map Prod.snd ++ sVer, u32sAll)
  | .request m next =>
    let rep := hspec.sign H chal k m ss μs
    let sHon := honestStage1Preimages spec hSigBound toMsg hPrev hSeq outHashOf hspec m ss μs
    let tr2 := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 tr1.2.1 tr1.2.2 (next rep)
    let out := tr2.1
    let cacheF := tr2.2.1
    let u32sF := tr2.2.2
    let u32sAll :=
      if encOutB toMsg out.1 out.2.1.1 ∈ cacheF.map Prod.snd then u32sF
      else p2shExtraU32 toMsg p_prev p_seq R_in ans32 out.1 cacheF u32sF
    let cPre := cacheBefore (encOutB toMsg out.1 out.2.1.1) cacheF
    let sVer := verifyStage1Preimages spec hSigBound toMsg hPrev hSeq outHashOf
      (genOutHashOf cPre) out.1 out.2.1.1 out.2.1.2
    ([p_prev, p_seq] ++ cacheF.map Prod.snd ++ sHon ++ sVer, u32sAll)

/-- Local-parameterized version of `p2shExtraU32` for `fullSimOutTree`. -/
def p2shExtraU32Local {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq u_prev u_seq : Bytes32)
    (m : M) (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32) : List Bytes32 :=
  match p2shFirstOut? toMsg m with
  | none => u32s
  | some u₁ =>
    let u32s1 := if u₁ = u_prev ∨ u₁ = u_seq ∨ (cache.lookup u₁).isSome then u32s else u₁ :: u32s
    let u₂ := resolve32Local h32 RO hPrev hSeq u_prev u_seq cache u₁
    if u₂ = u_prev ∨ u₂ = u_seq ∨ (cache.lookup u₂).isSome then u32s1 else u₂ :: u32s1

theorem p2shExtraU32Local_length_le {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq u_prev u_seq : Bytes32)
    (m : M) (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32) :
    (p2shExtraU32Local h32 toMsg RO hPrev hSeq u_prev u_seq m cache u32s).length ≤ u32s.length + 2 := by
  unfold p2shExtraU32Local
  cases p2shFirstOut? toMsg m with
  | none => dsimp only; omega
  | some u₁ => dsimp only; split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem p2shExtraU32Local_eq {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen) (R_in RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (m : M) (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32) :
    p2shExtraU32Local h32 toMsg RO hPrev hSeq (R_in p_prev) (R_in p_seq) m cache u32s =
      p2shExtraU32 toMsg p_prev p_seq R_in (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) m cache u32s :=
  rfl

/-- Local-parameterized version of `bip143GeneralOutputsSim` for `fullSimOutTree`. -/
def bip143GeneralOutputsLocal {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq u_prev u_seq : Bytes32)
    (cPre : List (Bytes32 × BoundedBytes maxLen))
    (m : M) (toMsg : M ↪ Bip143BoundedMsg maxLen) (s : BitVec 256) (v : Fin 256) : Bytes32 :=
  let base := v.val % 32
  if base ≠ 2 ∧ base ≠ 3 then RO (encOutB toMsg m s)
  else if base = 3 then
    match hlist : (toMsg m).1 with
    | [] => RO (encOutB toMsg m s)
    | o₀ :: _ =>
      let p₀ := toBoundedBytes (serializeTxOut o₀) (by
        have h := (toMsg m).2; rw [hlist] at h
        simp only [serializeOutputs, List.flatMap_cons, List.length_append] at h; omega)
      if h32p : p₀.1.val = 32 then
        let u₁ := asBytes32 p₀ h32p
        let u₂ := resolve32Local h32 RO hPrev hSeq u_prev u_seq cPre u₁
        resolve32Local h32 RO hPrev hSeq u_prev u_seq cPre u₂
      else if p₀ = p_prev then hPrev
      else if p₀ = p_seq then hSeq
      else RO p₀
  else zeroBytes32

theorem bip143GeneralOutputsLocal_eq {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (p_prev p_seq : BoundedBytes maxLen) (R_in RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (cPre : List (Bytes32 × BoundedBytes maxLen))
    (m : M) (toMsg : M ↪ Bip143BoundedMsg maxLen) (s : BitVec 256) (v : Fin 256) :
    bip143GeneralOutputsLocal h32 p_prev p_seq RO hPrev hSeq (R_in p_prev) (R_in p_seq) cPre m toMsg s v =
      bip143GeneralOutputsSim h32 p_prev p_seq R_in RO hPrev hSeq cPre m toMsg s v :=
  rfl

/-- Phase-2 leaf builder shared between `fullSimOutTree` and `fullSimOutTree_hits` so unification
    never unfolds `honestStage1Preimages` or `verifyStage1Preimages`. -/
def fullSimOutTreeLeaf {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq u_prev u_seq : Bytes32)
    (sHon : List (BoundedBytes maxLen))
    (m_out : M) (s_out : BitVec 256) (lt_out : BitVec 32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32)
    (seenMap : List (BoundedBytes maxLen × Bytes32)) :
    Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
  let u32sAll :=
    if encOutB toMsg m_out s_out ∈ cache.map Prod.snd then u32s
    else p2shExtraU32Local h32 toMsg RO hPrev hSeq u_prev u_seq m_out cache u32s
  let cPre := cacheBefore (encOutB toMsg m_out s_out) cache
  let sVer := verifyStage1Preimages spec hSigBound toMsg hPrev hSeq RO
    (fun m' s' v => bip143GeneralOutputsLocal h32 p_prev p_seq RO hPrev hSeq u_prev u_seq cPre m' toMsg s' v)
    m_out s_out lt_out
  queryInList u32sAll (seenMap.map Prod.fst) (seenMap.map Prod.snd) (sHon ++ sVer)

/-- Full adaptive `Sha256OutTree` bounding `Pr_{R_in}[badSha256 R_in S_sim U_sim]` for fixed
    `(H, k, R_kdf, RO, hPrev, hSeq, ss, μs)`. -/
noncomputable def fullSimOutTree {d E maxLen : Nat} (h32 : 32 ≤ maxLen)
    [SampleableType Scalar]
    (hspec : HonestSignSpec X V K M (BitVec 256) (BitVec 32) (Fin d → Scalar) G E)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (k : K)
    (R_kdf RO : BoundedBytes maxLen → Bytes32)
    (hPrev hSeq : Bytes32)
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (ss : Fin E → BitVec 256) (μs : Fin E → BitVec 32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen)) :
    Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
  .query p_prev [] fun u_prev =>
    .query p_seq [u_prev] fun u_seq =>
      buildStratOutTree h32 isKdf toMsg H R_kdf RO hPrev hSeq u_prev u_seq
        (fun mv cache1 u32s1 seenMap1 =>
          match mv with
          | .output m ρ _ =>
            fullSimOutTreeLeaf h32 spec hSigBound toMsg p_prev p_seq RO hPrev hSeq u_prev u_seq
              [] m ρ.1 ρ.2 cache1 u32s1 seenMap1
          | .request m next =>
            let rep := hspec.sign H chal k m ss μs
            let sHon := honestStage1Preimages spec hSigBound toMsg hPrev hSeq RO hspec m ss μs
            buildStratOutTree h32 isKdf toMsg H R_kdf RO hPrev hSeq u_prev u_seq
              (fun out cache2 u32s2 seenMap2 =>
                fullSimOutTreeLeaf h32 spec hSigBound toMsg p_prev p_seq RO hPrev hSeq u_prev u_seq
                  sHon out.1 out.2.1.1 out.2.1.2 cache2 u32s2 seenMap2)
              cache1 u32s1 seenMap1 (next rep))
        [] [] [(p_seq, u_seq), (p_prev, u_prev)] a

private theorem fullSimOutTree_fresh {d E maxLen : Nat} (h32 : 32 ≤ maxLen)
    [SampleableType Scalar]
    (hspec : HonestSignSpec X V K M (BitVec 256) (BitVec 32) (Fin d → Scalar) G E)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen) (hp_ne : p_prev ≠ p_seq)
    (H : X → V) (k : K)
    (R_kdf RO : BoundedBytes maxLen → Bytes32)
    (hPrev hSeq : Bytes32)
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (ss : Fin E → BitVec 256) (μs : Fin E → BitVec 32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen)) :
    (fullSimOutTree h32 hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf RO hPrev hSeq chal ss μs a).Fresh [] := by
  refine ⟨by simp, fun u_prev => ⟨by simp [hp_ne.symm], fun u_seq => ?_⟩⟩
  have hseen0 : ([(p_seq, u_seq), (p_prev, u_prev)] : List (BoundedBytes maxLen × Bytes32)).map Prod.fst =
      [p_seq, p_prev] := rfl
  rw [← hseen0]
  refine buildStratOutTree_fresh h32 isKdf toMsg H R_kdf RO hPrev hSeq u_prev u_seq _ ?_ [] [] _ a
  intro mv cache1 u32s1 seenMap1
  cases mv with
  | output m ρ g => exact queryInList_fresh _ _ _ _
  | request m next =>
    refine buildStratOutTree_fresh h32 isKdf toMsg H R_kdf RO hPrev hSeq u_prev u_seq _ ?_
      cache1 u32s1 seenMap1 (next _)
    intro out cache2 u32s2 seenMap2
    exact queryInList_fresh _ _ _ _

private theorem fullSimOutTreeLeaf_bounded {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq u_prev u_seq : Bytes32)
    (sHon : List (BoundedBytes maxLen))
    (m_out : M) (s_out : BitVec 256) (lt_out : BitVec 32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32)
    (seenMap : List (BoundedBytes maxLen × Bytes32))
    (rem extra : Nat)
    (hrem : sHon.length + (256 * d + 2) ≤ rem)
    (hu : u32s.length + 2 ≤ extra) :
    (fullSimOutTreeLeaf h32 spec hSigBound toMsg p_prev p_seq RO hPrev hSeq u_prev u_seq
      sHon m_out s_out lt_out cache u32s seenMap).Bounded seenMap.length rem extra := by
  unfold fullSimOutTreeLeaf
  dsimp only
  have huAll : (if encOutB toMsg m_out s_out ∈ cache.map Prod.snd then u32s
      else p2shExtraU32Local h32 toMsg RO hPrev hSeq u_prev u_seq m_out cache u32s).length ≤ extra := by
    split_ifs
    · omega
    · have := p2shExtraU32Local_length_le h32 toMsg RO hPrev hSeq u_prev u_seq m_out cache u32s; omega
  set sVer := verifyStage1Preimages spec hSigBound toMsg hPrev hSeq RO
    (fun m' s' v => bip143GeneralOutputsLocal h32 p_prev p_seq RO hPrev hSeq u_prev u_seq
      (cacheBefore (encOutB toMsg m_out s_out) cache) m' toMsg s' v) m_out s_out lt_out
  have hvl : sVer.length ≤ 256 * d + 2 :=
    verifyStage1Preimages_length_le spec hSigBound toMsg hPrev hSeq RO _ m_out s_out lt_out
  refine Sha256OutTree.bounded_mono (rem₁ := (sHon ++ sVer).length)
    (by rw [List.length_append]; omega) ?_
  simpa only [List.length_map] using
    queryInList_bounded _ (seenMap.map Prod.fst) (seenMap.map Prod.snd) (sHon ++ sVer)
      extra (by simp) huAll

private theorem fullSimOutTree_bounded {d E maxLen : Nat} (h32 : 32 ≤ maxLen)
    [SampleableType Scalar]
    (hspec : HonestSignSpec X V K M (BitVec 256) (BitVec 32) (Fin d → Scalar) G E)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (k : K)
    (R_kdf RO : BoundedBytes maxLen → Bytes32)
    (hPrev hSeq : Bytes32)
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (ss : Fin E → BitVec 256) (μs : Fin E → BitVec 32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (qR : Nat)
    (hR : a.PredROWithin (fun _ => True) (SingleROMove.PredROWithin (fun _ => True)) qR) :
    (fullSimOutTree h32 hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf RO hPrev hSeq chal ss μs a).Bounded
      0 (qR + E + d * hspec.tries + 256 * d + 4) (2 * qR + 2) := by
  set N_in := qR + E + d * hspec.tries + 256 * d + 4
  refine ⟨by omega, by simp, fun u_prev => ⟨by omega, by simp, fun u_seq => ?_⟩⟩
  have hrem : N_in - 1 - 1 = qR + (E + d * hspec.tries + 256 * d + 2) := by omega
  rw [hrem]
  change (buildStratOutTree h32 isKdf toMsg H R_kdf RO hPrev hSeq u_prev u_seq _ [] []
    [(p_seq, u_seq), (p_prev, u_prev)] a).Bounded
    ([(p_seq, u_seq), (p_prev, u_prev)] : List (BoundedBytes maxLen × Bytes32)).length
    (qR + (E + d * hspec.tries + 256 * d + 2)) (2 * qR + 2)
  refine buildStratOutTree_bounded h32 isKdf toMsg H R_kdf RO hPrev hSeq u_prev u_seq _
    (SingleROMove.PredROWithin (fun _ => True)) (E + d * hspec.tries + 256 * d + 2) (2 * qR + 2)
    ?_ hR [] [] [(p_seq, u_seq), (p_prev, u_prev)] (by simp)
  intro mv cache1 u32s1 seenMap1 q1 hmv hu1
  cases mv with
  | output m ρ _ =>
    exact fullSimOutTreeLeaf_bounded h32 spec hSigBound toMsg p_prev p_seq RO hPrev hSeq u_prev u_seq
      [] m ρ.1 ρ.2 cache1 u32s1 seenMap1 _ _ (by simp; omega) (by omega)
  | request m next =>
    dsimp only
    refine buildStratOutTree_bounded h32 isKdf toMsg H R_kdf RO hPrev hSeq u_prev u_seq _
      (fun _ _ => True) (E + d * hspec.tries + 256 * d + 2) (2 * qR + 2)
      ?_ (hmv _) cache1 u32s1 seenMap1 hu1
    intro out cache2 u32s2 seenMap2 q2 _ hu2
    have hhl := honestStage1Preimages_length spec hSigBound toMsg hPrev hSeq RO hspec m ss μs
    exact fullSimOutTreeLeaf_bounded h32 spec hSigBound toMsg p_prev p_seq RO hPrev hSeq u_prev u_seq
      _ out.1 out.2.1.1 out.2.1.2 cache2 u32s2 seenMap2 _ _ (by rw [hhl]; omega) (by omega)

private theorem fullSimOutTree_hits {d E maxLen : Nat} (h32 : 32 ≤ maxLen)
    [SampleableType Scalar]
    (hspec : HonestSignSpec X V K M (BitVec 256) (BitVec 32) (Fin d → Scalar) G E)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (k : K)
    (R_kdf R_in RO : BoundedBytes maxLen → Bytes32)
    (hPrev hSeq : Bytes32)
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (ss : Fin E → BitVec 256) (μs : Fin E → BitVec 32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (hbad : let tr := fullSha256Trace hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
              (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) hPrev hSeq RO
              (fun cPre m s v => bip143GeneralOutputsSim h32 p_prev p_seq R_in RO hPrev hSeq cPre m toMsg s v)
              chal ss μs a
            badSha256 R_in tr.1 tr.2) :
    (fullSimOutTree h32 hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf RO hPrev hSeq chal ss μs a).hits R_in := by
  -- Helper for `p2shExtraU32` disjointness from `seenMap`.
  have hExtraDisj : ∀ (m : M) (cache : List (Bytes32 × BoundedBytes maxLen))
      (u32s : List Bytes32) (seenMap : List (BoundedBytes maxLen × Bytes32)),
      (∀ x ∈ seenMap, x.2 = R_in x.1) →
      (∀ u ∈ u32s, ∀ x ∈ seenMap, x.2 ≠ u) →
      (∀ x ∈ cache, x.2 ∈ seenMap.map Prod.fst ∧ x.1 = R_in x.2) →
      (∀ x ∈ seenMap, x.1 = p_prev ∨ x.1 = p_seq ∨ x.1 ∈ cache.map Prod.snd) →
      ∀ u ∈ p2shExtraU32 toMsg p_prev p_seq R_in (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) m cache u32s,
      ∀ x ∈ seenMap, x.2 ≠ u := by
    intro m cache u32s seenMap hmap huDisj hcIn hseenSub
    have hdisj_miss : ∀ u : Bytes32,
        ¬ (u = R_in p_prev ∨ u = R_in p_seq ∨ (cache.lookup u).isSome) →
        ∀ x ∈ seenMap, x.2 ≠ u := by
      intro u hmiss x hx heq
      have h1 : u ≠ R_in p_prev := fun h => hmiss (Or.inl h)
      have h2 : u ≠ R_in p_seq := fun h => hmiss (Or.inr (Or.inl h))
      have h3 : cache.lookup u = none := by
        cases hlu : cache.lookup u with
        | none => rfl
        | some _ => exfalso; exact hmiss (Or.inr (Or.inr (by simp [hlu])))
      have hnfst := not_mem_fst_of_lookup_eq_none h3
      have hrx : R_in x.1 = u := (hmap x hx).symm.trans heq
      rcases hseenSub x hx with hxp | hxs | hxc
      · exact h1 (by rw [← hrx, hxp])
      · exact h2 (by rw [← hrx, hxs])
      · obtain ⟨⟨u', p'⟩, hmem, hp'⟩ := List.mem_map.mp hxc
        dsimp only at hp'
        have hu' : u' = u := (hcIn _ hmem).2.trans (by rw [hp', hrx])
        exact hnfst (hu' ▸ List.mem_map_of_mem (f := Prod.fst) hmem)
    unfold p2shExtraU32
    cases p2shFirstOut? toMsg m with
    | none => exact huDisj
    | some u₁ =>
      intro u hu x hx
      dsimp only at hu
      let u32s1 := if u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome then u32s else u₁ :: u32s
      have hd1 : ∀ w ∈ u32s1, ∀ y ∈ seenMap, y.2 ≠ w := by
        intro w hw y hy
        dsimp only [u32s1] at hw
        by_cases hc1 : u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome
        · rw [ite_eq_left hc1] at hw; exact huDisj w hw y hy
        · rw [ite_eq_right hc1] at hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hdisj_miss w hc1 y hy
          · exact huDisj w hw' y hy
      let u₂ := resolve32 h32 p_prev p_seq R_in RO hPrev hSeq cache u₁
      by_cases hc2 : u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cache.lookup u₂).isSome
      · rw [ite_eq_left hc2] at hu; exact hd1 u hu x hx
      · rw [ite_eq_right hc2] at hu
        rcases List.mem_cons.mp hu with hEq | hu'
        · rw [hEq]; exact hdisj_miss u₂ hc2 x hx
        · exact hd1 u hu' x hx
  -- Helper: lift `badSha256` from `[p_prev, p_seq] ++ cache.map Prod.snd ++ rest` to `seenMap.map Prod.fst ++ rest`.
  have hbadLift : ∀ (cache : List (Bytes32 × BoundedBytes maxLen))
      (seenMap : List (BoundedBytes maxLen × Bytes32)) (rest : List (BoundedBytes maxLen))
      (u32sAll : List Bytes32),
      (∀ x ∈ cache, x.2 ∈ seenMap.map Prod.fst ∧ x.1 = R_in x.2) →
      p_prev ∈ seenMap.map Prod.fst → p_seq ∈ seenMap.map Prod.fst →
      badSha256 R_in ([p_prev, p_seq] ++ cache.map Prod.snd ++ rest) u32sAll →
      badSha256 R_in (seenMap.map Prod.fst ++ rest) u32sAll := by
    intro cache seenMap rest u32sAll hcIn hpP hpS hb
    have hsub : ∀ q ∈ [p_prev, p_seq] ++ cache.map Prod.snd ++ rest, q ∈ seenMap.map Prod.fst ++ rest := by
      intro q hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with ((rfl | rfl) | hcm) | hr
      · exact Or.inl hpP
      · exact Or.inl hpS
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hcm
        exact Or.inl (hcIn x hx).1
      · exact Or.inr hr
    rcases hb with ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩ | ⟨p, hp, u, hu, heq⟩
    · exact Or.inl ⟨p₁, hsub p₁ hp₁, p₂, hsub p₂ hp₂, hne, heq⟩
    · exact Or.inr ⟨p, hsub p hp, u, hu, heq⟩
  dsimp only [fullSimOutTree, Sha256OutTree.hits]
  by_cases hcoll0 : R_in p_seq = R_in p_prev
  · exact Or.inr (Or.inl (by simp [hcoll0]))
  · right; right
    have hmap0 : ∀ x ∈ ([(p_seq, R_in p_seq), (p_prev, R_in p_prev)] : List (BoundedBytes maxLen × Bytes32)),
        x.2 = R_in x.1 := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    have hsub0 : ∀ x ∈ ([(p_seq, R_in p_seq), (p_prev, R_in p_prev)] : List (BoundedBytes maxLen × Bytes32)),
        x.1 = p_prev ∨ x.1 = p_seq ∨ x.1 ∈ ([] : List (Bytes32 × BoundedBytes maxLen)).map Prod.snd := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    let simBadLeaf (sHon : List (BoundedBytes maxLen)) (m_out : M) (s_out : BitVec 256) (lt_out : BitVec 32)
        (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32) : Prop :=
      let u32sAll :=
        if encOutB toMsg m_out s_out ∈ cache.map Prod.snd then u32s
        else p2shExtraU32 toMsg p_prev p_seq R_in
          (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) m_out cache u32s
      let cPre := cacheBefore (encOutB toMsg m_out s_out) cache
      let sVer := verifyStage1Preimages spec hSigBound toMsg hPrev hSeq RO
        (fun m' s' v => bip143GeneralOutputsSim h32 p_prev p_seq R_in RO hPrev hSeq cPre m' toMsg s' v)
        m_out s_out lt_out
      badSha256 R_in ([p_prev, p_seq] ++ cache.map Prod.snd ++ sHon ++ sVer) u32sAll
    have hbad1 :
        let tr := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
          (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) [] [] a
        match tr.1 with
        | .output m ρ _ => simBadLeaf [] m ρ.1 ρ.2 tr.2.1 tr.2.2
        | .request m next =>
          let tr2 := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
            (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) tr.2.1 tr.2.2
            (next (hspec.sign H chal k m ss μs))
          simBadLeaf (honestStage1Preimages spec hSigBound toMsg hPrev hSeq RO hspec m ss μs)
            tr2.1.1 tr2.1.2.1.1 tr2.1.2.1.2 tr2.2.1 tr2.2.2 := by
      unfold fullSha256Trace at hbad
      dsimp only [simBadLeaf] at hbad ⊢
      cases hmv1 : (traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
        (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) [] [] a).1
      · simpa only [hmv1, List.append_nil] using hbad
      · simpa only [hmv1] using hbad
    have hres := buildStratOutTree_hits h32 isKdf toMsg p_prev p_seq H R_kdf R_in RO hPrev hSeq
      (fun mv cache1 u32s1 seenMap1 =>
        match mv with
        | .output m ρ _ =>
          fullSimOutTreeLeaf h32 spec hSigBound toMsg p_prev p_seq RO hPrev hSeq (R_in p_prev) (R_in p_seq)
            [] m ρ.1 ρ.2 cache1 u32s1 seenMap1
        | .request m next =>
          let rep := hspec.sign H chal k m ss μs
          let sHon := honestStage1Preimages spec hSigBound toMsg hPrev hSeq RO hspec m ss μs
          buildStratOutTree h32 isKdf toMsg H R_kdf RO hPrev hSeq (R_in p_prev) (R_in p_seq)
            (fun out cache2 u32s2 seenMap2 =>
              fullSimOutTreeLeaf h32 spec hSigBound toMsg p_prev p_seq RO hPrev hSeq (R_in p_prev) (R_in p_seq)
                sHon out.1 out.2.1.1 out.2.1.2 cache2 u32s2 seenMap2)
            cache1 u32s1 seenMap1 (next rep))
      (fun mv cache1 u32s1 =>
        match mv with
        | .output m ρ _ => simBadLeaf [] m ρ.1 ρ.2 cache1 u32s1
        | .request m next =>
          let tr2 := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
            (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) cache1 u32s1
            (next (hspec.sign H chal k m ss μs))
          simBadLeaf (honestStage1Preimages spec hSigBound toMsg hPrev hSeq RO hspec m ss μs)
            tr2.1.1 tr2.1.2.1.1 tr2.1.2.1.2 tr2.2.1 tr2.2.2)
      ?_ [] [] [(p_seq, R_in p_seq), (p_prev, R_in p_prev)] a
      hmap0 (fun _ h => by simp at h) (fun _ h => by simp at h) hsub0 (by simp) (by simp) hbad1
    · rcases hres with hcoll | hhit
      · exfalso
        rcases hcoll with ⟨x, hx, y, hy, hne, heq⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact hne rfl
        · exact hcoll0 heq
        · exact hcoll0 heq.symm
        · exact hne rfl
      · exact hhit
    · intro mv cache1 u32s1 seenMap1 hmap1 huDisj1 hcIn1 hseenSub1 hpP1 hpS1 hP1
      cases mv with
      | output m ρ g =>
        unfold fullSimOutTreeLeaf
        dsimp only [simBadLeaf] at hP1 ⊢
        rw [List.append_nil] at hP1
        rw [List.nil_append]
        simp only [p2shExtraU32Local_eq, bip143GeneralOutputsLocal_eq]
        have huAllDisj : ∀ u ∈ (if encOutB toMsg m ρ.1 ∈ cache1.map Prod.snd then u32s1
            else p2shExtraU32 toMsg p_prev p_seq R_in
              (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) m cache1 u32s1),
            ∀ x ∈ seenMap1, x.2 ≠ u := by
          split_ifs
          · exact huDisj1
          · exact hExtraDisj m cache1 u32s1 seenMap1 hmap1 huDisj1 hcIn1 hseenSub1
        exact queryInList_hits_of_bad R_in _ seenMap1 _ hmap1 huAllDisj
          (hbadLift cache1 seenMap1 _ _ hcIn1 hpP1 hpS1 hP1)
      | request m next =>
        set sHon := honestStage1Preimages spec hSigBound toMsg hPrev hSeq RO hspec m ss μs
        refine buildStratOutTree_hits (α := M × (BitVec 256 × BitVec 32) × G) h32 isKdf toMsg p_prev p_seq H R_kdf R_in RO hPrev hSeq
          (fun out cache2 u32s2 seenMap2 =>
            fullSimOutTreeLeaf h32 spec hSigBound toMsg p_prev p_seq RO hPrev hSeq (R_in p_prev) (R_in p_seq)
              sHon out.1 out.2.1.1 out.2.1.2 cache2 u32s2 seenMap2)
          (fun out cache2 u32s2 =>
            simBadLeaf sHon out.1 out.2.1.1 out.2.1.2 cache2 u32s2)
          ?_ cache1 u32s1 seenMap1 (next (hspec.sign H chal k m ss μs)) hmap1 huDisj1 hcIn1 hseenSub1 hpP1 hpS1 ?_
        · intro out cache2 u32s2 seenMap2 hmap2 huDisj2 hcIn2 hseenSub2 hpP2 hpS2 hP2
          unfold fullSimOutTreeLeaf
          dsimp only [simBadLeaf] at hP2 ⊢
          simp only [p2shExtraU32Local_eq, bip143GeneralOutputsLocal_eq]
          have huAllDisj : ∀ u ∈ (if encOutB toMsg out.1 out.2.1.1 ∈ cache2.map Prod.snd then u32s2
              else p2shExtraU32 toMsg p_prev p_seq R_in
                (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) out.1 cache2 u32s2),
              ∀ x ∈ seenMap2, x.2 ≠ u := by
            split_ifs
            · exact huDisj2
            · exact hExtraDisj out.1 cache2 u32s2 seenMap2 hmap2 huDisj2 hcIn2 hseenSub2
          rw [List.append_assoc ([p_prev, p_seq] ++ cache2.map Prod.snd)] at hP2
          exact queryInList_hits_of_bad R_in _ seenMap2 _ hmap2 huAllDisj
            (hbadLift cache2 seenMap2 _ _ hcIn2 hpP2 hpS2 hP2)
        · exact hP1

/-- Probability bound on `badSha256` in the simulated Single-RO game:
  `Pr_{R_in}[badSha256 R_in S_sim U_sim] ≤ (N_in.choose 2 + (2 * qR + 2) * N_in) / 2^256`,
  where `N_in = qR + E + d * hspec.tries + 256 * d + 4`. -/
theorem prEvent_simBadSha256_le {d E maxLen : Nat} (h32 : 32 ≤ maxLen)
  [SampleableType Scalar]
    (hspec : HonestSignSpec X V K M (BitVec 256) (BitVec 32) (Fin d → Scalar) G E)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen) (hp_ne : p_prev ≠ p_seq)
    (H : X → V) (k : K)
    (R_kdf RO : BoundedBytes maxLen → Bytes32)
    (hPrev hSeq : Bytes32)
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (ss : Fin E → BitVec 256) (μs : Fin E → BitVec 32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (qR : Nat)
    (hR : a.PredROWithin (fun _ => True) (SingleROMove.PredROWithin (fun _ => True)) qR) :
    let N_in := qR + E + d * hspec.tries + 256 * d + 4
    Pr{let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)}[
      let tr := fullSha256Trace hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
        (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) hPrev hSeq RO
        (fun cPre m s v => bip143GeneralOutputsSim h32 p_prev p_seq R_in RO hPrev hSeq cPre m toMsg s v)
        chal ss μs a
      badSha256 R_in tr.1 tr.2] ≤
      ((N_in.choose 2 + (2 * qR + 2) * N_in : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  dsimp only
  set N_in := qR + E + d * hspec.tries + 256 * d + 4
  set T := fullSimOutTree h32 hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf RO hPrev hSeq chal ss μs a
  refine (prEvent_mono _ _ _ fun R_in hbad =>
    fullSimOutTree_hits h32 hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in RO hPrev hSeq chal ss μs a hbad).trans ?_
  have hle := Sha256OutTree.hits_le T [] 0 N_in (2 * qR + 2)
    (fullSimOutTree_fresh h32 hspec isKdf spec hSigBound toMsg p_prev p_seq hp_ne H k R_kdf RO hPrev hSeq chal ss μs a)
    (fullSimOutTree_bounded h32 hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf RO hPrev hSeq chal ss μs a qR hR)
  rw [Sha256OutTree.sum_range_add_eq, card_bytes32] at hle
  exact hle

/-! ### Exact Coupling Theorem (`sha256_to_singleRO_fixed`) -/

theorem generalSigB_one {d maxLen : Nat} (spec : Bip143VaultSpec d) (hHashType : spec.hashType = 1)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (hPrev hSeq : Bytes32) (i : Fin d) (oh : Bytes32) (lt : BitVec 32) :
    generalSigB spec hSigBound hPrev hSeq i oh lt 1 =
      encSigB spec hSigBound hPrev hSeq i oh lt := by
  have htb : ∀ {bs₁ bs₂ : List UInt8} (h₁ : bs₁.length ≤ maxLen) (h₂ : bs₂.length ≤ maxLen),
      bs₁ = bs₂ → toBoundedBytes bs₁ h₁ = toBoundedBytes bs₂ h₂ := by
    rintro _ _ _ _ rfl; rfl
  exact htb _ _ (by
    simp only [bip143GeneralPreimage, bip143EncodeSig, Bip143VaultSpec.toContext, hHashType]
    rfl)

theorem traceSha256Strat_kdf_congr {α : Type} {maxLen : Nat}
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_kdf₁ R_kdf₂ R_in : BoundedBytes maxLen → Bytes32)
    (ans32 : List (Bytes32 × BoundedBytes maxLen) → Bytes32 → Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32)
    (st : SingleROStrategy X V (BoundedBytes maxLen) α)
    (hkdf : ∀ p, p.1.val ≠ 32 → isKdf p → R_kdf₁ p = R_kdf₂ p) :
    traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf₁ R_in ans32 cache u32s st =
      traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf₂ R_in ans32 cache u32s st := by
  induction st generalizing cache u32s with
  | done out => rfl
  | hash x next ih => exact ih (H x) cache u32s
  | ro p next ih =>
    unfold traceSha256Strat
    by_cases h32p : p.1.val = 32
    · rw [dite_eq_left h32p, dite_eq_left h32p]; exact ih _ cache _
    · rw [dite_eq_right h32p, dite_eq_right h32p]
      by_cases hk : isKdf p
      · rw [ite_eq_left hk, ite_eq_left hk, hkdf p h32p hk]; exact ih _ cache u32s
      · rw [ite_eq_right hk, ite_eq_right hk]; exact ih (R_in p) ((R_in p, p) :: cache) _

private theorem p2shCov_of_trace {maxLen : Nat}
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (R_in : BoundedBytes maxLen → Bytes32)
    (ans32 : List (Bytes32 × BoundedBytes maxLen) → Bytes32 → Bytes32)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32)
    (m : M) (s : BitVec 256)
    (hrec : encOutB toMsg m s ∈ cache.map Prod.snd → ∀ u₁, p2shFirstOut? toMsg m = some u₁ →
      let cPre := cacheBefore (encOutB toMsg m s) cache
      (u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cPre.lookup u₁).isSome ∨ u₁ ∈ u32s) ∧
      (let u₂ := ans32 cPre u₁
       u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cPre.lookup u₂).isSome ∨ u₂ ∈ u32s)) :
    let u32sAll :=
      if encOutB toMsg m s ∈ cache.map Prod.snd then u32s
      else p2shExtraU32 toMsg p_prev p_seq R_in ans32 m cache u32s
    let cPre := cacheBefore (encOutB toMsg m s) cache
    ∀ u₁, p2shFirstOut? toMsg m = some u₁ →
      (u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cPre.lookup u₁).isSome ∨ u₁ ∈ u32sAll) ∧
      (let u₂ := ans32 cPre u₁
       u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cPre.lookup u₂).isSome ∨ u₂ ∈ u32sAll) := by
  dsimp only
  intro u₁ hp2
  by_cases hmem : encOutB toMsg m s ∈ cache.map Prod.snd
  · rw [ite_eq_left hmem]
    exact hrec hmem u₁ hp2
  · rw [ite_eq_right hmem, cacheBefore_of_not_mem _ _ hmem]
    unfold p2shExtraU32
    rw [hp2]
    dsimp only
    let u32s1 := if u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome then u32s else u₁ :: u32s
    let u₂ := ans32 cache u₁
    let u32s2 := if u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cache.lookup u₂).isSome then u32s1 else u₂ :: u32s1
    constructor
    · by_cases hc1 : u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome
      · rcases hc1 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · have hm1 : u₁ ∈ u32s1 := by dsimp only [u32s1]; rw [ite_eq_right hc1]; exact List.mem_cons_self
        have hm2 : u₁ ∈ u32s2 := by
          dsimp only [u32s2]; split_ifs
          · exact hm1
          · exact List.mem_cons_of_mem _ hm1
        exact Or.inr (Or.inr (Or.inr hm2))
    · by_cases hc2 : u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cache.lookup u₂).isSome
      · rcases hc2 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · have hm2 : u₂ ∈ u32s2 := by dsimp only [u32s2]; rw [ite_eq_right hc2]; exact List.mem_cons_self
        exact Or.inr (Or.inr (Or.inr hm2))

theorem fullSha256Trace_output {d E maxLen : Nat} [SampleableType Scalar]
    (hspec : HonestSignSpec X V K M (BitVec 256) (BitVec 32) (Fin d → Scalar) G E)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (k : K) (R_kdf R_in : BoundedBytes maxLen → Bytes32)
    (ans32 : List (Bytes32 × BoundedBytes maxLen) → Bytes32 → Bytes32)
    (hPrev hSeq : Bytes32) (outHashOf : BoundedBytes maxLen → Bytes32)
    (genOutHashOf : List (Bytes32 × BoundedBytes maxLen) → M → BitVec 256 → Fin 256 → Bytes32)
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (ss : Fin E → BitVec 256) (μs : Fin E → BitVec 32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (m : M) (ρ : BitVec 256 × BitVec 32) (g : G)
    (hmv : (traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 [] [] a).1 = .output m ρ g) :
    let tr1 := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 [] [] a
    let u32sAll :=
      if encOutB toMsg m ρ.1 ∈ tr1.2.1.map Prod.snd then tr1.2.2
      else p2shExtraU32 toMsg p_prev p_seq R_in ans32 m tr1.2.1 tr1.2.2
    let cPre := cacheBefore (encOutB toMsg m ρ.1) tr1.2.1
    let sVer := verifyStage1Preimages spec hSigBound toMsg hPrev hSeq outHashOf
      (genOutHashOf cPre) m ρ.1 ρ.2
    fullSha256Trace hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in ans32 hPrev hSeq
      outHashOf genOutHashOf chal ss μs a =
      ([p_prev, p_seq] ++ tr1.2.1.map Prod.snd ++ sVer, u32sAll) := by
  unfold fullSha256Trace; dsimp only; rw [hmv]

theorem fullSha256Trace_request {d E maxLen : Nat} [SampleableType Scalar]
    (hspec : HonestSignSpec X V K M (BitVec 256) (BitVec 32) (Fin d → Scalar) G E)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (k : K) (R_kdf R_in : BoundedBytes maxLen → Bytes32)
    (ans32 : List (Bytes32 × BoundedBytes maxLen) → Bytes32 → Bytes32)
    (hPrev hSeq : Bytes32) (outHashOf : BoundedBytes maxLen → Bytes32)
    (genOutHashOf : List (Bytes32 × BoundedBytes maxLen) → M → BitVec 256 → Fin 256 → Bytes32)
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (ss : Fin E → BitVec 256) (μs : Fin E → BitVec 32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (m : M) (next : Option ((BitVec 256 × BitVec 32) × G) →
      SingleROStrategy X V (BoundedBytes maxLen) (M × (BitVec 256 × BitVec 32) × G))
    (hmv : (traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 [] [] a).1 = .request m next) :
    let tr1 := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 [] [] a
    let rep := hspec.sign H chal k m ss μs
    let sHon := honestStage1Preimages spec hSigBound toMsg hPrev hSeq outHashOf hspec m ss μs
    let tr2 := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in ans32 tr1.2.1 tr1.2.2 (next rep)
    let out := tr2.1
    let u32sAll :=
      if encOutB toMsg out.1 out.2.1.1 ∈ tr2.2.1.map Prod.snd then tr2.2.2
      else p2shExtraU32 toMsg p_prev p_seq R_in ans32 out.1 tr2.2.1 tr2.2.2
    let cPre := cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2.2.1
    let sVer := verifyStage1Preimages spec hSigBound toMsg hPrev hSeq outHashOf
      (genOutHashOf cPre) out.1 out.2.1.1 out.2.1.2
    fullSha256Trace hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in ans32 hPrev hSeq
      outHashOf genOutHashOf chal ss μs a =
      ([p_prev, p_seq] ++ tr2.2.1.map Prod.snd ++ sHon ++ sVer, u32sAll) := by
  unfold fullSha256Trace; dsimp only; rw [hmv]

private theorem verifyWith_congr_nonAll
    {X V K P N S_sig W G : Type} {t d : Nat}
    (c : Construction X V K P N S_sig t W G)
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → W → G → Bool)
    (H : X → V) (pk : P) (g : G)
    (f₁ f₂ : Fin d → Fin 256 → Fin (2 ^ 256)) (w₁ w₂ : W)
    (hf : ∀ i v, f₁ i v = f₂ i v) (hw : w₁ = w₂) :
    (c.base.verify H pk (c.baseOf g).1 (c.baseOf g).2 && checkOfNonAll f₁ pk w₁ g) = true ↔
    (c.base.verify H pk (c.baseOf g).1 (c.baseOf g).2 && checkOfNonAll f₂ pk w₂ g) = true := by
  have hf' : f₁ = f₂ := funext fun i => funext fun v => hf i v
  subst hf'; subst hw; rfl

/-- Bidirectional coupling lemma under `swapOuter`: whenever `¬ badSha256 R_in S_ref U_ref` and
    either the real trace `(S_real ω, U_real ω)` or the simulated trace `(S_sim ω', U_sim ω')`
    is contained in `(S_ref, U_ref)`, the real and simulated executions agree identically on
    Phase 1, honest reply, Phase 2, `(S, U)`, challenges, non-ALL digests, and winning. -/
private theorem couple_traces_of_swapOuter {d E maxLen : Nat} (h36 : 36 ≤ maxLen)
    [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (hspec : HonestSignSpec X V K M (BitVec 256) (BitVec 32) (Fin d → Scalar) G E)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (spec : Bip143VaultSpec d) (hHashType : spec.hashType = 1)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hPrevNotKdf : ¬ isKdf (prevoutsPre spec h36))
    (hSeqNotKdf : ¬ isKdf (sequencePre spec (by omega)))
    (hOutNotKdf : ∀ m s, ¬ isKdf (encOutB toMsg m s))
    (hSigNotKdf : ∀ hPrev hSeq i oh lt v, ¬ isKdf (generalSigB spec hSigBound hPrev hSeq i oh lt v))
    (hSingleNotKdf : ∀ m p, p ∈ singlePreOf (toMsg m) → ¬ isKdf p)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → Scalar) → G → Bool)
    (rule : WinRule M (BitVec 256 × BitVec 32) G)
    (H : X → V) (k : K)
    (R_kdf R_in : BoundedBytes maxLen → Bytes32)
    (ss : Fin E → BitVec 256) (μs : Fin E → BitVec 32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (S_ref : List (BoundedBytes maxLen)) (U_ref : List Bytes32)
    (hnb : ¬ badSha256 R_in S_ref U_ref)
    (ω : (Bytes32 → Bytes32) × (BoundedBytes maxLen → Bytes32) × Bytes32 × Bytes32) :
    let p_prev := prevoutsPre spec h36
    let p_seq := sequencePre spec (by omega)
    let R := combine3 isKdf R_kdf R_in ω.1
    let ω' := swapOuter R_in p_prev p_seq S_ref ω
    let RO' := combine3 isKdf R_kdf ω'.2.1 ω'.1
    let hPrev' := ω'.2.2.1
    let hSeq' := ω'.2.2.2
    let chalR := sha256dChal h36 spec hSigBound toMsg red R
    let chalS : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar) := fun l i =>
      red.reduce (bytes32EquivFin256 (RO' (encSigB spec hSigBound hPrev' hSeq' i
        (RO' (encOutB toMsg l.1 l.2.1)) l.2.2)))
    let trR := fullSha256Trace hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
      (fun _ u => ω.1 u) (sha256d (by omega) R p_prev) (sha256d (by omega) R p_seq)
      (sha256d (by omega) R)
      (fun _ m s v => bip143GeneralOutputsSha256d (by omega) R (toMsg m) (bytes32EquivBitVec256.symm s) v)
      chalR ss μs a
    let trS := fullSha256Trace hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
      (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq') hPrev' hSeq' RO'
      (fun cPre m s v => bip143GeneralOutputsSim (by omega) p_prev p_seq R_in RO' hPrev' hSeq' cPre m toMsg s v)
      chalS ss μs a
    ((∀ p ∈ trR.1, p ∈ S_ref) ∧ (∀ u ∈ trR.2, u ∈ U_ref)) ∨
    ((∀ p ∈ trS.1, p ∈ S_ref) ∧ (∀ u ∈ trS.2, u ∈ U_ref)) →
    trR = trS ∧
    (let pk := c.base.pk k
     let ctxR := spec.toContextWithR h36 R
     let chkR (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
       checkOfNonAll (fun i v => bip143NonAllSha256dDigest (by omega) ctxR
         (bip143EncodeSig_toContext_le spec hSigBound _ _) R (toMsg l.1) l.2.1 l.2.2 i v) pk' z g
     let chkS (cPre : List (Bytes32 × BoundedBytes maxLen))
         (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
       checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec hSigBound p_prev p_seq R_in RO'
         hPrev' hSeq' cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
     let simA := simSha256Tree (by omega) isKdf isSig p_prev p_seq R_in hPrev' hSeq' a
     let t1S := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
       (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq') [] [] a
     (match a.run H R with
      | .output m ρ g => verifyWith c chkR H chalR pk m ρ g = true
      | .request m next =>
        let rep := hspec.sign H chalR k m ss μs
        let out := (next rep).run H R
        rule m rep out ∧ verifyWith c chkR H chalR pk out.1 out.2.1 out.2.2 = true) ↔
     (match simA.run H RO' with
      | .output m ρ g =>
        let cPre := cacheBefore (encOutB toMsg m ρ.1) t1S.2.1
        verifyWith c (chkS cPre) H chalS pk m ρ g = true
      | .request m next =>
        let rep := hspec.sign H chalS k m ss μs
        let out := (next rep).run H RO'
        let c2 := match t1S.1 with
          | .output _ _ _ => t1S.2.1
          | .request _ next0 =>
            (traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
              (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq') t1S.2.1 t1S.2.2 (next0 rep)).2.1
        let cPre := cacheBefore (encOutB toMsg out.1 out.2.1.1) c2
        rule m rep out ∧ verifyWith c (chkS cPre) H chalS pk out.1 out.2.1 out.2.2 = true)) := by
  rcases ω with ⟨R_out, RO_s1, hPrev_d, hSeq_d⟩
  dsimp only
  intro hcov
  let p_prev : BoundedBytes maxLen := prevoutsPre spec h36
  let p_seq : BoundedBytes maxLen := sequencePre spec (by omega)
  have hPrev_len : p_prev.1.val = 36 := prevoutsPre_len spec h36
  have hSeq_len : p_seq.1.val = 4 := sequencePre_len spec (by omega)
  have hPrev32 : p_prev.1.val ≠ 32 := by omega
  have hSeq32 : p_seq.1.val ≠ 32 := by omega
  let R := combine3 isKdf R_kdf R_in R_out
  let ω' := swapOuter R_in p_prev p_seq S_ref (R_out, RO_s1, hPrev_d, hSeq_d)
  let RO' := combine3 isKdf R_kdf ω'.2.1 ω'.1
  let hPrev' := ω'.2.2.1
  let hSeq' := ω'.2.2.2
  have hhPrev_eq : hPrev' = sha256d (by omega) R p_prev := by
    rw [sha256d_combine3_stage1 (by omega) isKdf R_kdf R_in R_out p_prev hPrev32 hPrevNotKdf]; rfl
  have hhSeq_eq : hSeq' = sha256d (by omega) R p_seq := by
    rw [sha256d_combine3_stage1 (by omega) isKdf R_kdf R_in R_out p_seq hSeq32 hSeqNotKdf]; rfl
  have hctx_eq : spec.toContext hPrev' hSeq' = spec.toContextWithR h36 R := by
    unfold Bip143VaultSpec.toContextWithR
    rw [hhPrev_eq, hhSeq_eq]
  obtain ⟨_, _, hROstage1, hres32⟩ :=
    resolve32_eq_of_swapOuter (by omega) isKdf p_prev p_seq R_kdf R_in RO_s1 R_out hPrev_d hSeq_d S_ref U_ref hnb
  have hRO_eq_sha256d : ∀ p ∈ S_ref, p ≠ p_prev → p ≠ p_seq → p.1.val ≠ 32 → ¬ isKdf p →
      RO' p = sha256d (by omega) R p := fun p hpS hnp hns h32p hk => by
    dsimp only [RO', R]
    rw [hROstage1 p hpS hnp hns h32p hk,
        sha256d_combine3_stage1 (by omega) isKdf R_kdf R_in R_out p h32p hk]
  have hout_eq_of_mem : ∀ m s, encOutB toMsg m s ∈ S_ref →
      RO' (encOutB toMsg m s) = sha256d (by omega) R (encOutB toMsg m s) := fun m s hmem => by
    have hlen := encOutB_len_ge toMsg m s
    exact hRO_eq_sha256d _ hmem (fun h => by rw [h] at hlen; omega)
      (fun h => by rw [h] at hlen; omega) (by omega) (hOutNotKdf m s)
  have hsig_eq_of_mem : ∀ i oh lt v, generalSigB spec hSigBound hPrev' hSeq' i oh lt v ∈ S_ref →
      RO' (generalSigB spec hSigBound hPrev' hSeq' i oh lt v) =
        sha256d (by omega) R (generalSigB spec hSigBound hPrev' hSeq' i oh lt v) := fun i oh lt v hmem => by
    have hlen := generalSigB_len_ge spec hSigBound hPrev' hSeq' i oh lt v
    exact hRO_eq_sha256d _ hmem (fun h => by rw [h] at hlen; omega)
      (fun h => by rw [h] at hlen; omega) (by omega) (hSigNotKdf hPrev' hSeq' i oh lt v)
  have hencSig_eq_of_mem : ∀ i oh lt, encSigB spec hSigBound hPrev' hSeq' i oh lt ∈ S_ref →
      RO' (encSigB spec hSigBound hPrev' hSeq' i oh lt) =
        sha256d (by omega) R (encSigB spec hSigBound hPrev' hSeq' i oh lt) := fun i oh lt hmem => by
    rw [← generalSigB_one spec hHashType] at hmem ⊢
    exact hsig_eq_of_mem i oh lt 1 hmem
  let chalR := sha256dChal h36 spec hSigBound toMsg red R
  let chalS : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar) := fun l i =>
    red.reduce (bytes32EquivFin256 (RO' (encSigB spec hSigBound hPrev' hSeq' i
      (RO' (encOutB toMsg l.1 l.2.1)) l.2.2)))
  have hchal_eq_of_mem : ∀ m s lt,
      encOutB toMsg m s ∈ S_ref →
      (∀ i : Fin d, encSigB spec hSigBound hPrev' hSeq' i (RO' (encOutB toMsg m s)) lt ∈ S_ref) →
      chalR (m, (s, lt)) = chalS (m, (s, lt)) := by
    intro m s lt houtS hsigS
    funext i
    have ho := hout_eq_of_mem m s houtS
    have hs := hencSig_eq_of_mem i (RO' (encOutB toMsg m s)) lt (hsigS i)
    dsimp only [chalR, chalS, sha256dChal]
    apply congrArg red.reduce
    apply congrArg bytes32EquivFin256
    rw [hs]
    apply congrArg (sha256d (by omega) R)
    unfold encSigB
    have htb : ∀ {bs₁ bs₂ : List UInt8} (h₁ : bs₁.length ≤ maxLen) (h₂ : bs₂.length ≤ maxLen),
        bs₁ = bs₂ → toBoundedBytes bs₁ h₁ = toBoundedBytes bs₂ h₂ := by
      rintro _ _ _ _ rfl; rfl
    apply htb
    change bip143EncodeSig (spec.toContextWithR h36 R)
        (i, sha256d (by omega) R (encOutB toMsg m s), uint32EquivBitVec32.symm lt) =
      bip143EncodeSig (spec.toContext hPrev' hSeq')
        (i, RO' (encOutB toMsg m s), uint32EquivBitVec32.symm lt)
    rw [← hctx_eq, ← ho]
  -- Helper: Phase-1/2 trace agreement when one side's `(cache, u32s)` is covered by `(S_ref, U_ref)`.
  have htrace_eq_of_cov : ∀ {α : Type} (st : SingleROStrategy X V (BoundedBytes maxLen) α)
      (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32)
      (hinv : ∀ x ∈ cache, x.1 = R_in x.2 ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2),
      let tR := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in (fun _ u => R_out u) cache u32s st
      let tS := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
        (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq') cache u32s st
      ((∀ x ∈ tR.2.1, x.2 ∈ S_ref) ∧ (∀ u ∈ tR.2.2, u ∈ U_ref)) ∨
      ((∀ x ∈ tS.2.1, x.2 ∈ S_ref) ∧ (∀ u ∈ tS.2.2, u ∈ U_ref)) →
      tR = tS := by
    intro α st cache u32s hinv tR tS hSide
    rcases hSide with ⟨hS, hU⟩ | ⟨hS, hU⟩
    · exact traceSha256Strat_congr isKdf toMsg p_prev p_seq H R_kdf R_in
        (fun _ u => R_out u) (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq')
        cache u32s st S_ref U_ref hS hU hinv (fun c u hc hu => (hres32 c u hc hu).symm)
    · symm
      exact traceSha256Strat_congr isKdf toMsg p_prev p_seq H R_kdf R_in
        (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq') (fun _ u => R_out u)
        cache u32s st S_ref U_ref hS hU hinv (fun c u hc hu => hres32 c u hc hu)
  -- Helper: verification-tail agreement (U_all, genOutputs, S_verify, chal, nonAll digests).
  have hverify_eq : ∀ (m : M) (s : BitVec 256) (lt : BitVec 32)
      (cacheF : List (Bytes32 × BoundedBytes maxLen)) (u32sF : List Bytes32),
      (∀ x ∈ cacheF, x.1 = R_in x.2 ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2) →
      (∀ x ∈ cacheF, x.2 ∈ S_ref) →
      (encOutB toMsg m s ∈ cacheF.map Prod.snd → ∀ u₁, p2shFirstOut? toMsg m = some u₁ →
        let cPre := cacheBefore (encOutB toMsg m s) cacheF
        (u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cPre.lookup u₁).isSome ∨ u₁ ∈ u32sF) ∧
        (R_out u₁ = R_in p_prev ∨ R_out u₁ = R_in p_seq ∨ (cPre.lookup (R_out u₁)).isSome ∨ R_out u₁ ∈ u32sF)) →
      let cPre := cacheBefore (encOutB toMsg m s) cacheF
      let u32sAllR := if encOutB toMsg m s ∈ cacheF.map Prod.snd then u32sF
        else p2shExtraU32 toMsg p_prev p_seq R_in (fun _ u => R_out u) m cacheF u32sF
      let u32sAllS := if encOutB toMsg m s ∈ cacheF.map Prod.snd then u32sF
        else p2shExtraU32 toMsg p_prev p_seq R_in
          (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq') m cacheF u32sF
      let sVerR := verifyStage1Preimages spec hSigBound toMsg (sha256d (by omega) R p_prev)
        (sha256d (by omega) R p_seq) (sha256d (by omega) R)
        (fun m' s' v => bip143GeneralOutputsSha256d (by omega) R (toMsg m') (bytes32EquivBitVec256.symm s') v)
        m s lt
      let sVerS := verifyStage1Preimages spec hSigBound toMsg hPrev' hSeq' RO'
        (fun m' s' v => bip143GeneralOutputsSim (by omega) p_prev p_seq R_in RO' hPrev' hSeq' cPre m' toMsg s' v)
        m s lt
      ((∀ p ∈ sVerR, p ∈ S_ref) ∧ (∀ u ∈ u32sAllR, u ∈ U_ref)) ∨
      ((∀ p ∈ sVerS, p ∈ S_ref) ∧ (∀ u ∈ u32sAllS, u ∈ U_ref)) →
      u32sAllR = u32sAllS ∧ sVerR = sVerS ∧
      chalR (m, (s, lt)) = chalS (m, (s, lt)) ∧
      (∀ i v,
        bip143NonAllSha256dDigest (by omega) (spec.toContextWithR h36 R)
          (bip143EncodeSig_toContext_le spec hSigBound _ _) R (toMsg m) s lt i v =
        bip143NonAllSimDigest (by omega) spec hSigBound p_prev p_seq R_in RO' hPrev' hSeq' cPre toMsg m s lt i v) := by
    intro m s lt cacheF u32sF hinvF hcFS hrecF cPre u32sAllR u32sAllS sVerR sVerS hSide
    have hcF_full : ∀ x ∈ cacheF, x.1 = R_in x.2 ∧ x.2 ∈ S_ref ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2 :=
      fun x hx => ⟨(hinvF x hx).1, hcFS x hx, (hinvF x hx).2.1, (hinvF x hx).2.2⟩
    have hcPre_full : ∀ x ∈ cPre, x.1 = R_in x.2 ∧ x.2 ∈ S_ref ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2 :=
      fun x hx => hcF_full x (cacheBefore_subset _ cacheF x hx)
    -- Step 1: `u32sAllR = u32sAllS` and `hp2shCov` for `(cPre, U_ref)`.
    have hU_and_p2sh : u32sAllR = u32sAllS ∧
        (∀ u₁, p2shFirstOut? toMsg m = some u₁ →
          (u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cPre.lookup u₁).isSome ∨ u₁ ∈ U_ref) ∧
          (R_out u₁ = R_in p_prev ∨ R_out u₁ = R_in p_seq ∨ (cPre.lookup (R_out u₁)).isSome ∨ R_out u₁ ∈ U_ref)) := by
      by_cases hmem : encOutB toMsg m s ∈ cacheF.map Prod.snd
      · have hUeq : u32sAllR = u32sAllS := by dsimp only [u32sAllR, u32sAllS]; rw [ite_eq_left hmem, ite_eq_left hmem]
        have hUsub : ∀ u ∈ u32sF, u ∈ U_ref := by
          rcases hSide with ⟨_, hU⟩ | ⟨_, hU⟩ <;>
            · intro u hu; apply hU; dsimp only [u32sAllR, u32sAllS]; rw [ite_eq_left hmem]; exact hu
        refine ⟨hUeq, fun u₁ hp2 => ?_⟩
        obtain ⟨h1, h2⟩ := hrecF hmem u₁ hp2
        exact ⟨h1.imp_right (fun h => h.imp_right (fun h => h.imp_right (hUsub u₁))),
               h2.imp_right (fun h => h.imp_right (fun h => h.imp_right (hUsub (R_out u₁))))⟩
      · have hcPre_eq : cPre = cacheF := cacheBefore_of_not_mem _ _ hmem
        have hUeq : u32sAllR = u32sAllS := by
          dsimp only [u32sAllR, u32sAllS]
          rw [ite_eq_right hmem, ite_eq_right hmem]
          unfold p2shExtraU32
          cases hp2 : p2shFirstOut? toMsg m with
          | none => rfl
          | some u₁ =>
            dsimp only
            have hu1_cov : u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cacheF.lookup u₁).isSome ∨ u₁ ∈ U_ref := by
              by_cases hc1 : u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cacheF.lookup u₁).isSome
              · rcases hc1 with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
              · right; right; right
                rcases hSide with ⟨_, hU⟩ | ⟨_, hU⟩
                · apply hU; dsimp only [u32sAllR]; rw [ite_eq_right hmem]; unfold p2shExtraU32; rw [hp2]; dsimp only
                  rw [ite_eq_right hc1]; split_ifs
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                · apply hU; dsimp only [u32sAllS]; rw [ite_eq_right hmem]; unfold p2shExtraU32; rw [hp2]; dsimp only
                  rw [ite_eq_right hc1]; split_ifs
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
            have hres1 : resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq' cacheF u₁ = R_out u₁ :=
              hres32 cacheF u₁ hcF_full hu1_cov
            rw [hres1]
        have hUsubR : ∀ u ∈ u32sAllR, u ∈ U_ref := by
          rcases hSide with ⟨_, hU⟩ | ⟨_, hU⟩
          · exact hU
          · rw [hUeq]; exact hU
        refine ⟨hUeq, fun u₁ hp2 => ?_⟩
        have hcov := p2shCov_of_trace toMsg p_prev p_seq R_in (fun _ u => R_out u)
          cacheF u32sF m s hrecF u₁ hp2
        exact ⟨hcov.1.imp_right (fun h => h.imp_right (fun h => h.imp_right (hUsubR u₁))),
               hcov.2.imp_right (fun h => h.imp_right (fun h => h.imp_right (hUsubR (R_out u₁))))⟩
    -- Step 2: `encOutB m s ∈ S_ref` and `singlePreOf (toMsg m) ⊆ S_ref`.
    have houtS : encOutB toMsg m s ∈ S_ref := by
      rcases hSide with ⟨hS, _⟩ | ⟨hS, _⟩
      · exact hS _ (by unfold sVerR verifyStage1Preimages; simp)
      · exact hS _ (by unfold sVerS verifyStage1Preimages; simp)
    have hsingleS : ∀ p ∈ singlePreOf (toMsg m), p ∈ S_ref := by
      intro p hp
      rcases hSide with ⟨hS, _⟩ | ⟨hS, _⟩
      · exact hS p (by unfold sVerR verifyStage1Preimages; simp [hp])
      · exact hS p (by unfold sVerS verifyStage1Preimages; simp [hp])
    -- Step 3: `bip143GeneralOutputsSim = bip143GeneralOutputsSha256d` for all `v : Fin 256`.
    have hgen_eq : ∀ v : Fin 256,
        bip143GeneralOutputsSim (by omega) p_prev p_seq R_in RO' hPrev' hSeq' cPre m toMsg s v =
          bip143GeneralOutputsSha256d (by omega) R (toMsg m) (bytes32EquivBitVec256.symm s) v := fun v =>
      bip143GeneralOutputsSim_eq_sha256d (by omega) isKdf toMsg p_prev p_seq hPrev32 hSeq32
        hPrevNotKdf hSeqNotKdf hOutNotKdf hSingleNotKdf R_kdf R_in RO_s1 R_out hPrev_d hSeq_d
        S_ref U_ref hPrev_len hSeq_len hnb m s cPre hcPre_full houtS hsingleS hU_and_p2sh.2 v
    -- Step 4: `sVerR = sVerS` (hence every entry of `sVerS` is in `S_ref`).
    have hsVer_eq : sVerR = sVerS := by
      dsimp only [sVerR, sVerS]
      unfold verifyStage1Preimages
      have h1 : sha256d (by omega) R p_prev = hPrev' := hhPrev_eq.symm
      have h2 : sha256d (by omega) R p_seq = hSeq' := hhSeq_eq.symm
      have h3 : sha256d (by omega) R (encOutB toMsg m s) = RO' (encOutB toMsg m s) :=
        (hout_eq_of_mem m s houtS).symm
      have h4 : ∀ v : Fin 256,
          bip143GeneralOutputsSha256d (by omega) R (toMsg m) (bytes32EquivBitVec256.symm s) v =
            bip143GeneralOutputsSim (by omega) p_prev p_seq R_in RO' hPrev' hSeq' cPre m toMsg s v :=
        fun v => (hgen_eq v).symm
      simp only [h1, h2, h3, h4]
    have hsVerS_sub : ∀ p ∈ sVerS, p ∈ S_ref := by
      rcases hSide with ⟨hS, _⟩ | ⟨hS, _⟩
      · rw [← hsVer_eq]; exact hS
      · exact hS
    -- Step 5: `chalR (m, (s, lt)) = chalS (m, (s, lt))` and non-ALL digests match for all `(i, v)`.
    have hsigCan_sub : ∀ i : Fin d, encSigB spec hSigBound hPrev' hSeq' i (RO' (encOutB toMsg m s)) lt ∈ S_ref := by
      intro i
      apply hsVerS_sub
      unfold sVerS verifyStage1Preimages
      simp only [List.mem_append, List.mem_ofFn]
      exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    have hchal_eq : chalR (m, (s, lt)) = chalS (m, (s, lt)) :=
      hchal_eq_of_mem m s lt houtS hsigCan_sub
    have hnonAll_eq : ∀ i v,
        bip143NonAllSha256dDigest (by omega) (spec.toContextWithR h36 R)
          (bip143EncodeSig_toContext_le spec hSigBound _ _) R (toMsg m) s lt i v =
        bip143NonAllSimDigest (by omega) spec hSigBound p_prev p_seq R_in RO' hPrev' hSeq' cPre toMsg m s lt i v := by
      intro i v
      have hpre_mem : generalSigB spec hSigBound hPrev' hSeq' i
          (bip143GeneralOutputsSim (by omega) p_prev p_seq R_in RO' hPrev' hSeq' cPre m toMsg s v) lt v ∈ S_ref := by
        by_cases hv1 : v = 1
        · subst hv1
          rw [generalSigB_one spec hHashType]
          have h1 : bip143GeneralOutputsSim (by omega) p_prev p_seq R_in RO' hPrev' hSeq' cPre m toMsg s 1 =
              RO' (encOutB toMsg m s) := by
            unfold bip143GeneralOutputsSim; simp
          rw [h1]
          exact hsigCan_sub i
        · apply hsVerS_sub
          unfold sVerS verifyStage1Preimages
          simp only [List.mem_append, List.mem_flatMap, List.mem_ofFn]
          exact Or.inr ⟨v, mem_nonAllHashTypes hv1, i, rfl⟩
      have hro_s := hsig_eq_of_mem i _ lt v hpre_mem
      unfold bip143NonAllSha256dDigest bip143NonAllSimDigest
      apply congrArg bytes32EquivFin256
      rw [hro_s]
      apply congrArg (sha256d (by omega) R)
      unfold generalSigB
      have htb : ∀ {bs₁ bs₂ : List UInt8} (h₁ : bs₁.length ≤ maxLen) (h₂ : bs₂.length ≤ maxLen),
          bs₁ = bs₂ → toBoundedBytes bs₁ h₁ = toBoundedBytes bs₂ h₂ := by
        rintro _ _ _ _ rfl; rfl
      exact htb _ _ (by rw [← hctx_eq, ← hgen_eq v])
    exact ⟨hU_and_p2sh.1, hsVer_eq, hchal_eq, hnonAll_eq⟩
  -- Main proof: Phase 1 → (if request: honest sign + Phase 2) → verification tail.
  let t1R := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in (fun _ u => R_out u) [] [] a
  let t1S := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
    (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq') [] [] a
  have ht1R_inv := traceSha256Strat_cache_inv isKdf toMsg p_prev p_seq H R_kdf R_in (fun _ u => R_out u)
    [] [] a (fun _ h => by simp at h)
  have ht1S_inv := traceSha256Strat_cache_inv isKdf toMsg p_prev p_seq H R_kdf R_in
    (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq') [] [] a (fun _ h => by simp at h)
  -- Phase-1 coverage from `hcov` (regardless of whether `t1R.1` / `t1S.1` is `.output` or `.request`).
  have ht1_cov : ((∀ x ∈ t1R.2.1, x.2 ∈ S_ref) ∧ (∀ u ∈ t1R.2.2, u ∈ U_ref)) ∨
      ((∀ x ∈ t1S.2.1, x.2 ∈ S_ref) ∧ (∀ u ∈ t1S.2.2, u ∈ U_ref)) := by
    have hP2_sub : ∀ (ans32 : List (Bytes32 × BoundedBytes maxLen) → Bytes32 → Bytes32)
        (m : M) (c : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32) (u : Bytes32),
        u ∈ u32s → u ∈ p2shExtraU32 toMsg p_prev p_seq R_in ans32 m c u32s := by
      intro ans32 m c u32s u hu
      unfold p2shExtraU32
      cases p2shFirstOut? toMsg m with
      | none => exact hu
      | some u₁ =>
        dsimp only; split_ifs
        · exact hu
        · exact List.mem_cons_of_mem _ hu
        · exact List.mem_cons_of_mem _ hu
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)
    rcases hcov with ⟨hS, hU⟩ | ⟨hS, hU⟩
    · left
      cases hmv : t1R.1 with
      | output m ρ g =>
        rw [fullSha256Trace_output hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
          _ _ _ _ _ chalR ss μs a m ρ g hmv] at hS hU
        dsimp only at hS hU
        refine ⟨fun x hx => hS x.2 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) hx))),
                fun u hu => hU u ?_⟩
        split_ifs
        · exact hu
        · exact hP2_sub _ m t1R.2.1 t1R.2.2 u hu
      | request m next =>
        rw [fullSha256Trace_request hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
          _ _ _ _ _ chalR ss μs a m next hmv] at hS hU
        dsimp only at hS hU
        have ht2_inv := traceSha256Strat_cache_inv isKdf toMsg p_prev p_seq H R_kdf R_in (fun _ u => R_out u)
          t1R.2.1 t1R.2.2 (next (hspec.sign H chalR k m ss μs)) ht1R_inv.2.1
        refine ⟨fun x hx => hS x.2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) (ht2_inv.1 x hx))))),
                fun u hu => hU u ?_⟩
        split_ifs
        · exact ht2_inv.2.2 u hu
        · exact hP2_sub _ _ _ _ u (ht2_inv.2.2 u hu)
    · right
      cases hmv : t1S.1 with
      | output m ρ g =>
        rw [fullSha256Trace_output hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
          _ _ _ _ _ chalS ss μs a m ρ g hmv] at hS hU
        dsimp only at hS hU
        refine ⟨fun x hx => hS x.2 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) hx))),
                fun u hu => hU u ?_⟩
        split_ifs
        · exact hu
        · exact hP2_sub _ m t1S.2.1 t1S.2.2 u hu
      | request m next =>
        rw [fullSha256Trace_request hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
          _ _ _ _ _ chalS ss μs a m next hmv] at hS hU
        dsimp only at hS hU
        have ht2_inv := traceSha256Strat_cache_inv isKdf toMsg p_prev p_seq H R_kdf R_in
          (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq')
          t1S.2.1 t1S.2.2 (next (hspec.sign H chalS k m ss μs)) ht1S_inv.2.1
        refine ⟨fun x hx => hS x.2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) (ht2_inv.1 x hx))))),
                fun u hu => hU u ?_⟩
        split_ifs
        · exact ht2_inv.2.2 u hu
        · exact hP2_sub _ _ _ _ u (ht2_inv.2.2 u hu)
  have ht1_eq : t1R = t1S := htrace_eq_of_cov a [] [] (fun _ h => by simp at h) ht1_cov
  have haR_eq : a.run H R = t1R.1 :=
    (traceSha256Strat_real_fst isKdf toMsg p_prev p_seq H R_kdf R_in R_out [] [] a).symm
  have hsimA_eq : (simSha256Tree (by omega) isKdf isSig p_prev p_seq R_in hPrev' hSeq' a).run H RO' =
      (match t1S.1 with
       | .output m ρ g => .output m ρ g
       | .request m next =>
         .request m fun rep =>
           simSha256Strat (by omega) isKdf isSig p_prev p_seq R_in hPrev' hSeq'
             (fun out _ => .done out) t1S.2.1 (next rep)) := by
    unfold simSha256Tree
    rw [traceSha256Strat_sim_run (by omega) isKdf isSig toMsg p_prev p_seq H R_kdf R_in ω'.2.1 ω'.1 hPrev' hSeq']
    cases t1S.1 <;> rfl
  -- Now split on `t1S.1`!
  rw [haR_eq, hsimA_eq, ht1_eq]
  cases hmv : t1S.1 with
  | output m ρ g =>
    have hmvR : t1R.1 = .output m ρ g := (congrArg Prod.fst ht1_eq).trans hmv
    have hc1_S : ∀ x ∈ t1S.2.1, x.2 ∈ S_ref := by
      rcases ht1_cov with ⟨hS, _⟩ | ⟨hS, _⟩
      · rw [← ht1_eq]; exact hS
      · exact hS
    have hrec1 : encOutB toMsg m ρ.1 ∈ t1S.2.1.map Prod.snd → ∀ u₁, p2shFirstOut? toMsg m = some u₁ →
        let cPre := cacheBefore (encOutB toMsg m ρ.1) t1S.2.1
        (u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cPre.lookup u₁).isSome ∨ u₁ ∈ t1S.2.2) ∧
        (R_out u₁ = R_in p_prev ∨ R_out u₁ = R_in p_seq ∨ (cPre.lookup (R_out u₁)).isSome ∨ R_out u₁ ∈ t1S.2.2) := by
      intro hmem u₁ hp2
      rw [← ht1_eq] at hmem ⊢
      exact traceSha256Strat_p2sh_recorded isKdf toMsg p_prev p_seq H R_kdf R_in (fun _ u => R_out u)
        [] [] a (fun _ h => by simp at h) m ρ.1 u₁ hp2 (by simp) hmem
    have hvSide :
        ((∀ p ∈ verifyStage1Preimages spec hSigBound toMsg (sha256d (by omega) R p_prev)
            (sha256d (by omega) R p_seq) (sha256d (by omega) R)
            (fun m' s' v => bip143GeneralOutputsSha256d (by omega) R (toMsg m') (bytes32EquivBitVec256.symm s') v)
            m ρ.1 ρ.2, p ∈ S_ref) ∧
         (∀ u ∈ (if encOutB toMsg m ρ.1 ∈ t1S.2.1.map Prod.snd then t1S.2.2
            else p2shExtraU32 toMsg p_prev p_seq R_in (fun _ u => R_out u) m t1S.2.1 t1S.2.2), u ∈ U_ref)) ∨
        ((∀ p ∈ verifyStage1Preimages spec hSigBound toMsg hPrev' hSeq' RO'
            (fun m' s' v => bip143GeneralOutputsSim (by omega) p_prev p_seq R_in RO' hPrev' hSeq'
              (cacheBefore (encOutB toMsg m ρ.1) t1S.2.1) m' toMsg s' v) m ρ.1 ρ.2, p ∈ S_ref) ∧
         (∀ u ∈ (if encOutB toMsg m ρ.1 ∈ t1S.2.1.map Prod.snd then t1S.2.2
            else p2shExtraU32 toMsg p_prev p_seq R_in
              (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq') m t1S.2.1 t1S.2.2), u ∈ U_ref)) := by
      rcases hcov with ⟨hS, hU⟩ | ⟨hS, hU⟩
      · left
        rw [fullSha256Trace_output hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
          _ _ _ _ _ chalR ss μs a m ρ g hmvR] at hS hU
        dsimp only at hS hU
        change ∀ p ∈ [p_prev, p_seq] ++ t1R.2.1.map Prod.snd ++ _, p ∈ S_ref at hS
        change ∀ u ∈ (if encOutB toMsg m ρ.1 ∈ t1R.2.1.map Prod.snd then t1R.2.2
          else p2shExtraU32 toMsg p_prev p_seq R_in (fun _ u => R_out u) m t1R.2.1 t1R.2.2), u ∈ U_ref at hU
        rw [ht1_eq] at hS hU
        exact ⟨fun p hp => hS p (List.mem_append_right _ hp), hU⟩
      · right
        rw [fullSha256Trace_output hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
          _ _ _ _ _ chalS ss μs a m ρ g hmv] at hS hU
        dsimp only at hS hU
        exact ⟨fun p hp => hS p (List.mem_append_right _ hp), hU⟩
    obtain ⟨hUeq, hsVeq, hchaleq, hnonAllEq⟩ :=
      hverify_eq m ρ.1 ρ.2 t1S.2.1 t1S.2.2 ht1S_inv.2.1 hc1_S hrec1 hvSide
    constructor
    · rw [fullSha256Trace_output hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
            _ _ _ _ _ chalR ss μs a m ρ g hmvR,
          fullSha256Trace_output hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
            _ _ _ _ _ chalS ss μs a m ρ g hmv]
      change ([p_prev, p_seq] ++ t1R.2.1.map Prod.snd ++ _,
              if encOutB toMsg m ρ.1 ∈ t1R.2.1.map Prod.snd then t1R.2.2
              else p2shExtraU32 toMsg p_prev p_seq R_in (fun _ u => R_out u) m t1R.2.1 t1R.2.2) =
             ([p_prev, p_seq] ++ t1S.2.1.map Prod.snd ++ _, _)
      rw [ht1_eq]
      exact Prod.ext (by rw [hsVeq]) hUeq
    · dsimp only
      exact verifyWith_congr_nonAll c checkOfNonAll H (c.base.pk k) g _ _ _ _ hnonAllEq hchaleq
  | request m next =>
    have hmvR : t1R.1 = .request m next := (congrArg Prod.fst ht1_eq).trans hmv
    -- Step R1: Honest signing preimages are in `S_ref`, so `repR = repS` and `sHonR = sHonS`.
    have hHon_and_rep :
        hspec.sign H chalR k m ss μs = hspec.sign H chalS k m ss μs ∧
        honestStage1Preimages spec hSigBound toMsg (sha256d (by omega) R p_prev)
          (sha256d (by omega) R p_seq) (sha256d (by omega) R) hspec m ss μs =
        honestStage1Preimages spec hSigBound toMsg hPrev' hSeq' RO' hspec m ss μs := by
      have hHon_sub :
          (∀ p ∈ honestStage1Preimages spec hSigBound toMsg (sha256d (by omega) R p_prev)
            (sha256d (by omega) R p_seq) (sha256d (by omega) R) hspec m ss μs, p ∈ S_ref) ∨
          (∀ p ∈ honestStage1Preimages spec hSigBound toMsg hPrev' hSeq' RO' hspec m ss μs, p ∈ S_ref) := by
        rcases hcov with ⟨hS, _⟩ | ⟨hS, _⟩
        · left
          rw [fullSha256Trace_request hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
            _ _ _ _ _ chalR ss μs a m next hmvR] at hS
          dsimp only at hS
          exact fun p hp => hS p (List.mem_append_left _ (List.mem_append_right _ hp))
        · right
          rw [fullSha256Trace_request hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
            _ _ _ _ _ chalS ss μs a m next hmv] at hS
          dsimp only at hS
          exact fun p hp => hS p (List.mem_append_left _ (List.mem_append_right _ hp))
      have houtHon : ∀ ρ ∈ hspec.labelsOf ss μs, encOutB toMsg m ρ.1 ∈ S_ref := by
        intro ρ hρ
        obtain ⟨e, he⟩ := hspec.labelsOf_salt ss μs ρ hρ
        rcases hHon_sub with hS | hS
        · apply hS; unfold honestStage1Preimages; simp only [List.mem_append, List.mem_ofFn]
          exact Or.inl ⟨e, by rw [he]⟩
        · apply hS; unfold honestStage1Preimages; simp only [List.mem_append, List.mem_ofFn]
          exact Or.inl ⟨e, by rw [he]⟩
      have hsigHon : ∀ ρ ∈ hspec.labelsOf ss μs, ∀ i : Fin d,
          encSigB spec hSigBound hPrev' hSeq' i (RO' (encOutB toMsg m ρ.1)) ρ.2 ∈ S_ref := by
        intro ρ hρ i
        rcases hHon_sub with hS | hS
        · have ho := hout_eq_of_mem m ρ.1 (houtHon ρ hρ)
          rw [ho, hhPrev_eq, hhSeq_eq]
          apply hS; unfold honestStage1Preimages; simp only [List.mem_append, List.mem_flatMap, List.mem_ofFn]
          exact Or.inr ⟨ρ, hρ, i, rfl⟩
        · apply hS; unfold honestStage1Preimages; simp only [List.mem_append, List.mem_flatMap, List.mem_ofFn]
          exact Or.inr ⟨ρ, hρ, i, rfl⟩
      have hrepEq : hspec.sign H chalR k m ss μs = hspec.sign H chalS k m ss μs :=
        hspec.congr_labels H chalR chalS k m ss μs fun ρ hρ =>
          hchal_eq_of_mem m ρ.1 ρ.2 (houtHon ρ hρ) (hsigHon ρ hρ)
      have hsHonEq :
          honestStage1Preimages spec hSigBound toMsg (sha256d (by omega) R p_prev)
            (sha256d (by omega) R p_seq) (sha256d (by omega) R) hspec m ss μs =
          honestStage1Preimages spec hSigBound toMsg hPrev' hSeq' RO' hspec m ss μs := by
        unfold honestStage1Preimages
        rw [← hhPrev_eq, ← hhSeq_eq]
        apply congrArg (List.append _)
        refine List.flatMap_congr fun ρ hρ => ?_
        apply congrArg List.ofFn
        funext i
        rw [← hout_eq_of_mem m ρ.1 (houtHon ρ hρ)]
      exact ⟨hrepEq, hsHonEq⟩
    obtain ⟨hrepEq, hsHonEq⟩ := hHon_and_rep
    let rep := hspec.sign H chalS k m ss μs
    let t2R := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in (fun _ u => R_out u)
      t1S.2.1 t1S.2.2 (next rep)
    let t2S := traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
      (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq') t1S.2.1 t1S.2.2 (next rep)
    have ht2_cov : ((∀ x ∈ t2R.2.1, x.2 ∈ S_ref) ∧ (∀ u ∈ t2R.2.2, u ∈ U_ref)) ∨
        ((∀ x ∈ t2S.2.1, x.2 ∈ S_ref) ∧ (∀ u ∈ t2S.2.2, u ∈ U_ref)) := by
      have hP2_sub : ∀ (ans32 : List (Bytes32 × BoundedBytes maxLen) → Bytes32 → Bytes32)
          (m' : M) (c : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32) (u : Bytes32),
          u ∈ u32s → u ∈ p2shExtraU32 toMsg p_prev p_seq R_in ans32 m' c u32s := by
        intro ans32 m' c u32s u hu
        unfold p2shExtraU32
        cases p2shFirstOut? toMsg m' with
        | none => exact hu
        | some u₁ =>
          dsimp only; split_ifs
          · exact hu
          · exact List.mem_cons_of_mem _ hu
          · exact List.mem_cons_of_mem _ hu
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)
      rcases hcov with ⟨hS, hU⟩ | ⟨hS, hU⟩
      · left
        rw [fullSha256Trace_request hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
          _ _ _ _ _ chalR ss μs a m next hmvR] at hS hU
        dsimp only at hS hU
        change ∀ p ∈ [p_prev, p_seq] ++ (traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in (fun _ u => R_out u)
          t1R.2.1 t1R.2.2 (next (hspec.sign H chalR k m ss μs))).2.1.map Prod.snd ++ _ ++ _, p ∈ S_ref at hS
        have ht2R_eq : traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in (fun _ u => R_out u)
            t1R.2.1 t1R.2.2 (next (hspec.sign H chalR k m ss μs)) = t2R := by
          dsimp only [t2R, rep]; rw [ht1_eq, hrepEq]
        rw [ht2R_eq] at hS hU
        refine ⟨fun x hx => hS x.2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) hx)))),
                fun u hu => hU u ?_⟩
        split_ifs
        · exact hu
        · exact hP2_sub _ _ _ _ u hu
      · right
        rw [fullSha256Trace_request hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
          _ _ _ _ _ chalS ss μs a m next hmv] at hS hU
        dsimp only at hS hU
        refine ⟨fun x hx => hS x.2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) hx)))),
                fun u hu => hU u ?_⟩
        split_ifs
        · exact hu
        · exact hP2_sub _ _ _ _ u hu
    have ht2_eq : t2R = t2S := htrace_eq_of_cov (next rep) t1S.2.1 t1S.2.2 ht1S_inv.2.1 ht2_cov
    have ht2S_inv := traceSha256Strat_cache_inv isKdf toMsg p_prev p_seq H R_kdf R_in
      (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq') t1S.2.1 t1S.2.2 (next rep) ht1S_inv.2.1
    have hc2_S : ∀ x ∈ t2S.2.1, x.2 ∈ S_ref := by
      rcases ht2_cov with ⟨hS, _⟩ | ⟨hS, _⟩
      · rw [← ht2_eq]; exact hS
      · exact hS
    let out := t2S.1
    have hrec2 : encOutB toMsg out.1 out.2.1.1 ∈ t2S.2.1.map Prod.snd →
        ∀ u₁, p2shFirstOut? toMsg out.1 = some u₁ →
        let cPre := cacheBefore (encOutB toMsg out.1 out.2.1.1) t2S.2.1
        (u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cPre.lookup u₁).isSome ∨ u₁ ∈ t2S.2.2) ∧
        (R_out u₁ = R_in p_prev ∨ R_out u₁ = R_in p_seq ∨ (cPre.lookup (R_out u₁)).isSome ∨ R_out u₁ ∈ t2S.2.2) := by
      intro hmem u₁ hp2
      by_cases hmem1 : encOutB toMsg out.1 out.2.1.1 ∈ t1S.2.1.map Prod.snd
      · obtain ⟨pre2, hpre2⟩ := traceSha256Strat_cache_suffix isKdf toMsg p_prev p_seq H R_kdf R_in
          (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq') t1S.2.1 t1S.2.2 (next rep)
        have hcPreEq : cacheBefore (encOutB toMsg out.1 out.2.1.1) t2S.2.1 =
            cacheBefore (encOutB toMsg out.1 out.2.1.1) t1S.2.1 := by
          rw [hpre2, cacheBefore_append_of_mem _ pre2 _ hmem1]
        have hmem1R : encOutB toMsg out.1 out.2.1.1 ∈ t1R.2.1.map Prod.snd := by
          rw [ht1_eq]; exact hmem1
        have h1 := traceSha256Strat_p2sh_recorded isKdf toMsg p_prev p_seq H R_kdf R_in (fun _ u => R_out u)
          [] [] a (fun _ h => by simp at h) out.1 out.2.1.1 u₁ hp2 (by simp) hmem1R
        change (let cPre := cacheBefore (encOutB toMsg out.1 out.2.1.1) t1R.2.1
          (u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cPre.lookup u₁).isSome ∨ u₁ ∈ t1R.2.2) ∧
          (R_out u₁ = R_in p_prev ∨ R_out u₁ = R_in p_seq ∨ (cPre.lookup (R_out u₁)).isSome ∨ R_out u₁ ∈ t1R.2.2)) at h1
        rw [ht1_eq] at h1
        dsimp only
        rw [hcPreEq]
        exact ⟨h1.1.imp_right (fun h => h.imp_right (fun h => h.imp_right (ht2S_inv.2.2 u₁))),
               h1.2.imp_right (fun h => h.imp_right (fun h => h.imp_right (ht2S_inv.2.2 (R_out u₁))))⟩
      · rw [← ht2_eq] at hmem ⊢
        exact traceSha256Strat_p2sh_recorded isKdf toMsg p_prev p_seq H R_kdf R_in (fun _ u => R_out u)
          t1S.2.1 t1S.2.2 (next rep) ht1S_inv.2.1 out.1 out.2.1.1 u₁ hp2 hmem1 hmem
    have hvSide :
        ((∀ p ∈ verifyStage1Preimages spec hSigBound toMsg (sha256d (by omega) R p_prev)
            (sha256d (by omega) R p_seq) (sha256d (by omega) R)
            (fun m' s' v => bip143GeneralOutputsSha256d (by omega) R (toMsg m') (bytes32EquivBitVec256.symm s') v)
            out.1 out.2.1.1 out.2.1.2, p ∈ S_ref) ∧
         (∀ u ∈ (if encOutB toMsg out.1 out.2.1.1 ∈ t2S.2.1.map Prod.snd then t2S.2.2
            else p2shExtraU32 toMsg p_prev p_seq R_in (fun _ u => R_out u) out.1 t2S.2.1 t2S.2.2), u ∈ U_ref)) ∨
        ((∀ p ∈ verifyStage1Preimages spec hSigBound toMsg hPrev' hSeq' RO'
            (fun m' s' v => bip143GeneralOutputsSim (by omega) p_prev p_seq R_in RO' hPrev' hSeq'
              (cacheBefore (encOutB toMsg out.1 out.2.1.1) t2S.2.1) m' toMsg s' v)
            out.1 out.2.1.1 out.2.1.2, p ∈ S_ref) ∧
         (∀ u ∈ (if encOutB toMsg out.1 out.2.1.1 ∈ t2S.2.1.map Prod.snd then t2S.2.2
            else p2shExtraU32 toMsg p_prev p_seq R_in
              (resolve32 (by omega) p_prev p_seq R_in RO' hPrev' hSeq') out.1 t2S.2.1 t2S.2.2), u ∈ U_ref)) := by
      rcases hcov with ⟨hS, hU⟩ | ⟨hS, hU⟩
      · left
        rw [fullSha256Trace_request hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
          _ _ _ _ _ chalR ss μs a m next hmvR] at hS hU
        dsimp only at hS hU
        have ht2R_eq : traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in (fun _ u => R_out u)
            t1R.2.1 t1R.2.2 (next (hspec.sign H chalR k m ss μs)) = t2R := by
          dsimp only [t2R, rep]; rw [ht1_eq, hrepEq]
        rw [ht2R_eq, ht2_eq] at hS hU
        exact ⟨fun p hp => hS p (List.mem_append_right _ hp), hU⟩
      · right
        rw [fullSha256Trace_request hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
          _ _ _ _ _ chalS ss μs a m next hmv] at hS hU
        dsimp only at hS hU
        exact ⟨fun p hp => hS p (List.mem_append_right _ hp), hU⟩
    obtain ⟨hUeq, hsVeq, hchaleq, hnonAllEq⟩ :=
      hverify_eq out.1 out.2.1.1 out.2.1.2 t2S.2.1 t2S.2.2 ht2S_inv.2.1 hc2_S hrec2 hvSide
    have hnextR : (next rep).run H R = out := by
      rw [← traceSha256Strat_real_fst isKdf toMsg p_prev p_seq H R_kdf R_in R_out t1S.2.1 t1S.2.2 (next rep)]
      exact congrArg Prod.fst ht2_eq
    have hnextS : (simSha256Strat (by omega) isKdf isSig p_prev p_seq R_in hPrev' hSeq'
        (fun o _ => .done o) t1S.2.1 (next rep)).run H RO' = out := by
      rw [traceSha256Strat_sim_run (by omega) isKdf isSig toMsg p_prev p_seq H R_kdf R_in ω'.2.1 ω'.1 hPrev' hSeq']
      rfl
    constructor
    · rw [fullSha256Trace_request hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
            _ _ _ _ _ chalR ss μs a m next hmvR,
          fullSha256Trace_request hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
            _ _ _ _ _ chalS ss μs a m next hmv]
      have ht2R_eq : traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in (fun _ u => R_out u)
          t1R.2.1 t1R.2.2 (next (hspec.sign H chalR k m ss μs)) = t2R := by
        dsimp only [t2R, rep]; rw [ht1_eq, hrepEq]
      rw [ht2R_eq, ht2_eq]
      exact Prod.ext (by rw [hsHonEq, hsVeq]) hUeq
    · dsimp only
      dsimp only [chalR, chalS, R, RO', hPrev', hSeq', p_prev, p_seq, ω', rep] at hrepEq hnextR hnextS
      rw [hrepEq, hnextR, hnextS]
      change (rule m rep out ∧ verifyWith c _ H _ _ out.1 out.2.1 out.2.2 = true) ↔
             (rule m rep out ∧ verifyWith c _ H _ _ out.1 out.2.1 out.2.2 = true)
      exact and_congr Iff.rfl (verifyWith_congr_nonAll c checkOfNonAll H (c.base.pk k) out.2.2 _ _ _ _
        hnonAllEq hchaleq)

/-- **Master Fixed-`(H, k, a)` Public SHA-256 → Single-RO Reduction.**
    Reduces the real public-SHA-256 experiment (single `R` for KDF, double `R(embed32(R(·)))`
    for `hashPrevouts`, `hashSequence`, `hashOutputs`, and ALL + non-ALL sighashes) to the
    Single-RO experiment over `(hPrev, hSeq, R_in, RO)` with explicit proved stage-1 collision
    and unrevealed-inner-digest hit term
    `(N_in.choose 2 + (2 * qR + 2) * N_in) / 2^256`,
    where `N_in = qR + E + d * hspec.tries + 256 * d + 4`. -/
theorem sha256_to_singleRO_fixed {d E maxLen : Nat} (h36 : 36 ≤ maxLen)
    [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (hspec : HonestSignSpec X V K M (BitVec 256) (BitVec 32) (Fin d → Scalar) G E)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (spec : Bip143VaultSpec d) (hHashType : spec.hashType = 1)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hPrevNotKdf : ¬ isKdf (prevoutsPre spec h36))
    (hSeqNotKdf : ¬ isKdf (sequencePre spec (by omega)))
    (hOutNotKdf : ∀ m s, ¬ isKdf (encOutB toMsg m s))
    (hSigNotKdf : ∀ hPrev hSeq i oh lt v, ¬ isKdf (generalSigB spec hSigBound hPrev hSeq i oh lt v))
    (hSingleNotKdf : ∀ m p, p ∈ singlePreOf (toMsg m) → ¬ isKdf p)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → Scalar) → G → Bool)
    (rule : WinRule M (BitVec 256 × BitVec 32) G)
    (kdfSalt : (BoundedBytes maxLen → Bytes32) → Fin E → BitVec 256)
    (kdfMask : (BoundedBytes maxLen → Bytes32) → Fin E → BitVec 32)
    (hkdfSalt_eq : ∀ R_kdf R₁ R_out, kdfSalt (combine3 isKdf R_kdf R₁ R_out) = kdfSalt R_kdf)
    (hkdfMask_eq : ∀ R_kdf R₁ R_out, kdfMask (combine3 isKdf R_kdf R₁ R_out) = kdfMask R_kdf)
    (H : X → V) (k : K)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (qR : Nat)
    (hR : a.PredROWithin (fun _ => True) (SingleROMove.PredROWithin (fun _ => True)) qR) :
    let p_prev := prevoutsPre spec h36
    let p_seq := sequencePre spec (by omega)
    let N_in := qR + E + d * hspec.tries + 256 * d + 4
    Pr{let R ← $ᵗ (BoundedBytes maxLen → Bytes32)}[
      let pk := c.base.pk k
      let chal := sha256dChal h36 spec hSigBound toMsg red R
      let ctx := spec.toContextWithR h36 R
      let chk (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
        checkOfNonAll (fun i v => bip143NonAllSha256dDigest (by omega) ctx
          (bip143EncodeSig_toContext_le spec hSigBound _ _) R (toMsg l.1) l.2.1 l.2.2 i v) pk' z g
      match a.run H R with
      | .output m ρ g => verifyWith c chk H chal pk m ρ g = true
      | .request m next =>
        let rep := hspec.sign H chal k m (kdfSalt R) (kdfMask R)
        let out := (next rep).run H R
        rule m rep out ∧ verifyWith c chk H chal pk out.1 out.2.1 out.2.2 = true] ≤
    Pr{let hPrev ← $ᵗ Bytes32
       let hSeq ← $ᵗ Bytes32
       let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
       let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)}[
      let pk := c.base.pk k
      let simA := simSha256Tree (by omega) isKdf isSig p_prev p_seq R_in hPrev hSeq a
      let chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar) := fun l i =>
        red.reduce (bytes32EquivFin256 (RO (encSigB spec hSigBound hPrev hSeq i
          (RO (encOutB toMsg l.1 l.2.1)) l.2.2)))
      let chk (cPre : List (Bytes32 × BoundedBytes maxLen))
          (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
        checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec hSigBound p_prev p_seq R_in RO
          hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
      let tr1 := traceSha256Strat isKdf toMsg p_prev p_seq H RO R_in
        (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
      match simA.run H RO with
      | .output m ρ g =>
        let cPre := cacheBefore (encOutB toMsg m ρ.1) tr1.2.1
        verifyWith c (chk cPre) H chal pk m ρ g = true
      | .request m next =>
        let rep := hspec.sign H chal k m (kdfSalt RO) (kdfMask RO)
        let out := (next rep).run H RO
        let tr2 := match tr1.1 with
          | .output _ _ _ => tr1.2.1
          | .request _ next0 =>
            (traceSha256Strat isKdf toMsg p_prev p_seq H RO R_in
              (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
        let cPre := cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2
        rule m rep out ∧ verifyWith c (chk cPre) H chal pk out.1 out.2.1 out.2.2 = true] +
      ((N_in.choose 2 + (2 * qR + 2) * N_in : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  dsimp only
  let p_prev : BoundedBytes maxLen := prevoutsPre spec h36
  let p_seq : BoundedBytes maxLen := sequencePre spec (by omega)
  have hp_ne : p_prev ≠ p_seq := prevoutsPre_ne_sequencePre spec h36 (by omega)
  let N_in := qR + E + d * hspec.tries + 256 * d + 4
  let ε : ℝ≥0∞ := ((N_in.choose 2 + (2 * qR + 2) * N_in : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)
  let pk := c.base.pk k
  let realWin (R : BoundedBytes maxLen → Bytes32) : Prop :=
    let chal := sha256dChal h36 spec hSigBound toMsg red R
    let ctx := spec.toContextWithR h36 R
    let chk (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
      checkOfNonAll (fun i v => bip143NonAllSha256dDigest (by omega) ctx
        (bip143EncodeSig_toContext_le spec hSigBound _ _) R (toMsg l.1) l.2.1 l.2.2 i v) pk' z g
    match a.run H R with
    | .output m ρ g => verifyWith c chk H chal pk m ρ g = true
    | .request m next =>
      let rep := hspec.sign H chal k m (kdfSalt R) (kdfMask R)
      let out := (next rep).run H R
      rule m rep out ∧ verifyWith c chk H chal pk out.1 out.2.1 out.2.2 = true
  let simWin (hPrev hSeq : Bytes32) (R_in RO : BoundedBytes maxLen → Bytes32) : Prop :=
    let simA := simSha256Tree (by omega) isKdf isSig p_prev p_seq R_in hPrev hSeq a
    let chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar) := fun l i =>
      red.reduce (bytes32EquivFin256 (RO (encSigB spec hSigBound hPrev hSeq i
        (RO (encOutB toMsg l.1 l.2.1)) l.2.2)))
    let chk (cPre : List (Bytes32 × BoundedBytes maxLen))
        (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
      checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec hSigBound p_prev p_seq R_in RO
        hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
    let tr1 := traceSha256Strat isKdf toMsg p_prev p_seq H RO R_in
      (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
    match simA.run H RO with
    | .output m ρ g =>
      let cPre := cacheBefore (encOutB toMsg m ρ.1) tr1.2.1
      verifyWith c (chk cPre) H chal pk m ρ g = true
    | .request m next =>
      let rep := hspec.sign H chal k m (kdfSalt RO) (kdfMask RO)
      let out := (next rep).run H RO
      let tr2 := match tr1.1 with
        | .output _ _ _ => tr1.2.1
        | .request _ next0 =>
          (traceSha256Strat isKdf toMsg p_prev p_seq H RO R_in
            (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
      let cPre := cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2
      rule m rep out ∧ verifyWith c (chk cPre) H chal pk out.1 out.2.1 out.2.2 = true
  let simBad (hPrev hSeq : Bytes32) (R_in RO : BoundedBytes maxLen → Bytes32) : Prop :=
    let chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar) := fun l i =>
      red.reduce (bytes32EquivFin256 (RO (encSigB spec hSigBound hPrev hSeq i
        (RO (encOutB toMsg l.1 l.2.1)) l.2.2)))
    let tr := fullSha256Trace hspec isKdf spec hSigBound toMsg p_prev p_seq H k RO R_in
      (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) hPrev hSeq RO
      (fun cPre m s v => bip143GeneralOutputsSim (by omega) p_prev p_seq R_in RO hPrev hSeq cPre m toMsg s v)
      chal (kdfSalt RO) (kdfMask RO) a
    badSha256 R_in tr.1 tr.2
  -- Step 1: Split `R` via `prEvent_combine3`, add unused `(RO_s1, hPrev, hSeq)`, and apply `swapOuter` bijection.
  let Ω := (Bytes32 → Bytes32) × (BoundedBytes maxLen → Bytes32) × Bytes32 × Bytes32
  have hstep1 :
      Pr{let R ← $ᵗ (BoundedBytes maxLen → Bytes32)}[realWin R] ≤
      Pr{let R_kdf ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let ω ← $ᵗ Ω}[
        simWin ω.2.2.1 ω.2.2.2 R_in (combine3 isKdf R_kdf ω.2.1 ω.1)] +
      Pr{let R_kdf ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let ω ← $ᵗ Ω}[
        simBad ω.2.2.1 ω.2.2.2 R_in (combine3 isKdf R_kdf ω.2.1 ω.1)] := by
    rw [prEvent_combine3 (by omega) isKdf realWin]
    have hadd :
        Pr{let R_kdf ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let R_out ← $ᵗ (Bytes32 → Bytes32)}[realWin (combine3 isKdf R_kdf R_in R_out)] =
        Pr{let R_kdf ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let ω ← $ᵗ Ω}[realWin (combine3 isKdf R_kdf R_in ω.1)] := by
      refine prEvent_bind_congr' _ _ _ fun R_kdf =>
        prEvent_bind_congr' _ _ _ fun R_in => ?_
      exact (SampleableType.prEvent_uniformSample_fst
        (α := Bytes32 → Bytes32) (β := (BoundedBytes maxLen → Bytes32) × Bytes32 × Bytes32)
        (fun R_out => realWin (combine3 isKdf R_kdf R_in R_out))).symm
    rw [hadd]
    have hpt : ∀ (R_kdf R_in : BoundedBytes maxLen → Bytes32),
        Pr{let ω ← $ᵗ Ω}[realWin (combine3 isKdf R_kdf R_in ω.1)] ≤
        Pr{let ω ← $ᵗ Ω}[simWin ω.2.2.1 ω.2.2.2 R_in (combine3 isKdf R_kdf ω.2.1 ω.1)] +
        Pr{let ω ← $ᵗ Ω}[simBad ω.2.2.1 ω.2.2.2 R_in (combine3 isKdf R_kdf ω.2.1 ω.1)] := by
      intro R_kdf R_in
      let ss := kdfSalt R_kdf
      let μs := kdfMask R_kdf
      let trR (ω : Ω) :=
        let R := combine3 isKdf R_kdf R_in ω.1
        fullSha256Trace hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
          (fun _ u => ω.1 u) (sha256d (by omega) R p_prev) (sha256d (by omega) R p_seq)
          (sha256d (by omega) R)
          (fun _ m s v => bip143GeneralOutputsSha256d (by omega) R (toMsg m) (bytes32EquivBitVec256.symm s) v)
          (sha256dChal h36 spec hSigBound toMsg red R) ss μs a
      let trS (ω' : Ω) :=
        let RO' := combine3 isKdf R_kdf ω'.2.1 ω'.1
        let chalS : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar) := fun l i =>
          red.reduce (bytes32EquivFin256 (RO' (encSigB spec hSigBound ω'.2.2.1 ω'.2.2.2 i
            (RO' (encOutB toMsg l.1 l.2.1)) l.2.2)))
        fullSha256Trace hspec isKdf spec hSigBound toMsg p_prev p_seq H k R_kdf R_in
          (resolve32 (by omega) p_prev p_seq R_in RO' ω'.2.2.1 ω'.2.2.2) ω'.2.2.1 ω'.2.2.2 RO'
          (fun cPre m s v => bip143GeneralOutputsSim (by omega) p_prev p_seq R_in RO'
            ω'.2.2.1 ω'.2.2.2 cPre m toMsg s v)
          chalS ss μs a
      have htrS_eq_simBad : ∀ ω' : Ω,
          simBad ω'.2.2.1 ω'.2.2.2 R_in (combine3 isKdf R_kdf ω'.2.1 ω'.1) ↔
            badSha256 R_in (trS ω').1 (trS ω').2 := by
        intro ω'
        dsimp only [simBad, trS]
        rw [hkdfSalt_eq, hkdfMask_eq]
        have hkdf_c : ∀ p, p.1.val ≠ 32 → isKdf p → combine3 isKdf R_kdf ω'.2.1 ω'.1 p = R_kdf p :=
          fun p h32p hk => combine3_kdf isKdf R_kdf ω'.2.1 ω'.1 p h32p hk
        have htr_c : ∀ {α : Type} c u (st : SingleROStrategy X V (BoundedBytes maxLen) α),
            traceSha256Strat isKdf toMsg p_prev p_seq H (combine3 isKdf R_kdf ω'.2.1 ω'.1) R_in
              (resolve32 (by omega) p_prev p_seq R_in (combine3 isKdf R_kdf ω'.2.1 ω'.1) ω'.2.2.1 ω'.2.2.2) c u st =
            traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
              (resolve32 (by omega) p_prev p_seq R_in (combine3 isKdf R_kdf ω'.2.1 ω'.1) ω'.2.2.1 ω'.2.2.2) c u st :=
          fun c u st => traceSha256Strat_kdf_congr isKdf toMsg p_prev p_seq H _ R_kdf R_in _ c u st hkdf_c
        unfold fullSha256Trace
        dsimp only
        rw [htr_c]
        cases (traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
          (resolve32 (by omega) p_prev p_seq R_in (combine3 isKdf R_kdf ω'.2.1 ω'.1) ω'.2.2.1 ω'.2.2.2) [] [] a).1
        · rfl
        · dsimp only; rw [htr_c]
      have hmem_prev_seq : ∀ (tr : List (BoundedBytes maxLen) × List Bytes32)
          (h1 : p_prev ∈ tr.1) (h2 : p_seq ∈ tr.1),
          ¬ badSha256 R_in tr.1 tr.2 →
          ∀ x : Ω, swapOuter R_in p_prev p_seq tr.1 (swapOuter R_in p_prev p_seq tr.1 x) = x := by
        intro tr h1 h2 hnb x
        exact swapOuter_involutive R_in p_prev p_seq tr.1 h1 h2 hp_ne
          (fun p₁ hp₁ p₂ hp₂ heq => by by_contra hne; exact hnb (Or.inl ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩)) x
      have htrR_prev : ∀ ω, p_prev ∈ (trR ω).1 ∧ p_seq ∈ (trR ω).1 := fun ω => by
        dsimp only [trR, fullSha256Trace]
        cases (traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in (fun _ u => ω.1 u) [] [] a).1 <;> simp
      have htrS_prev : ∀ ω', p_prev ∈ (trS ω').1 ∧ p_seq ∈ (trS ω').1 := fun ω' => by
        dsimp only [trS, fullSha256Trace]
        cases (traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
          (resolve32 (by omega) p_prev p_seq R_in (combine3 isKdf R_kdf ω'.2.1 ω'.1) ω'.2.2.1 ω'.2.2.2)
          [] [] a).1 <;> simp
      have hbij := prEvent_uniform_le_of_good_bij
        (W₁ := fun ω : Ω => realWin (combine3 isKdf R_kdf R_in ω.1))
        (B₁ := fun ω : Ω => badSha256 R_in (trR ω).1 (trR ω).2)
        (W₂ := fun ω' : Ω => simWin ω'.2.2.1 ω'.2.2.2 R_in (combine3 isKdf R_kdf ω'.2.1 ω'.1))
        (B₂ := fun ω' : Ω => badSha256 R_in (trS ω').1 (trS ω').2)
        (fwd := fun ω => swapOuter R_in p_prev p_seq (trR ω).1 ω)
        (bwd := fun ω' => swapOuter R_in p_prev p_seq (trS ω').1 ω')
        (fun ω hnb => by
          obtain ⟨htrEq, hwinIff⟩ := couple_traces_of_swapOuter h36 c hspec isKdf isSig spec hHashType hSigBound toMsg
            hPrevNotKdf hSeqNotKdf hOutNotKdf hSigNotKdf hSingleNotKdf red checkOfNonAll rule H k
            R_kdf R_in ss μs a (trR ω).1 (trR ω).2 hnb ω (Or.inl ⟨fun _ h => h, fun _ h => h⟩)
          have hps := htrR_prev ω
          have htrS_eq : trS (swapOuter R_in p_prev p_seq (trR ω).1 ω) = trR ω := htrEq.symm
          refine ⟨by rw [htrS_eq]; exact hnb, by rw [htrS_eq]; exact hmem_prev_seq (trR ω) hps.1 hps.2 hnb ω, ?_⟩
          intro hw1
          have hw1' : (let R := combine3 isKdf R_kdf R_in ω.1
              let chal := sha256dChal h36 spec hSigBound toMsg red R
              let ctx := spec.toContextWithR h36 R
              let chk (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
                checkOfNonAll (fun i v => bip143NonAllSha256dDigest (by omega) ctx
                  (bip143EncodeSig_toContext_le spec hSigBound _ _) R (toMsg l.1) l.2.1 l.2.2 i v) pk' z g
              match a.run H R with
              | .output m ρ g => verifyWith c chk H chal pk m ρ g = true
              | .request m next =>
                let rep := hspec.sign H chal k m ss μs
                let out := (next rep).run H R
                rule m rep out ∧ verifyWith c chk H chal pk out.1 out.2.1 out.2.2 = true) := by
            dsimp only [realWin] at hw1
            rw [hkdfSalt_eq, hkdfMask_eq] at hw1
            exact hw1
          have hw2 := hwinIff.mp hw1'
          dsimp only [simWin]
          rw [hkdfSalt_eq, hkdfMask_eq]
          have htr_c : ∀ {α : Type} c u (st : SingleROStrategy X V (BoundedBytes maxLen) α),
              traceSha256Strat isKdf toMsg p_prev p_seq H
                (combine3 isKdf R_kdf (swapOuter R_in p_prev p_seq (trR ω).1 ω).2.1
                  (swapOuter R_in p_prev p_seq (trR ω).1 ω).1) R_in
                (resolve32 (by omega) p_prev p_seq R_in
                  (combine3 isKdf R_kdf (swapOuter R_in p_prev p_seq (trR ω).1 ω).2.1
                    (swapOuter R_in p_prev p_seq (trR ω).1 ω).1)
                  (swapOuter R_in p_prev p_seq (trR ω).1 ω).2.2.1
                  (swapOuter R_in p_prev p_seq (trR ω).1 ω).2.2.2) c u st =
              traceSha256Strat isKdf toMsg p_prev p_seq H R_kdf R_in
                (resolve32 (by omega) p_prev p_seq R_in
                  (combine3 isKdf R_kdf (swapOuter R_in p_prev p_seq (trR ω).1 ω).2.1
                    (swapOuter R_in p_prev p_seq (trR ω).1 ω).1)
                  (swapOuter R_in p_prev p_seq (trR ω).1 ω).2.2.1
                  (swapOuter R_in p_prev p_seq (trR ω).1 ω).2.2.2) c u st :=
            fun c u st => traceSha256Strat_kdf_congr isKdf toMsg p_prev p_seq H _ R_kdf R_in _ c u st
              (fun p h32p hk => combine3_kdf isKdf R_kdf _ _ p h32p hk)
          dsimp only at hw2 ⊢
          simp only [htr_c]
          exact hw2)
        (fun ω' hnb => by
          have hps := htrS_prev ω'
          let ω := swapOuter R_in p_prev p_seq (trS ω').1 ω'
          have hinv_eq : swapOuter R_in p_prev p_seq (trS ω').1 ω = ω' :=
            hmem_prev_seq (trS ω') hps.1 hps.2 hnb ω'
          obtain ⟨htrEq, _⟩ := couple_traces_of_swapOuter h36 c hspec isKdf isSig spec hHashType hSigBound toMsg
            hPrevNotKdf hSeqNotKdf hOutNotKdf hSigNotKdf hSingleNotKdf red checkOfNonAll rule H k
            R_kdf R_in ss μs a (trS ω').1 (trS ω').2 hnb ω
            (Or.inr (by rw [hinv_eq]; exact ⟨fun _ h => h, fun _ h => h⟩))
          have htrR_eq : trR ω = trS ω' := by
            dsimp only [trR, trS]
            rw [hinv_eq] at htrEq
            exact htrEq
          exact ⟨by rw [htrR_eq]; exact hnb, by rw [htrR_eq]; exact hinv_eq⟩)
      refine hbij.trans (add_le_add le_rfl (le_of_eq (prEvent_iff _ _ _ fun ω' => (htrS_eq_simBad ω').symm)))
    -- Integrate `hpt` over `(R_kdf, R_in)`.
    have hbind_add : ∀ {α : Type} (mx : ProbComp α) (f g h : α → ProbComp Prop),
        (∀ x, prEvent (f x) ≤ prEvent (g x) + prEvent (h x)) →
        prEvent (mx >>= f) ≤ prEvent (mx >>= g) + prEvent (mx >>= h) := by
      intro α mx f g h hle
      simpa only [one_mul, add_zero] using
        prEvent_bind_le_combo mx f g h 1 0 fun x _ => by simpa only [one_mul, add_zero] using hle x
    exact hbind_add ($ᵗ (BoundedBytes maxLen → Bytes32)) _ _ _ fun R_kdf =>
      hbind_add ($ᵗ (BoundedBytes maxLen → Bytes32)) _ _ _ fun R_in => hpt R_kdf R_in
  -- Step 2: Recombine `(R_kdf, R_in, ω)` into `(hPrev, hSeq, R_in, RO)` via a single product equiv + `prEvent_combine3`.
  have hrecombine :
      ∀ (F : Bytes32 → Bytes32 → (BoundedBytes maxLen → Bytes32) → (BoundedBytes maxLen → Bytes32) → Prop),
      Pr{let R_kdf ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let ω ← $ᵗ Ω}[F ω.2.2.1 ω.2.2.2 R_in (combine3 isKdf R_kdf ω.2.1 ω.1)] =
      Pr{let hPrev ← $ᵗ Bytes32
         let hSeq ← $ᵗ Bytes32
         let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)}[F hPrev hSeq R_in RO] := by
    intro F
    let e : ((BoundedBytes maxLen → Bytes32) × (BoundedBytes maxLen → Bytes32) × Ω) ≃
        ((Bytes32 × Bytes32 × (BoundedBytes maxLen → Bytes32)) ×
         ((BoundedBytes maxLen → Bytes32) × (BoundedBytes maxLen → Bytes32) × (Bytes32 → Bytes32))) :=
      { toFun := fun x => ((x.2.2.2.2.1, x.2.2.2.2.2, x.2.1), (x.1, x.2.2.2.1, x.2.2.1))
        invFun := fun y => (y.2.1, y.1.2.2, (y.2.2.2, y.2.2.1, y.1.1, y.1.2.1))
        left_inv := fun ⟨_, _, ⟨_, _, _, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl }
    have hL :
        Pr{let R_kdf ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let ω ← $ᵗ Ω}[F ω.2.2.1 ω.2.2.2 R_in (combine3 isKdf R_kdf ω.2.1 ω.1)] =
        Pr{let x ← $ᵗ ((BoundedBytes maxLen → Bytes32) × (BoundedBytes maxLen → Bytes32) × Ω)}[
          F x.2.2.2.2.1 x.2.2.2.2.2 x.2.1 (combine3 isKdf x.1 x.2.2.2.1 x.2.2.1)] := by
      rw [SampleableType.prEvent_uniformSample_prod]
      refine prEvent_bind_congr' _ _ _ fun R_kdf => ?_
      rw [SampleableType.prEvent_uniformSample_prod]
    have hE := SampleableType.prEvent_uniformSample_equiv e
      (fun y => F y.1.1 y.1.2.1 y.1.2.2 (combine3 isKdf y.2.1 y.2.2.1 y.2.2.2))
    simp only [e, Equiv.coe_fn_mk] at hE
    rw [hL, hE, SampleableType.prEvent_uniformSample_prod]
    have hR1 :
        Pr{let a₁ ← $ᵗ (Bytes32 × Bytes32 × (BoundedBytes maxLen → Bytes32))
           let a₂ ← $ᵗ ((BoundedBytes maxLen → Bytes32) × (BoundedBytes maxLen → Bytes32) × (Bytes32 → Bytes32))}[
          F a₁.1 a₁.2.1 a₁.2.2 (combine3 isKdf a₂.1 a₂.2.1 a₂.2.2)] =
        Pr{let a₁ ← $ᵗ (Bytes32 × Bytes32 × (BoundedBytes maxLen → Bytes32))
           let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)}[F a₁.1 a₁.2.1 a₁.2.2 RO] := by
      refine prEvent_bind_congr' _ _ _ fun a₁ => ?_
      have hcomb := (prEvent_combine3 (by omega) isKdf (fun RO => F a₁.1 a₁.2.1 a₁.2.2 RO)).symm
      rw [SampleableType.prEvent_uniformSample_prod]
      refine (prEvent_bind_congr' _ _ _ fun R_kdf =>
        SampleableType.prEvent_uniformSample_prod (α := BoundedBytes maxLen → Bytes32)
          (β := Bytes32 → Bytes32) _).trans hcomb
    let e2 : ((Bytes32 × Bytes32 × (BoundedBytes maxLen → Bytes32)) × (BoundedBytes maxLen → Bytes32)) ≃
        (Bytes32 × Bytes32 × (BoundedBytes maxLen → Bytes32) × (BoundedBytes maxLen → Bytes32)) :=
      { toFun := fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2)
        invFun := fun y => ((y.1, y.2.1, y.2.2.1), y.2.2.2)
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hE2 := SampleableType.prEvent_uniformSample_equiv e2 (fun y => F y.1 y.2.1 y.2.2.1 y.2.2.2)
    simp only [e2, Equiv.coe_fn_mk] at hE2
    rw [hR1, ← SampleableType.prEvent_uniformSample_prod (α := Bytes32 × Bytes32 × (BoundedBytes maxLen → Bytes32))
      (β := BoundedBytes maxLen → Bytes32) (fun x => F x.1.1 x.1.2.1 x.1.2.2 x.2), hE2]
    rw [SampleableType.prEvent_uniformSample_prod]
    refine prEvent_bind_congr' _ _ _ fun hPrev => ?_
    rw [SampleableType.prEvent_uniformSample_prod]
    refine prEvent_bind_congr' _ _ _ fun hSeq => ?_
    rw [SampleableType.prEvent_uniformSample_prod]
  -- Step 3: Bound `Pr[simBad]` via `prEvent_simBadSha256_le` (swapping `R_in` inside `RO`).
  have hbad_le :
      Pr{let hPrev ← $ᵗ Bytes32
         let hSeq ← $ᵗ Bytes32
         let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)}[simBad hPrev hSeq R_in RO] ≤ ε := by
    refine prEvent_bind_le' _ _ _ fun hPrev _ =>
      prEvent_bind_le' _ _ _ fun hSeq _ => ?_
    rw [pr_swap ($ᵗ (BoundedBytes maxLen → Bytes32)) ($ᵗ (BoundedBytes maxLen → Bytes32))]
    refine prEvent_bind_le' _ _ _ fun RO _ => ?_
    exact prEvent_simBadSha256_le (by omega) hspec isKdf spec hSigBound toMsg p_prev p_seq hp_ne
      H k RO RO hPrev hSeq
      (fun l i => red.reduce (bytes32EquivFin256 (RO (encSigB spec hSigBound hPrev hSeq i
        (RO (encOutB toMsg l.1 l.2.1)) l.2.2))))
      (kdfSalt RO) (kdfMask RO) a qR hR
  calc Pr{let R ← $ᵗ (BoundedBytes maxLen → Bytes32)}[realWin R]
      ≤ _ + _ := hstep1
    _ = Pr{let hPrev ← $ᵗ Bytes32; let hSeq ← $ᵗ Bytes32
           let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)}[simWin hPrev hSeq R_in RO] +
        Pr{let hPrev ← $ᵗ Bytes32; let hSeq ← $ᵗ Bytes32
           let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)}[simBad hPrev hSeq R_in RO] := by
        rw [hrecombine simWin, hrecombine simBad]
    _ ≤ _ + ε := add_le_add le_rfl hbad_le

end Sha256ToSingleRO

/-! ## 6. Non-ALL Independence & Master Public-SHA-256 ROM Theorems -/

section Sha256ROMaster

variable {X V K P N S_sig M G Scalar : Type} {t : Nat}

/-! ### 6a. Total Primitive-Query Budgets & Domain-Disjointness Helpers -/

theorem twoLevel_prev_not_kdf {d maxLen : Nat} (hKdf : 59 ≤ maxLen) (spec : Bip143VaultSpec d) :
    ¬ isKdfTwoLevel hKdf (prevoutsPre spec (by omega)) := by
  intro h
  have h1 := isKdfTwoLevel_len hKdf h
  have h2 := prevoutsPre_len (maxLen := maxLen) spec (by omega)
  omega

theorem twoLevel_seq_not_kdf {d maxLen : Nat} (hKdf : 59 ≤ maxLen) (spec : Bip143VaultSpec d) :
    ¬ isKdfTwoLevel hKdf (sequencePre spec (by omega)) := by
  intro h
  have h1 := isKdfTwoLevel_len hKdf h
  have h2 := sequencePre_len (maxLen := maxLen) spec (by omega)
  omega

theorem fresh_prev_not_kdf {d maxLen : Nat} (hKdf : 40 ≤ maxLen) (spec : Bip143VaultSpec d) :
    ¬ isKdfFresh hKdf (prevoutsPre spec (by omega)) := by
  intro h
  have h1 := isKdfFresh_len hKdf h
  have h2 := prevoutsPre_len (maxLen := maxLen) spec (by omega)
  omega

theorem fresh_seq_not_kdf {d maxLen : Nat} (hKdf : 40 ≤ maxLen) (spec : Bip143VaultSpec d) :
    ¬ isKdfFresh hKdf (sequencePre spec (by omega)) := by
  intro h
  have h1 := isKdfFresh_len hKdf h
  have h2 := sequencePre_len (maxLen := maxLen) spec (by omega)
  omega

theorem twoLevel_out_not_kdf {maxLen : Nat} (hKdf : 59 ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (m : M) (s : BitVec 256) :
    ¬ isKdfTwoLevel hKdf (encOutB toMsg m s) := by
  rintro (⟨x, hx⟩ | ⟨x, hx⟩)
  · exact kdfSaltPreimage_ne_bip143EncodeOut x ((toMsg m).1, bytes32EquivBitVec256.symm s)
      (toBoundedBytes_injective _ _ hx)
  · exact kdfMaskPreimage_ne_bip143EncodeOut x ((toMsg m).1, bytes32EquivBitVec256.symm s)
      (toBoundedBytes_injective _ _ hx)

theorem fresh_out_not_kdf {maxLen : Nat} (hKdf : 40 ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (m : M) (s : BitVec 256) :
    ¬ isKdfFresh hKdf (encOutB toMsg m s) := by
  rintro ⟨x, hx⟩
  exact kdfFreshPreimage_ne_bip143EncodeOut x ((toMsg m).1, bytes32EquivBitVec256.symm s)
    (toBoundedBytes_injective _ _ hx)

theorem twoLevel_sig_not_kdf {d maxLen : Nat} (hKdf : 59 ≤ maxLen)
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (hPrev hSeq : Bytes32) (i : Fin d) (oh : Bytes32) (lt : BitVec 32) (v : Fin 256) :
    ¬ isKdfTwoLevel hKdf (generalSigB spec hSigBound hPrev hSeq i oh lt v) := by
  intro h
  have h1 := isKdfTwoLevel_len hKdf h
  have h2 := generalSigB_len_ge spec hSigBound hPrev hSeq i oh lt v
  omega

theorem fresh_sig_not_kdf {d maxLen : Nat} (hKdf : 40 ≤ maxLen)
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (hPrev hSeq : Bytes32) (i : Fin d) (oh : Bytes32) (lt : BitVec 32) (v : Fin 256) :
    ¬ isKdfFresh hKdf (generalSigB spec hSigBound hPrev hSeq i oh lt v) := by
  intro h
  have h1 := isKdfFresh_len hKdf h
  have h2 := generalSigB_len_ge spec hSigBound hPrev hSeq i oh lt v
  omega

private theorem serializeTxOut_length_eq_59_byte8 (o : Bip143TxOut)
    (h59 : (serializeTxOut o).length = 59) :
    (serializeTxOut o)[8]'(by omega) = (50 : UInt8) := by
  have hlt : o.scriptPubKey.length ≤ 0xfc := by
    by_contra hgt
    push Not at hgt
    have h59' := h59
    unfold serializeTxOut at h59'
    simp only [List.length_append, le64_length] at h59'
    unfold compactSize at h59'
    have hge : 1 ≤ (if o.scriptPubKey.length ≤ 0xfc then [UInt8.ofNat o.scriptPubKey.length]
        else if o.scriptPubKey.length ≤ 0xffff then 0xfd :: le16 o.scriptPubKey.length
        else if o.scriptPubKey.length ≤ 0xffffffff then 0xfe :: le32 (UInt32.ofNat o.scriptPubKey.length)
        else 0xff :: le64 (UInt64.ofNat o.scriptPubKey.length)).length := by
      split_ifs <;> simp [le16_length, le32_length, le64_length]
    omega
  have hcs : compactSize o.scriptPubKey.length = [UInt8.ofNat o.scriptPubKey.length] := by
    unfold compactSize; simp [hlt]
  have hlen50 : o.scriptPubKey.length = 50 := by
    have h59' := h59
    unfold serializeTxOut at h59'
    rw [hcs] at h59'
    simp only [List.length_append, le64_length, List.length_cons, List.length_nil] at h59'
    omega
  have hser : serializeTxOut o = le64 o.value ++ ([UInt8.ofNat 50] ++ o.scriptPubKey) := by
    unfold serializeTxOut; rw [hcs, hlen50, List.append_assoc]
  have hget : (le64 o.value ++ ([UInt8.ofNat 50] ++ o.scriptPubKey))[8]'(by
      simp [le64_length, hlen50]) = ([UInt8.ofNat 50] ++ o.scriptPubKey)[0]'(by simp) := by
    rw [List.getElem_append_right (by simp [le64_length])]
    simp [le64_length]
  simpa [hser] using hget

theorem serializeTxOut_ne_kdfTwoLevel (o : Bip143TxOut) (x : Bytes32 × UInt64) :
    serializeTxOut o ≠ kdfSaltPreimage x ∧ serializeTxOut o ≠ kdfMaskPreimage x := by
  constructor
  · intro heq
    have h59 : (serializeTxOut o).length = 59 := by rw [heq, kdfSaltPreimage_length]
    have hb := serializeTxOut_length_eq_59_byte8 o h59
    have hidx : (serializeTxOut o)[8]'(by omega) = (kdfSaltPreimage x)[8]'(by rw [kdfSaltPreimage_length]; omega) := by
      simp [heq]
    have hk : (kdfSaltPreimage x)[8]'(by rw [kdfSaltPreimage_length]; omega) = (0x2d : UInt8) := by
      have h8 : 8 < twoLevelSaltTag.length := by decide
      simp only [kdfSaltPreimage, List.append_assoc, List.getElem_append_left h8]
      rfl
    rw [hb, hk] at hidx; cases hidx
  · intro heq
    have h59 : (serializeTxOut o).length = 59 := by rw [heq, kdfMaskPreimage_length]
    have hb := serializeTxOut_length_eq_59_byte8 o h59
    have hidx : (serializeTxOut o)[8]'(by omega) = (kdfMaskPreimage x)[8]'(by rw [kdfMaskPreimage_length]; omega) := by
      simp [heq]
    have hk : (kdfMaskPreimage x)[8]'(by rw [kdfMaskPreimage_length]; omega) = (0x2d : UInt8) := by
      have h8 : 8 < twoLevelMaskTag.length := by decide
      simp only [kdfMaskPreimage, List.append_assoc, List.getElem_append_left h8]
      rfl
    rw [hb, hk] at hidx; cases hidx

theorem twoLevel_singlePre_not_kdf {maxLen : Nat} (hKdf : 59 ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (m : M) :
    ∀ p ∈ singlePreOf (toMsg m), ¬ isKdfTwoLevel hKdf p := by
  intro p hp
  unfold singlePreOf at hp
  split at hp
  · simp at hp
  · rename_i o₀ rest hcons
    dsimp only at hp
    split_ifs at hp with h32
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      rintro (⟨x, hx⟩ | ⟨x, hx⟩)
      · exact (serializeTxOut_ne_kdfTwoLevel o₀ x).1 (toBoundedBytes_injective _ _ hx).symm
      · exact (serializeTxOut_ne_kdfTwoLevel o₀ x).2 (toBoundedBytes_injective _ _ hx).symm

theorem serializeTxOut_length_ne_40 (o : Bip143TxOut) (h31 : o.scriptPubKey.length ≠ 31) :
    (serializeTxOut o).length ≠ 40 := by
  unfold serializeTxOut
  simp only [List.length_append, le64_length]
  unfold compactSize
  split_ifs <;> simp [le16_length, le32_length, le64_length] <;> omega

theorem fresh_singlePre_not_kdf {maxLen : Nat} (hKdf : 40 ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hm31 : ∀ m, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≠ 31) (m : M) :
    ∀ p ∈ singlePreOf (toMsg m), ¬ isKdfFresh hKdf p := by
  intro p hp
  unfold singlePreOf at hp
  split at hp
  · simp at hp
  · rename_i o₀ rest hcons
    dsimp only at hp
    split_ifs at hp with h32
    · simp at hp
    · simp only [List.mem_singleton] at hp
      subst hp
      intro hk
      have h40 := isKdfFresh_len hKdf hk
      have ho₀ : o₀ ∈ (toMsg m).1 := by rw [hcons]; exact List.mem_cons_self
      exact serializeTxOut_length_ne_40 o₀ (hm31 m o₀ ho₀) h40

theorem serializeTxOut_ne_bip143EncodeSig_of_le147 {d : Nat} (ctx : Bip143VaultContext d)
    (o : Bip143TxOut) (hle : o.scriptPubKey.length ≤ 147) (x : Fin d × Bytes32 × UInt32) :
    serializeTxOut o ≠ bip143EncodeSig ctx x := by
  intro h
  have h1 := congrArg List.length h
  have hge := bip143EncodeSig_length_ge ctx x
  have hcs : compactSize o.scriptPubKey.length = [UInt8.ofNat o.scriptPubKey.length] := by
    unfold compactSize; simp [show o.scriptPubKey.length ≤ 0xfc by omega]
  unfold serializeTxOut at h1
  rw [hcs] at h1
  simp only [List.length_append, le64_length, List.length_cons, List.length_nil] at h1
  omega

/-! ### 6b. Unified `runBeforeOut` Engine & Non-ALL Bridge Lemmas (`hcheckSig`, `hcheckMatch`,
    `hcongr`, `hmatch3`, `hα3`) -/

/-- Evaluates a `SigPreimage` query at the exact point it is encountered by `translateStrat`,
    mirroring `Layer2.lean:1429-1441`. -/
private noncomputable def evalSigAt {d maxLen : Nat} [SampleableType Scalar]
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (Hfib : BoundedBytes maxLen → red.Fiber) (HsigS : BoundedBytes maxLen → Scalar)
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (seenOut : List (Bytes32 × M × BitVec 256)) (sp : BoundedBytes maxLen) : Bytes32 :=
  open Classical in
  if hq : ∃ (i : Fin d) (h : Bytes32) (lt' : BitVec 32) (m' : M) (s' : BitVec 256),
      enc.encodeSig (i, h, lt') = sp ∧ (h, m', s') ∈ seenOut then
    let i := hq.choose
    let lt' := hq.choose_spec.choose_spec.choose
    let m' := hq.choose_spec.choose_spec.choose_spec.choose
    let s' := hq.choose_spec.choose_spec.choose_spec.choose_spec.choose
    bytes32EquivFin256.symm (red.lift (Hfib sp) (chal (m', (s', lt')) i))
  else
    bytes32EquivFin256.symm (red.lift (Hfib sp) (HsigS sp))

/-- Evaluates a non-KDF, non-32-byte stage-1 preimage `p` against `(Hout, Haux, Hfib, HsigS, chal)`
    at the current `seenOut` list. -/
private noncomputable def evalStage1At {d maxLen : Nat} [SampleableType Scalar]
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (Hout Haux : BoundedBytes maxLen → Bytes32)
    (Hfib : BoundedBytes maxLen → red.Fiber) (HsigS : BoundedBytes maxLen → Scalar)
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (seenOut : List (Bytes32 × M × BitVec 256)) (p : BoundedBytes maxLen) : Bytes32 :=
  open Classical in
  if ∃ ms, enc.encodeOut ms = p then Hout p
  else if ∃ x, enc.encodeSig x = p then evalSigAt enc red Hfib HsigS chal seenOut p
  else Haux p

/-- Resolves a 32-byte input `u` using a pre-computed value cache `vcache : List (Bytes32 × Bytes32)`
    instead of reading `RO` directly. Never touches `chal`. -/
private def resolve32Val {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (R_in Haux : BoundedBytes maxLen → Bytes32)
    (hPrev hSeq : Bytes32)
    (vcache : List (Bytes32 × Bytes32)) (u : Bytes32) : Bytes32 :=
  if u = R_in p_prev then hPrev
  else if u = R_in p_seq then hSeq
  else match vcache.lookup u with
  | some val => val
  | none => Haux (embed32 h32 u)

/-- Non-`SIGHASH_ALL` `hashOutputs` evaluated using `resolve32Val` on `vcache` and `(Hout, Haux)`.
    Never reads `Hsig`, `Hkdf`, or `chal`. -/
private noncomputable def bip143GeneralOutputsVal {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (p_prev p_seq : BoundedBytes maxLen)
    (R_in Hout Haux : BoundedBytes maxLen → Bytes32)
    (hPrev hSeq : Bytes32)
    (vcache : List (Bytes32 × Bytes32))
    (m : M) (toMsg : M ↪ Bip143BoundedMsg maxLen) (s : BitVec 256) (v : Fin 256) : Bytes32 :=
  open Classical in
  let base := v.val % 32
  if base ≠ 2 ∧ base ≠ 3 then
    Hout (encOutB toMsg m s)
  else if base = 3 then
    match hlist : (toMsg m).1 with
    | [] => Hout (encOutB toMsg m s)
    | o₀ :: _ =>
      let p₀ := toBoundedBytes (serializeTxOut o₀) (by
        have h := (toMsg m).2
        rw [hlist] at h
        simp only [serializeOutputs, List.flatMap_cons, List.length_append] at h
        omega)
      if h32p : p₀.1.val = 32 then
        let u₁ := asBytes32 p₀ h32p
        let u₂ := resolve32Val h32 p_prev p_seq R_in Haux hPrev hSeq vcache u₁
        resolve32Val h32 p_prev p_seq R_in Haux hPrev hSeq vcache u₂
      else if p₀ = p_prev then hPrev
      else if p₀ = p_seq then hSeq
      else if ∃ ms, enc.encodeOut ms = p₀ then Hout p₀
      else Haux p₀
  else
    zeroBytes32

/-- Non-`SIGHASH_ALL` sighash digest table computed purely from `(Hout, Haux, vcache)`.
    Returns `0` for `v = 1` (`SIGHASH_ALL` is checked via `chal`, not `checkOfNonAll`). -/
private noncomputable def bip143NonAllValDigest {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (p_prev p_seq : BoundedBytes maxLen)
    (R_in Hout Haux : BoundedBytes maxLen → Bytes32)
    (hPrev hSeq : Bytes32)
    (vcache : List (Bytes32 × Bytes32))
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (m : M) (s : BitVec 256) (lt : BitVec 32)
    (i : Fin d) (v : Fin 256) : Fin (2 ^ 256) :=
  if v = 1 then 0
  else
    let oh := bip143GeneralOutputsVal h32 enc p_prev p_seq R_in Hout Haux hPrev hSeq vcache m toMsg s v
    bytes32EquivFin256 (Haux (generalSigB spec hSigBound hPrev hSeq i oh lt v))

/-- Runs a `SingleROStrategy` simulating `simSha256Strat → singleToLayer2Strat → translateStrat`,
    recording parallel `(cache, vcache, seenOut)` and stopping strictly BEFORE inserting `stopPre`.
    Returns `Sum.inl vcache` if `stopPre` is encountered, or `Sum.inr (out, cache', vcache', seenOut')`
    if `st` completes without querying `stopPre`. -/
private noncomputable def runBeforeOut {α : Type} {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    [SampleableType Scalar]
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (p_prev p_seq stopPre : BoundedBytes maxLen)
    (H : X → V) (R_in : BoundedBytes maxLen → Bytes32)
    (evalKdf Hout Haux : BoundedBytes maxLen → Bytes32)
    (Hfib : BoundedBytes maxLen → red.Fiber) (HsigS : BoundedBytes maxLen → Scalar)
    (hPrev hSeq : Bytes32)
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar)) :
    List (Bytes32 × BoundedBytes maxLen) → List (Bytes32 × Bytes32) →
    List (Bytes32 × M × BitVec 256) → SingleROStrategy X V (BoundedBytes maxLen) α →
    Sum (List (Bytes32 × Bytes32))
      (α × List (Bytes32 × BoundedBytes maxLen) × List (Bytes32 × Bytes32) × List (Bytes32 × M × BitVec 256))
  | cache, vcache, seenOut, .done out => Sum.inr (out, cache, vcache, seenOut)
  | cache, vcache, seenOut, .hash x next =>
    runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq chal
      cache vcache seenOut (next (H x))
  | cache, vcache, seenOut, .ro p next =>
    if h32p : p.1.val = 32 then
      let u := asBytes32 p h32p
      if u = R_in p_prev then
        runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq chal
          cache vcache seenOut (next hPrev)
      else if u = R_in p_seq then
        runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq chal
          cache vcache seenOut (next hSeq)
      else match cache.lookup u with
      | some p₁ =>
        open Classical in
        let ans := evalStage1At enc red Hout Haux Hfib HsigS chal seenOut p₁
        let seenOut' :=
          if hms : ∃ ms, enc.encodeOut ms = p₁ then
            (Hout p₁, hms.choose.1, hms.choose.2) :: seenOut
          else seenOut
        runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq chal
          cache vcache seenOut' (next ans)
      | none =>
        runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq chal
          cache vcache seenOut (next (Haux p))
    else if isKdf p then
      runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq chal
        cache vcache seenOut (next (evalKdf p))
    else if p = stopPre then
      Sum.inl vcache
    else
      let val := evalStage1At enc red Hout Haux Hfib HsigS chal seenOut p
      runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq chal
        ((R_in p, p) :: cache) ((R_in p, val) :: vcache) seenOut (next (R_in p))

/-- **Theorem A (Target-Challenge Independence)**:
    `runBeforeOut` stopping before `stopPre = enc.encodeOut (m*, s*)` NEVER reads
    `chal (m*, (s*, lt'))` for any `lt'`, provided `stopPre ∉ cache.map Prod.snd` and
    `(m*, s*)` is not already in `seenOut`. -/
private theorem runBeforeOut_indep_stopPre {α : Type} {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    [SampleableType Scalar]
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (p_prev p_seq : BoundedBytes maxLen) (m_star : M) (s_star : BitVec 256)
    (H : X → V) (R_in : BoundedBytes maxLen → Bytes32)
    (evalKdf Hout Haux : BoundedBytes maxLen → Bytes32)
    (Hfib : BoundedBytes maxLen → red.Fiber) (HsigS : BoundedBytes maxLen → Scalar)
    (hPrev hSeq : Bytes32)
    (chal₁ chal₂ : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (hchal : ∀ l, (l.1, l.2.1) ≠ (m_star, s_star) → chal₁ l = chal₂ l)
    (cache : List (Bytes32 × BoundedBytes maxLen))
    (vcache : List (Bytes32 × Bytes32))
    (seenOut : List (Bytes32 × M × BitVec 256))
    (st : SingleROStrategy X V (BoundedBytes maxLen) α)
    (hcNot : enc.encodeOut (m_star, s_star) ∉ cache.map Prod.snd)
    (hseenNot : ∀ x ∈ seenOut, (x.2.1, x.2.2) ≠ (m_star, s_star)) :
    let res₁ := runBeforeOut h32 isKdf enc red p_prev p_seq (enc.encodeOut (m_star, s_star))
      H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq chal₁ cache vcache seenOut st
    let res₂ := runBeforeOut h32 isKdf enc red p_prev p_seq (enc.encodeOut (m_star, s_star))
      H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq chal₂ cache vcache seenOut st
    res₁ = res₂ ∧
    (∀ out c' vc' s', res₁ = Sum.inr (out, c', vc', s') →
      enc.encodeOut (m_star, s_star) ∉ c'.map Prod.snd ∧ ∀ x ∈ s', (x.2.1, x.2.2) ≠ (m_star, s_star)) := by
  classical
  dsimp only
  have hevalSig : ∀ sO sp, (∀ x ∈ sO, (x.2.1, x.2.2) ≠ (m_star, s_star)) →
      evalSigAt enc red Hfib HsigS chal₁ sO sp = evalSigAt enc red Hfib HsigS chal₂ sO sp := by
    intro sO sp hsO
    unfold evalSigAt
    split_ifs with hq
    · have hmem := hq.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2
      have hne := hsO _ hmem
      dsimp only at hne ⊢
      rw [hchal (hq.choose_spec.choose_spec.choose_spec.choose,
        (hq.choose_spec.choose_spec.choose_spec.choose_spec.choose, hq.choose_spec.choose_spec.choose)) hne]
    · rfl
  have hevalS1 : ∀ sO p, (∀ x ∈ sO, (x.2.1, x.2.2) ≠ (m_star, s_star)) →
      evalStage1At enc red Hout Haux Hfib HsigS chal₁ sO p =
      evalStage1At enc red Hout Haux Hfib HsigS chal₂ sO p := by
    intro sO p hsO
    unfold evalStage1At
    split_ifs
    · rfl
    · exact hevalSig sO p hsO
    · rfl
  induction st generalizing cache vcache seenOut with
  | done out =>
    refine ⟨rfl, ?_⟩
    rintro _ _ _ _ h
    cases h
    exact ⟨hcNot, hseenNot⟩
  | hash x next ih =>
    exact ih (H x) cache vcache seenOut hcNot hseenNot
  | ro p next ih =>
    unfold runBeforeOut
    by_cases h32p : p.1.val = 32
    · rw [dite_eq_left h32p, dite_eq_left h32p]
      dsimp only
      by_cases h1 : asBytes32 p h32p = R_in p_prev
      · rw [ite_eq_left h1, ite_eq_left h1]
        exact ih hPrev cache vcache seenOut hcNot hseenNot
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : asBytes32 p h32p = R_in p_seq
        · rw [ite_eq_left h2, ite_eq_left h2]
          exact ih hSeq cache vcache seenOut hcNot hseenNot
        · rw [ite_eq_right h2, ite_eq_right h2]
          cases hlu : cache.lookup (asBytes32 p h32p) with
          | none => exact ih (Haux p) cache vcache seenOut hcNot hseenNot
          | some p₁ =>
            dsimp only
            rw [hevalS1 seenOut p₁ hseenNot]
            have hp1_ne : p₁ ≠ enc.encodeOut (m_star, s_star) := by
              intro heq
              have hm := mem_of_lookup_eq_some hlu
              exact hcNot (heq ▸ List.mem_map_of_mem (f := Prod.snd) hm)
            have hseenNot' : ∀ x ∈ (if hms : ∃ ms, enc.encodeOut ms = p₁ then
                (Hout p₁, hms.choose.1, hms.choose.2) :: seenOut else seenOut),
                (x.2.1, x.2.2) ≠ (m_star, s_star) := by
              intro x hx
              by_cases hms : ∃ ms, enc.encodeOut ms = p₁
              · rw [dite_eq_left hms] at hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · intro heq
                  dsimp only at heq
                  have hms_eq : hms.choose = (m_star, s_star) := Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
                  exact hp1_ne (by rw [← hms.choose_spec, hms_eq])
                · exact hseenNot x hx'
              · rw [dite_eq_right hms] at hx
                exact hseenNot x hx
            exact ih _ cache vcache _ hcNot hseenNot'
    · rw [dite_eq_right h32p, dite_eq_right h32p]
      by_cases hk : isKdf p
      · rw [ite_eq_left hk, ite_eq_left hk]
        exact ih (evalKdf p) cache vcache seenOut hcNot hseenNot
      · rw [ite_eq_right hk, ite_eq_right hk]
        by_cases hstop : p = enc.encodeOut (m_star, s_star)
        · rw [ite_eq_left hstop, ite_eq_left hstop]
          exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
        · rw [ite_eq_right hstop, ite_eq_right hstop]
          dsimp only
          rw [hevalS1 seenOut p hseenNot]
          have hcNot' : enc.encodeOut (m_star, s_star) ∉ ((R_in p, p) :: cache).map Prod.snd := by
            simp only [List.map_cons, List.mem_cons, not_or]
            exact ⟨fun h => hstop h.symm, hcNot⟩
          exact ih (R_in p) ((R_in p, p) :: cache) _ seenOut hcNot' hseenNot

/-- Lightweight interface unifying two-level `singleToLayer2Strat` and fresh `singleFreshToLayer2Strat`
    for the `runBeforeOut` bridge lemmas. -/
private structure ModeToL2 {d maxLen : Nat}
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (Haux : BoundedBytes maxLen → Bytes32) where
  toL2 : {α β : Type} → (α → β) → SingleROStrategy X V (BoundedBytes maxLen) α →
    Layer2Strategy X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) β
  evalKdf : (Bytes32 × UInt64 → BitVec 256) → (Bytes32 × UInt64 → BitVec 32) → BoundedBytes maxLen → Bytes32
  kdfSeed : BoundedBytes maxLen → Bytes32
  roOf : (Bytes32 × UInt64 → BitVec 256) → (Bytes32 × UInt64 → BitVec 32) →
    (BoundedBytes maxLen → Bytes32) → (BoundedBytes maxLen → Fin (2 ^ 256)) → BoundedBytes maxLen → Bytes32
  toL2_done : ∀ {α β} (leaf : α → β) out, toL2 leaf (.done out) = .done (leaf out)
  toL2_hash : ∀ {α β} (leaf : α → β) x next, toL2 leaf (.hash x next) = .hash x fun v => toL2 leaf (next v)
  toL2_ro_nonKdf : ∀ {α β} (leaf : α → β) p next, ¬ isKdf p →
    toL2 leaf (.ro p next) = by
      classical
      exact
        if _h3 : ∃ x, enc.encodeOut x = p then .hashOut p fun h => toL2 leaf (next h)
        else if _h4 : ∃ x, enc.encodeSig x = p then .hashSig p fun z => toL2 leaf (next (bytes32EquivFin256.symm z))
        else toL2 leaf (next (Haux p))
  toL2_ro_kdf_translate : ∀ {α β γ Scalar' : Type} [SampleableType Scalar']
      (red : DigestReduction (Fin (2 ^ 256)) Scalar')
      HkdfSalt HkdfMask Hout Hfib HsigS (leaf : α → β) (leafT : β → List (Bytes32 × M × BitVec 256) → γ)
      seenOut p next, isKdf p →
      translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leafT seenOut (toL2 leaf (.ro p next)) =
      translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leafT seenOut
        (toL2 leaf (next (evalKdf HkdfSalt HkdfMask p)))
  toL2_ro_kdf_trace : ∀ {α β} (leaf : α → β) (o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32))
      seen p next, isKdf p →
      ((toL2 leaf (.ro p next)).trace o seen =
        (let tr := (toL2 leaf (next (evalKdf o.HkdfSalt o.HkdfMask p))).trace o seen;
         (tr.1, kdfSeed p :: tr.2.1, tr.2.2))) ∧
      (∀ HkdfSalt₁ HkdfMask₁,
        (∀ idx, HkdfSalt₁ (kdfSeed p, idx) = o.HkdfSalt (kdfSeed p, idx)) →
        (∀ idx, HkdfMask₁ (kdfSeed p, idx) = o.HkdfMask (kdfSeed p, idx)) →
        evalKdf HkdfSalt₁ HkdfMask₁ p = evalKdf o.HkdfSalt o.HkdfMask p)
  roOf_kdf : ∀ HkdfSalt HkdfMask Hout Hsig p, isKdf p → roOf HkdfSalt HkdfMask Hout Hsig p = evalKdf HkdfSalt HkdfMask p
  roOf_out : ∀ HkdfSalt HkdfMask Hout Hsig p, ¬ isKdf p → (∃ ms, enc.encodeOut ms = p) →
    roOf HkdfSalt HkdfMask Hout Hsig p = Hout p
  roOf_sig : ∀ HkdfSalt HkdfMask Hout Hsig p, ¬ isKdf p → (¬ ∃ ms, enc.encodeOut ms = p) → (∃ x, enc.encodeSig x = p) →
    roOf HkdfSalt HkdfMask Hout Hsig p = bytes32EquivFin256.symm (Hsig p)
  roOf_aux : ∀ HkdfSalt HkdfMask Hout Hsig p, ¬ isKdf p → (¬ ∃ ms, enc.encodeOut ms = p) → (¬ ∃ x, enc.encodeSig x = p) →
    roOf HkdfSalt HkdfMask Hout Hsig p = Haux p

private theorem simSha256Strat_ro_32_prev {α β : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → SingleROStrategy X V (BoundedBytes maxLen) β)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (p : BoundedBytes maxLen)
    (next : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) α)
    (h32p : p.1.val = 32) (h1 : asBytes32 p h32p = R_in p_prev) :
    simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (.ro p next) =
    simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (next hPrev) := by
  conv_lhs => unfold simSha256Strat
  rw [dite_eq_left h32p]; unfold resolve32Strat; rw [ite_eq_left h1]

private theorem simSha256Strat_ro_32_seq {α β : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → SingleROStrategy X V (BoundedBytes maxLen) β)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (p : BoundedBytes maxLen)
    (next : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) α)
    (h32p : p.1.val = 32) (h1 : asBytes32 p h32p ≠ R_in p_prev) (h2 : asBytes32 p h32p = R_in p_seq) :
    simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (.ro p next) =
    simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (next hSeq) := by
  conv_lhs => unfold simSha256Strat
  rw [dite_eq_left h32p]; unfold resolve32Strat; rw [ite_eq_right h1, ite_eq_left h2]

private theorem simSha256Strat_ro_32_none {α β : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → SingleROStrategy X V (BoundedBytes maxLen) β)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (p : BoundedBytes maxLen)
    (next : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) α)
    (h32p : p.1.val = 32) (h1 : asBytes32 p h32p ≠ R_in p_prev) (h2 : asBytes32 p h32p ≠ R_in p_seq)
    (hlu : cache.lookup (asBytes32 p h32p) = none) :
    simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (.ro p next) =
    .ro p fun ans => simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (next ans) := by
  conv_lhs => unfold simSha256Strat
  rw [dite_eq_left h32p]; unfold resolve32Strat; rw [ite_eq_right h1, ite_eq_right h2, hlu, embed32_asBytes32 h32 p h32p]

private theorem simSha256Strat_ro_32_some {α β : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → SingleROStrategy X V (BoundedBytes maxLen) β)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (p p₁ : BoundedBytes maxLen)
    (next : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) α)
    (h32p : p.1.val = 32) (h1 : asBytes32 p h32p ≠ R_in p_prev) (h2 : asBytes32 p h32p ≠ R_in p_seq)
    (hlu : cache.lookup (asBytes32 p h32p) = some p₁) :
    simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (.ro p next) =
    .ro p₁ fun ans => simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (next ans) := by
  conv_lhs => unfold simSha256Strat
  rw [dite_eq_left h32p]; unfold resolve32Strat; rw [ite_eq_right h1, ite_eq_right h2, hlu]

private theorem simSha256Strat_ro_kdf {α β : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → SingleROStrategy X V (BoundedBytes maxLen) β)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (p : BoundedBytes maxLen)
    (next : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) α)
    (h32p : p.1.val ≠ 32) (hk : isKdf p) :
    simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (.ro p next) =
    .ro p fun ans => simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (next ans) := by
  conv_lhs => unfold simSha256Strat
  rw [dite_eq_right h32p, ite_eq_left hk]

private theorem simSha256Strat_ro_sig {α β : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → SingleROStrategy X V (BoundedBytes maxLen) β)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (p : BoundedBytes maxLen)
    (next : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) α)
    (h32p : p.1.val ≠ 32) (hk : ¬ isKdf p) (hs : isSig p) :
    simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (.ro p next) =
    .ro p fun _ => simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf ((R_in p, p) :: cache) (next (R_in p)) := by
  conv_lhs => unfold simSha256Strat
  rw [dite_eq_right h32p, ite_eq_right hk, ite_eq_left hs]

private theorem simSha256Strat_ro_other {α β : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → SingleROStrategy X V (BoundedBytes maxLen) β)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (p : BoundedBytes maxLen)
    (next : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) α)
    (h32p : p.1.val ≠ 32) (hk : ¬ isKdf p) (hs : ¬ isSig p) :
    simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache (.ro p next) =
    simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf ((R_in p, p) :: cache) (next (R_in p)) := by
  conv_lhs => unfold simSha256Strat
  rw [dite_eq_right h32p, ite_eq_right hk, ite_eq_right hs]

/-- **Theorem B (Label Congruence)**:
    If `chal₁` and `chal₂` agree on all labels queried by `translateStrat ... (toL2 ... (simSha256Strat ... st))`,
    then `runBeforeOut` gives the identical result under `chal₁` and `chal₂`, and when it returns `Sum.inr`,
    its output and `seenOut` agree with `translateStrat.run`. -/
private theorem runBeforeOut_congr_labels {α β γ : Type} {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    [SampleableType Scalar]
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (p_prev p_seq stopPre : BoundedBytes maxLen)
    (H : X → V) (R_in Haux : BoundedBytes maxLen → Bytes32)
    (mp : ModeToL2 (X := X) (V := V) (M := M) isKdf enc Haux)
    (HkdfSalt : Bytes32 × UInt64 → BitVec 256) (HkdfMask : Bytes32 × UInt64 → BitVec 32)
    (Hout : BoundedBytes maxLen → Bytes32)
    (Hfib : BoundedBytes maxLen → red.Fiber) (HsigS : BoundedBytes maxLen → Scalar)
    (hPrev hSeq : Bytes32)
    (hKdfNot32 : ∀ p, isKdf p → p.1.val ≠ 32)
    (hOutNot32 : ∀ ms, (enc.encodeOut ms).1.val ≠ 32)
    (hSigNot32 : ∀ x, (enc.encodeSig x).1.val ≠ 32)
    (hOutDisjSig : ∀ ms x, enc.encodeOut ms ≠ enc.encodeSig x)
    (leafS : α → List (Bytes32 × BoundedBytes maxLen) → β)
    (leafT : β → List (Bytes32 × M × BitVec 256) → γ)
    (chal₁ chal₂ : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (cache : List (Bytes32 × BoundedBytes maxLen))
    (vcache : List (Bytes32 × Bytes32))
    (seenOut : List (Bytes32 × M × BitVec 256))
    (st : SingleROStrategy X V (BoundedBytes maxLen) α)
    (hinv : ∀ x ∈ cache, x.2.1.val ≠ 32 ∧ ¬ isKdf x.2) :
    open Classical in
    let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, enc.encodeSig x = p
    let t := translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leafT seenOut
      (mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) cache st))
    (∀ l ∈ t.labels H chal₁, chal₁ l = chal₂ l) →
    runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq chal₁ cache vcache seenOut st =
    runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq chal₂ cache vcache seenOut st ∧
    (∀ out c' vc' s',
      runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq chal₁ cache vcache seenOut st =
        Sum.inr (out, c', vc', s') →
      t.run H chal₁ = leafT (leafS out c') s') := by
  classical
  dsimp only
  let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, enc.encodeSig x = p
  have hstep_nonKdf : ∀ {δ : Type} (p₁ : BoundedBytes maxLen) (hp₁ : ¬ isKdf p₁)
      (sO : List (Bytes32 × M × BitVec 256))
      (k : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) β)
      (lT : β → List (Bytes32 × M × BitVec 256) → δ),
      let t := translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS lT sO (mp.toL2 id (.ro p₁ k))
      let sO' := if hms : ∃ ms, enc.encodeOut ms = p₁ then (Hout p₁, hms.choose.1, hms.choose.2) :: sO else sO
      (∀ l ∈ t.labels H chal₁, chal₁ l = chal₂ l) →
      evalStage1At enc red Hout Haux Hfib HsigS chal₁ sO p₁ =
        evalStage1At enc red Hout Haux Hfib HsigS chal₂ sO p₁ ∧
      (let ans := evalStage1At enc red Hout Haux Hfib HsigS chal₁ sO p₁
       let tNext := translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS lT sO' (mp.toL2 id (k ans))
       (∀ l ∈ tNext.labels H chal₁, chal₁ l = chal₂ l) ∧
       t.run H chal₁ = tNext.run H chal₁) := by
    intro δ p₁ hp₁ sO k lT
    dsimp only
    intro hlab
    have hro := mp.toL2_ro_nonKdf id p₁ k hp₁
    rw [hro] at hlab ⊢
    unfold evalStage1At
    by_cases hOut : ∃ ms, enc.encodeOut ms = p₁
    · simp only [dite_eq_left hOut, ite_eq_left hOut, translateStrat] at hlab ⊢
      exact ⟨trivial, hlab, trivial⟩
    · simp only [dite_eq_right hOut, ite_eq_right hOut] at hlab ⊢
      by_cases hSig : ∃ x, enc.encodeSig x = p₁
      · simp only [dite_eq_left hSig, ite_eq_left hSig, translateStrat, evalSigAt] at hlab ⊢
        by_cases hq : ∃ (i : Fin d) (h : Bytes32) (lt' : BitVec 32) (m' : M) (s' : BitVec 256),
            enc.encodeSig (i, h, lt') = p₁ ∧ (h, m', s') ∈ sO
        · simp only [dite_eq_left hq] at hlab ⊢
          have hhd := hlab _ List.mem_cons_self
          have htl : ∀ l ∈ (translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS lT sO
              (mp.toL2 id (k (bytes32EquivFin256.symm (red.lift (Hfib p₁)
                (chal₁ (hq.choose_spec.choose_spec.choose_spec.choose,
                  (hq.choose_spec.choose_spec.choose_spec.choose_spec.choose,
                   hq.choose_spec.choose_spec.choose)) hq.choose)))))).labels H chal₁,
              chal₁ l = chal₂ l :=
            fun l hl => hlab l (List.mem_cons_of_mem _ hl)
          exact ⟨by rw [hhd], htl, rfl⟩
        · simp only [dite_eq_right hq] at hlab ⊢
          exact ⟨trivial, hlab, trivial⟩
      · simp only [dite_eq_right hSig, ite_eq_right hSig] at hlab ⊢
        exact ⟨trivial, hlab, trivial⟩
  induction st generalizing cache vcache seenOut with
  | done out =>
    intro hlab
    refine ⟨rfl, ?_⟩
    rintro _ _ _ _ h
    cases h
    dsimp only [simSha256Strat]
    rw [mp.toL2_done]
    rfl
  | hash x next ih =>
    intro hlab
    have hlab' : ∀ l ∈ (translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leafT seenOut
        (mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) cache (next (H x))))).labels H chal₁,
        chal₁ l = chal₂ l := by
      dsimp only [simSha256Strat] at hlab
      rw [mp.toL2_hash] at hlab
      exact hlab
    obtain ⟨h1, h2⟩ := ih (H x) cache vcache seenOut hinv hlab'
    refine ⟨h1, fun out c' vc' s' hres => ?_⟩
    dsimp only [simSha256Strat]
    rw [mp.toL2_hash]
    exact h2 out c' vc' s' hres
  | ro p next ih =>
    intro hlab
    unfold runBeforeOut
    by_cases h32p : p.1.val = 32
    · rw [dite_eq_left h32p, dite_eq_left h32p]
      dsimp only
      by_cases h1 : asBytes32 p h32p = R_in p_prev
      · rw [ite_eq_left h1, ite_eq_left h1]
        rw [simSha256Strat_ro_32_prev h32 isKdf isSig p_prev p_seq R_in hPrev hSeq _ cache p next h32p h1] at hlab ⊢
        exact ih hPrev cache vcache seenOut hinv hlab
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : asBytes32 p h32p = R_in p_seq
        · rw [ite_eq_left h2, ite_eq_left h2]
          rw [simSha256Strat_ro_32_seq h32 isKdf isSig p_prev p_seq R_in hPrev hSeq _ cache p next h32p h1 h2] at hlab ⊢
          exact ih hSeq cache vcache seenOut hinv hlab
        · rw [ite_eq_right h2, ite_eq_right h2]
          cases hlu : cache.lookup (asBytes32 p h32p) with
          | none =>
            have hsim := simSha256Strat_ro_32_none h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
              (fun o c => .done (leafS o c)) cache p next h32p h1 h2 hlu
            have hp_notKdf : ¬ isKdf p := fun hk => hKdfNot32 p hk h32p
            have hp_notOut : ¬ ∃ ms, enc.encodeOut ms = p := by
              rintro ⟨ms, rfl⟩; exact hOutNot32 ms h32p
            have hp_notSig : ¬ ∃ x, enc.encodeSig x = p := by
              rintro ⟨x, rfl⟩; exact hSigNot32 x h32p
            have htoL2 : mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) cache (.ro p next)) =
                mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) cache (next (Haux p))) := by
              rw [hsim, mp.toL2_ro_nonKdf id p _ hp_notKdf]
              simp only [dite_eq_right hp_notOut, dite_eq_right hp_notSig]
            rw [htoL2] at hlab ⊢
            exact ih (Haux p) cache vcache seenOut hinv hlab
          | some p₁ =>
            dsimp only
            have hsim := simSha256Strat_ro_32_some h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
              (fun o c => .done (leafS o c)) cache p p₁ next h32p h1 h2 hlu
            have hp₁_notKdf : ¬ isKdf p₁ := (hinv (_, p₁) (mem_of_lookup_eq_some hlu)).2
            rw [hsim] at hlab ⊢
            obtain ⟨hevalEq, hlab', hrunEq⟩ := hstep_nonKdf p₁ hp₁_notKdf seenOut
              (fun ans => simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) cache (next ans))
              leafT hlab
            obtain ⟨hrec1, hrec2⟩ := ih _ cache vcache _ hinv hlab'
            refine ⟨by rw [← hevalEq]; exact hrec1, fun out c' vc' s' hres => ?_⟩
            rw [hrunEq]
            exact hrec2 out c' vc' s' hres
    · rw [dite_eq_right h32p, dite_eq_right h32p]
      by_cases hk : isKdf p
      · rw [ite_eq_left hk, ite_eq_left hk]
        have hsim := simSha256Strat_ro_kdf h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
          (fun o c => .done (leafS o c)) cache p next h32p hk
        rw [hsim, mp.toL2_ro_kdf_translate red HkdfSalt HkdfMask Hout Hfib HsigS id leafT seenOut p _ hk] at hlab ⊢
        exact ih (mp.evalKdf HkdfSalt HkdfMask p) cache vcache seenOut hinv hlab
      · rw [ite_eq_right hk, ite_eq_right hk]
        by_cases hstop : p = stopPre
        · rw [ite_eq_left hstop, ite_eq_left hstop]
          exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
        · rw [ite_eq_right hstop, ite_eq_right hstop]
          dsimp only
          have hinv' : ∀ x ∈ (R_in p, p) :: cache, x.2.1.val ≠ 32 ∧ ¬ isKdf x.2 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨h32p, hk⟩
            · exact hinv x hx'
          by_cases hSig : isSig p
          · have hsim := simSha256Strat_ro_sig h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
              (fun o c => .done (leafS o c)) cache p next h32p hk hSig
            rw [hsim] at hlab ⊢
            obtain ⟨hevalEq, hlab', hrunEq⟩ := hstep_nonKdf p hk seenOut
              (fun _ => simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) ((R_in p, p) :: cache) (next (R_in p)))
              leafT hlab
            have hnotOut : ¬ ∃ ms, enc.encodeOut ms = p := by
              rintro ⟨ms, rfl⟩
              rcases hSig with ⟨x, hx⟩
              exact hOutDisjSig ms x hx.symm
            simp only [dite_eq_right hnotOut] at hlab' hrunEq
            obtain ⟨hrec1, hrec2⟩ := ih (R_in p) ((R_in p, p) :: cache)
              ((R_in p, evalStage1At enc red Hout Haux Hfib HsigS chal₁ seenOut p) :: vcache) seenOut hinv' hlab'
            refine ⟨by rw [← hevalEq]; exact hrec1, fun out c' vc' s' hres => ?_⟩
            rw [hrunEq]
            exact hrec2 out c' vc' s' hres
          · have hsim := simSha256Strat_ro_other h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
              (fun o c => .done (leafS o c)) cache p next h32p hk hSig
            rw [hsim] at hlab ⊢
            have hevalEq : evalStage1At enc red Hout Haux Hfib HsigS chal₁ seenOut p =
                evalStage1At enc red Hout Haux Hfib HsigS chal₂ seenOut p := by
              unfold evalStage1At
              by_cases hOut : ∃ ms, enc.encodeOut ms = p
              · rw [ite_eq_left hOut, ite_eq_left hOut]
              · rw [ite_eq_right hOut, ite_eq_right hOut, ite_eq_right hSig, ite_eq_right hSig]
            obtain ⟨hrec1, hrec2⟩ := ih (R_in p) ((R_in p, p) :: cache)
              ((R_in p, evalStage1At enc red Hout Haux Hfib HsigS chal₁ seenOut p) :: vcache) seenOut hinv' hlab
            exact ⟨by rw [← hevalEq]; exact hrec1, hrec2⟩

/-- **Theorem D (`hcheckSig` helper)**:
    If `Hsig₁` and `Hsig₂` agree on every `SigPreimage` queried by
    `mp.toL2 id (simSha256Strat ... st)`, then `traceSha256Strat` produces the identical
    `(result, cache, u32s)` under `RO₁` and `RO₂`, and `RO₁ = RO₂` on every entry of `cache`. -/
private theorem traceSha256Strat_congr_hsig {α β : Type} {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_in Haux : BoundedBytes maxLen → Bytes32)
    (mp : ModeToL2 (X := X) (V := V) (M := M) isKdf enc Haux)
    (HkdfSalt : Bytes32 × UInt64 → BitVec 256) (HkdfMask : Bytes32 × UInt64 → BitVec 32)
    (Hout : BoundedBytes maxLen → Bytes32)
    (Hsig₁ Hsig₂ : BoundedBytes maxLen → Fin (2 ^ 256))
    (hPrev hSeq : Bytes32)
    (hKdfNot32 : ∀ p, isKdf p → p.1.val ≠ 32)
    (hOutNot32 : ∀ ms, (enc.encodeOut ms).1.val ≠ 32)
    (hSigNot32 : ∀ x, (enc.encodeSig x).1.val ≠ 32)
    (hOutDisjSig : ∀ ms x, enc.encodeOut ms ≠ enc.encodeSig x)
    (leafS : α → List (Bytes32 × BoundedBytes maxLen) → β)
    (cache : List (Bytes32 × BoundedBytes maxLen))
    (u32s : List Bytes32)
    (seen : List Bytes32)
    (st : SingleROStrategy X V (BoundedBytes maxLen) α)
    (hinv : ∀ x ∈ cache, x.1 = R_in x.2 ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2)
    (hcacheEq : ∀ x ∈ cache, mp.roOf HkdfSalt HkdfMask Hout Hsig₁ x.2 = mp.roOf HkdfSalt HkdfMask Hout Hsig₂ x.2) :
    open Classical in
    let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, enc.encodeSig x = p
    let o₁ : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
      { H, HkdfSalt, HkdfMask, Hout, Hsig := Hsig₁ }
    let RO₁ := mp.roOf HkdfSalt HkdfMask Hout Hsig₁
    let RO₂ := mp.roOf HkdfSalt HkdfMask Hout Hsig₂
    let trL2 := (mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) cache st)).trace o₁ seen
    (∀ z ∈ trL2.2.2.2.1, Hsig₁ z.1 = Hsig₂ z.1) →
    let tr₁ := traceSha256Strat isKdf toMsg p_prev p_seq H RO₁ R_in (resolve32 h32 p_prev p_seq R_in RO₁ hPrev hSeq) cache u32s st
    let tr₂ := traceSha256Strat isKdf toMsg p_prev p_seq H RO₂ R_in (resolve32 h32 p_prev p_seq R_in RO₂ hPrev hSeq) cache u32s st
    tr₁ = tr₂ ∧ (∀ x ∈ tr₁.2.1, RO₁ x.2 = RO₂ x.2) ∧ trL2.1 = leafS tr₁.1 tr₁.2.1 := by
  classical
  dsimp only
  let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, enc.encodeSig x = p
  let o₁ : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
    { H, HkdfSalt, HkdfMask, Hout, Hsig := Hsig₁ }
  let RO₁ := mp.roOf HkdfSalt HkdfMask Hout Hsig₁
  let RO₂ := mp.roOf HkdfSalt HkdfMask Hout Hsig₂
  have hres32_eq : ∀ (c : List (Bytes32 × BoundedBytes maxLen)) u,
      (∀ x ∈ c, RO₁ x.2 = RO₂ x.2) →
      resolve32 h32 p_prev p_seq R_in RO₁ hPrev hSeq c u =
      resolve32 h32 p_prev p_seq R_in RO₂ hPrev hSeq c u := by
    intro c u hc
    unfold resolve32
    split_ifs
    · rfl
    · rfl
    · cases hlu : c.lookup u with
      | some p₁ => exact hc (u, p₁) (mem_of_lookup_eq_some hlu)
      | none =>
        have h32e : (embed32 h32 u).1.val = 32 := rfl
        have hnk : ¬ isKdf (embed32 h32 u) := fun hk => hKdfNot32 _ hk h32e
        have hno : ¬ ∃ ms, enc.encodeOut ms = embed32 h32 u := by rintro ⟨ms, h⟩; exact hOutNot32 ms (h ▸ h32e)
        have hns : ¬ ∃ x, enc.encodeSig x = embed32 h32 u := by rintro ⟨x, h⟩; exact hSigNot32 x (h ▸ h32e)
        dsimp only [RO₁, RO₂]
        rw [mp.roOf_aux _ _ _ _ _ hnk hno hns, mp.roOf_aux _ _ _ _ _ hnk hno hns]
  have hro_step : ∀ (p₁ : BoundedBytes maxLen) (hp₁ : ¬ isKdf p₁)
      (k : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) β) (s : List Bytes32),
      let tr := (mp.toL2 id (.ro p₁ k)).trace o₁ s
      let s' := if ∃ ms, enc.encodeOut ms = p₁ then Hout p₁ :: s else s
      tr.1 = ((mp.toL2 id (k (RO₁ p₁))).trace o₁ s').1 ∧
      (∀ z ∈ ((mp.toL2 id (k (RO₁ p₁))).trace o₁ s').2.2.2.1, z ∈ tr.2.2.2.1) ∧
      ((∃ x, enc.encodeSig x = p₁) → (p₁, s) ∈ tr.2.2.2.1) := by
    intro p₁ hp₁ k s
    dsimp only
    rw [mp.toL2_ro_nonKdf id p₁ k hp₁]
    by_cases hOut : ∃ ms, enc.encodeOut ms = p₁
    · simp only [dite_eq_left hOut, ite_eq_left hOut, Layer2Strategy.trace, RO₁,
        mp.roOf_out HkdfSalt HkdfMask Hout Hsig₁ p₁ hp₁ hOut]
      refine ⟨rfl, fun _ h => h, fun hSig => ?_⟩
      rcases hOut with ⟨ms, rfl⟩; rcases hSig with ⟨x, hx⟩; exact absurd hx.symm (hOutDisjSig ms x)
    · simp only [dite_eq_right hOut, ite_eq_right hOut]
      by_cases hSig : ∃ x, enc.encodeSig x = p₁
      · simp only [dite_eq_left hSig, Layer2Strategy.trace, RO₁,
          mp.roOf_sig HkdfSalt HkdfMask Hout Hsig₁ p₁ hp₁ hOut hSig]
        exact ⟨rfl, fun z hz => List.mem_cons_of_mem _ hz, fun _ => List.mem_cons_self⟩
      · simp only [dite_eq_right hSig, RO₁, mp.roOf_aux HkdfSalt HkdfMask Hout Hsig₁ p₁ hp₁ hOut hSig]
        exact ⟨trivial, fun _ h => h, fun h => absurd h hSig⟩
  induction st generalizing cache u32s seen with
  | done out =>
    intro _
    refine ⟨rfl, hcacheEq, ?_⟩
    dsimp only [simSha256Strat]
    rw [mp.toL2_done]
    rfl
  | hash x next ih =>
    intro hsig
    have htr_eq : (mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) cache (.hash x next))).trace o₁ seen =
        (mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) cache (next (H x)))).trace o₁ seen := by
      dsimp only [simSha256Strat]; rw [mp.toL2_hash]; rfl
    rw [htr_eq] at hsig ⊢
    exact ih (H x) cache u32s seen hinv hcacheEq hsig
  | ro p next ih =>
    intro hsig
    unfold traceSha256Strat
    by_cases h32p : p.1.val = 32
    · rw [dite_eq_left h32p, dite_eq_left h32p]
      dsimp only
      have hres := hres32_eq cache (asBytes32 p h32p) hcacheEq
      rw [hres]
      by_cases h1 : asBytes32 p h32p = R_in p_prev
      · have hsim := simSha256Strat_ro_32_prev h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
          (fun o c => .done (leafS o c)) cache p next h32p h1
        have hr1 : resolve32 h32 p_prev p_seq R_in RO₂ hPrev hSeq cache (asBytes32 p h32p) = hPrev := by
          unfold resolve32; rw [ite_eq_left h1]
        rw [hsim] at hsig ⊢
        rw [hr1]
        exact ih hPrev cache _ seen hinv hcacheEq hsig
      · by_cases h2 : asBytes32 p h32p = R_in p_seq
        · have hsim := simSha256Strat_ro_32_seq h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
            (fun o c => .done (leafS o c)) cache p next h32p h1 h2
          have hr2 : resolve32 h32 p_prev p_seq R_in RO₂ hPrev hSeq cache (asBytes32 p h32p) = hSeq := by
            unfold resolve32; rw [ite_eq_right h1, ite_eq_left h2]
          rw [hsim] at hsig ⊢
          rw [hr2]
          exact ih hSeq cache _ seen hinv hcacheEq hsig
        · cases hlu : cache.lookup (asBytes32 p h32p) with
          | none =>
            have hsim := simSha256Strat_ro_32_none h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
              (fun o c => .done (leafS o c)) cache p next h32p h1 h2 hlu
            have hnk : ¬ isKdf p := fun hk => hKdfNot32 p hk h32p
            have hno : ¬ ∃ ms, enc.encodeOut ms = p := by rintro ⟨ms, rfl⟩; exact hOutNot32 ms h32p
            have hns : ¬ ∃ x, enc.encodeSig x = p := by rintro ⟨x, rfl⟩; exact hSigNot32 x h32p
            have hr3 : resolve32 h32 p_prev p_seq R_in RO₂ hPrev hSeq cache (asBytes32 p h32p) = RO₁ p := by
              unfold resolve32; rw [ite_eq_right h1, ite_eq_right h2, hlu, embed32_asBytes32 h32 p h32p]
              dsimp only [RO₁, RO₂]
              rw [mp.roOf_aux _ _ _ _ _ hnk hno hns, mp.roOf_aux _ _ _ _ _ hnk hno hns]
            rw [hsim] at hsig ⊢
            obtain ⟨h1eq, hsub, _⟩ := hro_step p hnk _ seen
            rw [hr3, h1eq]
            exact ih (RO₁ p) cache _ _ hinv hcacheEq (fun z hz => hsig z (hsub z hz))
          | some p₁ =>
            have hsim := simSha256Strat_ro_32_some h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
              (fun o c => .done (leafS o c)) cache p p₁ next h32p h1 h2 hlu
            have hnk : ¬ isKdf p₁ := (hinv (_, p₁) (mem_of_lookup_eq_some hlu)).2.2
            have hr3 : resolve32 h32 p_prev p_seq R_in RO₂ hPrev hSeq cache (asBytes32 p h32p) = RO₁ p₁ := by
              rw [← hres]; unfold resolve32; rw [ite_eq_right h1, ite_eq_right h2, hlu]
            rw [hsim] at hsig ⊢
            obtain ⟨h1eq, hsub, _⟩ := hro_step p₁ hnk _ seen
            rw [hr3, h1eq]
            exact ih (RO₁ p₁) cache _ _ hinv hcacheEq (fun z hz => hsig z (hsub z hz))
    · rw [dite_eq_right h32p, dite_eq_right h32p]
      by_cases hk : isKdf p
      · rw [ite_eq_left hk, ite_eq_left hk]
        have hsim := simSha256Strat_ro_kdf h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
          (fun o c => .done (leafS o c)) cache p next h32p hk
        have hro1 : RO₁ p = mp.evalKdf HkdfSalt HkdfMask p := mp.roOf_kdf _ _ _ _ p hk
        have hro2 : RO₂ p = mp.evalKdf HkdfSalt HkdfMask p := mp.roOf_kdf _ _ _ _ p hk
        rw [hsim] at hsig ⊢
        obtain ⟨htrK, _⟩ := mp.toL2_ro_kdf_trace id o₁ seen p _ hk
        rw [htrK] at hsig ⊢
        dsimp only [RO₁, RO₂] at hro1 hro2 ⊢
        rw [hro1, hro2]
        exact ih (mp.evalKdf HkdfSalt HkdfMask p) cache u32s seen hinv hcacheEq hsig
      · rw [ite_eq_right hk, ite_eq_right hk]
        dsimp only
        have hinv' : ∀ x ∈ (R_in p, p) :: cache, x.1 = R_in x.2 ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨rfl, h32p, hk⟩
          · exact hinv x hx'
        have hu2eq : (match p2shOfOutPre? toMsg p with
            | none => u32s
            | some u₁ =>
              let u32s1 := if u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome then u32s else u₁ :: u32s
              let u₂ := resolve32 h32 p_prev p_seq R_in RO₁ hPrev hSeq cache u₁
              if u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cache.lookup u₂).isSome then u32s1 else u₂ :: u32s1) =
            (match p2shOfOutPre? toMsg p with
            | none => u32s
            | some u₁ =>
              let u32s1 := if u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome then u32s else u₁ :: u32s
              let u₂ := resolve32 h32 p_prev p_seq R_in RO₂ hPrev hSeq cache u₁
              if u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cache.lookup u₂).isSome then u32s1 else u₂ :: u32s1) := by
          cases p2shOfOutPre? toMsg p with
          | none => rfl
          | some u₁ => dsimp only; rw [hres32_eq cache u₁ hcacheEq]
        rw [hu2eq]
        by_cases hSig : isSig p
        · have hsim := simSha256Strat_ro_sig h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
            (fun o c => .done (leafS o c)) cache p next h32p hk hSig
          rw [hsim] at hsig ⊢
          obtain ⟨h1eq, hsub, hmemSig⟩ := hro_step p hk _ seen
          have hsigp : Hsig₁ p = Hsig₂ p := hsig (p, seen) (hmemSig hSig)
          have hno : ¬ ∃ ms, enc.encodeOut ms = p := by
            rintro ⟨ms, rfl⟩; rcases hSig with ⟨x, hx⟩; exact hOutDisjSig ms x hx.symm
          have hcacheEq' : ∀ x ∈ (R_in p, p) :: cache, RO₁ x.2 = RO₂ x.2 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · dsimp only [RO₁, RO₂]
              rw [mp.roOf_sig _ _ _ _ p hk hno hSig, mp.roOf_sig _ _ _ _ p hk hno hSig, hsigp]
            · exact hcacheEq x hx'
          rw [h1eq]
          exact ih (R_in p) ((R_in p, p) :: cache) _ _ hinv' hcacheEq' (fun z hz => hsig z (hsub z hz))
        · have hsim := simSha256Strat_ro_other h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
            (fun o c => .done (leafS o c)) cache p next h32p hk hSig
          rw [hsim] at hsig ⊢
          have hcacheEq' : ∀ x ∈ (R_in p, p) :: cache, RO₁ x.2 = RO₂ x.2 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · dsimp only [RO₁, RO₂]
              by_cases hOut : ∃ ms, enc.encodeOut ms = p
              · rw [mp.roOf_out _ _ _ _ p hk hOut, mp.roOf_out _ _ _ _ p hk hOut]
              · rw [mp.roOf_aux _ _ _ _ p hk hOut hSig, mp.roOf_aux _ _ _ _ p hk hOut hSig]
            · exact hcacheEq x hx'
          exact ih (R_in p) ((R_in p, p) :: cache) _ seen hinv' hcacheEq' hsig

/-- **Theorem C (`hcheckMatch` helper)**:
    Under `¬ badHashTranscript` and `¬ badSeedHit`, `runBeforeOut` (using `(HkdfSalt₁, HkdfMask₁,
    HsigS₁, chal)`) produces a value cache `vc'` matching `((cacheBefore stopPre tr.2.1).lookup ·).map RO`
    for `RO = mp.roOf HkdfSalt HkdfMask Hout o.Hsig`. -/
private theorem runBeforeOut_match_trace {α β : Type} {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    [SampleableType Scalar]
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq stopPre : BoundedBytes maxLen)
    (H : X → V) (R_in Haux : BoundedBytes maxLen → Bytes32)
    (mp : ModeToL2 (X := X) (V := V) (M := M) isKdf enc Haux)
    (HkdfSalt HkdfSalt₁ : Bytes32 × UInt64 → BitVec 256)
    (HkdfMask HkdfMask₁ : Bytes32 × UInt64 → BitVec 32)
    (Hout : BoundedBytes maxLen → Bytes32)
    (Hfib : BoundedBytes maxLen → red.Fiber) (HsigS HsigS₁ : BoundedBytes maxLen → Scalar)
    (hPrev hSeq : Bytes32)
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (seed : Bytes32)
    (allKdf : List Bytes32) (allOut : List (BoundedBytes maxLen))
    (allSig : List (BoundedBytes maxLen × List Bytes32))
    (hnb : ¬ badHashTranscript enc Hout allOut allSig)
    (hns : ¬ badSeedHit seed allKdf)
    (hkdfEq : ∀ sd ≠ seed, (∀ idx, HkdfSalt₁ (sd, idx) = HkdfSalt (sd, idx)) ∧
      (∀ idx, HkdfMask₁ (sd, idx) = HkdfMask (sd, idx)))
    (hchalEq : ∀ m' s' lt' (i : Fin d), enc.encodeOut (m', s') ∈ allOut →
      chal (m', (s', lt')) i = HsigS (enc.encodeSig (i, Hout (enc.encodeOut (m', s')), lt')))
    (hsigEq : ∀ sp, (∀ m' s' lt' (i : Fin d), enc.encodeOut (m', s') ∈ allOut →
        enc.encodeSig (i, Hout (enc.encodeOut (m', s')), lt') ≠ sp) →
      HsigS₁ sp = HsigS sp)
    (hKdfNot32 : ∀ p, isKdf p → p.1.val ≠ 32)
    (hOutNot32 : ∀ ms, (enc.encodeOut ms).1.val ≠ 32)
    (hSigNot32 : ∀ x, (enc.encodeSig x).1.val ≠ 32)
    (hOutDisjSig : ∀ ms x, enc.encodeOut ms ≠ enc.encodeSig x)
    (leafS : α → List (Bytes32 × BoundedBytes maxLen) → β)
    (cache : List (Bytes32 × BoundedBytes maxLen))
    (vcache : List (Bytes32 × Bytes32))
    (u32s : List Bytes32)
    (seen : List Bytes32)
    (seenOut : List (Bytes32 × M × BitVec 256))
    (st : SingleROStrategy X V (BoundedBytes maxLen) α)
    (hinv : ∀ x ∈ cache, x.1 = R_in x.2 ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2)
    (hstopNot : stopPre ∉ cache.map Prod.snd) :
    open Classical in
    let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, enc.encodeSig x = p
    let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
      { H, HkdfSalt, HkdfMask, Hout, Hsig := fun sp => red.lift (Hfib sp) (HsigS sp) }
    let RO := mp.roOf HkdfSalt HkdfMask Hout o.Hsig
    let trL2 := (mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) cache st)).trace o seen
    let trR := traceSha256Strat isKdf toMsg p_prev p_seq H RO R_in (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) cache u32s st
    let res := runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in (mp.evalKdf HkdfSalt₁ HkdfMask₁) Hout Haux Hfib HsigS₁ hPrev hSeq chal cache vcache seenOut st
    (∀ u, vcache.lookup u = (cache.lookup u).map RO) →
    (seen = seenOut.map Prod.fst) →
    (∀ x ∈ seenOut, x.1 = Hout (enc.encodeOut (x.2.1, x.2.2)) ∧ enc.encodeOut (x.2.1, x.2.2) ∈ allOut) →
    (∀ sd ∈ trL2.2.1, sd ∈ allKdf) →
    (∀ p ∈ trL2.2.2.1, p ∈ allOut) →
    (∀ z ∈ trL2.2.2.2.1, z ∈ allSig) →
    match res with
    | Sum.inl vc' =>
      stopPre ∈ trR.2.1.map Prod.snd ∧
      ∀ u, vc'.lookup u = ((cacheBefore stopPre trR.2.1).lookup u).map RO
    | Sum.inr (out, c', vc', sO') =>
      out = trR.1 ∧ c' = trR.2.1 ∧ stopPre ∉ trR.2.1.map Prod.snd ∧
      (∀ u, vc'.lookup u = (trR.2.1.lookup u).map RO) ∧
      trL2.2.2.2.2 = sO'.map Prod.fst ∧
      (∀ x ∈ sO', x.1 = Hout (enc.encodeOut (x.2.1, x.2.2)) ∧ enc.encodeOut (x.2.1, x.2.2) ∈ allOut) := by
  classical
  dsimp only
  let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, enc.encodeSig x = p
  let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
    { H, HkdfSalt, HkdfMask, Hout, Hsig := fun sp => red.lift (Hfib sp) (HsigS sp) }
  let RO := mp.roOf HkdfSalt HkdfMask Hout o.Hsig
  -- Core helper: `evalStage1At` matches `RO` whenever `p` is non-KDF and (if `isSig p`) `(p, seen) ∈ allSig`.
  have heval_eq_ro : ∀ (p₁ : BoundedBytes maxLen) (s : List Bytes32) (sO : List (Bytes32 × M × BitVec 256)),
      ¬ isKdf p₁ →
      s = sO.map Prod.fst →
      (∀ x ∈ sO, x.1 = Hout (enc.encodeOut (x.2.1, x.2.2)) ∧ enc.encodeOut (x.2.1, x.2.2) ∈ allOut) →
      ((∃ x, enc.encodeSig x = p₁) → (p₁, s) ∈ allSig) →
      evalStage1At enc red Hout Haux Hfib HsigS₁ chal sO p₁ = RO p₁ := by
    intro p₁ s sO hnk hsEq hsO hsigMem
    unfold evalStage1At
    dsimp only [RO]
    by_cases hOut : ∃ ms, enc.encodeOut ms = p₁
    · rw [ite_eq_left hOut, mp.roOf_out _ _ _ _ p₁ hnk hOut]
    · rw [ite_eq_right hOut]
      by_cases hSig : ∃ x, enc.encodeSig x = p₁
      · rw [ite_eq_left hSig, mp.roOf_sig _ _ _ _ p₁ hnk hOut hSig]
        unfold evalSigAt
        by_cases hq : ∃ (i : Fin d) (h : Bytes32) (lt' : BitVec 32) (m' : M) (s' : BitVec 256),
            enc.encodeSig (i, h, lt') = p₁ ∧ (h, m', s') ∈ sO
        · rw [dite_eq_left hq]
          have hspec := hq.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
          have hm := hsO _ hspec.2
          dsimp only at hm ⊢
          rw [hchalEq _ _ _ _ hm.2, ← hm.1, hspec.1]
        · rw [dite_eq_right hq]
          have hnotMatch : ∀ m' s' lt' (i : Fin d), enc.encodeOut (m', s') ∈ allOut →
              enc.encodeSig (i, Hout (enc.encodeOut (m', s')), lt') ≠ p₁ := by
            intro m' s' lt' i hmOut hEq
            have hmemAll : (p₁, s) ∈ allSig := hsigMem hSig
            by_cases hInS : Hout (enc.encodeOut (m', s')) ∈ s
            · rw [hsEq] at hInS
              obtain ⟨⟨h0, m0, s0⟩, hxMem, hxEq⟩ := List.mem_map.mp hInS
              dsimp only at hxEq
              rw [← hxEq] at hEq
              exact hq ⟨i, h0, lt', m0, s0, hEq, hxMem⟩
            · exact hnb (Or.inr ⟨(p₁, s), hmemAll, i, Hout (enc.encodeOut (m', s')), lt', hEq, hInS,
                enc.encodeOut (m', s'), hmOut, rfl⟩)
          rw [hsigEq p₁ hnotMatch]
      · rw [ite_eq_right hSig, mp.roOf_aux _ _ _ _ p₁ hnk hOut hSig]
  -- Trace step helper for non-KDF `.ro p₁ k`.
  have hro_trace : ∀ (p₁ : BoundedBytes maxLen) (hp₁ : ¬ isKdf p₁)
      (k : Bytes32 → SingleROStrategy X V (BoundedBytes maxLen) β) (s : List Bytes32),
      let tr := (mp.toL2 id (.ro p₁ k)).trace o s
      let s' := if ∃ ms, enc.encodeOut ms = p₁ then Hout p₁ :: s else s
      let trNext := (mp.toL2 id (k (RO p₁))).trace o s'
      tr.2.2.2.2 = trNext.2.2.2.2 ∧
      (∀ sd ∈ trNext.2.1, sd ∈ tr.2.1) ∧
      (∀ q ∈ trNext.2.2.1, q ∈ tr.2.2.1) ∧
      (∀ z ∈ trNext.2.2.2.1, z ∈ tr.2.2.2.1) ∧
      ((∃ ms, enc.encodeOut ms = p₁) → p₁ ∈ tr.2.2.1) ∧
      ((∃ x, enc.encodeSig x = p₁) → (p₁, s) ∈ tr.2.2.2.1) := by
    intro p₁ hp₁ k s
    dsimp only
    rw [mp.toL2_ro_nonKdf id p₁ k hp₁]
    by_cases hOut : ∃ ms, enc.encodeOut ms = p₁
    · simp only [dite_eq_left hOut, ite_eq_left hOut, Layer2Strategy.trace, RO,
        mp.roOf_out _ _ _ _ p₁ hp₁ hOut]
      refine ⟨rfl, fun _ h => h, fun q hq => List.mem_cons_of_mem _ hq, fun _ h => h,
        fun _ => List.mem_cons_self, fun hSig => ?_⟩
      rcases hOut with ⟨ms, rfl⟩; rcases hSig with ⟨x, hx⟩; exact absurd hx.symm (hOutDisjSig ms x)
    · simp only [dite_eq_right hOut, ite_eq_right hOut]
      by_cases hSig : ∃ x, enc.encodeSig x = p₁
      · simp only [dite_eq_left hSig, Layer2Strategy.trace, RO, mp.roOf_sig _ _ _ _ p₁ hp₁ hOut hSig]
        exact ⟨trivial, fun _ h => h, fun _ h => h, fun z hz => List.mem_cons_of_mem _ hz,
          fun h => absurd h hOut, fun _ => List.mem_cons_self⟩
      · simp only [dite_eq_right hSig, RO, mp.roOf_aux _ _ _ _ p₁ hp₁ hOut hSig]
        exact ⟨trivial, fun _ h => h, fun _ h => h, fun _ h => h,
          fun h => absurd h hOut, fun h => absurd h hSig⟩
  induction st generalizing cache vcache u32s seen seenOut with
  | done out =>
    intro hvc hsEq hsO _ _ _
    dsimp only [runBeforeOut, traceSha256Strat, simSha256Strat]
    rw [mp.toL2_done]
    exact ⟨rfl, rfl, hstopNot, hvc, hsEq, hsO⟩
  | hash x next ih =>
    intro hvc hsEq hsO hkSub hoSub hsSub
    have htr_eq : (mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) cache (.hash x next))).trace o seen =
        (mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) cache (next (H x)))).trace o seen := by
      dsimp only [simSha256Strat]; rw [mp.toL2_hash]; rfl
    rw [htr_eq] at hkSub hoSub hsSub ⊢
    exact ih (H x) cache vcache u32s seen seenOut hinv hstopNot hvc hsEq hsO hkSub hoSub hsSub
  | ro p next ih =>
    intro hvc hsEq hsO hkSub hoSub hsSub
    unfold runBeforeOut traceSha256Strat
    by_cases h32p : p.1.val = 32
    · rw [dite_eq_left h32p, dite_eq_left h32p]
      dsimp only
      by_cases h1 : asBytes32 p h32p = R_in p_prev
      · rw [ite_eq_left h1]
        have hr1 : resolve32 h32 p_prev p_seq R_in RO hPrev hSeq cache (asBytes32 p h32p) = hPrev := by
          unfold resolve32; rw [ite_eq_left h1]
        have hsim := simSha256Strat_ro_32_prev h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
          (fun o c => .done (leafS o c)) cache p next h32p h1
        rw [hsim] at hkSub hoSub hsSub ⊢
        rw [hr1]
        exact ih hPrev cache vcache _ seen seenOut hinv hstopNot hvc hsEq hsO hkSub hoSub hsSub
      · rw [ite_eq_right h1]
        by_cases h2 : asBytes32 p h32p = R_in p_seq
        · rw [ite_eq_left h2]
          have hr2 : resolve32 h32 p_prev p_seq R_in RO hPrev hSeq cache (asBytes32 p h32p) = hSeq := by
            unfold resolve32; rw [ite_eq_right h1, ite_eq_left h2]
          have hsim := simSha256Strat_ro_32_seq h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
            (fun o c => .done (leafS o c)) cache p next h32p h1 h2
          rw [hsim] at hkSub hoSub hsSub ⊢
          rw [hr2]
          exact ih hSeq cache vcache _ seen seenOut hinv hstopNot hvc hsEq hsO hkSub hoSub hsSub
        · rw [ite_eq_right h2]
          cases hlu : cache.lookup (asBytes32 p h32p) with
          | none =>
            have hnk : ¬ isKdf p := fun hk => hKdfNot32 p hk h32p
            have hno : ¬ ∃ ms, enc.encodeOut ms = p := by rintro ⟨ms, rfl⟩; exact hOutNot32 ms h32p
            have hns' : ¬ ∃ x, enc.encodeSig x = p := by rintro ⟨x, rfl⟩; exact hSigNot32 x h32p
            have hr3 : resolve32 h32 p_prev p_seq R_in RO hPrev hSeq cache (asBytes32 p h32p) = Haux p := by
              unfold resolve32; rw [ite_eq_right h1, ite_eq_right h2, hlu, embed32_asBytes32 h32 p h32p]
              exact mp.roOf_aux _ _ _ _ p hnk hno hns'
            have hsim := simSha256Strat_ro_32_none h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
              (fun o c => .done (leafS o c)) cache p next h32p h1 h2 hlu
            rw [hsim] at hkSub hoSub hsSub ⊢
            obtain ⟨hsEnd, hk', ho', hs', _, _⟩ := hro_trace p hnk _ seen
            have hroP : RO p = Haux p := mp.roOf_aux _ _ _ _ p hnk hno hns'
            rw [hroP] at hsEnd hk' ho' hs'
            simp only [ite_eq_right hno] at hsEnd hk' ho' hs'
            rw [hr3]
            have hrec := ih (Haux p) cache vcache (asBytes32 p h32p :: u32s) seen seenOut hinv hstopNot hvc hsEq hsO
              (fun sd h => hkSub sd (hk' sd h)) (fun q h => hoSub q (ho' q h)) (fun z h => hsSub z (hs' z h))
            have hu32_eq : (if asBytes32 p h32p = R_in p_prev ∨ asBytes32 p h32p = R_in p_seq ∨
                (Option.none : Option (BoundedBytes maxLen)).isSome then u32s else asBytes32 p h32p :: u32s) =
                asBytes32 p h32p :: u32s := by
              simp [h1, h2]
            rw [hu32_eq]
            cases hres : runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in (mp.evalKdf HkdfSalt₁ HkdfMask₁) Hout Haux Hfib HsigS₁ hPrev hSeq chal cache vcache seenOut (next (Haux p)) with
            | inl vc' => rw [hres] at hrec; exact hrec
            | inr val =>
              rw [hres] at hrec
              rcases val with ⟨out, c', vc', sO'⟩
              exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hsEnd.trans hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩
          | some p₁ =>
            dsimp only
            have hnk : ¬ isKdf p₁ := (hinv (_, p₁) (mem_of_lookup_eq_some hlu)).2.2
            have hr3 : resolve32 h32 p_prev p_seq R_in RO hPrev hSeq cache (asBytes32 p h32p) = RO p₁ := by
              unfold resolve32; rw [ite_eq_right h1, ite_eq_right h2, hlu]
            have hsim := simSha256Strat_ro_32_some h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
              (fun o c => .done (leafS o c)) cache p p₁ next h32p h1 h2 hlu
            rw [hsim] at hkSub hoSub hsSub ⊢
            obtain ⟨hsEnd, hk', ho', hs', hOutMem, hSigMem⟩ := hro_trace p₁ hnk _ seen
            have hevalEq : evalStage1At enc red Hout Haux Hfib HsigS₁ chal seenOut p₁ = RO p₁ :=
              heval_eq_ro p₁ seen seenOut hnk hsEq hsO (fun hSig => hsSub _ (hSigMem hSig))
            rw [hevalEq, hr3]
            let s' := if ∃ ms, enc.encodeOut ms = p₁ then Hout p₁ :: seen else seen
            let sO' := if hms : ∃ ms, enc.encodeOut ms = p₁ then (Hout p₁, hms.choose.1, hms.choose.2) :: seenOut else seenOut
            have hsEq' : s' = sO'.map Prod.fst := by
              dsimp only [s', sO']
              by_cases hms : ∃ ms, enc.encodeOut ms = p₁
              · simp [hms, hsEq]
              · simp [hms, hsEq]
            have hsO' : ∀ x ∈ sO', x.1 = Hout (enc.encodeOut (x.2.1, x.2.2)) ∧ enc.encodeOut (x.2.1, x.2.2) ∈ allOut := by
              intro x hx
              dsimp only [sO'] at hx
              by_cases hms : ∃ ms, enc.encodeOut ms = p₁
              · rw [dite_eq_left hms] at hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · dsimp only
                  have heq : enc.encodeOut (hms.choose.1, hms.choose.2) = p₁ := hms.choose_spec
                  rw [heq]
                  exact ⟨rfl, hoSub p₁ (hOutMem hms)⟩
                · exact hsO x hx'
              · rw [dite_eq_right hms] at hx
                exact hsO x hx
            have hu32_eq : (if asBytes32 p h32p = R_in p_prev ∨ asBytes32 p h32p = R_in p_seq ∨
                (some p₁).isSome then u32s else asBytes32 p h32p :: u32s) = u32s := by
              simp
            rw [hu32_eq]
            have hrec := ih (RO p₁) cache vcache u32s s' sO' hinv hstopNot hvc hsEq' hsO'
              (fun sd h => hkSub sd (hk' sd h)) (fun q h => hoSub q (ho' q h)) (fun z h => hsSub z (hs' z h))
            cases hres : runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in (mp.evalKdf HkdfSalt₁ HkdfMask₁) Hout Haux Hfib HsigS₁ hPrev hSeq chal cache vcache sO' (next (RO p₁)) with
            | inl vc' => rw [hres] at hrec; exact hrec
            | inr val =>
              rw [hres] at hrec
              rcases val with ⟨out, c', vc', sO''⟩
              exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hsEnd.trans hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩
    · rw [dite_eq_right h32p, dite_eq_right h32p]
      by_cases hk : isKdf p
      · rw [ite_eq_left hk, ite_eq_left hk]
        have hsim := simSha256Strat_ro_kdf h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
          (fun o c => .done (leafS o c)) cache p next h32p hk
        rw [hsim] at hkSub hoSub hsSub ⊢
        obtain ⟨htrK, hEvalEq⟩ := mp.toL2_ro_kdf_trace id o seen p _ hk
        rw [htrK] at hkSub hoSub hsSub ⊢
        have hsd_ne : mp.kdfSeed p ≠ seed := fun heq => hns (heq ▸ hkSub (mp.kdfSeed p) List.mem_cons_self)
        have hevalK : mp.evalKdf HkdfSalt₁ HkdfMask₁ p = mp.evalKdf HkdfSalt HkdfMask p :=
          hEvalEq HkdfSalt₁ HkdfMask₁ (hkdfEq (mp.kdfSeed p) hsd_ne).1 (hkdfEq (mp.kdfSeed p) hsd_ne).2
        have hroK : RO p = mp.evalKdf HkdfSalt HkdfMask p := mp.roOf_kdf _ _ _ _ p hk
        dsimp only [RO] at hroK ⊢
        rw [hevalK, hroK]
        exact ih (mp.evalKdf HkdfSalt HkdfMask p) cache vcache u32s seen seenOut hinv hstopNot hvc hsEq hsO
          (fun sd' h => hkSub sd' (List.mem_cons_of_mem _ h)) hoSub hsSub
      · rw [ite_eq_right hk, ite_eq_right hk]
        by_cases hstop : p = stopPre
        · rw [ite_eq_left hstop]
          dsimp only
          subst hstop
          obtain ⟨pre, hpre⟩ := traceSha256Strat_cache_suffix isKdf toMsg p_prev p_seq H RO R_in
            (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) ((R_in p, p) :: cache) _ (next (R_in p))
          refine ⟨by rw [hpre]; simp, fun u => ?_⟩
          rw [hpre, cacheBefore_append_of_mem _ pre _ (by simp), cacheBefore_cons_self _ _ _ hstopNot]
          exact hvc u
        · rw [ite_eq_right hstop]
          dsimp only
          have hinv' : ∀ x ∈ (R_in p, p) :: cache, x.1 = R_in x.2 ∧ x.2.1.val ≠ 32 ∧ ¬ isKdf x.2 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨rfl, h32p, hk⟩
            · exact hinv x hx'
          have hstopNot' : stopPre ∉ ((R_in p, p) :: cache).map Prod.snd := by
            simp only [List.map_cons, List.mem_cons, not_or]
            exact ⟨fun h => hstop h.symm, hstopNot⟩
          by_cases hSig : isSig p
          · have hsim := simSha256Strat_ro_sig h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
              (fun o c => .done (leafS o c)) cache p next h32p hk hSig
            rw [hsim] at hkSub hoSub hsSub ⊢
            obtain ⟨hsEnd, hk', ho', hs', _, hSigMem⟩ := hro_trace p hk _ seen
            have hno : ¬ ∃ ms, enc.encodeOut ms = p := by
              rintro ⟨ms, rfl⟩; rcases hSig with ⟨x, hx⟩; exact hOutDisjSig ms x hx.symm
            simp only [ite_eq_right hno] at hsEnd hk' ho' hs'
            have hevalEq : evalStage1At enc red Hout Haux Hfib HsigS₁ chal seenOut p = RO p :=
              heval_eq_ro p seen seenOut hk hsEq hsO (fun _ => hsSub _ (hSigMem hSig))
            have hvc' : ∀ u, ((R_in p, evalStage1At enc red Hout Haux Hfib HsigS₁ chal seenOut p) :: vcache).lookup u =
                (((R_in p, p) :: cache).lookup u).map RO := by
              intro u
              simp only [List.lookup_cons]
              cases hbe : (u == R_in p)
              · exact hvc u
              · simp [hevalEq]
            have hrec := ih (R_in p) ((R_in p, p) :: cache) _
              (match p2shOfOutPre? toMsg p with
               | none => u32s
               | some u₁ =>
                 let u32s1 := if u₁ = R_in p_prev ∨ u₁ = R_in p_seq ∨ (cache.lookup u₁).isSome then u32s else u₁ :: u32s
                 let u₂ := resolve32 h32 p_prev p_seq R_in RO hPrev hSeq cache u₁
                 if u₂ = R_in p_prev ∨ u₂ = R_in p_seq ∨ (cache.lookup u₂).isSome then u32s1 else u₂ :: u32s1)
              seen seenOut hinv' hstopNot' hvc' hsEq hsO
              (fun sd h => hkSub sd (hk' sd h)) (fun q h => hoSub q (ho' q h)) (fun z h => hsSub z (hs' z h))
            cases hres : runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in (mp.evalKdf HkdfSalt₁ HkdfMask₁) Hout Haux Hfib HsigS₁ hPrev hSeq chal ((R_in p, p) :: cache) _ seenOut (next (R_in p)) with
            | inl vc' => rw [hres] at hrec; exact hrec
            | inr val =>
              rw [hres] at hrec
              rcases val with ⟨out, c', vc', sO''⟩
              exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hsEnd.trans hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩
          · have hsim := simSha256Strat_ro_other h32 isKdf isSig p_prev p_seq R_in hPrev hSeq
              (fun o c => .done (leafS o c)) cache p next h32p hk hSig
            rw [hsim] at hkSub hoSub hsSub ⊢
            have hevalEq : evalStage1At enc red Hout Haux Hfib HsigS₁ chal seenOut p = RO p :=
              heval_eq_ro p seen seenOut hk hsEq hsO (fun h => absurd h hSig)
            have hvc' : ∀ u, ((R_in p, evalStage1At enc red Hout Haux Hfib HsigS₁ chal seenOut p) :: vcache).lookup u =
                (((R_in p, p) :: cache).lookup u).map RO := by
              intro u
              simp only [List.lookup_cons]
              cases hbe : (u == R_in p)
              · exact hvc u
              · simp [hevalEq]
            exact ih (R_in p) ((R_in p, p) :: cache) _ _ seen seenOut hinv' hstopNot' hvc' hsEq hsO hkSub hoSub hsSub

/-- Equivalence of `bip143NonAllValDigest` (using `vcache`) and `bip143NonAllSimDigest` (using `cPre`
    and `RO = mp.roOf ...`) for every `v ≠ 1`, whenever `vcache` matches `cPre.map RO`. -/
private theorem bip143NonAllValDigest_eq_sim {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (spec : Bip143VaultSpec d) (hHashType : spec.hashType = 1)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (R_in Haux : BoundedBytes maxLen → Bytes32)
    (mp : ModeToL2 (X := X) (V := V) (M := M) isKdf enc Haux)
    (HkdfSalt : Bytes32 × UInt64 → BitVec 256) (HkdfMask : Bytes32 × UInt64 → BitVec 32)
    (Hout : BoundedBytes maxLen → Bytes32) (Hsig : BoundedBytes maxLen → Fin (2 ^ 256))
    (hPrev hSeq : Bytes32)
    (hEncOut : ∀ m s, enc.encodeOut (m, s) = encOutB toMsg m s)
    (hEncSig : ∀ i oh lt, enc.encodeSig (i, oh, lt) = encSigB spec hSigBound hPrev hSeq i oh lt)
    (hseq : (spec.sequence.toNat / 256) % 256 ≠ 0)
    (hKdfNot32 : ∀ p, isKdf p → p.1.val ≠ 32)
    (hOutNot32 : ∀ ms, (enc.encodeOut ms).1.val ≠ 32)
    (hSigNot32 : ∀ x, (enc.encodeSig x).1.val ≠ 32)
    (hOutNotKdf : ∀ m s, ¬ isKdf (encOutB toMsg m s))
    (hSigNotKdf : ∀ hP hS i oh lt v, ¬ isKdf (generalSigB spec hSigBound hP hS i oh lt v))
    (hSingleNotKdf : ∀ m, ∀ p ∈ singlePreOf (toMsg m), ¬ isKdf p)
    (hmSpk : ∀ m, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (cPre : List (Bytes32 × BoundedBytes maxLen)) (vcPre : List (Bytes32 × Bytes32))
    (hvc : ∀ u, vcPre.lookup u = (cPre.lookup u).map (mp.roOf HkdfSalt HkdfMask Hout Hsig))
    (m : M) (s : BitVec 256) (lt : BitVec 32) (i : Fin d) (v : Fin 256) (hv : v ≠ 1) :
    bip143NonAllValDigest h32 spec hSigBound enc p_prev p_seq R_in Hout Haux hPrev hSeq vcPre toMsg m s lt i v =
    bip143NonAllSimDigest h32 spec hSigBound p_prev p_seq R_in (mp.roOf HkdfSalt HkdfMask Hout Hsig) hPrev hSeq cPre toMsg m s lt i v := by
  let RO := mp.roOf HkdfSalt HkdfMask Hout Hsig
  have hresEq : ∀ u, resolve32Val h32 p_prev p_seq R_in Haux hPrev hSeq vcPre u =
      resolve32 h32 p_prev p_seq R_in RO hPrev hSeq cPre u := by
    intro u
    unfold resolve32Val resolve32
    split_ifs
    · rfl
    · rfl
    · rw [hvc u]
      cases cPre.lookup u with
      | some p₁ => rfl
      | none =>
        have h32e : (embed32 h32 u).1.val = 32 := rfl
        have hnk : ¬ isKdf (embed32 h32 u) := fun hk => hKdfNot32 _ hk h32e
        have hno : ¬ ∃ ms, enc.encodeOut ms = embed32 h32 u := by rintro ⟨ms, h⟩; exact hOutNot32 ms (h ▸ h32e)
        have hns : ¬ ∃ x, enc.encodeSig x = embed32 h32 u := by rintro ⟨x, h⟩; exact hSigNot32 x (h ▸ h32e)
        exact (mp.roOf_aux _ _ _ _ _ hnk hno hns).symm
  have hgenEq :
      bip143GeneralOutputsVal h32 enc p_prev p_seq R_in Hout Haux hPrev hSeq vcPre m toMsg s v =
      bip143GeneralOutputsSim h32 p_prev p_seq R_in RO hPrev hSeq cPre m toMsg s v := by
    unfold bip143GeneralOutputsVal bip143GeneralOutputsSim
    by_cases hb1 : v.val % 32 ≠ 2 ∧ v.val % 32 ≠ 3
    · rw [ite_eq_left hb1, ite_eq_left hb1]
      exact (mp.roOf_out _ _ _ _ _ (hOutNotKdf m s) ⟨(m, s), hEncOut m s⟩).symm
    · rw [ite_eq_right hb1, ite_eq_right hb1]
      by_cases hb3 : v.val % 32 = 3
      · rw [ite_eq_left hb3, ite_eq_left hb3]
        split
        · exact (mp.roOf_out _ _ _ _ _ (hOutNotKdf m s) ⟨(m, s), hEncOut m s⟩).symm
        · rename_i o₀ rest hcons
          let p₀ : BoundedBytes maxLen := toBoundedBytes (serializeTxOut o₀) (by
            have h := (toMsg m).2
            rw [hcons] at h
            simp only [serializeOutputs, List.flatMap_cons, List.length_append] at h
            omega)
          change (if h32p : p₀.1.val = 32 then _ else if p₀ = p_prev then hPrev else if p₀ = p_seq then hSeq else _) =
                 (if h32p : p₀.1.val = 32 then _ else if p₀ = p_prev then hPrev else if p₀ = p_seq then hSeq else RO p₀)
          by_cases h32p : p₀.1.val = 32
          · rw [dite_eq_left h32p, dite_eq_left h32p]
            dsimp only
            rw [hresEq, hresEq]
          · rw [dite_eq_right h32p, dite_eq_right h32p]
            by_cases hp1 : p₀ = p_prev
            · rw [ite_eq_left hp1, ite_eq_left hp1]
            · rw [ite_eq_right hp1, ite_eq_right hp1]
              by_cases hp2 : p₀ = p_seq
              · rw [ite_eq_left hp2, ite_eq_left hp2]
              · rw [ite_eq_right hp2, ite_eq_right hp2]
                have hp0_mem : p₀ ∈ singlePreOf (toMsg m) := by
                  unfold singlePreOf
                  split
                  · rename_i hnil; rw [hcons] at hnil; cases hnil
                  · rename_i o'' rest'' hcons'
                    have ho' : o'' = o₀ := by rw [hcons] at hcons'; exact (List.cons.inj hcons').1.symm
                    subst ho'
                    dsimp only
                    rw [ite_eq_right h32p]
                    exact List.mem_cons_self
                have hnk : ¬ isKdf p₀ := hSingleNotKdf m p₀ hp0_mem
                have hns : ¬ ∃ x, enc.encodeSig x = p₀ := by
                  rintro ⟨⟨i', oh', lt'⟩, hx⟩
                  rw [hEncSig] at hx
                  have ho₀_mem : o₀ ∈ (toMsg m).1 := by rw [hcons]; exact List.mem_cons_self
                  exact serializeTxOut_ne_bip143EncodeSig_of_le147 (spec.toContext hPrev hSeq) o₀
                    (hmSpk m o₀ ho₀_mem) _ (toBoundedBytes_injective _ _ hx).symm
                by_cases hOut : ∃ ms, enc.encodeOut ms = p₀
                · rw [ite_eq_left hOut]
                  dsimp only [RO]
                  exact (mp.roOf_out _ _ _ _ p₀ hnk hOut).symm
                · rw [ite_eq_right hOut]
                  dsimp only [RO]
                  exact (mp.roOf_aux _ _ _ _ p₀ hnk hOut hns).symm
      · rw [ite_eq_right hb3, ite_eq_right hb3]
  unfold bip143NonAllValDigest bip143NonAllSimDigest
  rw [ite_eq_right hv]
  dsimp only
  rw [hgenEq]
  apply congrArg bytes32EquivFin256
  let pSig := generalSigB spec hSigBound hPrev hSeq i
    (bip143GeneralOutputsSim h32 p_prev p_seq R_in RO hPrev hSeq cPre m toMsg s v) lt v
  have hnk : ¬ isKdf pSig := hSigNotKdf hPrev hSeq i _ lt v
  have hvne : UInt32.ofNat v.val ≠ (spec.toContext hPrev hSeq).hashType := by
    dsimp only [Bip143VaultSpec.toContext]
    rw [hHashType]
    intro h
    have hnat := congrArg UInt32.toNat h
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : v.val < 2 ^ 32)] at hnat
    have h1 : (1 : UInt32).toNat = 1 := rfl
    exact hv (Fin.ext (by omega))
  have hno : ¬ ∃ ms, enc.encodeOut ms = pSig := by
    rintro ⟨⟨m', s'⟩, hEq⟩
    rw [hEncOut] at hEq
    have hdisj := bip143GeneralPreimage_nonAll_disjoint (spec.toContext hPrev hSeq) hseq
      i (bip143GeneralOutputsSim h32 p_prev p_seq R_in RO hPrev hSeq cPre m toMsg s v)
      (uint32EquivBitVec32.symm lt) v hvne
    exact hdisj.2.2.2.1 ((toMsg m').1, bytes32EquivBitVec256.symm s') (toBoundedBytes_injective _ _ hEq).symm
  have hns : ¬ ∃ x, enc.encodeSig x = pSig := by
    rintro ⟨⟨i', oh', lt'⟩, hEq⟩
    rw [hEncSig] at hEq
    have hdisj := bip143GeneralPreimage_nonAll_disjoint (spec.toContext hPrev hSeq) hseq
      i (bip143GeneralOutputsSim h32 p_prev p_seq R_in RO hPrev hSeq cPre m toMsg s v)
      (uint32EquivBitVec32.symm lt) v hvne
    exact hdisj.2.2.2.2 (i', oh', uint32EquivBitVec32.symm lt') (toBoundedBytes_injective _ _ hEq).symm
  exact (mp.roOf_aux _ _ _ _ pSig hnk hno hns).symm

/-! ### 6c. Concrete `ModeToL2` Instances, Two-Phase `vcache` Evaluators & Unified Check Bridge -/

private theorem singleToLayer2Strat_ro {M S L Seed KdfIdx RawPreimage : Type} {d : Nat} {α β : Type}
    (dom : SingleRODomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32) (HmaskTail : Seed × KdfIdx → dom.MaskTail)
    (leaf : α → β) (p : RawPreimage) (next : Bytes32 → SingleROStrategy X V RawPreimage α) :
    open Classical in
    singleToLayer2Strat dom Haux HmaskTail leaf (.ro p next) =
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
        singleToLayer2Strat dom Haux HmaskTail leaf (next (Haux p)) := rfl

private theorem singleFreshToLayer2Strat_ro {M S L Seed KdfIdx RawPreimage : Type} {d : Nat} {α β : Type}
    (dom : SingleROFreshDomain M S L Seed KdfIdx RawPreimage d)
    (Haux : RawPreimage → Bytes32) (leaf : α → β)
    (p : RawPreimage) (next : Bytes32 → SingleROStrategy X V RawPreimage α) :
    open Classical in
    singleFreshToLayer2Strat dom Haux leaf (.ro p next) =
      if h1 : ∃ x, dom.encKdf x = p then
        .kdfSalt h1.choose.1 h1.choose.2 fun s =>
          singleFreshToLayer2Strat dom Haux leaf (next (dom.saltEquiv.symm s))
      else if _h2 : ∃ x, dom.encOut x = p then
        .hashOut p fun h => singleFreshToLayer2Strat dom Haux leaf (next h)
      else if _h3 : ∃ x, dom.encSig x = p then
        .hashSig p fun z =>
          singleFreshToLayer2Strat dom Haux leaf (next (bytes32EquivFin256.symm z))
      else
        singleFreshToLayer2Strat dom Haux leaf (next (Haux p)) := rfl

private theorem simSha256Strat_leaf_congr {α β : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (p_prev p_seq : BoundedBytes maxLen) (R_in : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (leaf₁ leaf₂ : α → List (Bytes32 × BoundedBytes maxLen) → SingleROStrategy X V (BoundedBytes maxLen) β)
    (hleaf : ∀ a c, leaf₁ a c = leaf₂ a c)
    (c : List (Bytes32 × BoundedBytes maxLen)) (st : SingleROStrategy X V (BoundedBytes maxLen) α) :
    simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf₁ c st =
    simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf₂ c st := by
  induction st generalizing c with
  | done a => exact hleaf a c
  | hash x next ih =>
    simp only [simSha256Strat]; congr 1; funext v; exact ih v c
  | ro p next ih =>
    by_cases h32p : p.1.val = 32
    · by_cases hp1 : asBytes32 p h32p = R_in p_prev
      · rw [simSha256Strat_ro_32_prev h32 _ _ _ _ _ _ _ _ _ _ _ h32p hp1,
            simSha256Strat_ro_32_prev h32 _ _ _ _ _ _ _ _ _ _ _ h32p hp1]
        exact ih hPrev c
      · by_cases hp2 : asBytes32 p h32p = R_in p_seq
        · rw [simSha256Strat_ro_32_seq h32 _ _ _ _ _ _ _ _ _ _ _ h32p hp1 hp2,
              simSha256Strat_ro_32_seq h32 _ _ _ _ _ _ _ _ _ _ _ h32p hp1 hp2]
          exact ih hSeq c
        · cases hlu : c.lookup (asBytes32 p h32p) with
          | none =>
            rw [simSha256Strat_ro_32_none h32 _ _ _ _ _ _ _ _ _ _ _ h32p hp1 hp2 hlu,
                simSha256Strat_ro_32_none h32 _ _ _ _ _ _ _ _ _ _ _ h32p hp1 hp2 hlu]
            congr 1; funext y; exact ih y c
          | some p₁ =>
            rw [simSha256Strat_ro_32_some h32 _ _ _ _ _ _ _ _ _ _ p₁ next h32p hp1 hp2 hlu,
                simSha256Strat_ro_32_some h32 _ _ _ _ _ _ _ _ _ _ p₁ next h32p hp1 hp2 hlu]
            congr 1; funext y; exact ih y c
    · by_cases hk : isKdf p
      · rw [simSha256Strat_ro_kdf h32 _ _ _ _ _ _ _ _ _ _ _ h32p hk,
            simSha256Strat_ro_kdf h32 _ _ _ _ _ _ _ _ _ _ _ h32p hk]
        congr 1; funext y; exact ih y c
      · by_cases hs : isSig p
        · rw [simSha256Strat_ro_sig h32 _ _ _ _ _ _ _ _ _ _ _ h32p hk hs,
              simSha256Strat_ro_sig h32 _ _ _ _ _ _ _ _ _ _ _ h32p hk hs]
          congr 1; funext _; exact ih _ _
        · rw [simSha256Strat_ro_other h32 _ _ _ _ _ _ _ _ _ _ _ h32p hk hs,
              simSha256Strat_ro_other h32 _ _ _ _ _ _ _ _ _ _ _ h32p hk hs]
          exact ih _ _

/-- `ModeToL2` instance for two-level (`2×`) mode on `bip143TwoLevelDomain`. -/
private noncomputable def modeTwoLevel {d maxLen : Nat}
    (spec : Bip143VaultSpec d) (hKdf : 59 ≤ maxLen)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (hseq : (spec.sequence.toNat / 256) % 256 ≠ 0)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hPrev hSeq : Bytes32)
    (Haux : BoundedBytes maxLen → Bytes32)
    (HmaskTail : Bytes32 × UInt64 → Fin 28 → UInt8) :
    open Classical in
    let dom := (bip143TwoLevelDomain (spec.toContext hPrev hSeq) hKdf
      (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq)).comapMsg toMsg
    ModeToL2 (X := X) (V := V) (M := M) (isKdfTwoLevel hKdf) dom.toLayer2Encoding Haux := by
  classical
  let ctx := spec.toContext hPrev hSeq
  let dom := (bip143TwoLevelDomain ctx hKdf (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq)).comapMsg toMsg
  have hd : dom.RoleDisjoint :=
    SingleRODomain.comapMsg_roleDisjoint _ toMsg
      (bip143TwoLevelDomain_roleDisjoint ctx hKdf (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq) hseq)
  refine
    { toL2 := fun leaf st => singleToLayer2Strat dom Haux HmaskTail leaf st
      evalKdf := fun HkdfSalt HkdfMask p =>
        if h1 : ∃ x, dom.encKdfSalt x = p then dom.saltEquiv.symm (HkdfSalt h1.choose)
        else if h2 : ∃ x, dom.encKdfMask x = p then dom.maskEquiv.symm (HkdfMask h2.choose, HmaskTail h2.choose)
        else zeroBytes32
      kdfSeed := fun p =>
        if h1 : ∃ x, dom.encKdfSalt x = p then h1.choose.1
        else if h2 : ∃ x, dom.encKdfMask x = p then h2.choose.1
        else zeroBytes32
      roOf := fun HkdfSalt HkdfMask Hout Hsig => glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux
      toL2_done := fun _ _ => rfl
      toL2_hash := fun _ _ _ => rfl
      toL2_ro_nonKdf := fun leaf p next hnk => by
        rw [singleToLayer2Strat_ro dom Haux HmaskTail leaf p next]
        have hns : ¬ ∃ x, dom.encKdfSalt x = p := fun ⟨x, hx⟩ => hnk (Or.inl ⟨x, hx⟩)
        have hnm : ¬ ∃ x, dom.encKdfMask x = p := fun ⟨x, hx⟩ => hnk (Or.inr ⟨x, hx⟩)
        simp only [dite_eq_right hns, dite_eq_right hnm]
        change _ = if _h3 : ∃ x, dom.toLayer2Encoding.encodeOut x = p then _ else
                   if _h4 : ∃ x, dom.toLayer2Encoding.encodeSig x = p then _ else _
        by_cases h3 : ∃ x, dom.encOut x = p
        · have h3' : ∃ x, dom.toLayer2Encoding.encodeOut x = p := h3
          simp only [dite_eq_left h3, dite_eq_left h3']
        · have h3' : ¬ ∃ x, dom.toLayer2Encoding.encodeOut x = p := h3
          simp only [dite_eq_right h3, dite_eq_right h3']
          by_cases h4 : ∃ x, dom.encSig x = p
          · have h4' : ∃ x, dom.toLayer2Encoding.encodeSig x = p := h4
            simp only [dite_eq_left h4, dite_eq_left h4']
          · have h4' : ¬ ∃ x, dom.toLayer2Encoding.encodeSig x = p := h4
            simp only [dite_eq_right h4, dite_eq_right h4']
      toL2_ro_kdf_translate := fun red HkdfSalt HkdfMask Hout Hfib HsigS leaf leafT seenOut p next hk => by
        rcases hk with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · have h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfSalt x := ⟨x, rfl⟩
          change translateStrat _ _ _ _ _ _ _ _ _ (singleToLayer2Strat dom Haux HmaskTail leaf (.ro (dom.encKdfSalt x) next)) =
            translateStrat _ _ _ _ _ _ _ _ _ (singleToLayer2Strat dom Haux HmaskTail leaf (next (if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfSalt x then dom.saltEquiv.symm (HkdfSalt h1.choose) else _)))
          rw [singleToLayer2Strat_ro dom Haux HmaskTail leaf (dom.encKdfSalt x) next]
          simp only [dite_eq_left h1, translateStrat]
        · have h1 : ¬ ∃ x', dom.encKdfSalt x' = dom.encKdfMask x := fun ⟨x', hx'⟩ => hd.2.2.2.2.1 x' x hx'
          have h2 : ∃ x', dom.encKdfMask x' = dom.encKdfMask x := ⟨x, rfl⟩
          change translateStrat _ _ _ _ _ _ _ _ _ (singleToLayer2Strat dom Haux HmaskTail leaf (.ro (dom.encKdfMask x) next)) =
            translateStrat _ _ _ _ _ _ _ _ _ (singleToLayer2Strat dom Haux HmaskTail leaf (next (if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfMask x then _ else if h2 : ∃ x', dom.encKdfMask x' = dom.encKdfMask x then dom.maskEquiv.symm (HkdfMask h2.choose, HmaskTail h2.choose) else _)))
          rw [singleToLayer2Strat_ro dom Haux HmaskTail leaf (dom.encKdfMask x) next]
          simp only [dite_eq_right h1, dite_eq_left h2, translateStrat]
      toL2_ro_kdf_trace := fun leaf o seen p next hk => by
        rcases hk with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · have h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfSalt x := ⟨x, rfl⟩
          refine ⟨?_, fun Hs Hm hHs _ => by
            change (if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfSalt x then dom.saltEquiv.symm (Hs h1.choose) else _) =
                   (if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfSalt x then dom.saltEquiv.symm (o.HkdfSalt h1.choose) else _)
            change ∀ idx, Hs (if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfSalt x then h1.choose.1 else _, idx) =
                          o.HkdfSalt (if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfSalt x then h1.choose.1 else _, idx) at hHs
            simp only [dite_eq_left h1] at hHs ⊢
            exact congrArg dom.saltEquiv.symm (hHs h1.choose.2)⟩
          change Layer2Strategy.trace o seen (singleToLayer2Strat dom Haux HmaskTail leaf (.ro (dom.encKdfSalt x) next)) =
            (let tr := Layer2Strategy.trace o seen (singleToLayer2Strat dom Haux HmaskTail leaf (next (if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfSalt x then dom.saltEquiv.symm (o.HkdfSalt h1.choose) else _)));
             (tr.1, (if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfSalt x then h1.choose.1 else _) :: tr.2.1, tr.2.2))
          rw [singleToLayer2Strat_ro dom Haux HmaskTail leaf (dom.encKdfSalt x) next]
          simp only [dite_eq_left h1, Layer2Strategy.trace]
        · have h1 : ¬ ∃ x', dom.encKdfSalt x' = dom.encKdfMask x := fun ⟨x', hx'⟩ => hd.2.2.2.2.1 x' x hx'
          have h2 : ∃ x', dom.encKdfMask x' = dom.encKdfMask x := ⟨x, rfl⟩
          refine ⟨?_, fun Hs Hm _ hHm => by
            change (if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfMask x then _ else if h2 : ∃ x', dom.encKdfMask x' = dom.encKdfMask x then dom.maskEquiv.symm (Hm h2.choose, HmaskTail h2.choose) else _) =
                   (if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfMask x then _ else if h2 : ∃ x', dom.encKdfMask x' = dom.encKdfMask x then dom.maskEquiv.symm (o.HkdfMask h2.choose, HmaskTail h2.choose) else _)
            change ∀ idx, Hm (if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfMask x then _ else if h2 : ∃ x', dom.encKdfMask x' = dom.encKdfMask x then h2.choose.1 else _, idx) =
                          o.HkdfMask (if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfMask x then _ else if h2 : ∃ x', dom.encKdfMask x' = dom.encKdfMask x then h2.choose.1 else _, idx) at hHm
            simp only [dite_eq_right h1, dite_eq_left h2] at hHm ⊢
            exact congrArg (fun l => dom.maskEquiv.symm (l, HmaskTail h2.choose)) (hHm h2.choose.2)⟩
          change Layer2Strategy.trace o seen (singleToLayer2Strat dom Haux HmaskTail leaf (.ro (dom.encKdfMask x) next)) =
            (let tr := Layer2Strategy.trace o seen (singleToLayer2Strat dom Haux HmaskTail leaf (next (if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfMask x then _ else if h2 : ∃ x', dom.encKdfMask x' = dom.encKdfMask x then dom.maskEquiv.symm (o.HkdfMask h2.choose, HmaskTail h2.choose) else _)));
             (tr.1, (if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfMask x then _ else if h2 : ∃ x', dom.encKdfMask x' = dom.encKdfMask x then h2.choose.1 else _) :: tr.2.1, tr.2.2))
          rw [singleToLayer2Strat_ro dom Haux HmaskTail leaf (dom.encKdfMask x) next]
          simp only [dite_eq_right h1, dite_eq_left h2, Layer2Strategy.trace]
      roOf_kdf := fun HkdfSalt HkdfMask Hout Hsig p hk => by
        rcases hk with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · have h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfSalt x := ⟨x, rfl⟩
          have hx : h1.choose = x := hd.1 h1.choose_spec
          change glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux (dom.encKdfSalt x) =
            if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfSalt x then dom.saltEquiv.symm (HkdfSalt h1.choose) else _
          rw [dite_eq_left h1, hx]
          exact glueRO_encKdfSalt dom hd HkdfSalt HkdfMask HmaskTail Hout Hsig Haux x
        · have h1 : ¬ ∃ x', dom.encKdfSalt x' = dom.encKdfMask x := fun ⟨x', hx'⟩ => hd.2.2.2.2.1 x' x hx'
          have h2 : ∃ x', dom.encKdfMask x' = dom.encKdfMask x := ⟨x, rfl⟩
          have hx : h2.choose = x := hd.2.1 h2.choose_spec
          change glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux (dom.encKdfMask x) =
            if h1 : ∃ x', dom.encKdfSalt x' = dom.encKdfMask x then _ else if h2 : ∃ x', dom.encKdfMask x' = dom.encKdfMask x then dom.maskEquiv.symm (HkdfMask h2.choose, HmaskTail h2.choose) else _
          rw [dite_eq_right h1, dite_eq_left h2, hx]
          exact glueRO_encKdfMask dom hd HkdfSalt HkdfMask HmaskTail Hout Hsig Haux x
      roOf_out := fun HkdfSalt HkdfMask Hout Hsig p _ ⟨ms, hms⟩ => by
        subst hms; exact glueRO_encOut dom hd HkdfSalt HkdfMask HmaskTail Hout Hsig Haux ms
      roOf_sig := fun HkdfSalt HkdfMask Hout Hsig p _ _ ⟨x, hx⟩ => by
        subst hx; exact glueRO_encSig dom hd HkdfSalt HkdfMask HmaskTail Hout Hsig Haux x
      roOf_aux := fun HkdfSalt HkdfMask Hout Hsig p hnk hno hns => by
        unfold glueRO
        have h1 : ¬ ∃ x, dom.encKdfSalt x = p := fun ⟨x, hx⟩ => hnk (Or.inl ⟨x, hx⟩)
        have h2 : ¬ ∃ x, dom.encKdfMask x = p := fun ⟨x, hx⟩ => hnk (Or.inr ⟨x, hx⟩)
        have h3 : ¬ ∃ x, dom.encOut x = p := hno
        have h4 : ¬ ∃ x, dom.encSig x = p := hns
        simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4] }

/-- `ModeToL2` instance for Normal (`fresh`) mode on `bip143FreshDomain`. -/
private noncomputable def modeFresh {d maxLen : Nat}
    (spec : Bip143VaultSpec d) (hKdf : 40 ≤ maxLen)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (hseq : (spec.sequence.toNat / 256) % 256 ≠ 0)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hPrev hSeq : Bytes32)
    (Haux : BoundedBytes maxLen → Bytes32) :
    open Classical in
    let dom := (bip143FreshDomain (spec.toContext hPrev hSeq) hKdf
      (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq)).comapMsg toMsg
    ModeToL2 (X := X) (V := V) (M := M) (isKdfFresh hKdf) dom.toLayer2Encoding Haux := by
  classical
  let ctx := spec.toContext hPrev hSeq
  let dom := (bip143FreshDomain ctx hKdf (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq)).comapMsg toMsg
  have hd : dom.RoleDisjoint :=
    SingleROFreshDomain.comapMsg_roleDisjoint _ toMsg
      (bip143FreshDomain_roleDisjoint ctx hKdf (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq) hseq)
  refine
    { toL2 := fun leaf st => singleFreshToLayer2Strat dom Haux leaf st
      evalKdf := fun HkdfSalt _ p =>
        if h1 : ∃ x, dom.encKdf x = p then dom.saltEquiv.symm (HkdfSalt h1.choose)
        else zeroBytes32
      kdfSeed := fun p =>
        if h1 : ∃ x, dom.encKdf x = p then h1.choose.1
        else zeroBytes32
      roOf := fun HkdfSalt _ Hout Hsig => glueROFresh dom HkdfSalt Hout Hsig Haux
      toL2_done := fun _ _ => rfl
      toL2_hash := fun _ _ _ => rfl
      toL2_ro_nonKdf := fun leaf p next hnk => by
        rw [singleFreshToLayer2Strat_ro dom Haux leaf p next]
        have hns : ¬ ∃ x, dom.encKdf x = p := fun ⟨x, hx⟩ => hnk ⟨x, hx⟩
        simp only [dite_eq_right hns]
        change _ = if _h3 : ∃ x, dom.toLayer2Encoding.encodeOut x = p then _ else
                   if _h4 : ∃ x, dom.toLayer2Encoding.encodeSig x = p then _ else _
        by_cases h3 : ∃ x, dom.encOut x = p
        · have h3' : ∃ x, dom.toLayer2Encoding.encodeOut x = p := h3
          simp only [dite_eq_left h3, dite_eq_left h3']
        · have h3' : ¬ ∃ x, dom.toLayer2Encoding.encodeOut x = p := h3
          simp only [dite_eq_right h3, dite_eq_right h3']
          by_cases h4 : ∃ x, dom.encSig x = p
          · have h4' : ∃ x, dom.toLayer2Encoding.encodeSig x = p := h4
            simp only [dite_eq_left h4, dite_eq_left h4']
          · have h4' : ¬ ∃ x, dom.toLayer2Encoding.encodeSig x = p := h4
            simp only [dite_eq_right h4, dite_eq_right h4']
      toL2_ro_kdf_translate := fun red HkdfSalt HkdfMask Hout Hfib HsigS leaf leafT seenOut p next hk => by
        rcases hk with ⟨x, rfl⟩
        have h1 : ∃ x', dom.encKdf x' = dom.encKdf x := ⟨x, rfl⟩
        change translateStrat _ _ _ _ _ _ _ _ _ (singleFreshToLayer2Strat dom Haux leaf (.ro (dom.encKdf x) next)) =
          translateStrat _ _ _ _ _ _ _ _ _ (singleFreshToLayer2Strat dom Haux leaf (next (if h1 : ∃ x', dom.encKdf x' = dom.encKdf x then dom.saltEquiv.symm (HkdfSalt h1.choose) else _)))
        rw [singleFreshToLayer2Strat_ro]
        simp only [dite_eq_left h1, translateStrat]
      toL2_ro_kdf_trace := fun leaf o seen p next hk => by
        rcases hk with ⟨x, rfl⟩
        have h1 : ∃ x', dom.encKdf x' = dom.encKdf x := ⟨x, rfl⟩
        refine ⟨?_, fun Hs _ hHs _ => by
          change (if h1 : ∃ x', dom.encKdf x' = dom.encKdf x then dom.saltEquiv.symm (Hs h1.choose) else _) =
                 (if h1 : ∃ x', dom.encKdf x' = dom.encKdf x then dom.saltEquiv.symm (o.HkdfSalt h1.choose) else _)
          change ∀ idx, Hs (if h1 : ∃ x', dom.encKdf x' = dom.encKdf x then h1.choose.1 else _, idx) =
                        o.HkdfSalt (if h1 : ∃ x', dom.encKdf x' = dom.encKdf x then h1.choose.1 else _, idx) at hHs
          simp only [dite_eq_left h1] at hHs ⊢
          exact congrArg dom.saltEquiv.symm (hHs h1.choose.2)⟩
        change Layer2Strategy.trace o seen (singleFreshToLayer2Strat dom Haux leaf (.ro (dom.encKdf x) next)) =
          (let tr := Layer2Strategy.trace o seen (singleFreshToLayer2Strat dom Haux leaf (next (if h1 : ∃ x', dom.encKdf x' = dom.encKdf x then dom.saltEquiv.symm (o.HkdfSalt h1.choose) else _)));
           (tr.1, (if h1 : ∃ x', dom.encKdf x' = dom.encKdf x then h1.choose.1 else _) :: tr.2.1, tr.2.2))
        rw [singleFreshToLayer2Strat_ro]
        simp only [dite_eq_left h1, Layer2Strategy.trace]
      roOf_kdf := fun HkdfSalt _ Hout Hsig p hk => by
        rcases hk with ⟨x, rfl⟩
        have h1 : ∃ x', dom.encKdf x' = dom.encKdf x := ⟨x, rfl⟩
        have hx : h1.choose = x := hd.1 h1.choose_spec
        change glueROFresh dom HkdfSalt Hout Hsig Haux (dom.encKdf x) =
          if h1 : ∃ x', dom.encKdf x' = dom.encKdf x then dom.saltEquiv.symm (HkdfSalt h1.choose) else _
        simp only [dite_eq_left h1, hx, glueROFresh_encKdf dom hd]
      roOf_out := fun HkdfSalt _ Hout Hsig p _ ⟨ms, hms⟩ => by
        subst hms; exact glueROFresh_encOut dom hd HkdfSalt Hout Hsig Haux ms
      roOf_sig := fun HkdfSalt _ Hout Hsig p _ _ ⟨x, hx⟩ => by
        subst hx; exact glueROFresh_encSig dom hd HkdfSalt Hout Hsig Haux x
      roOf_aux := fun HkdfSalt _ Hout Hsig p hnk hno hns => by
        unfold glueROFresh
        have h1 : ¬ ∃ x, dom.encKdf x = p := fun ⟨x, hx⟩ => hnk ⟨x, hx⟩
        have h2 : ¬ ∃ x, dom.encOut x = p := hno
        have h3 : ¬ ∃ x, dom.encSig x = p := hns
        simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3] }

/-- Two-phase `vcache` extraction via `runBeforeOut` stopping strictly before `encOutB toMsg l.1 l.2.1`. -/
private noncomputable def vcacheOfRunBeforeOut {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    [SampleableType Scalar]
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_in evalKdf Hout Haux : BoundedBytes maxLen → Bytes32)
    (Hfib : BoundedBytes maxLen → red.Fiber) (HsigS : BoundedBytes maxLen → Scalar)
    (hPrev hSeq : Bytes32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (rep : Option ((BitVec 256 × BitVec 32) × G))
    (l : M × (BitVec 256 × BitVec 32)) : List (Bytes32 × Bytes32) :=
  let stopPre := encOutB toMsg l.1 l.2.1
  match runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq chal [] [] [] a with
  | Sum.inl vc1 => vc1
  | Sum.inr (.output _ _ _, _, vc1, _) => vc1
  | Sum.inr (.request _ next0, c1, vc1, sO1) =>
    match runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq chal c1 vc1 sO1 (next0 rep) with
    | Sum.inl vc2 => vc2
    | Sum.inr (_, _, vc2, _) => vc2

/-- Step-3 `vcache` extraction: runs Phase 1 on `chal` stopping before `encOutB toMsg l.1 l.2.1`,
    and if Phase 1 requests `m ≠ l.1`, runs Phase 2 on `patchFn chal m r` with reply `pubFn r`
    stopping before `encOutB toMsg l.1 l.2.1`. Completely independent of `chal l`! -/
private noncomputable def vcacheStep3 {R_win : Type} {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    [DecidableEq M] [SampleableType Scalar]
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_in evalKdf Hout Haux : BoundedBytes maxLen → Bytes32)
    (Hfib : BoundedBytes maxLen → red.Fiber) (HsigS : BoundedBytes maxLen → Scalar)
    (hPrev hSeq : Bytes32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (patchFn : (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar)) → M → R_win →
      (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar)))
    (pubFn : R_win → Option ((BitVec 256 × BitVec 32) × G))
    (r : R_win) (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (l : M × (BitVec 256 × BitVec 32)) : List (Bytes32 × Bytes32) :=
  let stopPre := encOutB toMsg l.1 l.2.1
  match runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq chal [] [] [] a with
  | Sum.inl vc1 => vc1
  | Sum.inr (.output _ _ _, _, vc1, _) => vc1
  | Sum.inr (.request m next0, c1, vc1, sO1) =>
    if l.1 = m then []
    else
      match runBeforeOut h32 isKdf enc red p_prev p_seq stopPre H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq
          (patchFn chal m r) c1 vc1 sO1 (next0 (pubFn r)) with
      | Sum.inl vc2 => vc2
      | Sum.inr (_, _, vc2, _) => vc2

/-- `vcacheStep3` is completely invariant under `Function.update chal l u`! -/
private theorem vcacheStep3_indep_update {R_win : Type} {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    [DecidableEq M] [SampleableType Scalar]
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hEncOut : ∀ m s, enc.encodeOut (m, s) = encOutB toMsg m s)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_in evalKdf Hout Haux : BoundedBytes maxLen → Bytes32)
    (Hfib : BoundedBytes maxLen → red.Fiber) (HsigS : BoundedBytes maxLen → Scalar)
    (hPrev hSeq : Bytes32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (patchFn : (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar)) → M → R_win →
      (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar)))
    (pubFn : R_win → Option ((BitVec 256 × BitVec 32) × G))
    (hpatchUpd : ∀ chal m r l u l', l.1 ≠ m → (l'.1, l'.2.1) ≠ (l.1, l.2.1) →
      patchFn (Function.update chal l u) m r l' = patchFn chal m r l')
    (r : R_win) (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (l : M × (BitVec 256 × BitVec 32)) (u : Fin d → Scalar) :
    vcacheStep3 h32 isKdf enc red toMsg p_prev p_seq H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq a
      patchFn pubFn r (Function.update chal l u) l =
    vcacheStep3 h32 isKdf enc red toMsg p_prev p_seq H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq a
      patchFn pubFn r chal l := by
  unfold vcacheStep3
  dsimp only
  rw [← hEncOut l.1 l.2.1]
  have h1 := runBeforeOut_indep_stopPre h32 isKdf enc red p_prev p_seq l.1 l.2.1 H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq
    (Function.update chal l u) chal
    (fun l' hne => Function.update_of_ne (fun heq => hne (by rw [heq])) u chal)
    [] [] [] a (by simp) (by simp)
  rw [h1.1]
  cases hres1 : runBeforeOut h32 isKdf enc red p_prev p_seq (enc.encodeOut (l.1, l.2.1))
      H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq chal [] [] [] a with
  | inl vc1 => rfl
  | inr val1 =>
    rcases val1 with ⟨mv, c1, vc1, sO1⟩
    cases mv with
    | output _ _ _ => rfl
    | request m next0 =>
      dsimp only
      by_cases hlm : l.1 = m
      · rw [ite_eq_left hlm, ite_eq_left hlm]
      · rw [ite_eq_right hlm, ite_eq_right hlm]
        obtain ⟨hc1Not, hsO1Not⟩ := h1.2 (.request m next0) c1 vc1 sO1 (h1.1.trans hres1)
        have h2 := runBeforeOut_indep_stopPre h32 isKdf enc red p_prev p_seq l.1 l.2.1 H R_in evalKdf Hout Haux Hfib HsigS hPrev hSeq
          (patchFn (Function.update chal l u) m r) (patchFn chal m r)
          (fun l' hne => hpatchUpd chal m r l u l' hlm hne)
          c1 vc1 sO1 (next0 (pubFn r)) hc1Not hsO1Not
        rw [h2.1]

/-- `vcacheStep3` agrees with `vcacheOfRunBeforeOut` on `patchFn chal m r` whenever Phase 1
    queries no label modified by `patchFn` and `l.1 ≠ m`. -/
private theorem vcacheStep3_eq_runBeforeOut {R_win : Type} {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    [DecidableEq M] [SampleableType Scalar]
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_in Haux : BoundedBytes maxLen → Bytes32)
    (mp : ModeToL2 (X := X) (V := V) (M := M) isKdf enc Haux)
    (HkdfSalt : Bytes32 × UInt64 → BitVec 256) (HkdfMask : Bytes32 × UInt64 → BitVec 32)
    (Hout : BoundedBytes maxLen → Bytes32)
    (Hfib : BoundedBytes maxLen → red.Fiber) (HsigS : BoundedBytes maxLen → Scalar)
    (hPrev hSeq : Bytes32)
    (hKdfNot32 : ∀ p, isKdf p → p.1.val ≠ 32)
    (hOutNot32 : ∀ ms, (enc.encodeOut ms).1.val ≠ 32)
    (hSigNot32 : ∀ x, (enc.encodeSig x).1.val ≠ 32)
    (hOutDisjSig : ∀ ms x, enc.encodeOut ms ≠ enc.encodeSig x)
    (hIsSig : isSig = fun p => ∃ x, enc.encodeSig x = p)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (patchFn : (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar)) → M → R_win →
      (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar)))
    (pubFn : R_win → Option ((BitVec 256 × BitVec 32) × G))
    (r : R_win) (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (m : M) (nextL1 : Option ((BitVec 256 × BitVec 32) × G) →
      Strategy X V (M × (BitVec 256 × BitVec 32)) (Fin d → Scalar) (M × (BitVec 256 × BitVec 32) × G))
    (l : M × (BitVec 256 × BitVec 32)) (hlm : l.1 ≠ m) :
    let t := translateTree enc red HkdfSalt HkdfMask Hout Hfib HsigS
      (mp.toL2 (fun
        | .output m' ρ g => .output m' ρ g
        | .request m' next => .request m' fun rep => mp.toL2 id (next rep))
        (simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a))
    t.run H chal = .request m nextL1 →
    (∀ l' ∈ t.labels H chal, chal l' = patchFn chal m r l') →
    vcacheStep3 h32 isKdf enc red toMsg p_prev p_seq H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq a
      patchFn pubFn r chal l =
    vcacheOfRunBeforeOut h32 isKdf enc red toMsg p_prev p_seq H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq a
      (patchFn chal m r) (pubFn r) l := by
  subst hIsSig
  dsimp only
  intro hrun hfresh
  let leafS : SingleROMove X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen) →
      List (Bytes32 × BoundedBytes maxLen) →
      SingleROMove X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen) :=
    fun mv cache => match mv with
      | .output m' ρ g => .output m' ρ g
      | .request m' next => .request m' fun rep =>
          simSha256Strat h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq (fun o _ => .done o) cache (next rep)
  let leafT : SingleROMove X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen) →
      List (Bytes32 × M × BitVec 256) →
      Move X V M (BitVec 256 × BitVec 32) (Fin d → Scalar) G :=
    fun mv seenOut => match mv with
      | .output m' ρ g => .output m' ρ g
      | .request m' next => .request m' fun rep =>
          translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS (fun out _ => out) seenOut (mp.toL2 id (next rep))
  have htreeEq :
      ∀ (leaf1 : Layer2Move X V M (BitVec 256) (BitVec 32) (Fin (2 ^ 256)) G Bytes32 UInt64
          (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) → List (Bytes32 × M × BitVec 256) →
          Move X V M (BitVec 256 × BitVec 32) (Fin d → Scalar) G)
        (_hleaf1 : ∀ mv sO, leaf1 mv sO = match mv with
          | Layer2Move.output m' ρ g => Move.output m' ρ g
          | Layer2Move.request m' next => Move.request m' fun rep =>
              translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS (fun out _ => out) sO (next rep))
        (st : SingleROStrategy X V (BoundedBytes maxLen) (SingleROMove X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen)))
        (sO : List (Bytes32 × M × BitVec 256)),
      translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leaf1 sO
        (mp.toL2 (fun
          | SingleROMove.output m' ρ g => Layer2Move.output m' ρ g
          | SingleROMove.request m' next => Layer2Move.request m' fun rep => mp.toL2 id (next rep)) st) =
      translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leafT sO (mp.toL2 id st) := by
    intro leaf1 hleaf1 st
    induction st with
    | done mv =>
      intro sO
      rw [mp.toL2_done, mp.toL2_done]
      simp only [translateStrat]
      rw [hleaf1]
      cases mv <;> rfl
    | hash x next ih =>
      intro sO
      rw [mp.toL2_hash, mp.toL2_hash]
      simp only [translateStrat]
      congr 1; funext v; exact ih v sO
    | ro p next ih =>
      intro sO
      by_cases hk : isKdf p
      · rw [mp.toL2_ro_kdf_translate red HkdfSalt HkdfMask Hout Hfib HsigS _ _ sO p next hk,
            mp.toL2_ro_kdf_translate red HkdfSalt HkdfMask Hout Hfib HsigS _ _ sO p next hk]
        exact ih _ sO
      · rw [mp.toL2_ro_nonKdf _ p next hk, mp.toL2_ro_nonKdf _ p next hk]
        by_cases hOut : ∃ ms, enc.encodeOut ms = p
        · simp only [dite_eq_left hOut, translateStrat]; exact ih _ _
        · simp only [dite_eq_right hOut]
          by_cases hSig : ∃ x, enc.encodeSig x = p
          · simp only [dite_eq_left hSig, translateStrat]
            by_cases hq : ∃ (i : Fin d) (h : Bytes32) (lt' : BitVec 32) (m' : M) (s' : BitVec 256),
                enc.encodeSig (i, h, lt') = p ∧ (h, m', s') ∈ sO
            · simp only [dite_eq_left hq]; congr 1; funext w; exact ih _ sO
            · simp only [dite_eq_right hq]; exact ih _ sO
          · simp only [dite_eq_right hSig]; exact ih _ sO
  have hteq : translateTree enc red HkdfSalt HkdfMask Hout Hfib HsigS
      (mp.toL2 (fun
        | SingleROMove.output m' ρ g => Layer2Move.output m' ρ g
        | SingleROMove.request m' next => Layer2Move.request m' fun rep => mp.toL2 id (next rep))
        (simSha256Tree h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq a)) =
      translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leafT []
        (mp.toL2 id (simSha256Tree h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq a)) := by
    unfold translateTree
    exact htreeEq _ (fun mv _ => by cases mv <;> rfl)
      (simSha256Tree h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq a) []
  have hsimEq : simSha256Tree h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq a =
      simSha256Strat h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) [] a :=
    simSha256Strat_leaf_congr h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq _ _ (fun mv _ => by cases mv <;> rfl) [] a
  have hrun' : (translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leafT []
      (mp.toL2 id (simSha256Strat h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) [] a))).run H chal =
      Move.request m nextL1 := by
    rw [← hsimEq, ← hteq]; exact hrun
  have hfresh' : ∀ l' ∈ (translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leafT []
      (mp.toL2 id (simSha256Strat h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) [] a))).labels H chal,
      chal l' = patchFn chal m r l' := by
    rw [← hsimEq, ← hteq]; exact hfresh
  have hdec : ‹DecidablePred (fun p => ∃ x, enc.encodeSig x = p)› = (fun _ => Fintype.decidableExistsFintype) :=
    Subsingleton.elim _ _
  rw [hdec] at hrun' hfresh'
  have h1 := runBeforeOut_congr_labels h32 isKdf enc red p_prev p_seq (encOutB toMsg l.1 l.2.1)
    H R_in Haux mp HkdfSalt HkdfMask Hout Hfib HsigS hPrev hSeq hKdfNot32 hOutNot32 hSigNot32 hOutDisjSig
    leafS leafT chal (patchFn chal m r) [] [] [] a (by simp) hfresh'
  unfold vcacheStep3 vcacheOfRunBeforeOut
  dsimp only
  rw [← h1.1]
  cases hres1 : runBeforeOut h32 isKdf enc red p_prev p_seq (encOutB toMsg l.1 l.2.1)
      H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq chal [] [] [] a with
  | inl vc1 => rfl
  | inr val1 =>
    rcases val1 with ⟨mv, c1, vc1, sO1⟩
    have hmvRun := h1.2 mv c1 vc1 sO1 hres1
    rw [hrun'] at hmvRun
    cases mv with
    | output _ _ _ => cases hmvRun
    | request m' next0 =>
      dsimp only [leafT, leafS] at hmvRun
      have hmEq : m = m' := by cases hmvRun; rfl
      subst hmEq
      dsimp only
      rw [ite_eq_right hlm]

/-- Helper lemma: `vcacheOfRunBeforeOut` satisfies `hcongr` for `twoLevel_fixed_bound_checkChal`
    and `fresh_fixed_bound_checkChal`. -/
private theorem vcacheOfRunBeforeOut_congr {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    [SampleableType Scalar]
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_in Haux : BoundedBytes maxLen → Bytes32)
    (mp : ModeToL2 (X := X) (V := V) (M := M) isKdf enc Haux)
    (HkdfSalt : Bytes32 × UInt64 → BitVec 256) (HkdfMask : Bytes32 × UInt64 → BitVec 32)
    (Hout : BoundedBytes maxLen → Bytes32)
    (Hfib : BoundedBytes maxLen → red.Fiber) (HsigS : BoundedBytes maxLen → Scalar)
    (hPrev hSeq : Bytes32)
    (hKdfNot32 : ∀ p, isKdf p → p.1.val ≠ 32)
    (hOutNot32 : ∀ ms, (enc.encodeOut ms).1.val ≠ 32)
    (hSigNot32 : ∀ x, (enc.encodeSig x).1.val ≠ 32)
    (hOutDisjSig : ∀ ms x, enc.encodeOut ms ≠ enc.encodeSig x)
    (hIsSig : isSig = fun p => ∃ x, enc.encodeSig x = p)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (chal₁ chal₂ : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (rep : Option ((BitVec 256 × BitVec 32) × G))
    (m : M) (nextL1 : Option ((BitVec 256 × BitVec 32) × G) →
      Strategy X V (M × (BitVec 256 × BitVec 32)) (Fin d → Scalar) (M × (BitVec 256 × BitVec 32) × G))
    (l : M × (BitVec 256 × BitVec 32)) :
    let t := translateTree enc red HkdfSalt HkdfMask Hout Hfib HsigS
      (mp.toL2 (fun
        | .output m' ρ g => .output m' ρ g
        | .request m' next => .request m' fun rep => mp.toL2 id (next rep))
        (simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a))
    t.run H chal₁ = .request m nextL1 →
    (∀ l' ∈ t.labels H chal₁, chal₁ l' = chal₂ l') →
    (∀ l' ∈ (nextL1 rep).labels H chal₂, chal₁ l' = chal₂ l') →
    vcacheOfRunBeforeOut h32 isKdf enc red toMsg p_prev p_seq H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq a chal₁ rep l =
    vcacheOfRunBeforeOut h32 isKdf enc red toMsg p_prev p_seq H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq a chal₂ rep l := by
  subst hIsSig
  dsimp only
  intro hrun hlab1 hlab2
  let leafS : SingleROMove X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen) →
      List (Bytes32 × BoundedBytes maxLen) →
      SingleROMove X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen) :=
    fun mv cache => match mv with
      | .output m' ρ g => .output m' ρ g
      | .request m' next => .request m' fun rep =>
          simSha256Strat h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq (fun o _ => .done o) cache (next rep)
  let leafT : SingleROMove X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen) →
      List (Bytes32 × M × BitVec 256) →
      Move X V M (BitVec 256 × BitVec 32) (Fin d → Scalar) G :=
    fun mv seenOut => match mv with
      | .output m' ρ g => .output m' ρ g
      | .request m' next => .request m' fun rep =>
          translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS (fun out _ => out) seenOut (mp.toL2 id (next rep))
  have htreeEq :
      ∀ (leaf1 : Layer2Move X V M (BitVec 256) (BitVec 32) (Fin (2 ^ 256)) G Bytes32 UInt64
          (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) → List (Bytes32 × M × BitVec 256) →
          Move X V M (BitVec 256 × BitVec 32) (Fin d → Scalar) G)
        (_hleaf1 : ∀ mv sO, leaf1 mv sO = match mv with
          | Layer2Move.output m' ρ g => Move.output m' ρ g
          | Layer2Move.request m' next => Move.request m' fun rep =>
              translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS (fun out _ => out) sO (next rep))
        (st : SingleROStrategy X V (BoundedBytes maxLen) (SingleROMove X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen)))
        (sO : List (Bytes32 × M × BitVec 256)),
      translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leaf1 sO
        (mp.toL2 (fun
          | SingleROMove.output m' ρ g => Layer2Move.output m' ρ g
          | SingleROMove.request m' next => Layer2Move.request m' fun rep => mp.toL2 id (next rep)) st) =
      translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leafT sO (mp.toL2 id st) := by
    intro leaf1 hleaf1 st
    induction st with
    | done mv => intro sO; rw [mp.toL2_done, mp.toL2_done]; simp only [translateStrat]; rw [hleaf1]; cases mv <;> rfl
    | hash x next ih => intro sO; rw [mp.toL2_hash, mp.toL2_hash]; simp only [translateStrat]; congr 1; funext v; exact ih v sO
    | ro p next ih =>
      intro sO
      by_cases hk : isKdf p
      · rw [mp.toL2_ro_kdf_translate red HkdfSalt HkdfMask Hout Hfib HsigS _ _ sO p next hk,
            mp.toL2_ro_kdf_translate red HkdfSalt HkdfMask Hout Hfib HsigS _ _ sO p next hk]
        exact ih _ sO
      · rw [mp.toL2_ro_nonKdf _ p next hk, mp.toL2_ro_nonKdf _ p next hk]
        by_cases hOut : ∃ ms, enc.encodeOut ms = p
        · simp only [dite_eq_left hOut, translateStrat]; exact ih _ _
        · simp only [dite_eq_right hOut]
          by_cases hSig : ∃ x, enc.encodeSig x = p
          · simp only [dite_eq_left hSig, translateStrat]
            by_cases hq : ∃ (i : Fin d) (h : Bytes32) (lt' : BitVec 32) (m' : M) (s' : BitVec 256),
                enc.encodeSig (i, h, lt') = p ∧ (h, m', s') ∈ sO
            · simp only [dite_eq_left hq]; congr 1; funext w; exact ih _ sO
            · simp only [dite_eq_right hq]; exact ih _ sO
          · simp only [dite_eq_right hSig]; exact ih _ sO
  have hteq : translateTree enc red HkdfSalt HkdfMask Hout Hfib HsigS
      (mp.toL2 (fun
        | SingleROMove.output m' ρ g => Layer2Move.output m' ρ g
        | SingleROMove.request m' next => Layer2Move.request m' fun rep => mp.toL2 id (next rep))
        (simSha256Tree h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq a)) =
      translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leafT []
        (mp.toL2 id (simSha256Tree h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq a)) := by
    unfold translateTree
    exact htreeEq _ (fun mv _ => by cases mv <;> rfl)
      (simSha256Tree h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq a) []
  have hsimEq : simSha256Tree h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq a =
      simSha256Strat h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) [] a :=
    simSha256Strat_leaf_congr h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq _ _ (fun mv _ => by cases mv <;> rfl) [] a
  have hrun' : (translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leafT []
      (mp.toL2 id (simSha256Strat h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) [] a))).run H chal₁ =
      Move.request m nextL1 := by
    rw [← hsimEq, ← hteq]; exact hrun
  have hlab1' : ∀ l' ∈ (translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS leafT []
      (mp.toL2 id (simSha256Strat h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) [] a))).labels H chal₁,
      chal₁ l' = chal₂ l' := by
    rw [← hsimEq, ← hteq]; exact hlab1
  have hdec : ‹DecidablePred (fun p => ∃ x, enc.encodeSig x = p)› = (fun _ => Fintype.decidableExistsFintype) :=
    Subsingleton.elim _ _
  rw [hdec] at hrun' hlab1'
  have h1 := runBeforeOut_congr_labels h32 isKdf enc red p_prev p_seq (encOutB toMsg l.1 l.2.1)
    H R_in Haux mp HkdfSalt HkdfMask Hout Hfib HsigS hPrev hSeq hKdfNot32 hOutNot32 hSigNot32 hOutDisjSig
    leafS leafT chal₁ chal₂ [] [] [] a (by simp) hlab1'
  have hcacheInv : ∀ {α : Type} (st : SingleROStrategy X V (BoundedBytes maxLen) α)
      (c : List (Bytes32 × BoundedBytes maxLen)) vc sO
      (hc : ∀ x ∈ c, x.2.1.val ≠ 32 ∧ ¬ isKdf x.2)
      out c' vc' sO',
      runBeforeOut h32 isKdf enc red p_prev p_seq (encOutB toMsg l.1 l.2.1)
        H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq chal₁ c vc sO st =
        Sum.inr (out, c', vc', sO') →
      ∀ x ∈ c', x.2.1.val ≠ 32 ∧ ¬ isKdf x.2 := by
    intro α st
    induction st with
    | done out => rintro c vc sO hc _ _ _ _ h; cases h; exact hc
    | hash x next ih => intro c vc sO hc out c' vc' sO' h; exact ih (H x) c vc sO hc out c' vc' sO' h
    | ro p next ih =>
      intro c vc sO hc out c' vc' sO' h
      unfold runBeforeOut at h
      by_cases h32p : p.1.val = 32
      · rw [dite_eq_left h32p] at h; dsimp only at h
        split_ifs at h
        · exact ih hPrev c vc sO hc out c' vc' sO' h
        · exact ih hSeq c vc sO hc out c' vc' sO' h
        · cases hlu : c.lookup (asBytes32 p h32p) with
          | none => rw [hlu] at h; exact ih (Haux p) c vc sO hc out c' vc' sO' h
          | some p₁ => rw [hlu] at h; exact ih _ c vc _ hc out c' vc' sO' h
      · rw [dite_eq_right h32p] at h
        by_cases hk : isKdf p
        · rw [ite_eq_left hk] at h; exact ih _ c vc sO hc out c' vc' sO' h
        · rw [ite_eq_right hk] at h
          by_cases hst : p = encOutB toMsg l.1 l.2.1
          · rw [ite_eq_left hst] at h; cases h
          · rw [ite_eq_right hst] at h
            have hc' : ∀ x ∈ (R_in p, p) :: c, x.2.1.val ≠ 32 ∧ ¬ isKdf x.2 := by
              intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨h32p, hk⟩
              · exact hc x hx'
            exact ih (R_in p) ((R_in p, p) :: c) _ sO hc' out c' vc' sO' h
  unfold vcacheOfRunBeforeOut
  dsimp only
  rw [h1.1]
  cases hres1 : runBeforeOut h32 isKdf enc red p_prev p_seq (encOutB toMsg l.1 l.2.1)
      H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq chal₂ [] [] [] a with
  | inl vc1 => rfl
  | inr val1 =>
    rcases val1 with ⟨mv, c1, vc1, sO1⟩
    have hmvRun := h1.2 mv c1 vc1 sO1 (h1.1.trans hres1)
    rw [hrun'] at hmvRun
    cases mv with
    | output _ _ _ => cases hmvRun
    | request m' next0 =>
      dsimp only [leafT, leafS] at hmvRun
      have hnextEq : nextL1 = fun rep' =>
          translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS (fun out _ => out) sO1
            (mp.toL2 id (simSha256Strat h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq (fun o _ => .done o) c1 (next0 rep'))) := by
        cases hmvRun; rfl
      rw [hnextEq] at hlab2
      have hlab2' : ∀ l' ∈ (translateStrat enc red HkdfSalt HkdfMask Hout Hfib HsigS (fun out _ => out) sO1
          (mp.toL2 id (simSha256Strat h32 isKdf (fun p => ∃ x, enc.encodeSig x = p) p_prev p_seq R_in hPrev hSeq (fun o _ => .done o) c1 (next0 rep)))).labels H chal₂,
          chal₂ l' = chal₁ l' := fun l' hl' => (hlab2 l' hl').symm
      rw [hdec] at hlab2'
      have hc1Inv := hcacheInv a [] [] [] (by simp) (.request m' next0) c1 vc1 sO1 (h1.1.trans hres1)
      have h2 := runBeforeOut_congr_labels h32 isKdf enc red p_prev p_seq (encOutB toMsg l.1 l.2.1)
        H R_in Haux mp HkdfSalt HkdfMask Hout Hfib HsigS hPrev hSeq hKdfNot32 hOutNot32 hSigNot32 hOutDisjSig
        (fun o _ => o) (fun out _ => out) chal₂ chal₁ c1 vc1 sO1 (next0 rep) hc1Inv hlab2'
      dsimp only
      rw [h2.1]

/-- Helper: mapping the leaf of `mp.toL2` commutes with `Layer2Strategy.trace` and leaves
    `(kdf, out, sig, seen')` identical. -/
private theorem toL2_trace_map {α β : Type} {d maxLen : Nat}
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (Haux : BoundedBytes maxLen → Bytes32)
    (mp : ModeToL2 (X := X) (V := V) (M := M) isKdf enc Haux)
    (f : α → β)
    (o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32))
    (seen : List Bytes32) (st : SingleROStrategy X V (BoundedBytes maxLen) α) :
    (mp.toL2 f st).trace o seen =
      let tr := (mp.toL2 id st).trace o seen
      (f tr.1, tr.2) := by
  classical
  induction st generalizing seen with
  | done out => rw [mp.toL2_done, mp.toL2_done]; rfl
  | hash x next ih => rw [mp.toL2_hash, mp.toL2_hash]; exact ih (o.H x) seen
  | ro p next ih =>
    by_cases hk : isKdf p
    · rw [(mp.toL2_ro_kdf_trace f o seen p next hk).1, (mp.toL2_ro_kdf_trace id o seen p next hk).1]
      dsimp only
      rw [ih (mp.evalKdf o.HkdfSalt o.HkdfMask p) seen]
    · rw [mp.toL2_ro_nonKdf f p next hk, mp.toL2_ro_nonKdf id p next hk]
      by_cases hOut : ∃ ms, enc.encodeOut ms = p
      · simp only [dite_eq_left hOut, Layer2Strategy.trace]; rw [ih (o.Hout p) (o.Hout p :: seen)]
      · simp only [dite_eq_right hOut]
        by_cases hSig : ∃ x, enc.encodeSig x = p
        · simp only [dite_eq_left hSig, Layer2Strategy.trace]
          rw [ih (bytes32EquivFin256.symm (o.Hsig p)) seen]
        · simp only [dite_eq_right hSig]; exact ih (Haux p) seen

/-- Unified two-phase `checkSig` for `layer2_fixed_bound_full`. -/
private noncomputable def checkSigOfMode {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → Scalar) → G → Bool)
    (H : X → V) (R_in Haux : BoundedBytes maxLen → Bytes32)
    (mp : ModeToL2 (X := X) (V := V) (M := M) isKdf enc Haux)
    (hPrev hSeq : Bytes32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (HkdfSalt : Bytes32 × UInt64 → BitVec 256) (HkdfMask : Bytes32 × UInt64 → BitVec 32)
    (Hout : BoundedBytes maxLen → Bytes32) (Hsig : BoundedBytes maxLen → Fin (2 ^ 256))
    (rep : Option ((BitVec 256 × BitVec 32) × G))
    (pk : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
  let RO := mp.roOf HkdfSalt HkdfMask Hout Hsig
  let tr1 := traceSha256Strat isKdf toMsg p_prev p_seq H RO R_in (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) [] [] a
  let cF := match tr1.1 with
    | .output _ _ _ => tr1.2.1
    | .request _ next0 =>
      (traceSha256Strat isKdf toMsg p_prev p_seq H RO R_in (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq)
        tr1.2.1 tr1.2.2 (next0 rep)).2.1
  let cPre := cacheBefore (encOutB toMsg l.1 l.2.1) cF
  checkOfNonAll (fun i v => if v = 1 then 0 else
    bip143NonAllSimDigest h32 spec hSigBound p_prev p_seq R_in RO hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk z g

/-- Unified two-phase `checkL1` for `layer2_fixed_bound_full`. -/
private noncomputable def checkL1OfMode {d maxLen : Nat} (h32 : 32 ≤ maxLen)
    [SampleableType Scalar]
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (spec : Bip143VaultSpec d)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → Scalar) → G → Bool)
    (H : X → V) (R_in Haux : BoundedBytes maxLen → Bytes32)
    (mp : ModeToL2 (X := X) (V := V) (M := M) isKdf enc Haux)
    (hPrev hSeq : Bytes32)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (HkdfSalt : Bytes32 × UInt64 → BitVec 256) (HkdfMask : Bytes32 × UInt64 → BitVec 32)
    (Hout : BoundedBytes maxLen → Bytes32)
    (Hfib : BoundedBytes maxLen → red.Fiber) (HsigS : BoundedBytes maxLen → Scalar)
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
    (rep : Option ((BitVec 256 × BitVec 32) × G))
    (pk : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
  let vcPre := vcacheOfRunBeforeOut h32 isKdf enc red toMsg p_prev p_seq H R_in (mp.evalKdf HkdfSalt HkdfMask)
    Hout Haux Hfib HsigS hPrev hSeq a chal rep l
  checkOfNonAll (bip143NonAllValDigest h32 spec hSigBound enc p_prev p_seq R_in Hout Haux hPrev hSeq vcPre toMsg l.1 l.2.1 l.2.2) pk z g

/-- Unified `hcheckSig` proof for `layer2_fixed_bound_full`. -/
private theorem checkSigOfMode_congr_hsig {d E maxLen : Nat} (h32 : 32 ≤ maxLen)
    [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (hspec : HonestSignSpec X V K M (BitVec 256) (BitVec 32) (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ UInt64)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (spec : Bip143VaultSpec d) (hHashType : spec.hashType = 1)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → Scalar) → G → Bool)
    (H : X → V) (k : K) (R_in Haux : BoundedBytes maxLen → Bytes32)
    (mp : ModeToL2 (X := X) (V := V) (M := M) isKdf enc Haux)
    (hPrev hSeq : Bytes32)
    (hEncOut : ∀ m s, enc.encodeOut (m, s) = encOutB toMsg m s)
    (hEncSig : ∀ i oh lt, enc.encodeSig (i, oh, lt) = encSigB spec hSigBound hPrev hSeq i oh lt)
    (hseq : (spec.sequence.toNat / 256) % 256 ≠ 0)
    (hKdfNot32 : ∀ p, isKdf p → p.1.val ≠ 32)
    (hOutNot32 : ∀ ms, (enc.encodeOut ms).1.val ≠ 32)
    (hSigNot32 : ∀ x, (enc.encodeSig x).1.val ≠ 32)
    (hOutDisjSig : ∀ ms x, enc.encodeOut ms ≠ enc.encodeSig x)
    (hOutNotKdf : ∀ m s, ¬ isKdf (encOutB toMsg m s))
    (hSigNotKdf : ∀ hP hS i oh lt v, ¬ isKdf (generalSigB spec hSigBound hP hS i oh lt v))
    (hSingleNotKdf : ∀ m, ∀ p ∈ singlePreOf (toMsg m), ¬ isKdf p)
    (hmSpk : ∀ m, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (HkdfSalt : Bytes32 × UInt64 → BitVec 256) (HkdfMask : Bytes32 × UInt64 → BitVec 32)
    (Hout : BoundedBytes maxLen → Bytes32) (seed : Bytes32)
    (Hsig₁ Hsig₂ : BoundedBytes maxLen → Fin (2 ^ 256)) :
    open Classical in
    let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, enc.encodeSig x = p
    let aL2 : Layer2Tree X V M (BitVec 256) (BitVec 32) (Fin (2 ^ 256)) G Bytes32 UInt64
        (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) :=
      mp.toL2 (fun
        | SingleROMove.output m ρ g => Layer2Move.output m ρ g
        | SingleROMove.request m next => Layer2Move.request m fun rep => mp.toL2 id (next rep))
        (simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a)
    let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
      { H, HkdfSalt, HkdfMask, Hout, Hsig := Hsig₁ }
    match aL2.trace o [] with
    | ⟨.output m ρ g, _, _, sig1, _⟩ =>
      (∀ x ∈ sig1, Hsig₁ x.1 = Hsig₂ x.1) →
      checkSigOfMode h32 isKdf spec hSigBound enc toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
        HkdfSalt HkdfMask Hout Hsig₁ none (c.base.pk k) (m, ρ) (layer2Chal enc red Hout Hsig₁ (m, ρ)) g =
      checkSigOfMode h32 isKdf spec hSigBound enc toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
        HkdfSalt HkdfMask Hout Hsig₂ none (c.base.pk k) (m, ρ) (layer2Chal enc red Hout Hsig₁ (m, ρ)) g
    | ⟨.request m next, _, _, sig1, seen1⟩ =>
      let ss : Fin E → BitVec 256 := fun e => HkdfSalt (seed, embedIdx e)
      let μs : Fin E → BitVec 32 := fun e => HkdfMask (seed, embedIdx e)
      let rep := hspec.sign H (layer2Chal enc red Hout Hsig₁) k m ss μs
      let tr2 := (next rep).trace o seen1
      (∀ x ∈ sig1 ++ tr2.2.2.2.1, Hsig₁ x.1 = Hsig₂ x.1) →
      checkSigOfMode h32 isKdf spec hSigBound enc toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
        HkdfSalt HkdfMask Hout Hsig₁ rep (c.base.pk k) (tr2.1.1, tr2.1.2.1)
        (layer2Chal enc red Hout Hsig₁ (tr2.1.1, tr2.1.2.1)) tr2.1.2.2 =
      checkSigOfMode h32 isKdf spec hSigBound enc toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
        HkdfSalt HkdfMask Hout Hsig₂ rep (c.base.pk k) (tr2.1.1, tr2.1.2.1)
        (layer2Chal enc red Hout Hsig₁ (tr2.1.1, tr2.1.2.1)) tr2.1.2.2 := by
  classical
  dsimp only
  let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, enc.encodeSig x = p
  let RO₁ := mp.roOf HkdfSalt HkdfMask Hout Hsig₁
  let RO₂ := mp.roOf HkdfSalt HkdfMask Hout Hsig₂
  let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
    { H, HkdfSalt, HkdfMask, Hout, Hsig := Hsig₁ }
  have hmap1 := toL2_trace_map isKdf enc Haux mp (fun
    | SingleROMove.output m ρ g => Layer2Move.output m ρ g
    | SingleROMove.request m next => Layer2Move.request m fun rep => mp.toL2 id (next rep))
    o [] (simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a)
  rw [hmap1]
  -- Helper: given `cF` with `RO₁ = RO₂` on `cF`, the non-ALL digest tables at `cPre = cacheBefore _ cF` agree for all `v ≠ 1`.
  have hdigEq : ∀ (cF : List (Bytes32 × BoundedBytes maxLen)) (m' : M) (s' : BitVec 256) (lt' : BitVec 32),
      (∀ x ∈ cF, RO₁ x.2 = RO₂ x.2) →
      (fun i v => if v = 1 then 0 else bip143NonAllSimDigest h32 spec hSigBound p_prev p_seq R_in RO₁ hPrev hSeq
        (cacheBefore (encOutB toMsg m' s') cF) toMsg m' s' lt' i v) =
      (fun i v => if v = 1 then 0 else bip143NonAllSimDigest h32 spec hSigBound p_prev p_seq R_in RO₂ hPrev hSeq
        (cacheBefore (encOutB toMsg m' s') cF) toMsg m' s' lt' i v) := by
    intro cF m' s' lt' hcEq
    funext i v
    by_cases hv : v = 1
    · rw [ite_eq_left hv, ite_eq_left hv]
    · rw [ite_eq_right hv, ite_eq_right hv]
      let cPre := cacheBefore (encOutB toMsg m' s') cF
      let vcPre : List (Bytes32 × Bytes32) := cPre.map fun x => (x.1, RO₁ x.2)
      have hvc1 : ∀ u, vcPre.lookup u = (cPre.lookup u).map RO₁ := by
        have hgen : ∀ (l : List (Bytes32 × BoundedBytes maxLen)) u,
            (l.map fun x => (x.1, RO₁ x.2)).lookup u = (l.lookup u).map RO₁ := by
          intro l u; induction l with
          | nil => rfl
          | cons x xs ih =>
            rw [List.map_cons, List.lookup_cons, List.lookup_cons]
            cases (u == x.1)
            · exact ih
            · rfl
        exact hgen cPre
      have hvc2 : ∀ u, vcPre.lookup u = (cPre.lookup u).map RO₂ := by
        intro u
        rw [hvc1 u]
        cases hlu : cPre.lookup u with
        | none => rfl
        | some p₁ =>
          have hmem := cacheBefore_subset (encOutB toMsg m' s') cF (u, p₁) (mem_of_lookup_eq_some hlu)
          simp [hcEq (u, p₁) hmem]
      rw [← bip143NonAllValDigest_eq_sim h32 isKdf spec hHashType hSigBound enc toMsg p_prev p_seq R_in Haux mp
            HkdfSalt HkdfMask Hout Hsig₁ hPrev hSeq hEncOut hEncSig hseq hKdfNot32 hOutNot32 hSigNot32
            hOutNotKdf hSigNotKdf hSingleNotKdf hmSpk cPre vcPre hvc1 m' s' lt' i v hv,
          ← bip143NonAllValDigest_eq_sim h32 isKdf spec hHashType hSigBound enc toMsg p_prev p_seq R_in Haux mp
            HkdfSalt HkdfMask Hout Hsig₂ hPrev hSeq hEncOut hEncSig hseq hKdfNot32 hOutNot32 hSigNot32
            hOutNotKdf hSigNotKdf hSingleNotKdf hmSpk cPre vcPre hvc2 m' s' lt' i v hv]
  let leafS : SingleROMove X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen) →
      List (Bytes32 × BoundedBytes maxLen) →
      SingleROMove X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen) :=
    fun mv cache => match mv with
      | .output m' ρ g => .output m' ρ g
      | .request m' next => .request m' fun rep =>
          simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o _ => .done o) cache (next rep)
  have hsimEq : simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a =
      simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) [] a :=
    simSha256Strat_leaf_congr h32 isKdf isSig p_prev p_seq R_in hPrev hSeq _ _ (fun mv _ => by cases mv <;> rfl) [] a
  cases htr1L2 : (mp.toL2 id (simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a)).trace o [] with
  | mk mv1 rest1 =>
    rcases rest1 with ⟨kdf1, out1, sig1, seen1⟩
    have htr1L2' : (mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) [] a)).trace o [] =
        (mv1, kdf1, out1, sig1, seen1) := by rw [← hsimEq]; exact htr1L2
    cases mv1 with
    | output m ρ g =>
      intro hsig
      have h1 := traceSha256Strat_congr_hsig h32 isKdf enc toMsg p_prev p_seq H R_in Haux mp
        HkdfSalt HkdfMask Hout Hsig₁ Hsig₂ hPrev hSeq hKdfNot32 hOutNot32 hSigNot32 hOutDisjSig
        leafS [] [] [] a (by simp) (by simp) (by rw [htr1L2']; exact hsig)
      obtain ⟨htr1Eq, hc1Eq, hmv1Eq⟩ := h1
      rw [htr1L2'] at hmv1Eq
      unfold checkSigOfMode
      dsimp only
      rw [← htr1Eq]
      cases hm : (traceSha256Strat isKdf toMsg p_prev p_seq H RO₁ R_in (resolve32 h32 p_prev p_seq R_in RO₁ hPrev hSeq) [] [] a).1 with
      | output _ _ _ =>
        dsimp only
        rw [hdigEq _ m ρ.1 ρ.2 hc1Eq]
      | request _ _ =>
        dsimp only [leafS] at hmv1Eq
        rw [hm] at hmv1Eq
        cases hmv1Eq
    | request m nextS =>
      intro hsig
      have h1 := traceSha256Strat_congr_hsig h32 isKdf enc toMsg p_prev p_seq H R_in Haux mp
        HkdfSalt HkdfMask Hout Hsig₁ Hsig₂ hPrev hSeq hKdfNot32 hOutNot32 hSigNot32 hOutDisjSig
        leafS [] [] [] a (by simp) (by simp) (by
          rw [htr1L2']; exact fun z hz => hsig z (List.mem_append_left _ hz))
      obtain ⟨htr1Eq, hc1Eq, hmv1Eq⟩ := h1
      rw [htr1L2'] at hmv1Eq
      let tr1 := traceSha256Strat isKdf toMsg p_prev p_seq H RO₁ R_in (resolve32 h32 p_prev p_seq R_in RO₁ hPrev hSeq) [] [] a
      have hinv1 := (traceSha256Strat_cache_inv isKdf toMsg p_prev p_seq H RO₁ R_in
        (resolve32 h32 p_prev p_seq R_in RO₁ hPrev hSeq) [] [] a (by simp)).2.1
      cases hm : tr1.1 with
      | output _ _ _ =>
        dsimp only [leafS] at hmv1Eq; rw [hm] at hmv1Eq; cases hmv1Eq
      | request m0 next0 =>
        dsimp only [leafS] at hmv1Eq; rw [hm] at hmv1Eq
        have hnextEq : nextS = fun rep => simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o _ => .done o) tr1.2.1 (next0 rep) := by
          cases hmv1Eq; rfl
        have hmEq : m = m0 := by cases hmv1Eq; rfl
        subst hmEq
        let ss : Fin E → BitVec 256 := fun e => HkdfSalt (seed, embedIdx e)
        let μs : Fin E → BitVec 32 := fun e => HkdfMask (seed, embedIdx e)
        let rep := hspec.sign H (layer2Chal enc red Hout Hsig₁) k m ss μs
        have hsig2 : ∀ z ∈ ((mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o _ => .done o) tr1.2.1 (next0 rep))).trace o seen1).2.2.2.1,
            Hsig₁ z.1 = Hsig₂ z.1 := by
          intro z hz
          apply hsig z
          apply List.mem_append_right
          rw [hnextEq]
          exact hz
        have h2 := traceSha256Strat_congr_hsig h32 isKdf enc toMsg p_prev p_seq H R_in Haux mp
          HkdfSalt HkdfMask Hout Hsig₁ Hsig₂ hPrev hSeq hKdfNot32 hOutNot32 hSigNot32 hOutDisjSig
          (fun o _ => o) tr1.2.1 tr1.2.2 seen1 (next0 rep) hinv1 hc1Eq hsig2
        obtain ⟨htr2Eq, hc2Eq, _⟩ := h2
        unfold checkSigOfMode
        dsimp only
        rw [← htr1Eq, hm]
        dsimp only
        rw [← htr2Eq, hdigEq _ _ _ _ hc2Eq]

/-- Unified `hcheckMatch` proof for `layer2_fixed_bound_full`. -/
private theorem checkSigOfMode_match_checkL1 {d E maxLen : Nat} (h32 : 32 ≤ maxLen)
    [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (hspec : HonestSignSpec X V K M (BitVec 256) (BitVec 32) (Fin d → Scalar) G E)
    (embedIdx : Fin E ↪ UInt64)
    (isKdf : BoundedBytes maxLen → Prop) [DecidablePred isKdf]
    (spec : Bip143VaultSpec d) (hHashType : spec.hashType = 1)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (enc : Layer2Encoding M (BitVec 256) (BitVec 32) (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) d)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (p_prev p_seq : BoundedBytes maxLen)
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → Scalar) → G → Bool)
    (H : X → V) (k : K) (R_in Haux : BoundedBytes maxLen → Bytes32)
    (mp : ModeToL2 (X := X) (V := V) (M := M) isKdf enc Haux)
    (hPrev hSeq : Bytes32)
    (hEncOut : ∀ m s, enc.encodeOut (m, s) = encOutB toMsg m s)
    (hEncSig : ∀ i oh lt, enc.encodeSig (i, oh, lt) = encSigB spec hSigBound hPrev hSeq i oh lt)
    (hseq : (spec.sequence.toNat / 256) % 256 ≠ 0)
    (hKdfNot32 : ∀ p, isKdf p → p.1.val ≠ 32)
    (hOutNot32 : ∀ ms, (enc.encodeOut ms).1.val ≠ 32)
    (hSigNot32 : ∀ x, (enc.encodeSig x).1.val ≠ 32)
    (hOutDisjSig : ∀ ms x, enc.encodeOut ms ≠ enc.encodeSig x)
    (hOutNotKdf : ∀ m s, ¬ isKdf (encOutB toMsg m s))
    (hSigNotKdf : ∀ hP hS i oh lt v, ¬ isKdf (generalSigB spec hSigBound hP hS i oh lt v))
    (hSingleNotKdf : ∀ m, ∀ p ∈ singlePreOf (toMsg m), ¬ isKdf p)
    (hmSpk : ∀ m, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (a : SingleROTree X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (HkdfSalt HkdfSalt₁ : Bytes32 × UInt64 → BitVec 256)
    (HkdfMask HkdfMask₁ : Bytes32 × UInt64 → BitVec 32)
    (Hout : BoundedBytes maxLen → Bytes32)
    (Hfib : BoundedBytes maxLen → red.Fiber) (HsigS HsigS₁ : BoundedBytes maxLen → Scalar)
    (chal : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar)) (seed : Bytes32) :
    open Classical in
    let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, enc.encodeSig x = p
    let aL2 : Layer2Tree X V M (BitVec 256) (BitVec 32) (Fin (2 ^ 256)) G Bytes32 UInt64
        (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) :=
      mp.toL2 (fun
        | SingleROMove.output m ρ g => Layer2Move.output m ρ g
        | SingleROMove.request m next => Layer2Move.request m fun rep => mp.toL2 id (next rep))
        (simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a)
    let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
      { H, HkdfSalt, HkdfMask, Hout, Hsig := fun sp => red.lift (Hfib sp) (HsigS sp) }
    let tr := genTranscript enc red hspec embedIdx o k seed aL2
    ¬ badHashTranscript enc Hout tr.2.1 tr.2.2 →
    ¬ badSeedHit seed tr.1 →
    (∀ sd ≠ seed, (∀ idx, HkdfSalt₁ (sd, idx) = HkdfSalt (sd, idx)) ∧
      (∀ idx, HkdfMask₁ (sd, idx) = HkdfMask (sd, idx))) →
    (∀ m' s' lt' (i : Fin d), enc.encodeOut (m', s') ∈ tr.2.1 →
      chal (m', (s', lt')) i = HsigS (enc.encodeSig (i, Hout (enc.encodeOut (m', s')), lt'))) →
    (∀ sp, (∀ m' s' lt' (i : Fin d), enc.encodeOut (m', s') ∈ tr.2.1 →
        enc.encodeSig (i, Hout (enc.encodeOut (m', s')), lt') ≠ sp) →
      HsigS₁ sp = HsigS sp) →
    match aL2.run o with
    | .output m ρ g =>
      checkSigOfMode h32 isKdf spec hSigBound enc toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
        HkdfSalt HkdfMask Hout o.Hsig none (c.base.pk k) (m, ρ) (chal (m, ρ)) g =
      checkL1OfMode h32 isKdf spec hSigBound enc red toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
        HkdfSalt₁ HkdfMask₁ Hout Hfib HsigS₁ chal none (c.base.pk k) (m, ρ) (chal (m, ρ)) g
    | .request m next =>
      let ss : Fin E → BitVec 256 := fun e => HkdfSalt (seed, embedIdx e)
      let μs : Fin E → BitVec 32 := fun e => HkdfMask (seed, embedIdx e)
      let rep := hspec.sign H (layer2Chal enc red Hout o.Hsig) k m ss μs
      let out := (next rep).run o
      checkSigOfMode h32 isKdf spec hSigBound enc toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
        HkdfSalt HkdfMask Hout o.Hsig rep (c.base.pk k) (out.1, out.2.1) (chal (out.1, out.2.1)) out.2.2 =
      checkL1OfMode h32 isKdf spec hSigBound enc red toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
        HkdfSalt₁ HkdfMask₁ Hout Hfib HsigS₁ chal rep (c.base.pk k) (out.1, out.2.1) (chal (out.1, out.2.1)) out.2.2 := by
  classical
  dsimp only
  intro hnb hns hkdfEq hchalEq hsigEq
  let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, enc.encodeSig x = p
  let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
    { H, HkdfSalt, HkdfMask, Hout, Hsig := fun sp => red.lift (Hfib sp) (HsigS sp) }
  let RO := mp.roOf HkdfSalt HkdfMask Hout o.Hsig
  let leafS : SingleROMove X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen) →
      List (Bytes32 × BoundedBytes maxLen) →
      SingleROMove X V M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen) :=
    fun mv cache => match mv with
      | .output m' ρ g => .output m' ρ g
      | .request m' next => .request m' fun rep =>
          simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o _ => .done o) cache (next rep)
  have hsimEq : simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a =
      simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) [] a :=
    simSha256Strat_leaf_congr h32 isKdf isSig p_prev p_seq R_in hPrev hSeq _ _ (fun mv _ => by cases mv <;> rfl) [] a
  have htr1L2_fst : ((mp.toL2 id (simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a)).trace o []).1 =
      leafS (traceSha256Strat isKdf toMsg p_prev p_seq H RO R_in (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) [] [] a).1
            (traceSha256Strat isKdf toMsg p_prev p_seq H RO R_in (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) [] [] a).2.1 := by
    rw [hsimEq]
    exact (traceSha256Strat_congr_hsig h32 isKdf enc toMsg p_prev p_seq H R_in Haux mp
      HkdfSalt HkdfMask Hout o.Hsig o.Hsig hPrev hSeq hKdfNot32 hOutNot32 hSigNot32 hOutDisjSig
      leafS [] [] [] a (by simp) (by simp) (fun _ _ => rfl)).2.2
  have hmap1 := toL2_trace_map isKdf enc Haux mp (fun
    | SingleROMove.output m ρ g => Layer2Move.output m ρ g
    | SingleROMove.request m next => Layer2Move.request m fun rep => mp.toL2 id (next rep))
    o [] (simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a)
  have htrace_fst : ∀ {α : Type} (st : Layer2Strategy X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) α)
      (seen : List Bytes32), (st.trace o seen).1 = st.run o := by
    have hseen : ∀ {α : Type} (st : Layer2Strategy X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) α)
        (s₁ s₂ : List Bytes32), (st.trace o s₁).1 = (st.trace o s₂).1 := by
      intro α st
      induction st with
      | done out => intro _ _; rfl
      | hash x next ih => intro s₁ s₂; exact ih (o.H x) s₁ s₂
      | kdfSalt sd idx next ih => intro s₁ s₂; exact ih (o.HkdfSalt (sd, idx)) s₁ s₂
      | kdfMask sd idx next ih => intro s₁ s₂; exact ih (o.HkdfMask (sd, idx)) s₁ s₂
      | hashOut p next ih => intro s₁ s₂; exact ih (o.Hout p) (o.Hout p :: s₁) (o.Hout p :: s₂)
      | hashSig p next ih => intro s₁ s₂; exact ih (o.Hsig p) s₁ s₂
    intro α st seen; exact hseen st seen []
  have hrun1_eq : (mp.toL2 (fun
      | SingleROMove.output m ρ g => Layer2Move.output m ρ g
      | SingleROMove.request m next => Layer2Move.request m fun rep => mp.toL2 id (next rep))
      (simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a)).run o =
      ((mp.toL2 (fun
        | SingleROMove.output m ρ g => Layer2Move.output m ρ g
        | SingleROMove.request m next => Layer2Move.request m fun rep => mp.toL2 id (next rep))
        (simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a)).trace o []).1 :=
    (htrace_fst _ []).symm
  let tr1 := traceSha256Strat isKdf toMsg p_prev p_seq H RO R_in (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) [] [] a
  have htr1_inv := (traceSha256Strat_cache_inv isKdf toMsg p_prev p_seq H RO R_in
    (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) [] [] a (by simp)).2.1
  -- Helper: given `vcPre` matching `cPre.map RO`, `checkOfNonAll` matches!
  have hfinish : ∀ (cPre : List (Bytes32 × BoundedBytes maxLen)) (vcPre : List (Bytes32 × Bytes32))
      (m' : M) (s' : BitVec 256) (lt' : BitVec 32) (z : Fin d → Scalar) (g' : G),
      (∀ u, vcPre.lookup u = (cPre.lookup u).map RO) →
      checkOfNonAll (fun i v => if v = 1 then 0 else bip143NonAllSimDigest h32 spec hSigBound p_prev p_seq R_in RO hPrev hSeq cPre toMsg m' s' lt' i v)
        (c.base.pk k) z g' =
      checkOfNonAll (bip143NonAllValDigest h32 spec hSigBound enc p_prev p_seq R_in Hout Haux hPrev hSeq vcPre toMsg m' s' lt')
        (c.base.pk k) z g' := by
    intro cPre vcPre m' s' lt' z g' hvc
    apply congrArg (fun f => checkOfNonAll f (c.base.pk k) z g')
    funext i v
    by_cases hv : v = 1
    · rw [ite_eq_left hv]; unfold bip143NonAllValDigest; rw [ite_eq_left hv]
    · rw [ite_eq_right hv]
      exact (bip143NonAllValDigest_eq_sim h32 isKdf spec hHashType hSigBound enc toMsg p_prev p_seq R_in Haux mp
        HkdfSalt HkdfMask Hout o.Hsig hPrev hSeq hEncOut hEncSig hseq hKdfNot32 hOutNot32 hSigNot32
        hOutNotKdf hSigNotKdf hSingleNotKdf hmSpk cPre vcPre hvc m' s' lt' i v hv).symm
  rw [hrun1_eq, hmap1]
  dsimp only
  rw [htr1L2_fst]
  cases hmv : tr1.1 with
  | output m ρ g =>
    dsimp only [leafS]
    have htr_out : genTranscript enc red hspec embedIdx o k seed
        (mp.toL2 (fun
          | SingleROMove.output m' ρ' g' => Layer2Move.output m' ρ' g'
          | SingleROMove.request m' next => Layer2Move.request m' fun rep => mp.toL2 id (next rep))
          (simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a)) =
        let trL2 := (mp.toL2 id (simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a)).trace o []
        (trL2.2.1, trL2.2.2.1 ++ [enc.encodeOut (m, ρ.1)], trL2.2.2.2.1) := by
      unfold genTranscript
      rw [hmap1]
      dsimp only
      rw [htr1L2_fst, hmv]
    rw [htr_out, hsimEq] at hnb hns hchalEq hsigEq
    have h1 := runBeforeOut_match_trace h32 isKdf enc red toMsg p_prev p_seq (encOutB toMsg m ρ.1)
      H R_in Haux mp HkdfSalt HkdfSalt₁ HkdfMask HkdfMask₁ Hout Hfib HsigS HsigS₁ hPrev hSeq chal seed
      _ _ _ hnb hns hkdfEq hchalEq hsigEq hKdfNot32 hOutNot32 hSigNot32 hOutDisjSig
      leafS [] [] [] [] [] a (by simp) (by simp) (by simp) rfl (by simp)
      (fun _ h => h) (fun p h => List.mem_append_left _ h) (fun _ h => h)
    unfold checkSigOfMode checkL1OfMode vcacheOfRunBeforeOut
    dsimp only
    rw [hmv]
    cases hres1 : runBeforeOut h32 isKdf enc red p_prev p_seq (encOutB toMsg m ρ.1)
        H R_in (mp.evalKdf HkdfSalt₁ HkdfMask₁) Hout Haux Hfib HsigS₁ hPrev hSeq chal [] [] [] a with
    | inl vc1 =>
      rw [hres1] at h1
      exact hfinish _ vc1 m ρ.1 ρ.2 (chal (m, ρ)) g h1.2
    | inr val1 =>
      rw [hres1] at h1
      rcases val1 with ⟨mv', c1', vc1, sO1⟩
      obtain ⟨hmv', hc1', hnot, hvc1, _, _⟩ := h1
      rw [hmv', hmv]
      dsimp only
      have hcPreEq : cacheBefore (encOutB toMsg m ρ.1) tr1.2.1 = tr1.2.1 :=
        cacheBefore_of_not_mem _ _ hnot
      rw [hcPreEq]
      exact hfinish _ vc1 m ρ.1 ρ.2 (chal (m, ρ)) g hvc1
  | request m next0 =>
    dsimp only [leafS]
    let ss : Fin E → BitVec 256 := fun e => HkdfSalt (seed, embedIdx e)
    let μs : Fin E → BitVec 32 := fun e => HkdfMask (seed, embedIdx e)
    let rep := hspec.sign H (layer2Chal enc red Hout o.Hsig) k m ss μs
    let tr2 := traceSha256Strat isKdf toMsg p_prev p_seq H RO R_in (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq)
      tr1.2.1 tr1.2.2 (next0 rep)
    let out := tr2.1
    have hrun2_eq : (mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o _ => .done o) tr1.2.1 (next0 rep))).run o = out := by
      rw [← htrace_fst _ []]
      exact (traceSha256Strat_congr_hsig h32 isKdf enc toMsg p_prev p_seq H R_in Haux mp
        HkdfSalt HkdfMask Hout o.Hsig o.Hsig hPrev hSeq hKdfNot32 hOutNot32 hSigNot32 hOutDisjSig
        (fun o _ => o) tr1.2.1 tr1.2.2 [] (next0 rep) htr1_inv (fun _ _ => rfl) (fun _ _ => rfl)).2.2
    have htr_req : genTranscript enc red hspec embedIdx o k seed
        (mp.toL2 (fun
          | SingleROMove.output m' ρ' g' => Layer2Move.output m' ρ' g'
          | SingleROMove.request m' next => Layer2Move.request m' fun rep => mp.toL2 id (next rep))
          (simSha256Tree h32 isKdf isSig p_prev p_seq R_in hPrev hSeq a)) =
        let trL1 := (mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o c => .done (leafS o c)) [] a)).trace o []
        let trL2 := (mp.toL2 id (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq (fun o _ => .done o) tr1.2.1 (next0 rep))).trace o trL1.2.2.2.2
        let honestOut := List.ofFn (fun e : Fin E => enc.encodeOut (m, hspec.saltOf ss e))
        (trL1.2.1 ++ trL2.2.1, trL1.2.2.1 ++ honestOut ++ trL2.2.2.1 ++ [enc.encodeOut (trL2.1.1, trL2.1.2.1.1)],
          trL1.2.2.2.1 ++ trL2.2.2.2.1) := by
      unfold genTranscript
      rw [hmap1]
      dsimp only
      rw [htr1L2_fst, hmv, hsimEq]
    rw [htr_req] at hnb hns hchalEq hsigEq
    have h1 := runBeforeOut_match_trace h32 isKdf enc red toMsg p_prev p_seq (encOutB toMsg out.1 out.2.1.1)
      H R_in Haux mp HkdfSalt HkdfSalt₁ HkdfMask HkdfMask₁ Hout Hfib HsigS HsigS₁ hPrev hSeq chal seed
      _ _ _ hnb hns hkdfEq hchalEq hsigEq hKdfNot32 hOutNot32 hSigNot32 hOutDisjSig
      leafS [] [] [] [] [] a (by simp) (by simp) (by simp) rfl (by simp)
      (fun sd h => List.mem_append_left _ h)
      (fun p h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
      (fun z h => List.mem_append_left _ h)
    unfold checkSigOfMode checkL1OfMode vcacheOfRunBeforeOut
    dsimp only
    rw [hrun2_eq, hmv]
    dsimp only
    cases hres1 : runBeforeOut h32 isKdf enc red p_prev p_seq (encOutB toMsg out.1 out.2.1.1)
        H R_in (mp.evalKdf HkdfSalt₁ HkdfMask₁) Hout Haux Hfib HsigS₁ hPrev hSeq chal [] [] [] a with
    | inl vc1 =>
      rw [hres1] at h1
      obtain ⟨hmem1, hvc1⟩ := h1
      obtain ⟨pre2, hpre2⟩ := traceSha256Strat_cache_suffix isKdf toMsg p_prev p_seq H RO R_in
        (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)
      have hcPreEq : cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2.2.1 =
          cacheBefore (encOutB toMsg out.1 out.2.1.1) tr1.2.1 := by
        rw [hpre2, cacheBefore_append_of_mem _ pre2 _ hmem1]
      rw [hcPreEq]
      exact hfinish _ vc1 out.1 out.2.1.1 out.2.1.2 (chal (out.1, out.2.1)) out.2.2 hvc1
    | inr val1 =>
      rw [hres1] at h1
      rcases val1 with ⟨mv', c1', vc1, sO1⟩
      obtain ⟨hmv', hc1', hnot1, hvc1, hsEq1, hsO1⟩ := h1
      rw [hmv', hmv]
      dsimp only
      rw [hc1']
      have h2 := runBeforeOut_match_trace h32 isKdf enc red toMsg p_prev p_seq (encOutB toMsg out.1 out.2.1.1)
        H R_in Haux mp HkdfSalt HkdfSalt₁ HkdfMask HkdfMask₁ Hout Hfib HsigS HsigS₁ hPrev hSeq chal seed
        _ _ _ hnb hns hkdfEq hchalEq hsigEq hKdfNot32 hOutNot32 hSigNot32 hOutDisjSig
        (fun o _ => o) tr1.2.1 vc1 tr1.2.2 _ sO1 (next0 rep) htr1_inv hnot1 hvc1 hsEq1 hsO1
        (fun sd h => List.mem_append_right _ h)
        (fun p h => List.mem_append_left _ (List.mem_append_right _ h))
        (fun z h => List.mem_append_right _ h)
      cases hres2 : runBeforeOut h32 isKdf enc red p_prev p_seq (encOutB toMsg out.1 out.2.1.1)
          H R_in (mp.evalKdf HkdfSalt₁ HkdfMask₁) Hout Haux Hfib HsigS₁ hPrev hSeq chal tr1.2.1 vc1 sO1 (next0 rep) with
      | inl vc2 =>
        rw [hres2] at h2
        exact hfinish _ vc2 out.1 out.2.1.1 out.2.1.2 (chal (out.1, out.2.1)) out.2.2 h2.2
      | inr val2 =>
        rw [hres2] at h2
        rcases val2 with ⟨out', c2', vc2, sO2⟩
        obtain ⟨_, _, hnot2, hvc2, _, _⟩ := h2
        have hcPreEq : cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2.2.1 = tr2.2.1 :=
          cacheBefore_of_not_mem _ _ hnot2
        rw [hcPreEq]
        exact hfinish _ vc2 out.1 out.2.1.1 out.2.1.2 (chal (out.1, out.2.1)) out.2.2 hvc2

/-! ### 6d. Master Public SHA-256 ROM Theorems (`unforgeable_twoLevel_sha256RO` & `unforgeable_fresh_sha256RO`) -/

/-- Layer-1 adversary extracted from a public-SHA-256 two-level (`2×`) adversary `adv`,
    preserving exact hash budget `qH` and challenge budget `qR`. -/
noncomputable def sha256TwoLevelToLayer1Adv {d maxLen : Nat}
    [SampleableType Scalar]
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hSigBound : ∀ pk x, (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (adv : SingleROAdversary X V P M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen)) :
    Adversary X V P M (BitVec 256 × BitVec 32) (Fin d → Scalar) G :=
  open Classical in
  fun pk => do
    let a ← adv pk
    let hPrev ← $ᵗ Bytes32
    let hSeq ← $ᵗ Bytes32
    let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
    let ctx := (specOfPk pk).toContext hPrev hSeq
    let dom := (bip143TwoLevelDomain ctx hKdfBound
      (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) hPrev hSeq)).comapMsg toMsg
    let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
    let simA := simSha256Tree (by omega) (isKdfTwoLevel hKdfBound) isSig
      (prevoutsPre (specOfPk pk) (by omega)) (sequencePre (specOfPk pk) (by omega)) R_in hPrev hSeq a
    let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
    let HmaskTail ← $ᵗ (Bytes32 × UInt64 → Fin 28 → UInt8)
    let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
    let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
    let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
    let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
    let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
    return translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
      (singleToLayer2Tree dom Haux HmaskTail simA)

private theorem sha256TwoLevelToLayer1Adv_budgets {d maxLen : Nat}
    [SampleableType Scalar]
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hSigBound : ∀ pk x, (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (adv : SingleROAdversary X V P M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (qH qR : Nat) (hb : SingleROTotalBudgetOK adv qH qR) :
    let A₁ := sha256TwoLevelToLayer1Adv hKdfBound specOfPk hSigBound toMsg red adv
    (∀ pk, ∀ t ∈ support (A₁ pk), t.Within qR) ∧
    (∀ pk, ∀ t ∈ support (A₁ pk), t.HashWithin qH) := by
  classical
  have hKdfNot32 : ∀ p, isKdfTwoLevel hKdfBound p → p.1.val ≠ 32 := fun p hk => by
    have h := isKdfTwoLevel_len hKdfBound hk; omega
  constructor <;> (
    intro pk t ht
    simp only [sha256TwoLevelToLayer1Adv, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
    rcases ht with ⟨a, ha, hPrev, _, hSeq, _, R_in, _, Haux, _, HmaskTail, _,
      HkdfSalt, _, HkdfMask, _, Hout, _, Hfib, _, HsigS, _, rfl⟩
    obtain ⟨hH, hR⟩ := hb pk a ha
    let ctx := (specOfPk pk).toContext hPrev hSeq
    let dom := (bip143TwoLevelDomain ctx hKdfBound
      (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) hPrev hSeq)).comapMsg toMsg
    have hsimB := simSha256Tree_budgets (by omega) (isKdfTwoLevel hKdfBound) (fun p => ∃ x, dom.encSig x = p)
      hKdfNot32 (prevoutsPre (specOfPk pk) (by omega)) (sequencePre (specOfPk pk) (by omega)) R_in hPrev hSeq
      a qH qR hH hR
    have hL2b := singleToLayer2Tree_budgets dom Haux HmaskTail
      (simSha256Tree (by omega) (isKdfTwoLevel hKdfBound) (fun p => ∃ x, dom.encSig x = p)
        (prevoutsPre (specOfPk pk) (by omega)) (sequencePre (specOfPk pk) (by omega)) R_in hPrev hSeq a)
      ⟨qH, qR, qR, qR⟩ (hsimB (fun _ => True)).1 (hsimB dom.isKdf).2.2 (hsimB dom.isOut).2.2 (hsimB dom.isSig).2.2
  )
  · exact translateTree_within _ _ _ _ _ _ _ _ _ hL2b.2.2.2
  · exact translateTree_hashWithin _ _ _ _ _ _ _ _ _ hL2b.1

/-- Layer-1 adversary extracted from a public-SHA-256 Normal (`fresh`) adversary `adv`,
    preserving exact hash budget `qH` and challenge budget `qR`. -/
noncomputable def sha256FreshToLayer1Adv {d maxLen : Nat}
    [SampleableType Scalar]
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hSigBound : ∀ pk x, (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (adv : SingleROAdversary X V P M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen)) :
    Adversary X V P M (BitVec 256 × BitVec 32) (Fin d → Scalar) G :=
  open Classical in
  fun pk => do
    let a ← adv pk
    let hPrev ← $ᵗ Bytes32
    let hSeq ← $ᵗ Bytes32
    let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
    let ctx := (specOfPk pk).toContext hPrev hSeq
    let dom := (bip143FreshDomain ctx hKdfBound
      (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) hPrev hSeq)).comapMsg toMsg
    let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
    let simA := simSha256Tree (by omega) (isKdfFresh hKdfBound) isSig
      (prevoutsPre (specOfPk pk) (by omega)) (sequencePre (specOfPk pk) (by omega)) R_in hPrev hSeq a
    let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
    let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
    let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
    let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
    let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
    let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
    return translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
      (singleFreshToLayer2Tree dom Haux simA)

private theorem sha256FreshToLayer1Adv_budgets {d maxLen : Nat}
    [SampleableType Scalar]
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hSigBound : ∀ pk x, (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (adv : SingleROAdversary X V P M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (qH qR : Nat) (hb : SingleROTotalBudgetOK adv qH qR) :
    let A₁ := sha256FreshToLayer1Adv hKdfBound specOfPk hSigBound toMsg red adv
    (∀ pk, ∀ t ∈ support (A₁ pk), t.Within qR) ∧
    (∀ pk, ∀ t ∈ support (A₁ pk), t.HashWithin qH) := by
  classical
  have hKdfNot32 : ∀ p, isKdfFresh hKdfBound p → p.1.val ≠ 32 := fun p hk => by
    have h := isKdfFresh_len hKdfBound hk; omega
  constructor <;> (
    intro pk t ht
    simp only [sha256FreshToLayer1Adv, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
    rcases ht with ⟨a, ha, hPrev, _, hSeq, _, R_in, _, Haux, _,
      HkdfSalt, _, HkdfMask, _, Hout, _, Hfib, _, HsigS, _, rfl⟩
    obtain ⟨hH, hR⟩ := hb pk a ha
    let ctx := (specOfPk pk).toContext hPrev hSeq
    let dom := (bip143FreshDomain ctx hKdfBound
      (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) hPrev hSeq)).comapMsg toMsg
    have hsimB := simSha256Tree_budgets (by omega) (isKdfFresh hKdfBound) (fun p => ∃ x, dom.encSig x = p)
      hKdfNot32 (prevoutsPre (specOfPk pk) (by omega)) (sequencePre (specOfPk pk) (by omega)) R_in hPrev hSeq
      a qH qR hH hR
    have hL2b := singleFreshToLayer2Tree_budgets dom Haux
      (simSha256Tree (by omega) (isKdfFresh hKdfBound) (fun p => ∃ x, dom.encSig x = p)
        (prevoutsPre (specOfPk pk) (by omega)) (sequencePre (specOfPk pk) (by omega)) R_in hPrev hSeq a)
      ⟨qH, qR, qR, qR⟩ (hsimB (fun _ => True)).1 (hsimB dom.isKdf).2.2 (hsimB dom.isOut).2.2 (hsimB dom.isSig).2.2
  )
  · exact translateTree_within _ _ _ _ _ _ _ _ _ hL2b.2.2.2
  · exact translateTree_hashWithin _ _ _ _ _ _ _ _ _ hL2b.1

/-- Direct evaluation equation: `(simSha256Strat ... st).run H RO` depends ONLY on
    `traceSha256Strat` and is completely independent of `isSig`. -/
private theorem simSha256Strat_run_eq_trace {α β : Type} {maxLen : Nat} (h32 : 32 ≤ maxLen)
    (isKdf isSig : BoundedBytes maxLen → Prop) [DecidablePred isKdf] [DecidablePred isSig]
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (p_prev p_seq : BoundedBytes maxLen)
    (H : X → V) (R_in RO : BoundedBytes maxLen → Bytes32) (hPrev hSeq : Bytes32)
    (leaf : α → List (Bytes32 × BoundedBytes maxLen) → SingleROStrategy X V (BoundedBytes maxLen) β)
    (cache : List (Bytes32 × BoundedBytes maxLen)) (u32s : List Bytes32)
    (st : SingleROStrategy X V (BoundedBytes maxLen) α) :
    (simSha256Strat h32 isKdf isSig p_prev p_seq R_in hPrev hSeq leaf cache st).run H RO =
      let tr := traceSha256Strat isKdf toMsg p_prev p_seq H RO R_in
        (resolve32 h32 p_prev p_seq R_in RO hPrev hSeq) cache u32s st
      (leaf tr.1 tr.2.1).run H RO := by
  induction st generalizing cache u32s with
  | done out => rfl
  | hash x next ih => exact ih (H x) cache u32s
  | ro p next ih =>
    unfold simSha256Strat traceSha256Strat
    by_cases h32p : p.1.val = 32
    · rw [dite_eq_left h32p, dite_eq_left h32p]; dsimp only
      unfold resolve32Strat resolve32
      by_cases h1 : asBytes32 p h32p = R_in p_prev
      · rw [ite_eq_left h1, ite_eq_left h1]; exact ih hPrev cache _
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : asBytes32 p h32p = R_in p_seq
        · rw [ite_eq_left h2, ite_eq_left h2]; exact ih hSeq cache _
        · rw [ite_eq_right h2, ite_eq_right h2]
          cases hlu : cache.lookup (asBytes32 p h32p)
          · exact ih (RO (embed32 h32 (asBytes32 p h32p))) cache _
          · exact ih (RO _) cache _
    · rw [dite_eq_right h32p, dite_eq_right h32p]
      by_cases hk : isKdf p
      · rw [ite_eq_left hk, ite_eq_left hk]; exact ih (RO p) cache u32s
      · rw [ite_eq_right hk, ite_eq_right hk]
        by_cases hs : isSig p
        · rw [ite_eq_left hs]; exact ih (R_in p) ((R_in p, p) :: cache) _
        · rw [ite_eq_right hs]; exact ih (R_in p) ((R_in p, p) :: cache) _

/-- Instance-irrelevance for `prEvent` under `bind` over `$ᵗ α`: any two `SampleableType α`
    instances (such as `instSampleableTypeFunc` vs `instSampleableTypePiFintype`) induce the
    exact same uniform distribution. -/
private theorem prEvent_uniformSample_bind_inst_irrel {α : Type}
    (s₁ s₂ : SampleableType α) (P : α → ProbComp Prop) :
    prEvent (@uniformSample α s₁ >>= P) = prEvent (@uniformSample α s₂ >>= P) := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    SampleableType.evalDist_uniformSample_inst_irrel s₁ s₂]

set_option maxHeartbeats 800000 in
/-- **End-to-End Public SHA-256 ROM Theorem for Two-Level (`2×`) Signing.**
    Models public SHA-256 itself as a single random oracle `R : BoundedBytes maxLen → Bytes32`:
    - Two-level KDF salt and mask use single `R(p)` (59-byte tagged preimages).
    - `hashPrevouts` (36B), `hashSequence` (4B), `hashOutputs` (≥43B), and ALL / non-ALL
      BIP-143 sighashes (≥157B) all use literal double SHA-256 `R(embed32(R(p)))`.
    - Adversary has consistent adaptive access to `(H, R)` with explicit total budget `(qH, qR)`.
    - All stage-1 inner-digest collisions and unrevealed-inner-digest hits (including P2SH 32-byte
      `SIGHASH_SINGLE` outputs) are charged explicitly as `(nIn.choose 2 + (2 * qR + 2) * nIn) / 2^256`. -/
theorem unforgeable_twoLevel_sha256RO {d maxLen : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [DecidableEq M] [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hHashType : ∀ pk, (specOfPk pk).hashType = 1)
    (hSeqNonZero : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x, (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → Scalar) → G → Bool)
    (hcheckNonAllOnly : ∀ f₁ f₂ pk z g, (∀ i v, v ≠ 1 → f₁ i v = f₂ i v) →
      checkOfNonAll f₁ pk z g = checkOfNonAll f₂ pk z g)
    (act : BitVec 32 → BitVec 32 → BitVec 32) {E : Nat} (sched : EpochSchedule (BitVec 32) E) (B : Nat)
    (embedIdx : Fin E ↪ UInt64)
    (sim : Simulator X V P N S_sig t G (Fin d → Scalar)) (α Γ C : ℝ≥0∞)
    (baseBound : Nat → ℝ≥0∞) (Qs qH qR : Nat)
    (adv : SingleROAdversary X V P M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (hact : IsMaskAction act)
    (hsize : ∀ e, sched.size e ≤ B)
    (hα : ∀ (f : Fin d → Fin 256 → Fin (2 ^ 256)),
      ForgerBoundLOnKeygen c (fun pk (_ : M × (BitVec 256 × BitVec 32)) z g => checkOfNonAll f pk z g) α)
    (hΓ : SimulatableOnKeygen c sim Γ)
    (hratio : EpochRatioBound c B C)
    (hbase : ∀ q (B_adv : Malleable.Adversary X V P N S_sig t),
      (∀ p, ∀ b ∈ support (B_adv p), b.Within q) →
      Malleable.advantage c.base B_adv ≤ baseBound q)
    (hsimQ : SimBudget sim Qs)
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E + 1
    let nSig := qR + d * sched.totalTries + d
    let nIn := qR + E + d * sched.totalTries + 256 * d + 4
    advSha256TwoLevel c hKdfBound specOfPk hSigBound toMsg red checkOfNonAll changedMessageRule act sched embedIdx adv ≤
      C * Γ * baseBound (qH + Qs) + baseBound qH +
      saltError qR E (2 ^ 256) + (qR + 1) * α +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * red.bias +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := open Classical in by
  dsimp only
  let A₁ := sha256TwoLevelToLayer1Adv hKdfBound specOfPk hSigBound toMsg red adv
  obtain ⟨hA₁Qc, hA₁Qh⟩ := sha256TwoLevelToLayer1Adv_budgets hKdfBound specOfPk hSigBound toMsg red adv qH qR hb
  let nOut := qR + E + 1
  let nIn := qR + E + d * sched.totalTries + 256 * d + 4
  let eSha : ℝ≥0∞ := ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)
  let eL2 : ℝ≥0∞ :=
    (qR : ℝ≥0∞) / Fintype.card Bytes32 +
    ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / Fintype.card Bytes32 +
    ((qR + d * sched.totalTries + d : ℕ) : ℝ≥0∞) * red.bias
  let eL1 : ℝ≥0∞ := saltError qR E (Fintype.card (BitVec 256)) + (qR + 1) * α
  -- Step 1: Step-2 bound on `A₁`.
  have hstep2_A₁ :
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a₁ ← A₁ (c.base.pk k)
         let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
         let ss ← $ᵗ (Fin E → BitVec 256)
         let μs ← $ᵗ (Fin E → BitVec 32)
         let rows ← $ᵗ (Fin E → BitVec 32 → (Fin d → Scalar))}[
        let r := idealEpochs c act sched H k ss μs rows
        badHEpoch c H chal k a₁ r ∧ outcomeSaltFresh H chal a₁ r] ≤
      C * Γ * baseBound (qH + Qs) + baseBound qH := by
    have hsw :
        Pr{let H ← $ᵗ (X → V)
           let k ← c.base.keygen H
           let a₁ ← A₁ (c.base.pk k)
           let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
           let ss ← $ᵗ (Fin E → BitVec 256)
           let μs ← $ᵗ (Fin E → BitVec 32)
           let rows ← $ᵗ (Fin E → BitVec 32 → (Fin d → Scalar))}[
          let r := idealEpochs c act sched H k ss μs rows
          badHEpoch c H chal k a₁ r ∧ outcomeSaltFresh H chal a₁ r] =
        Pr{let H ← $ᵗ (X → V)
           let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
           let k ← c.base.keygen H
           let a₁ ← A₁ (c.base.pk k)
           let ss ← $ᵗ (Fin E → BitVec 256)
           let μs ← $ᵗ (Fin E → BitVec 32)
           let rows ← $ᵗ (Fin E → BitVec 32 → (Fin d → Scalar))}[
          let r := idealEpochs c act sched H k ss μs rows
          badHEpoch c H chal k a₁ r ∧ outcomeSaltFresh H chal a₁ r] := by
      refine prEvent_bind_congr' _ _ _ fun H => ?_
      symm
      have h := prEvent_swap ($ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar)))
        (do let k ← c.base.keygen H; let a₁ ← A₁ (c.base.pk k); pure (k, a₁))
        (fun chal ka => do
          let ss ← $ᵗ (Fin E → BitVec 256); let μs ← $ᵗ (Fin E → BitVec 32)
          let rows ← $ᵗ (Fin E → BitVec 32 → (Fin d → Scalar))
          let r := idealEpochs c act sched H ka.1 ss μs rows
          pure (badHEpoch c H chal ka.1 ka.2 r ∧ outcomeSaltFresh H chal ka.2 r))
      simpa only [prEvent_norm] using h
    rw [hsw]
    have h2 := step2_twoLevel c act sched B sim Γ C A₁ hact hsize hΓ hratio
    have hB1 := hbase (qH + Qs) (c.simReduction sim A₁) (c.simReduction_within sim A₁ qH Qs hA₁Qh hsimQ)
    have hB2 := hbase qH (c.botReduction A₁) (c.botReduction_within A₁ qH hA₁Qh)
    have hRHS : C * Γ * Malleable.advantage c.base (c.simReduction sim A₁) +
        Malleable.advantage c.base (c.botReduction A₁) ≤
        C * Γ * baseBound (qH + Qs) + baseBound qH :=
      add_le_add (mul_le_mul' le_rfl hB1) hB2
    refine (le_of_eq ?_).trans (le_trans h2 hRHS)
    refine prEvent_bind_congr' _ _ _ fun H =>
      (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
      prEvent_bind_congr' _ _ _ fun chal =>
      prEvent_bind_congr' _ _ _ fun k =>
      prEvent_bind_congr' _ _ _ fun a₁ =>
      (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
      prEvent_bind_congr' _ _ _ fun ss =>
      (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
      prEvent_bind_congr' _ _ _ fun μs =>
      SampleableType.prEvent_uniformSample_inst_irrel _ _ _
  -- Step 2: Fixed `(H, k, a)` bound: `sha256_to_singleRO_fixed` → `glueRO` → `layer2_fixed_bound_full` → `twoLevel_fixed_bound_checkChal`.
  classical
  have hfixed_a : ∀ H (k : K), GeneratedKey c H k →
      ∀ a ∈ support (adv (c.base.pk k)),
      let pk := c.base.pk k
      Pr{let R ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let seed ← $ᵗ Bytes32}[
        let chal := sha256dChal (by omega) (specOfPk pk) (hSigBound pk) toMsg red R
        let chk := checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R
        match a.run H R with
        | .output m ρ g => verifyWith c chk H chal pk m ρ g = true
        | .request m next =>
          let ss : Fin E → BitVec 256 := fun e =>
            bytes32EquivBitVec256 (R (toBoundedBytes (kdfSaltPreimage (seed, embedIdx e))
              (by rw [kdfSaltPreimage_length]; exact hKdfBound)))
          let μs : Fin E → BitVec 32 := fun e =>
            (bytes32MaskEquiv (R (toBoundedBytes (kdfMaskPreimage (seed, embedIdx e))
              (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1
          let rep := signTwoLevel c act sched H chal k m ss μs
          let out := (next rep).run H R
          out.1 ≠ m ∧ verifyWith c chk H chal pk out.1 out.2.1 out.2.2 = true] ≤
      Pr{let hPrev ← $ᵗ Bytes32
         let hSeq ← $ᵗ Bytes32
         let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let HmaskTail ← $ᵗ (Bytes32 × UInt64 → Fin 28 → UInt8)
         let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
         let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
         let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
         let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
         let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
         let ss ← $ᵗ (Fin E → BitVec 256)
         let μs ← $ᵗ (Fin E → BitVec 32)
         let rows ← $ᵗ (Fin E → BitVec 32 → (Fin d → Scalar))}[
        let ctx := (specOfPk pk).toContext hPrev hSeq
        let dom := (bip143TwoLevelDomain ctx hKdfBound
          (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) hPrev hSeq)).comapMsg toMsg
        let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
        let simA := simSha256Tree (by omega) (isKdfTwoLevel hKdfBound) isSig
          (prevoutsPre (specOfPk pk) (by omega)) (sequencePre (specOfPk pk) (by omega)) R_in hPrev hSeq a
        let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
          (singleToLayer2Tree dom Haux HmaskTail simA)
        let r := idealEpochs c act sched H k ss μs rows
        badHEpoch c H chal k t r ∧ outcomeSaltFresh H chal t r] + (eL1 + eL2 + eSha) := by
    intro H k hk a ha pk
    obtain ⟨hH, hR⟩ := hb pk a ha
    let spec := specOfPk pk
    let p_prev : BoundedBytes maxLen := prevoutsPre spec (by omega)
    let p_seq : BoundedBytes maxLen := sequencePre spec (by omega)
    have hKdfNot32 : ∀ p, isKdfTwoLevel hKdfBound p → p.1.val ≠ 32 := fun p h => by
      have hl := isKdfTwoLevel_len hKdfBound h; omega
    -- Substep 2a: Swap `seed` outside `R`, apply `sha256_to_singleRO_fixed` pointwise in `seed`, swap `seed` inside `(hPrev, hSeq, R_in)`.
    have hsha :
        Pr{let R ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let seed ← $ᵗ Bytes32}[
          let chal := sha256dChal (by omega) spec (hSigBound pk) toMsg red R
          let chk := checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R
          match a.run H R with
          | .output m ρ g => verifyWith c chk H chal pk m ρ g = true
          | .request m next =>
            let ss : Fin E → BitVec 256 := fun e =>
              bytes32EquivBitVec256 (R (toBoundedBytes (kdfSaltPreimage (seed, embedIdx e))
                (by rw [kdfSaltPreimage_length]; exact hKdfBound)))
            let μs : Fin E → BitVec 32 := fun e =>
              (bytes32MaskEquiv (R (toBoundedBytes (kdfMaskPreimage (seed, embedIdx e))
                (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1
            let rep := signTwoLevel c act sched H chal k m ss μs
            let out := (next rep).run H R
            out.1 ≠ m ∧ verifyWith c chk H chal pk out.1 out.2.1 out.2.2 = true] ≤
        Pr{let hPrev ← $ᵗ Bytes32
           let hSeq ← $ᵗ Bytes32
           let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let seed ← $ᵗ Bytes32}[
          let ctx := spec.toContext hPrev hSeq
          let dom := (bip143TwoLevelDomain ctx hKdfBound
            (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
          let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
          let simA := simSha256Tree (by omega) (isKdfTwoLevel hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
          let chal := singleROChal dom.encOut dom.encSig red RO
          let tr1 := traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
            (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
          let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
            checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
              hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
          match simA.run H RO with
          | .output m ρ g =>
            verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
          | .request m next =>
            let ss : Fin E → BitVec 256 := fun e => dom.saltEquiv (RO (dom.encKdfSalt (seed, embedIdx e)))
            let μs : Fin E → BitVec 32 := fun e => dom.maskProj (RO (dom.encKdfMask (seed, embedIdx e)))
            let rep := signTwoLevel c act sched H chal k m ss μs
            let out := (next rep).run H RO
            let tr2 := match tr1.1 with
              | .output _ _ _ => tr1.2.1
              | .request _ next0 =>
                (traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
                  (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
            out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true] +
        eSha := by
      rw [pr_swap ($ᵗ (BoundedBytes maxLen → Bytes32)) ($ᵗ Bytes32)]
      have hswapR :
          Pr{let seed ← $ᵗ Bytes32
             let hPrev ← $ᵗ Bytes32
             let hSeq ← $ᵗ Bytes32
             let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)}[
            let ctx := spec.toContext hPrev hSeq
            let dom := (bip143TwoLevelDomain ctx hKdfBound
              (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
            let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
            let simA := simSha256Tree (by omega) (isKdfTwoLevel hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
            let chal := singleROChal dom.encOut dom.encSig red RO
            let tr1 := traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
              (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
            let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
              checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
                hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
            match simA.run H RO with
            | .output m ρ g =>
              verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
            | .request m next =>
              let ss : Fin E → BitVec 256 := fun e => dom.saltEquiv (RO (dom.encKdfSalt (seed, embedIdx e)))
              let μs : Fin E → BitVec 32 := fun e => dom.maskProj (RO (dom.encKdfMask (seed, embedIdx e)))
              let rep := signTwoLevel c act sched H chal k m ss μs
              let out := (next rep).run H RO
              let tr2 := match tr1.1 with
                | .output _ _ _ => tr1.2.1
                | .request _ next0 =>
                  (traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
                    (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
              out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true] =
          Pr{let hPrev ← $ᵗ Bytes32
             let hSeq ← $ᵗ Bytes32
             let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let seed ← $ᵗ Bytes32}[
            let ctx := spec.toContext hPrev hSeq
            let dom := (bip143TwoLevelDomain ctx hKdfBound
              (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
            let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
            let simA := simSha256Tree (by omega) (isKdfTwoLevel hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
            let chal := singleROChal dom.encOut dom.encSig red RO
            let tr1 := traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
              (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
            let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
              checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
                hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
            match simA.run H RO with
            | .output m ρ g =>
              verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
            | .request m next =>
              let ss : Fin E → BitVec 256 := fun e => dom.saltEquiv (RO (dom.encKdfSalt (seed, embedIdx e)))
              let μs : Fin E → BitVec 32 := fun e => dom.maskProj (RO (dom.encKdfMask (seed, embedIdx e)))
              let rep := signTwoLevel c act sched H chal k m ss μs
              let out := (next rep).run H RO
              let tr2 := match tr1.1 with
                | .output _ _ _ => tr1.2.1
                | .request _ next0 =>
                  (traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
                    (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
              out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true] := by
        rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ Bytes32)]
        refine prEvent_bind_congr' _ _ _ fun hPrev => ?_
        rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ Bytes32)]
        refine prEvent_bind_congr' _ _ _ fun hSeq => ?_
        rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ (BoundedBytes maxLen → Bytes32))]
        refine prEvent_bind_congr' _ _ _ fun R_in => ?_
        rw [pr_swap ($ᵗ Bytes32) ($ᵗ (BoundedBytes maxLen → Bytes32))]
      rw [← hswapR]
      refine prEvent_bind_le_add ($ᵗ Bytes32) _ _ eSha fun seed _ => ?_
      have hsha0 := sha256_to_singleRO_fixed (by omega) c (twoLevelSpec c act sched)
        (isKdfTwoLevel hKdfBound) (fun _ => False) spec (hHashType pk) (hSigBound pk) toMsg
        (twoLevel_prev_not_kdf hKdfBound spec) (twoLevel_seq_not_kdf hKdfBound spec)
        (twoLevel_out_not_kdf hKdfBound toMsg) (twoLevel_sig_not_kdf hKdfBound spec (hSigBound pk))
        (twoLevel_singlePre_not_kdf hKdfBound toMsg) red checkOfNonAll changedMessageRule
        (fun R e => bytes32EquivBitVec256 (R (toBoundedBytes (kdfSaltPreimage (seed, embedIdx e))
          (by rw [kdfSaltPreimage_length]; exact hKdfBound))))
        (fun R e => (bytes32MaskEquiv (R (toBoundedBytes (kdfMaskPreimage (seed, embedIdx e))
          (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1)
        (fun R_kdf R₁ R_out => funext fun e => congrArg bytes32EquivBitVec256
          (combine3_kdf (isKdfTwoLevel hKdfBound) R_kdf R₁ R_out _
            (by simp [toBoundedBytes, kdfSaltPreimage_length]) (Or.inl ⟨(seed, embedIdx e), rfl⟩)))
        (fun R_kdf R₁ R_out => funext fun e => congrArg (fun b => (bytes32MaskEquiv b).1)
          (combine3_kdf (isKdfTwoLevel hKdfBound) R_kdf R₁ R_out _
            (by simp [toBoundedBytes, kdfMaskPreimage_length]) (Or.inr ⟨(seed, embedIdx e), rfl⟩)))
        H k a qR hR
      refine (le_of_eq ?_).trans (hsha0.trans (add_le_add (le_of_eq ?_) le_rfl))
      · exact prEvent_iff _ _ _ fun R => by
          have hchkEq : ∀ l z g,
              checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R pk l z g =
              checkOfNonAll (fun i v => bip143NonAllSha256dDigest (by omega) (spec.toContextWithR (by omega) R)
                (bip143EncodeSig_toContext_le spec (hSigBound pk) _ _) R (toMsg l.1) l.2.1 l.2.2 i v) pk z g := by
            intro l z g; rfl
          dsimp only [twoLevelSpec, changedMessageRule]
          cases a.run H R with
          | output m ρ g =>
            simp only [verifyWith, hchkEq]; rfl
          | request m next =>
            refine and_congr_right fun _ => ?_
            simp only [verifyWith, hchkEq]; rfl
      · refine prEvent_bind_congr' _ _ _ fun hPrev =>
          prEvent_bind_congr' _ _ _ fun hSeq =>
          prEvent_bind_congr' _ _ _ fun R_in =>
          prEvent_iff _ _ _ fun RO => ?_
        let ctx := spec.toContext hPrev hSeq
        let dom := (bip143TwoLevelDomain ctx hKdfBound
          (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
        let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
        let tr1 := traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
          (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
        have hrunF := simSha256Strat_run_eq_trace (by omega) (isKdfTwoLevel hKdfBound) (fun _ => False)
          toMsg p_prev p_seq H R_in RO hPrev hSeq
          (fun mv cache => match mv with
            | SingleROMove.output m ρ g => .done (SingleROMove.output m ρ g)
            | SingleROMove.request m next => .done (SingleROMove.request m fun rep =>
                simSha256Strat (by omega) (isKdfTwoLevel hKdfBound) (fun _ => False) p_prev p_seq R_in hPrev hSeq
                  (fun o _ => .done o) cache (next rep)))
          [] [] a
        have hrunD := simSha256Strat_run_eq_trace (by omega) (isKdfTwoLevel hKdfBound) isSig
          toMsg p_prev p_seq H R_in RO hPrev hSeq
          (fun mv cache => match mv with
            | SingleROMove.output m ρ g => .done (SingleROMove.output m ρ g)
            | SingleROMove.request m next => .done (SingleROMove.request m fun rep =>
                simSha256Strat (by omega) (isKdfTwoLevel hKdfBound) isSig p_prev p_seq R_in hPrev hSeq
                  (fun o _ => .done o) cache (next rep)))
          [] [] a
        dsimp only [simSha256Tree]
        rw [hrunF, hrunD]
        dsimp only [twoLevelSpec, changedMessageRule, singleROChal,
          bip143TwoLevelDomain, SingleRODomain.comapMsg, SingleRODomain.maskProj, pk]
        cases hmv : (traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
            (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a).1 with
        | output m ρ g => dsimp only [SingleROStrategy.run, singleROChal]; rfl
        | request m next0 =>
          dsimp only [SingleROStrategy.run, singleROChal]
          let chalR : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar) := fun l i =>
            red.reduce (bytes32EquivFin256 (RO (encSigB spec (hSigBound pk) hPrev hSeq i
              (RO (encOutB toMsg l.1 l.2.1)) l.2.2)))
          let ssR : Fin E → BitVec 256 := fun e =>
            bytes32EquivBitVec256 (RO (toBoundedBytes (kdfSaltPreimage (seed, embedIdx e))
              (by rw [kdfSaltPreimage_length]; exact hKdfBound)))
          let μsR : Fin E → BitVec 32 := fun e =>
            (bytes32MaskEquiv (RO (toBoundedBytes (kdfMaskPreimage (seed, embedIdx e))
              (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1
          let repR := signTwoLevel c act sched H chalR k m ssR μsR
          have h2F := simSha256Strat_run_eq_trace (by omega) (isKdfTwoLevel hKdfBound) (fun _ => False)
            toMsg p_prev p_seq H R_in RO hPrev hSeq (fun o _ => .done o) tr1.2.1 tr1.2.2 (next0 repR)
          have h2D := simSha256Strat_run_eq_trace (by omega) (isKdfTwoLevel hKdfBound) isSig
            toMsg p_prev p_seq H R_in RO hPrev hSeq (fun o _ => .done o) tr1.2.1 tr1.2.2 (next0 repR)
          have h2Eq : (simSha256Strat (by omega) (isKdfTwoLevel hKdfBound) (fun _ => False) p_prev p_seq R_in hPrev hSeq
                (fun o _ => .done o) tr1.2.1 (next0 repR)).run H RO =
              (simSha256Strat (by omega) (isKdfTwoLevel hKdfBound) isSig p_prev p_seq R_in hPrev hSeq
                (fun o _ => .done o) tr1.2.1 (next0 repR)).run H RO := h2F.trans h2D.symm
          dsimp only [tr1, repR, chalR, ssR, μsR, encOutB, encSigB] at h2Eq ⊢
          rw [h2Eq]
          rfl
    -- Substep 2b: Bound each fixed `(hPrev, hSeq, R_in)` via `glueRO` → `layer2_fixed_bound_full` → `twoLevel_fixed_bound_checkChal`.
    have hinner : ∀ hPrev hSeq (R_in : BoundedBytes maxLen → Bytes32),
        Pr{let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let seed ← $ᵗ Bytes32}[
          let ctx := spec.toContext hPrev hSeq
          let dom := (bip143TwoLevelDomain ctx hKdfBound
            (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
          let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
          let simA := simSha256Tree (by omega) (isKdfTwoLevel hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
          let chal := singleROChal dom.encOut dom.encSig red RO
          let tr1 := traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
            (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
          let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
            checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
              hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
          match simA.run H RO with
          | .output m ρ g =>
            verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
          | .request m next =>
            let ss : Fin E → BitVec 256 := fun e => dom.saltEquiv (RO (dom.encKdfSalt (seed, embedIdx e)))
            let μs : Fin E → BitVec 32 := fun e => dom.maskProj (RO (dom.encKdfMask (seed, embedIdx e)))
            let rep := signTwoLevel c act sched H chal k m ss μs
            let out := (next rep).run H RO
            let tr2 := match tr1.1 with
              | .output _ _ _ => tr1.2.1
              | .request _ next0 =>
                (traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
                  (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
            out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true] ≤
        Pr{let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let HmaskTail ← $ᵗ (Bytes32 × UInt64 → Fin 28 → UInt8)
           let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
           let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
           let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
           let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
           let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
           let ss ← $ᵗ (Fin E → BitVec 256)
           let μs ← $ᵗ (Fin E → BitVec 32)
           let rows ← $ᵗ (Fin E → BitVec 32 → (Fin d → Scalar))}[
          let ctx := spec.toContext hPrev hSeq
          let dom := (bip143TwoLevelDomain ctx hKdfBound
            (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
          let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
          let simA := simSha256Tree (by omega) (isKdfTwoLevel hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
          let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
            (singleToLayer2Tree dom Haux HmaskTail simA)
          let r := idealEpochs c act sched H k ss μs rows
          badHEpoch c H chal k t r ∧ outcomeSaltFresh H chal t r] + (eL1 + eL2) := by
      intro hPrev hSeq R_in
      let ctx := spec.toContext hPrev hSeq
      let dom := (bip143TwoLevelDomain ctx hKdfBound
        (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
      have hd : dom.RoleDisjoint :=
        SingleRODomain.comapMsg_roleDisjoint _ toMsg
          (bip143TwoLevelDomain_roleDisjoint ctx hKdfBound
            (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq) (hSeqNonZero pk))
      let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
      let simA := simSha256Tree (by omega) (isKdfTwoLevel hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
      -- Partition `RO` via `prEvent_singleRO_eq_glueRO`.
      have hpart :
          Pr{let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let seed ← $ᵗ Bytes32}[
            let chal := singleROChal dom.encOut dom.encSig red RO
            let tr1 := traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
              (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
            let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
              checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
                hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
            match simA.run H RO with
            | .output m ρ g =>
              verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
            | .request m next =>
              let ss : Fin E → BitVec 256 := fun e => dom.saltEquiv (RO (dom.encKdfSalt (seed, embedIdx e)))
              let μs : Fin E → BitVec 32 := fun e => dom.maskProj (RO (dom.encKdfMask (seed, embedIdx e)))
              let rep := signTwoLevel c act sched H chal k m ss μs
              let out := (next rep).run H RO
              let tr2 := match tr1.1 with
                | .output _ _ _ => tr1.2.1
                | .request _ next0 =>
                  (traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
                    (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
              out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true] =
          Pr{let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let HmaskTail ← $ᵗ (Bytes32 × UInt64 → Fin 28 → UInt8)
             let rest ← $ᵗ ((Bytes32 × UInt64 → BitVec 256) × (Bytes32 × UInt64 → BitVec 32) ×
                            (BoundedBytes maxLen → Bytes32) × (BoundedBytes maxLen → Fin (2 ^ 256)) × Bytes32)}[
            let mp := modeTwoLevel (X := X) (V := V) spec hKdfBound (hSigBound pk) (hSeqNonZero pk) toMsg hPrev hSeq Haux HmaskTail
            let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
              { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1, Hsig := rest.2.2.2.1 }
            let aL2 := singleToLayer2Tree dom Haux HmaskTail simA
            let chal := layer2Chal dom.toLayer2Encoding red o.Hout o.Hsig
            match aL2.run o with
            | .output m ρ g =>
              verifyWith c (checkSigOfMode (by omega) (isKdfTwoLevel hKdfBound) spec (hSigBound pk)
                dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
                o.HkdfSalt o.HkdfMask o.Hout o.Hsig none) o.H chal pk m ρ g = true
            | .request m next =>
              let ss : Fin E → BitVec 256 := fun e => o.HkdfSalt (rest.2.2.2.2, embedIdx e)
              let μs : Fin E → BitVec 32 := fun e => o.HkdfMask (rest.2.2.2.2, embedIdx e)
              let rep := (twoLevelSpec c act sched).sign o.H chal k m ss μs
              let out := (next rep).run o
              changedMessageRule m rep out ∧
                verifyWith c (checkSigOfMode (by omega) (isKdfTwoLevel hKdfBound) spec (hSigBound pk)
                  dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
                  o.HkdfSalt o.HkdfMask o.Hout o.Hsig rep) o.H chal pk out.1 out.2.1 out.2.2 = true] := by
        rw [pr_swap ($ᵗ (BoundedBytes maxLen → Bytes32)) ($ᵗ Bytes32)]
        have h1 : ∀ seed : Bytes32,
            Pr{let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)}[
              let chal := singleROChal dom.encOut dom.encSig red RO
              let tr1 := traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
                (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
              let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
                checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
                  hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
              match simA.run H RO with
              | .output m ρ g =>
                verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
              | .request m next =>
                let ss : Fin E → BitVec 256 := fun e => dom.saltEquiv (RO (dom.encKdfSalt (seed, embedIdx e)))
                let μs : Fin E → BitVec 32 := fun e => dom.maskProj (RO (dom.encKdfMask (seed, embedIdx e)))
                let rep := signTwoLevel c act sched H chal k m ss μs
                let out := (next rep).run H RO
                let tr2 := match tr1.1 with
                  | .output _ _ _ => tr1.2.1
                  | .request _ next0 =>
                    (traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
                      (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
                out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true] =
            Pr{let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
               let HmaskTail ← $ᵗ (Bytes32 × UInt64 → Fin 28 → UInt8)
               let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
               let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
               let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
               let Hsig ← $ᵗ (BoundedBytes maxLen → Fin (2 ^ 256))}[
              let mp := modeTwoLevel (X := X) (V := V) spec hKdfBound (hSigBound pk) (hSeqNonZero pk) toMsg hPrev hSeq Haux HmaskTail
              let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
                { H, HkdfSalt, HkdfMask, Hout, Hsig }
              let aL2 := singleToLayer2Tree dom Haux HmaskTail simA
              let chal := layer2Chal dom.toLayer2Encoding red o.Hout o.Hsig
              match aL2.run o with
              | .output m ρ g =>
                verifyWith c (checkSigOfMode (by omega) (isKdfTwoLevel hKdfBound) spec (hSigBound pk)
                  dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
                  o.HkdfSalt o.HkdfMask o.Hout o.Hsig none) o.H chal pk m ρ g = true
              | .request m next =>
                let ss : Fin E → BitVec 256 := fun e => o.HkdfSalt (seed, embedIdx e)
                let μs : Fin E → BitVec 32 := fun e => o.HkdfMask (seed, embedIdx e)
                let rep := (twoLevelSpec c act sched).sign o.H chal k m ss μs
                let out := (next rep).run o
                changedMessageRule m rep out ∧
                  verifyWith c (checkSigOfMode (by omega) (isKdfTwoLevel hKdfBound) spec (hSigBound pk)
                    dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
                    o.HkdfSalt o.HkdfMask o.Hout o.Hsig rep) o.H chal pk out.1 out.2.1 out.2.2 = true] := by
          intro seed
          let P_RO (RO : BoundedBytes maxLen → Bytes32) : Prop :=
            let chal := singleROChal dom.encOut dom.encSig red RO
            let tr1 := traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
              (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
            let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
              checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
                hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
            match simA.run H RO with
            | .output m ρ g =>
              verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
            | .request m next =>
              let ss : Fin E → BitVec 256 := fun e => dom.saltEquiv (RO (dom.encKdfSalt (seed, embedIdx e)))
              let μs : Fin E → BitVec 32 := fun e => dom.maskProj (RO (dom.encKdfMask (seed, embedIdx e)))
              let rep := signTwoLevel c act sched H chal k m ss μs
              let out := (next rep).run H RO
              let tr2 := match tr1.1 with
                | .output _ _ _ => tr1.2.1
                | .request _ next0 =>
                  (traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
                    (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
              out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true
          refine (SampleableType.prEvent_uniformSample_inst_irrel _ _ P_RO).trans
            ((prEvent_singleRO_eq_glueRO dom hd P_RO).trans ?_)
          refine (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun Haux =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun HmaskTail =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun HkdfSalt =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun HkdfMask =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun Hout =>
            (SampleableType.prEvent_uniformSample_inst_irrel _ _ _).trans <|
            prEvent_iff _ _ _ fun Hsig => ?_
          dsimp only [P_RO]
          let RO := glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux
          let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
            { H, HkdfSalt, HkdfMask, Hout, Hsig }
          have hchal_eq : singleROChal dom.encOut dom.encSig red RO =
              layer2Chal dom.toLayer2Encoding red Hout Hsig := by
            funext l i
            simp only [singleROChal, layer2Chal, SingleRODomain.toLayer2Encoding, RO]
            rw [glueRO_encOut dom hd, glueRO_encSig dom hd]; simp
          have hss_eq : (fun e => dom.saltEquiv (RO (dom.encKdfSalt (seed, embedIdx e)))) =
              fun e => HkdfSalt (seed, embedIdx e) := by
            funext e; dsimp only [RO]; rw [glueRO_encKdfSalt dom hd]; simp
          have hμs_eq : (fun e => dom.maskProj (RO (dom.encKdfMask (seed, embedIdx e)))) =
              fun e => HkdfMask (seed, embedIdx e) := by
            funext e; dsimp only [RO, SingleRODomain.maskProj]; rw [glueRO_encKdfMask dom hd]; simp
          have hrun1 : (singleToLayer2Tree dom Haux HmaskTail simA).run o =
              match simA.run H RO with
              | SingleROMove.output m ρ g => Layer2Move.output m ρ g
              | SingleROMove.request m next => Layer2Move.request m fun rep => singleToLayer2Strat dom Haux HmaskTail id (next rep) := by
            have h := singleToLayer2Strat_run dom H HkdfSalt HkdfMask HmaskTail Hout Hsig Haux
              (fun mv => match mv with
                | SingleROMove.output m ρ g => Layer2Move.output m ρ g
                | SingleROMove.request m next => Layer2Move.request m fun rep => singleToLayer2Strat dom Haux HmaskTail id (next rep))
              simA
            have heqTree : singleToLayer2Tree dom Haux HmaskTail simA =
                singleToLayer2Strat dom Haux HmaskTail
                  (fun mv => match mv with
                    | SingleROMove.output m ρ g => Layer2Move.output m ρ g
                    | SingleROMove.request m next => Layer2Move.request m fun rep => singleToLayer2Strat dom Haux HmaskTail id (next rep))
                  simA := by
              unfold singleToLayer2Tree; congr 1; funext mv; cases mv <;> rfl
            rw [heqTree]; exact h
          let tr1 := traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
            (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
          have htr1_run := simSha256Strat_run_eq_trace (by omega) (isKdfTwoLevel hKdfBound) isSig
            toMsg p_prev p_seq H R_in RO hPrev hSeq
            (fun mv cache => match mv with
              | SingleROMove.output m ρ g => .done (SingleROMove.output m ρ g)
              | SingleROMove.request m next => .done (SingleROMove.request m fun rep =>
                  simSha256Strat (by omega) (isKdfTwoLevel hKdfBound) isSig p_prev p_seq R_in hPrev hSeq
                    (fun o _ => .done o) cache (next rep)))
            [] [] a
          have hchkNonAll : ∀ cPre m' (ρ' : BitVec 256 × BitVec 32) z' g',
              checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
                hPrev hSeq cPre toMsg m' ρ'.1 ρ'.2 i v) pk z' g' =
              checkOfNonAll (fun i v => if v = 1 then 0 else bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
                hPrev hSeq cPre toMsg m' ρ'.1 ρ'.2 i v) pk z' g' := fun cPre m' ρ' z' g' =>
            hcheckNonAllOnly _ _ pk z' g' fun i v hv => by rw [ite_eq_right hv]
          dsimp only [twoLevelSpec, changedMessageRule]
          rw [hchal_eq, hrun1]
          dsimp only [simA, simSha256Tree]
          rw [htr1_run]
          cases hmv : (traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
              (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a).1 with
          | output m ρ g =>
            dsimp only [SingleROStrategy.run, verifyWith, checkSigOfMode, modeTwoLevel]
            dsimp only [RO] at hmv hchkNonAll ⊢
            rw [hmv]
            dsimp only [SingleROStrategy.run]
            rw [hchkNonAll]
          | request m next0 =>
            dsimp only [RO] at hmv hchkNonAll ⊢
            rw [hmv]
            dsimp only [SingleROStrategy.run]
            have hss_eq' : (fun e => dom.saltEquiv (glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux (dom.encKdfSalt (seed, embedIdx e)))) =
                fun e => HkdfSalt (seed, embedIdx e) := hss_eq
            have hμs_eq' : (fun e => dom.maskProj (glueRO dom HkdfSalt HkdfMask HmaskTail Hout Hsig Haux (dom.encKdfMask (seed, embedIdx e)))) =
                fun e => HkdfMask (seed, embedIdx e) := hμs_eq
            rw [hss_eq', hμs_eq']
            let rep2 := signTwoLevel c act sched H (layer2Chal dom.toLayer2Encoding red Hout Hsig) k m
              (fun e => HkdfSalt (seed, embedIdx e)) (fun e => HkdfMask (seed, embedIdx e))
            have hrun2 := singleToLayer2Strat_run dom H HkdfSalt HkdfMask HmaskTail Hout Hsig Haux id
              (simSha256Strat (by omega) (isKdfTwoLevel hKdfBound) isSig p_prev p_seq R_in hPrev hSeq
                (fun o _ => .done o) tr1.2.1 (next0 rep2))
            dsimp only [id, tr1, RO] at hrun2
            rw [hrun2]
            refine and_congr_right fun _ => ?_
            dsimp only [verifyWith, checkSigOfMode, modeTwoLevel]
            rw [hmv]
            dsimp only
            rw [hchkNonAll]
        rw [prEvent_bind_congr' ($ᵗ Bytes32) _ _ h1]
        rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ (BoundedBytes maxLen → Bytes32))]
        refine prEvent_bind_congr' _ _ _ fun Haux => ?_
        rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ (Bytes32 × UInt64 → Fin 28 → UInt8))]
        refine prEvent_bind_congr' _ _ _ fun HmaskTail => ?_
        rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ (Bytes32 × UInt64 → BitVec 256))]
        symm; rw [SampleableType.prEvent_uniformSample_prod]
        refine prEvent_bind_congr' _ _ _ fun HkdfSalt => ?_
        symm; rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ (Bytes32 × UInt64 → BitVec 32))]
        symm; rw [SampleableType.prEvent_uniformSample_prod]
        refine prEvent_bind_congr' _ _ _ fun HkdfMask => ?_
        symm; rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ (BoundedBytes maxLen → Bytes32))]
        symm; rw [SampleableType.prEvent_uniformSample_prod]
        refine prEvent_bind_congr' _ _ _ fun Hout => ?_
        symm; rw [pr_swap ($ᵗ Bytes32) ($ᵗ (BoundedBytes maxLen → Fin (2 ^ 256)))]
        symm; rw [SampleableType.prEvent_uniformSample_prod]
      rw [hpart]
      refine prEvent_bind_le_add ($ᵗ (BoundedBytes maxLen → Bytes32)) _ _ (eL1 + eL2) fun Haux _ => ?_
      refine prEvent_bind_le_add ($ᵗ (Bytes32 × UInt64 → Fin 28 → UInt8)) _ _ (eL1 + eL2) fun HmaskTail _ => ?_
      let mp := modeTwoLevel (X := X) (V := V) spec hKdfBound (hSigBound pk) (hSeqNonZero pk) toMsg hPrev hSeq Haux HmaskTail
      have hsimB := simSha256Tree_budgets (by omega) (isKdfTwoLevel hKdfBound) isSig hKdfNot32
        p_prev p_seq R_in hPrev hSeq a qH qR hH hR
      have hL2b := singleToLayer2Tree_budgets dom Haux HmaskTail simA ⟨qH, qR, qR, qR⟩
        (hsimB (fun _ => True)).1 (hsimB dom.isKdf).2.2 (hsimB dom.isOut).2.2 (hsimB dom.isSig).2.2
      have hOutNot32 : ∀ ms, (dom.toLayer2Encoding.encodeOut ms).1.val ≠ 32 := fun ms => by
        have := encOutB_len_ge toMsg ms.1 ms.2
        change (encOutB toMsg ms.1 ms.2).1.val ≠ 32; omega
      have hSigNot32 : ∀ x, (dom.toLayer2Encoding.encodeSig x).1.val ≠ 32 := fun x => by
        have := generalSigB_len_ge spec (hSigBound pk) hPrev hSeq x.1 x.2.1 x.2.2 1
        rw [generalSigB_one spec (hHashType pk)] at this
        change (encSigB spec (hSigBound pk) hPrev hSeq x.1 x.2.1 x.2.2).1.val ≠ 32; omega
      have htreeEq_mp : mp.toL2 (fun
          | SingleROMove.output m ρ g => Layer2Move.output m ρ g
          | SingleROMove.request m next => Layer2Move.request m fun rep => mp.toL2 id (next rep)) simA =
          singleToLayer2Tree dom Haux HmaskTail simA := by
        unfold singleToLayer2Tree mp modeTwoLevel; dsimp only; congr 1; funext mv; cases mv <;> rfl
      have hstepB := layer2_fixed_bound_full c dom.toLayer2Encoding red hd.2.2.1 hd.2.2.2.1
        (checkSigOfMode (by omega) (isKdfTwoLevel hKdfBound) spec (hSigBound pk) dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a)
        (checkL1OfMode (by omega) (isKdfTwoLevel hKdfBound) spec (hSigBound pk) dom.toLayer2Encoding red toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a)
        changedMessageRule (twoLevelSpec c act sched) embedIdx ⟨qH, qR, qR, qR⟩ H k
        (singleToLayer2Tree dom Haux HmaskTail simA) hL2b.2.1 hL2b.2.2.1 hL2b.2.2.2
        (fun Hs Hm Ho sd Hg1 Hg2 => by
          have h := checkSigOfMode_congr_hsig (by omega) c (twoLevelSpec c act sched) embedIdx
            (isKdfTwoLevel hKdfBound) spec (hHashType pk) (hSigBound pk) dom.toLayer2Encoding red toMsg p_prev p_seq
            checkOfNonAll H k R_in Haux mp hPrev hSeq (fun _ _ => rfl) (fun _ _ _ => rfl) (hSeqNonZero pk)
            hKdfNot32 hOutNot32 hSigNot32 (fun ms x => hd.2.2.2.2.2.2.2.2.2 ms x)
            (twoLevel_out_not_kdf hKdfBound toMsg) (twoLevel_sig_not_kdf hKdfBound spec (hSigBound pk))
            (twoLevel_singlePre_not_kdf hKdfBound toMsg) hmSpk a Hs Hm Ho sd Hg1 Hg2
          dsimp only at h
          have htreeEq' : mp.toL2 (fun
              | SingleROMove.output m ρ g => Layer2Move.output m ρ g
              | SingleROMove.request m next => Layer2Move.request m fun rep => mp.toL2 id (next rep))
              (simSha256Tree (by omega) (isKdfTwoLevel hKdfBound)
                (fun p => ∃ x, dom.toLayer2Encoding.encodeSig x = p) p_prev p_seq R_in hPrev hSeq a) =
              singleToLayer2Tree dom Haux HmaskTail simA := htreeEq_mp
          rw [htreeEq'] at h
          dsimp only
          cases htr : Layer2Strategy.trace { H := H, HkdfSalt := Hs, HkdfMask := Hm, Hout := Ho, Hsig := Hg1 } []
              (singleToLayer2Tree dom Haux HmaskTail simA) with
          | mk mv rest =>
            rw [htr] at h
            cases mv <;> exact h)
        (fun Hs Hs1 Hm Hm1 Ho Hf Hsg Hsg1 ch sd => by
          have h := checkSigOfMode_match_checkL1 (by omega) c (twoLevelSpec c act sched) embedIdx
            (isKdfTwoLevel hKdfBound) spec (hHashType pk) (hSigBound pk) dom.toLayer2Encoding red toMsg p_prev p_seq
            checkOfNonAll H k R_in Haux mp hPrev hSeq (fun _ _ => rfl) (fun _ _ _ => rfl) (hSeqNonZero pk)
            hKdfNot32 hOutNot32 hSigNot32 (fun ms x => hd.2.2.2.2.2.2.2.2.2 ms x)
            (twoLevel_out_not_kdf hKdfBound toMsg) (twoLevel_sig_not_kdf hKdfBound spec (hSigBound pk))
            (twoLevel_singlePre_not_kdf hKdfBound toMsg) hmSpk a Hs Hs1 Hm Hm1 Ho Hf Hsg Hsg1 ch sd
          dsimp only at h
          have htreeEq' : mp.toL2 (fun
              | SingleROMove.output m ρ g => Layer2Move.output m ρ g
              | SingleROMove.request m next => Layer2Move.request m fun rep => mp.toL2 id (next rep))
              (simSha256Tree (by omega) (isKdfTwoLevel hKdfBound)
                (fun p => ∃ x, dom.toLayer2Encoding.encodeSig x = p) p_prev p_seq R_in hPrev hSeq a) =
              singleToLayer2Tree dom Haux HmaskTail simA := htreeEq_mp
          rw [htreeEq'] at h
          dsimp only
          intro h1 h2 h3 h4 h5
          specialize h h1 h2 h3 h4 h5
          cases hrun : Layer2Strategy.run { H := H, HkdfSalt := Hs, HkdfMask := Hm, Hout := Ho, Hsig := fun sp => red.lift (Hf sp) (Hsg sp) }
              (singleToLayer2Tree dom Haux HmaskTail simA) with
          | output m ρ g => rw [hrun] at h; exact h
          | request m next => rw [hrun] at h; exact h)
      have hstepC :
          Pr{let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
             let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
             let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
             let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
             let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
             let ss ← $ᵗ (Fin E → BitVec 256)
             let μs ← $ᵗ (Fin E → BitVec 32)}[
            let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleToLayer2Tree dom Haux HmaskTail simA)
            let chkL := checkL1OfMode (by omega) (isKdfTwoLevel hKdfBound) spec (hSigBound pk) dom.toLayer2Encoding red
              toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a HkdfSalt HkdfMask Hout Hfib HsigS
            match t.run H chal with
            | .output m ρ g => verifyWith c (chkL chal none) H chal pk m ρ g = true
            | .request m next =>
              let rep := (twoLevelSpec c act sched).sign H chal k m ss μs
              let out := (next rep).run H chal
              changedMessageRule m rep out ∧ verifyWith c (chkL chal rep) H chal pk out.1 out.2.1 out.2.2 = true] ≤
          Pr{let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
             let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
             let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
             let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
             let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
             let ss ← $ᵗ (Fin E → BitVec 256)
             let μs ← $ᵗ (Fin E → BitVec 32)
             let rows ← $ᵗ (Fin E → BitVec 32 → (Fin d → Scalar))}[
            let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleToLayer2Tree dom Haux HmaskTail simA)
            let r := idealEpochs c act sched H k ss μs rows
            badHEpoch c H chal k t r ∧ outcomeSaltFresh H chal t r] + eL1 := by
        refine prEvent_bind_le_add _ _ _ eL1 fun HkdfSalt _ =>
          prEvent_bind_le_add _ _ _ eL1 fun HkdfMask _ =>
          prEvent_bind_le_add _ _ _ eL1 fun Hout _ =>
          prEvent_bind_le_add _ _ _ eL1 fun Hfib _ =>
          prEvent_bind_le_add _ _ _ eL1 fun HsigS _ => ?_
        let chkStep3 : Option (EpochWin (BitVec 256) (BitVec 32) (Fin d → Scalar) G sched) →
            (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar)) →
            P → M × (BitVec 256 × BitVec 32) → (Fin d → Scalar) → G → Bool := fun r chal pk' l z g =>
          let vc := vcacheStep3 (by omega) (isKdfTwoLevel hKdfBound) dom.toLayer2Encoding red toMsg p_prev p_seq
            H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq a
            (fun ch m r' => patchEpoch ch m r') EpochWin.pub r chal l
          checkOfNonAll (bip143NonAllValDigest (by omega) spec (hSigBound pk) dom.toLayer2Encoding p_prev p_seq
            R_in Hout Haux hPrev hSeq vc toMsg l.1 l.2.1 l.2.2) pk' z g
        have hwithin : (translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
            (singleToLayer2Tree dom Haux HmaskTail simA)).Within qR :=
          translateTree_within _ _ _ _ _ _ _ _ _ hL2b.2.2.2
        have h13 := twoLevel_fixed_bound_checkChal c
          (checkL1OfMode (by omega) (isKdfTwoLevel hKdfBound) spec (hSigBound pk) dom.toLayer2Encoding red
            toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a HkdfSalt HkdfMask Hout Hfib HsigS)
          act sched chkStep3 α H k _ qR hwithin
          (fun ch1 ch2 rep m next hrun hl1 hl2 => by
            dsimp only [checkL1OfMode]
            rw [vcacheOfRunBeforeOut_congr (by omega) (isKdfTwoLevel hKdfBound) isSig dom.toLayer2Encoding red toMsg p_prev p_seq
              H R_in Haux mp HkdfSalt HkdfMask Hout Hfib HsigS hPrev hSeq hKdfNot32 hOutNot32 hSigNot32
              (fun ms x => hd.2.2.2.2.2.2.2.2.2 ms x) rfl a ch1 ch2 rep m next _ (by rw [htreeEq_mp]; exact hrun) (by rw [htreeEq_mp]; exact hl1) hl2])
          (fun w ch m next hrun hfr hne hchk => by
            have hfr' : ∀ l' ∈ (translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
                (singleToLayer2Tree dom Haux HmaskTail simA)).labels H ch,
                ch l' = patchEpoch ch m (some w) l' := by
              intro l' hl'
              dsimp only [patchEpoch]
              split_ifs with hmatch
              · exfalso
                unfold outcomeSaltFresh at hfr
                rw [hrun] at hfr
                exact hfr l' hl' hmatch.1 hmatch.2
              · rfl
            dsimp only [chkStep3, checkL1OfMode] at hchk ⊢
            rw [vcacheStep3_eq_runBeforeOut (by omega) (isKdfTwoLevel hKdfBound) isSig dom.toLayer2Encoding red toMsg p_prev p_seq
              H R_in Haux mp HkdfSalt HkdfMask Hout Hfib HsigS hPrev hSeq hKdfNot32 hOutNot32 hSigNot32
              (fun ms x => hd.2.2.2.2.2.2.2.2.2 ms x) rfl a (fun ch' m' r' => patchEpoch ch' m' r') EpochWin.pub
              (some w) ch m next _ hne (by rw [htreeEq_mp]; exact hrun) (by rw [htreeEq_mp]; exact hfr')]
            exact hchk)
          (fun w l ch hsearch => by
            let vcFixed := vcacheStep3 (by omega) (isKdfTwoLevel hKdfBound) dom.toLayer2Encoding red toMsg p_prev p_seq
              H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq a
              (fun ch' m' r' => patchEpoch ch' m' r') EpochWin.pub (some w) ch l
            let fFixed := bip143NonAllValDigest (by omega) spec (hSigBound pk) dom.toLayer2Encoding p_prev p_seq
              R_in Hout Haux hPrev hSeq vcFixed toMsg l.1 l.2.1 l.2.2
            have heq : ∀ u g, chkStep3 (some w) (Function.update ch l u) (c.base.pk k) l u g =
                checkOfNonAll fFixed (c.base.pk k) u g := by
              intro u g
              dsimp only [chkStep3, fFixed, vcFixed]
              rw [vcacheStep3_indep_update (by omega) (isKdfTwoLevel hKdfBound) dom.toLayer2Encoding red toMsg
                (fun _ _ => rfl) p_prev p_seq H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq a
                (fun ch' m' r' => patchEpoch ch' m' r') EpochWin.pub
                (fun ch' m' r' l0 u0 l' _ hne => by
                  have hne' : l' ≠ l0 := fun h => hne (by rw [h])
                  rcases r' with _ | w'
                  · exact Function.update_of_ne hne' u0 ch'
                  · dsimp only [patchEpoch]
                    split_ifs
                    · rfl
                    · exact Function.update_of_ne hne' u0 ch')
                (some w) ch l u]
            refine (le_of_eq (prEvent_iff _ _ _ fun u => exists_congr fun g => by rw [heq u g])).trans ?_
            exact (le_of_eq (SampleableType.prEvent_uniformSample_inst_irrel _ _ _)).trans
              (hα fFixed H k hk l w.payload hsearch))
        refine (le_of_eq ?_).trans (h13.trans (le_of_eq ?_))
        · exact (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun chal =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun ss =>
            (SampleableType.prEvent_uniformSample_inst_irrel _ _ _).trans <|
            prEvent_iff _ _ _ fun μs => by
              dsimp only [twoLevelSpec, changedMessageRule, pk]
              cases Strategy.run H chal _ <;> rfl
        · dsimp only [eL1]; rw [add_assoc]
          refine congrArg (· + _) ?_
          exact (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun chal =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun ss =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun μs =>
            SampleableType.prEvent_uniformSample_inst_irrel _ _ _
      have hstepB' :
          Pr{let rest ← $ᵗ ((Bytes32 × UInt64 → BitVec 256) × (Bytes32 × UInt64 → BitVec 32) ×
                            (BoundedBytes maxLen → Bytes32) × (BoundedBytes maxLen → Fin (2 ^ 256)) × Bytes32)}[
            let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
              { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1, Hsig := rest.2.2.2.1 }
            let aL2 := singleToLayer2Tree dom Haux HmaskTail simA
            let chal := layer2Chal dom.toLayer2Encoding red o.Hout o.Hsig
            match aL2.run o with
            | .output m ρ g =>
              verifyWith c (checkSigOfMode (by omega) (isKdfTwoLevel hKdfBound) spec (hSigBound pk)
                dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
                o.HkdfSalt o.HkdfMask o.Hout o.Hsig none) o.H chal pk m ρ g = true
            | .request m next =>
              let ss : Fin E → BitVec 256 := fun e => o.HkdfSalt (rest.2.2.2.2, embedIdx e)
              let μs : Fin E → BitVec 32 := fun e => o.HkdfMask (rest.2.2.2.2, embedIdx e)
              let rep := (twoLevelSpec c act sched).sign o.H chal k m ss μs
              let out := (next rep).run o
              changedMessageRule m rep out ∧
                verifyWith c (checkSigOfMode (by omega) (isKdfTwoLevel hKdfBound) spec (hSigBound pk)
                  dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
                  o.HkdfSalt o.HkdfMask o.Hout o.Hsig rep) o.H chal pk out.1 out.2.1 out.2.2 = true] ≤
          Pr{let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
             let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
             let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
             let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
             let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
             let ss ← $ᵗ (Fin E → BitVec 256)
             let μs ← $ᵗ (Fin E → BitVec 32)}[
            let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleToLayer2Tree dom Haux HmaskTail simA)
            let chkL := checkL1OfMode (by omega) (isKdfTwoLevel hKdfBound) spec (hSigBound pk) dom.toLayer2Encoding red
              toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a HkdfSalt HkdfMask Hout Hfib HsigS
            match t.run H chal with
            | .output m ρ g => verifyWith c (chkL chal none) H chal pk m ρ g = true
            | .request m next =>
              let rep := (twoLevelSpec c act sched).sign H chal k m ss μs
              let out := (next rep).run H chal
              changedMessageRule m rep out ∧ verifyWith c (chkL chal rep) H chal pk out.1 out.2.1 out.2.2 = true] + eL2 := by
        refine (le_of_eq ?_).trans (hstepB.trans (le_of_eq ?_))
        · exact (SampleableType.prEvent_uniformSample_inst_irrel _ _ _).trans <|
            prEvent_iff _ _ _ fun _ => by dsimp only [pk]; cases Layer2Strategy.run _ _ <;> rfl
        · dsimp only [twoLevelSpec, eL2, nOut]
          rw [add_assoc, add_assoc]
          refine congrArg₂ (· + ·) ?_ (by ac_rfl)
          exact (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun _ =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun _ =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun _ =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun _ =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun _ =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun chal =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun _ =>
            (SampleableType.prEvent_uniformSample_inst_irrel _ _ _).trans <|
            prEvent_iff _ _ _ fun _ => by cases Strategy.run H chal _ <;> rfl
      exact hstepB'.trans (by calc _ ≤ (_ + eL1) + eL2 := add_le_add hstepC le_rfl
        _ = _ + (eL1 + eL2) := by rw [add_assoc])
    have havg3 :
        Pr{let hPrev ← $ᵗ Bytes32
           let hSeq ← $ᵗ Bytes32
           let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let seed ← $ᵗ Bytes32}[
          let ctx := spec.toContext hPrev hSeq
          let dom := (bip143TwoLevelDomain ctx hKdfBound
            (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
          let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
          let simA := simSha256Tree (by omega) (isKdfTwoLevel hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
          let chal := singleROChal dom.encOut dom.encSig red RO
          let tr1 := traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
            (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
          let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
            checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
              hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
          match simA.run H RO with
          | .output m ρ g =>
            verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
          | .request m next =>
            let ss : Fin E → BitVec 256 := fun e => dom.saltEquiv (RO (dom.encKdfSalt (seed, embedIdx e)))
            let μs : Fin E → BitVec 32 := fun e => dom.maskProj (RO (dom.encKdfMask (seed, embedIdx e)))
            let rep := signTwoLevel c act sched H chal k m ss μs
            let out := (next rep).run H RO
            let tr2 := match tr1.1 with
              | .output _ _ _ => tr1.2.1
              | .request _ next0 =>
                (traceSha256Strat (isKdfTwoLevel hKdfBound) toMsg p_prev p_seq H RO R_in
                  (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
            out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true] ≤
        _ + (eL1 + eL2) :=
      prEvent_bind_le_add _ _ _ (eL1 + eL2) fun hPrev _ =>
        prEvent_bind_le_add _ _ _ (eL1 + eL2) fun hSeq _ =>
          prEvent_bind_le_add _ _ _ (eL1 + eL2) fun R_in _ => hinner hPrev hSeq R_in
    exact hsha.trans (by calc _ ≤ (_ + (eL1 + eL2)) + eSha := add_le_add havg3 le_rfl
      _ = _ + (eL1 + eL2 + eSha) := by rw [add_assoc])
  -- Step 3: Average `hfixed_a` over `(H, k, a)` and plug in `hstep2_A₁`.
  have hreorder :
      advSha256TwoLevel c hKdfBound specOfPk hSigBound toMsg red checkOfNonAll changedMessageRule act sched embedIdx adv =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let R ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let seed ← $ᵗ Bytes32}[
        let pk := c.base.pk k
        let chal := sha256dChal (by omega) (specOfPk pk) (hSigBound pk) toMsg red R
        let chk := checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R
        match a.run H R with
        | .output m ρ g => verifyWith c chk H chal pk m ρ g = true
        | .request m next =>
          let ss : Fin E → BitVec 256 := fun e =>
            bytes32EquivBitVec256 (R (toBoundedBytes (kdfSaltPreimage (seed, embedIdx e))
              (by rw [kdfSaltPreimage_length]; exact hKdfBound)))
          let μs : Fin E → BitVec 32 := fun e =>
            (bytes32MaskEquiv (R (toBoundedBytes (kdfMaskPreimage (seed, embedIdx e))
              (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1
          let rep := signTwoLevel c act sched H chal k m ss μs
          let out := (next rep).run H R
          out.1 ≠ m ∧ verifyWith c chk H chal pk out.1 out.2.1 out.2.2 = true] := by
    unfold advSha256TwoLevel changedMessageRule
    refine prEvent_bind_congr' _ _ _ fun H =>
      prEvent_bind_congr' _ _ _ fun k => ?_
    rw [prEvent_swap ($ᵗ (BoundedBytes maxLen → Bytes32)) (adv (c.base.pk k))]
  rw [hreorder]
  have havg :
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let R ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let seed ← $ᵗ Bytes32}[
        let pk := c.base.pk k
        let chal := sha256dChal (by omega) (specOfPk pk) (hSigBound pk) toMsg red R
        let chk := checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R
        match a.run H R with
        | .output m ρ g => verifyWith c chk H chal pk m ρ g = true
        | .request m next =>
          let ss : Fin E → BitVec 256 := fun e =>
            bytes32EquivBitVec256 (R (toBoundedBytes (kdfSaltPreimage (seed, embedIdx e))
              (by rw [kdfSaltPreimage_length]; exact hKdfBound)))
          let μs : Fin E → BitVec 32 := fun e =>
            (bytes32MaskEquiv (R (toBoundedBytes (kdfMaskPreimage (seed, embedIdx e))
              (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1
          let rep := signTwoLevel c act sched H chal k m ss μs
          let out := (next rep).run H R
          out.1 ≠ m ∧ verifyWith c chk H chal pk out.1 out.2.1 out.2.2 = true] ≤
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a₁ ← A₁ (c.base.pk k)
         let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
         let ss ← $ᵗ (Fin E → BitVec 256)
         let μs ← $ᵗ (Fin E → BitVec 32)
         let rows ← $ᵗ (Fin E → BitVec 32 → (Fin d → Scalar))}[
        let r := idealEpochs c act sched H k ss μs rows
        badHEpoch c H chal k a₁ r ∧ outcomeSaltFresh H chal a₁ r] + (eL1 + eL2 + eSha) := by
    refine prEvent_bind_le_add ($ᵗ (X → V)) _ _ (eL1 + eL2 + eSha) fun H _ =>
      prEvent_bind_le_add (c.base.keygen H) _ _ (eL1 + eL2 + eSha) fun k hk => ?_
    have hExp :
        Pr{let a₁ ← A₁ (c.base.pk k)
           let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
           let ss ← $ᵗ (Fin E → BitVec 256)
           let μs ← $ᵗ (Fin E → BitVec 32)
           let rows ← $ᵗ (Fin E → BitVec 32 → (Fin d → Scalar))}[
          let r := idealEpochs c act sched H k ss μs rows
          badHEpoch c H chal k a₁ r ∧ outcomeSaltFresh H chal a₁ r] =
        Pr{let a ← adv (c.base.pk k)
           let hPrev ← $ᵗ Bytes32
           let hSeq ← $ᵗ Bytes32
           let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let HmaskTail ← $ᵗ (Bytes32 × UInt64 → Fin 28 → UInt8)
           let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
           let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
           let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
           let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
           let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
           let ss ← $ᵗ (Fin E → BitVec 256)
           let μs ← $ᵗ (Fin E → BitVec 32)
           let rows ← $ᵗ (Fin E → BitVec 32 → (Fin d → Scalar))}[
          let pk := c.base.pk k
          let ctx := (specOfPk pk).toContext hPrev hSeq
          let dom := (bip143TwoLevelDomain ctx hKdfBound
            (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) hPrev hSeq)).comapMsg toMsg
          let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
          let simA := simSha256Tree (by omega) (isKdfTwoLevel hKdfBound) isSig
            (prevoutsPre (specOfPk pk) (by omega)) (sequencePre (specOfPk pk) (by omega)) R_in hPrev hSeq a
          let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
            (singleToLayer2Tree dom Haux HmaskTail simA)
          let r := idealEpochs c act sched H k ss μs rows
          badHEpoch c H chal k t r ∧ outcomeSaltFresh H chal t r] := by
      simp only [A₁, sha256TwoLevelToLayer1Adv, prEvent_norm]
    rw [hExp]
    exact prEvent_bind_le_add (adv (c.base.pk k)) _ _ (eL1 + eL2 + eSha) fun a ha => hfixed_a H k hk a ha
  have hfin := havg.trans (add_le_add hstep2_A₁ le_rfl)
  have hcardBV : Fintype.card (BitVec 256) = 2 ^ 256 :=
    (Fintype.card_congr bytes32EquivBitVec256.symm).trans card_bytes32
  simp only [eL1, eL2, eSha, card_bytes32, hcardBV, nOut, nIn, add_assoc] at hfin ⊢
  exact hfin

set_option maxHeartbeats 800000 in
/-- **End-to-End Public SHA-256 ROM Theorem for Normal (`fresh`) Signing.**
    Models public SHA-256 itself as the exact same single random oracle
    `R : BoundedBytes maxLen → Bytes32` as `unforgeable_twoLevel_sha256RO`:
    - Normal (`fresh`) KDF uses single `R(p)` (40-byte preimage `seed || counter`).
    - `hashPrevouts` (36B), `hashSequence` (4B), `hashOutputs` (≥43B), and ALL / non-ALL
      BIP-143 sighashes (≥157B) all use literal double SHA-256 `R(embed32(R(p)))`.
    - Adversary has consistent adaptive access to `(H, R)` with explicit total budget `(qH, qR)`.
    - All stage-1 inner-digest collisions and unrevealed-inner-digest hits are charged
      explicitly as `(nIn.choose 2 + (2 * qR + 2) * nIn) / 2^256`. -/
theorem unforgeable_fresh_sha256RO {d maxLen : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fintype M] [DecidableEq M] [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hHashType : ∀ pk, (specOfPk pk).hashType = 1)
    (hSeqNonZero : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x, (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → Scalar) → G → Bool)
    (hcheckNonAllOnly : ∀ f₁ f₂ pk z g, (∀ i v, v ≠ 1 → f₁ i v = f₂ i v) →
      checkOfNonAll f₁ pk z g = checkOfNonAll f₂ pk z g)
    (ι : BitVec 256 ↪ BitVec 256 × BitVec 32) {T : Nat} (embedIdx : Fin T ↪ UInt64)
    (sim : Simulator X V P N S_sig t G (Fin d → Scalar))
    (α Γ : ℝ≥0∞) (baseBound : Nat → ℝ≥0∞) (Qs qH qR : Nat)
    (adv : SingleROAdversary X V P M (BitVec 256) (BitVec 32) G (BoundedBytes maxLen))
    (hα : ∀ f : Fin d → Fin 256 → Fin (2 ^ 256),
      ForgerBoundLOnKeygen c (fun pk (_ : M × (BitVec 256 × BitVec 32)) z g => checkOfNonAll f pk z g) α)
    (hΓ : SimulatableOnKeygen c sim Γ)
    (hbase : ∀ q (B_adv : Malleable.Adversary X V P N S_sig t),
      (∀ p, ∀ b ∈ support (B_adv p), b.Within q) →
      Malleable.advantage c.base B_adv ≤ baseBound q)
    (hsimQ : SimBudget sim Qs)
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nIn := qR + T + d * T + 256 * d + 4
    advSha256Fresh c hKdfBound specOfPk hSigBound toMsg red checkOfNonAll changedMessageRule ι embedIdx adv ≤
      Γ * baseBound (qH + Qs) +
      baseBound qH +
      saltError qR T (2 ^ 256) + (qR + 1) * α +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((qR + d * T + d : ℕ) : ℝ≥0∞) * red.bias +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := open Classical in by
  dsimp only
  let A₁ := sha256FreshToLayer1Adv hKdfBound specOfPk hSigBound toMsg red adv
  obtain ⟨hA₁Qc, hA₁Qh⟩ := sha256FreshToLayer1Adv_budgets hKdfBound specOfPk hSigBound toMsg red adv qH qR hb
  let nOut := qR + T + 1
  let nIn := qR + T + d * T + 256 * d + 4
  let eSha : ℝ≥0∞ := ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)
  let eL2 : ℝ≥0∞ :=
    (qR : ℝ≥0∞) / (Fintype.card Bytes32 : ℕ) +
    ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (Fintype.card Bytes32 : ℕ) +
    ((qR + d * T + d : ℕ) : ℝ≥0∞) * red.bias
  let eL1 : ℝ≥0∞ := saltError qR T (Fintype.card (BitVec 256)) + (qR + 1) * α
  -- Step 1: Base bounds on `A₁`.
  have hQ := fresh_embedded_queries c ι sim A₁ qH Qs hA₁Qh hsimQ
  have hB1 : Malleable.advantage c.base (simReductionVia c ι sim A₁) ≤ baseBound (qH + Qs) :=
    hbase (qH + Qs) _ hQ.1
  have hB2 : Malleable.advantage c.base (c.botReduction A₁) ≤ baseBound qH :=
    hbase qH _ hQ.2
  have hsim_eq : Malleable.advantage c.base (simReductionVia c ι sim A₁) =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a₁ ← A₁ (c.base.pk k)
         let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
         let r₀ ← $ᵗ (BitVec 256)
         let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal (ι r₀) s a₁)] := by
    simp only [Malleable.advantage, Malleable.experiment, simReductionVia, prEvent_norm]
  have hbot_eq : Malleable.advantage c.base (c.botReduction A₁) =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a₁ ← A₁ (c.base.pk k)
         let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))}[
        Malleable.wins c.base H k (c.botTree chal a₁)] := by
    simp only [Malleable.advantage, Malleable.experiment, Construction.botReduction, prEvent_norm]
  -- Step 2: Fixed `(H, k, a)` bound: `sha256_to_singleRO_fixed` → `glueROFresh` → `layer2_fixed_bound_full` → `fresh_fixed_bound_checkChal`.
  classical
  have hfixed_a : ∀ H (k : K), GeneratedKey c H k →
      ∀ a ∈ support (adv (c.base.pk k)),
      let pk := c.base.pk k
      Pr{let R ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let seed ← $ᵗ Bytes32}[
        let chal := sha256dChal (by omega) (specOfPk pk) (hSigBound pk) toMsg red R
        let chk := checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R
        match a.run H R with
        | .output m ρ g => verifyWith c chk H chal pk m ρ g = true
        | .request m next =>
          let ρs : Fin T → BitVec 256 × BitVec 32 := fun j =>
            ι (bytes32EquivBitVec256 (R (toBoundedBytes (kdfFreshPreimage (seed, embedIdx j))
              (by rw [kdfFreshPreimage_length]; exact hKdfBound))))
          let rep := c.sign H chal k m ρs
          let out := (next rep).run H R
          out.1 ≠ m ∧ verifyWith c chk H chal pk out.1 out.2.1 out.2.2 = true] ≤
      Γ * Pr{let hPrev ← $ᵗ Bytes32
             let hSeq ← $ᵗ Bytes32
             let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
             let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
             let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
             let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
             let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
             let r₀ ← $ᵗ (BitVec 256)
             let s ← sim pk}[
            let ctx := (specOfPk pk).toContext hPrev hSeq
            let dom := (bip143FreshDomain ctx hKdfBound
              (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) hPrev hSeq)).comapMsg toMsg
            let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
            let simA := simSha256Tree (by omega) (isKdfFresh hKdfBound) isSig
              (prevoutsPre (specOfPk pk) (by omega)) (sequencePre (specOfPk pk) (by omega)) R_in hPrev hSeq a
            let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleFreshToLayer2Tree dom Haux simA)
            Malleable.wins c.base H k (c.simTree chal (ι r₀) s t)] +
      Pr{let hPrev ← $ᵗ Bytes32
         let hSeq ← $ᵗ Bytes32
         let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
         let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
         let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
         let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
         let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))}[
        let ctx := (specOfPk pk).toContext hPrev hSeq
        let dom := (bip143FreshDomain ctx hKdfBound
          (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) hPrev hSeq)).comapMsg toMsg
        let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
        let simA := simSha256Tree (by omega) (isKdfFresh hKdfBound) isSig
          (prevoutsPre (specOfPk pk) (by omega)) (sequencePre (specOfPk pk) (by omega)) R_in hPrev hSeq a
        let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
          (singleFreshToLayer2Tree dom Haux simA)
        Malleable.wins c.base H k (c.botTree chal t)] + (eL1 + eL2 + eSha) := by
    intro H k hk a ha
    let pk := c.base.pk k
    let spec := specOfPk pk
    let p_prev : BoundedBytes maxLen := prevoutsPre spec (by omega)
    let p_seq : BoundedBytes maxLen := sequencePre spec (by omega)
    obtain ⟨hH, hR⟩ := hb pk a ha
    have hKdfNot32 : ∀ p, isKdfFresh hKdfBound p → p.1.val ≠ 32 := fun p hkdf => by
      have h := isKdfFresh_len hKdfBound hkdf; omega
    -- Substep 2a: Apply `sha256_to_singleRO_fixed` for every fixed `seed`.
    have hsha :
        Pr{let R ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let seed ← $ᵗ Bytes32}[
          let chal := sha256dChal (by omega) spec (hSigBound pk) toMsg red R
          let chk := checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R
          match a.run H R with
          | .output m ρ g => verifyWith c chk H chal pk m ρ g = true
          | .request m next =>
            let ρs : Fin T → BitVec 256 × BitVec 32 := fun j =>
              ι (bytes32EquivBitVec256 (R (toBoundedBytes (kdfFreshPreimage (seed, embedIdx j))
                (by rw [kdfFreshPreimage_length]; exact hKdfBound))))
            let rep := c.sign H chal k m ρs
            let out := (next rep).run H R
            out.1 ≠ m ∧ verifyWith c chk H chal pk out.1 out.2.1 out.2.2 = true] ≤
        Pr{let hPrev ← $ᵗ Bytes32
           let hSeq ← $ᵗ Bytes32
           let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let seed ← $ᵗ Bytes32}[
          let ctx := spec.toContext hPrev hSeq
          let dom := (bip143FreshDomain ctx hKdfBound
            (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
          let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
          let simA := simSha256Tree (by omega) (isKdfFresh hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
          let chal := singleROChal dom.encOut dom.encSig red RO
          let tr1 := traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
            (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
          let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
            checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
              hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
          match simA.run H RO with
          | .output m ρ g =>
            verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
          | .request m next =>
            let ρs : Fin T → BitVec 256 × BitVec 32 := fun j =>
              ι (dom.saltEquiv (RO (dom.encKdf (seed, embedIdx j))))
            let rep := c.sign H chal k m ρs
            let out := (next rep).run H RO
            let tr2 := match tr1.1 with
              | .output _ _ _ => tr1.2.1
              | .request _ next0 =>
                (traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
                  (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
            out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true] + eSha := by
      rw [pr_swap ($ᵗ (BoundedBytes maxLen → Bytes32)) ($ᵗ Bytes32)]
      have hswapR :
          Pr{let seed ← $ᵗ Bytes32
             let hPrev ← $ᵗ Bytes32
             let hSeq ← $ᵗ Bytes32
             let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)}[
            let ctx := spec.toContext hPrev hSeq
            let dom := (bip143FreshDomain ctx hKdfBound
              (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
            let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
            let simA := simSha256Tree (by omega) (isKdfFresh hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
            let chal := singleROChal dom.encOut dom.encSig red RO
            let tr1 := traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
              (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
            let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
              checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
                hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
            match simA.run H RO with
            | .output m ρ g =>
              verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
            | .request m next =>
              let ρs : Fin T → BitVec 256 × BitVec 32 := fun j =>
                ι (dom.saltEquiv (RO (dom.encKdf (seed, embedIdx j))))
              let rep := c.sign H chal k m ρs
              let out := (next rep).run H RO
              let tr2 := match tr1.1 with
                | .output _ _ _ => tr1.2.1
                | .request _ next0 =>
                  (traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
                    (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
              out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true] =
          Pr{let hPrev ← $ᵗ Bytes32
             let hSeq ← $ᵗ Bytes32
             let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let seed ← $ᵗ Bytes32}[
            let ctx := spec.toContext hPrev hSeq
            let dom := (bip143FreshDomain ctx hKdfBound
              (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
            let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
            let simA := simSha256Tree (by omega) (isKdfFresh hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
            let chal := singleROChal dom.encOut dom.encSig red RO
            let tr1 := traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
              (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
            let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
              checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
                hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
            match simA.run H RO with
            | .output m ρ g =>
              verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
            | .request m next =>
              let ρs : Fin T → BitVec 256 × BitVec 32 := fun j =>
                ι (dom.saltEquiv (RO (dom.encKdf (seed, embedIdx j))))
              let rep := c.sign H chal k m ρs
              let out := (next rep).run H RO
              let tr2 := match tr1.1 with
                | .output _ _ _ => tr1.2.1
                | .request _ next0 =>
                  (traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
                    (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
              out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true] := by
        rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ Bytes32)]
        refine prEvent_bind_congr' _ _ _ fun hPrev => ?_
        rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ Bytes32)]
        refine prEvent_bind_congr' _ _ _ fun hSeq => ?_
        rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ (BoundedBytes maxLen → Bytes32))]
        refine prEvent_bind_congr' _ _ _ fun R_in => ?_
        rw [pr_swap ($ᵗ Bytes32) ($ᵗ (BoundedBytes maxLen → Bytes32))]
      rw [← hswapR]
      refine prEvent_bind_le_add ($ᵗ Bytes32) _ _ eSha fun seed _ => ?_
      have hsha0 := sha256_to_singleRO_fixed (by omega) c (freshSpec c ι T)
        (isKdfFresh hKdfBound) (fun _ => False) spec (hHashType pk) (hSigBound pk) toMsg
        (fresh_prev_not_kdf hKdfBound spec) (fresh_seq_not_kdf hKdfBound spec)
        (fresh_out_not_kdf hKdfBound toMsg) (fresh_sig_not_kdf hKdfBound spec (hSigBound pk))
        (fresh_singlePre_not_kdf hKdfBound toMsg (fun m o ho => (hmSpk m o ho).2))
        red checkOfNonAll changedMessageRule
        (fun R j => bytes32EquivBitVec256 (R (toBoundedBytes (kdfFreshPreimage (seed, embedIdx j))
          (by rw [kdfFreshPreimage_length]; exact hKdfBound))))
        (fun _ _ => 0)
        (fun R_kdf R₁ R_out => funext fun j => congrArg bytes32EquivBitVec256
          (combine3_kdf (isKdfFresh hKdfBound) R_kdf R₁ R_out _
            (by simp [toBoundedBytes, kdfFreshPreimage_length]) ⟨(seed, embedIdx j), rfl⟩))
        (fun _ _ _ => rfl)
        H k a qR hR
      refine (le_of_eq ?_).trans (hsha0.trans (add_le_add (le_of_eq ?_) le_rfl))
      · exact prEvent_iff _ _ _ fun R => by
          have hchkEq : ∀ l z g,
              checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R pk l z g =
              checkOfNonAll (fun i v => bip143NonAllSha256dDigest (by omega) (spec.toContextWithR (by omega) R)
                (bip143EncodeSig_toContext_le spec (hSigBound pk) _ _) R (toMsg l.1) l.2.1 l.2.2 i v) pk z g := by
            intro l z g; rfl
          dsimp only [freshSpec, changedMessageRule]
          cases a.run H R with
          | output m ρ g => simp only [verifyWith, hchkEq]; rfl
          | request m next =>
            refine and_congr_right fun _ => ?_
            simp only [verifyWith, hchkEq]; rfl
      · refine prEvent_bind_congr' _ _ _ fun hPrev =>
          prEvent_bind_congr' _ _ _ fun hSeq =>
          prEvent_bind_congr' _ _ _ fun R_in =>
          prEvent_iff _ _ _ fun RO => ?_
        let ctx := spec.toContext hPrev hSeq
        let dom := (bip143FreshDomain ctx hKdfBound
          (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
        let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
        let tr1 := traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
          (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
        have hrunF := simSha256Strat_run_eq_trace (by omega) (isKdfFresh hKdfBound) (fun _ => False)
          toMsg p_prev p_seq H R_in RO hPrev hSeq
          (fun mv cache => match mv with
            | SingleROMove.output m ρ g => .done (SingleROMove.output m ρ g)
            | SingleROMove.request m next => .done (SingleROMove.request m fun rep =>
                simSha256Strat (by omega) (isKdfFresh hKdfBound) (fun _ => False) p_prev p_seq R_in hPrev hSeq
                  (fun o _ => .done o) cache (next rep)))
          [] [] a
        have hrunD := simSha256Strat_run_eq_trace (by omega) (isKdfFresh hKdfBound) isSig
          toMsg p_prev p_seq H R_in RO hPrev hSeq
          (fun mv cache => match mv with
            | SingleROMove.output m ρ g => .done (SingleROMove.output m ρ g)
            | SingleROMove.request m next => .done (SingleROMove.request m fun rep =>
                simSha256Strat (by omega) (isKdfFresh hKdfBound) isSig p_prev p_seq R_in hPrev hSeq
                  (fun o _ => .done o) cache (next rep)))
          [] [] a
        dsimp only [simSha256Tree]
        rw [hrunF, hrunD]
        dsimp only [freshSpec, changedMessageRule, singleROChal,
          bip143FreshDomain, SingleROFreshDomain.comapMsg, pk]
        cases hmv : (traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
            (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a).1 with
        | output m ρ g => dsimp only [SingleROStrategy.run, singleROChal]; rfl
        | request m next0 =>
          dsimp only [SingleROStrategy.run, singleROChal]
          let chalR : M × (BitVec 256 × BitVec 32) → (Fin d → Scalar) := fun l i =>
            red.reduce (bytes32EquivFin256 (RO (encSigB spec (hSigBound pk) hPrev hSeq i
              (RO (encOutB toMsg l.1 l.2.1)) l.2.2)))
          let ρsR : Fin T → BitVec 256 × BitVec 32 := fun j =>
            ι (bytes32EquivBitVec256 (RO (toBoundedBytes (kdfFreshPreimage (seed, embedIdx j))
              (by rw [kdfFreshPreimage_length]; exact hKdfBound))))
          let repR := c.sign H chalR k m ρsR
          have h2F := simSha256Strat_run_eq_trace (by omega) (isKdfFresh hKdfBound) (fun _ => False)
            toMsg p_prev p_seq H R_in RO hPrev hSeq (fun o _ => .done o) tr1.2.1 tr1.2.2 (next0 repR)
          have h2D := simSha256Strat_run_eq_trace (by omega) (isKdfFresh hKdfBound) isSig
            toMsg p_prev p_seq H R_in RO hPrev hSeq (fun o _ => .done o) tr1.2.1 tr1.2.2 (next0 repR)
          have h2Eq : (simSha256Strat (by omega) (isKdfFresh hKdfBound) (fun _ => False) p_prev p_seq R_in hPrev hSeq
                (fun o _ => .done o) tr1.2.1 (next0 repR)).run H RO =
              (simSha256Strat (by omega) (isKdfFresh hKdfBound) isSig p_prev p_seq R_in hPrev hSeq
                (fun o _ => .done o) tr1.2.1 (next0 repR)).run H RO := h2F.trans h2D.symm
          dsimp only [tr1, repR, chalR, ρsR, encOutB, encSigB] at h2Eq ⊢
          rw [h2Eq]
          rfl
    -- Substep 2b: Bound each fixed `(hPrev, hSeq, R_in)` via `glueROFresh` → `layer2_fixed_bound_full` → `fresh_fixed_bound_checkChal`.
    have hinner : ∀ hPrev hSeq (R_in : BoundedBytes maxLen → Bytes32),
        Pr{let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let seed ← $ᵗ Bytes32}[
          let ctx := spec.toContext hPrev hSeq
          let dom := (bip143FreshDomain ctx hKdfBound
            (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
          let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
          let simA := simSha256Tree (by omega) (isKdfFresh hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
          let chal := singleROChal dom.encOut dom.encSig red RO
          let tr1 := traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
            (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
          let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
            checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
              hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
          match simA.run H RO with
          | .output m ρ g =>
            verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
          | .request m next =>
            let ρs : Fin T → BitVec 256 × BitVec 32 := fun j =>
              ι (dom.saltEquiv (RO (dom.encKdf (seed, embedIdx j))))
            let rep := c.sign H chal k m ρs
            let out := (next rep).run H RO
            let tr2 := match tr1.1 with
              | .output _ _ _ => tr1.2.1
              | .request _ next0 =>
                (traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
                  (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
            out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true] ≤
        Γ * Pr{let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
               let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
               let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
               let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
               let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
               let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
               let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
               let r₀ ← $ᵗ (BitVec 256)
               let s ← sim pk}[
              let ctx := spec.toContext hPrev hSeq
              let dom := (bip143FreshDomain ctx hKdfBound
                (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
              let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
              let simA := simSha256Tree (by omega) (isKdfFresh hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
              let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
                (singleFreshToLayer2Tree dom Haux simA)
              Malleable.wins c.base H k (c.simTree chal (ι r₀) s t)] +
        Pr{let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
           let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
           let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
           let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
           let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))}[
          let ctx := spec.toContext hPrev hSeq
          let dom := (bip143FreshDomain ctx hKdfBound
            (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
          let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
          let simA := simSha256Tree (by omega) (isKdfFresh hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
          let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
            (singleFreshToLayer2Tree dom Haux simA)
          Malleable.wins c.base H k (c.botTree chal t)] + (eL1 + eL2) := by
      intro hPrev hSeq R_in
      let ctx := spec.toContext hPrev hSeq
      let dom := (bip143FreshDomain ctx hKdfBound
        (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
      have hd : dom.RoleDisjoint :=
        SingleROFreshDomain.comapMsg_roleDisjoint _ toMsg
          (bip143FreshDomain_roleDisjoint ctx hKdfBound
            (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq) (hSeqNonZero pk))
      let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
      let simA := simSha256Tree (by omega) (isKdfFresh hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
      -- Partition `RO` via `prEvent_singleRO_eq_glueROFresh` (adding unused `HkdfMask`).
      have hpart :
          Pr{let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let seed ← $ᵗ Bytes32}[
            let chal := singleROChal dom.encOut dom.encSig red RO
            let tr1 := traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
              (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
            let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
              checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
                hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
            match simA.run H RO with
            | .output m ρ g =>
              verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
            | .request m next =>
              let ρs : Fin T → BitVec 256 × BitVec 32 := fun j =>
                ι (dom.saltEquiv (RO (dom.encKdf (seed, embedIdx j))))
              let rep := c.sign H chal k m ρs
              let out := (next rep).run H RO
              let tr2 := match tr1.1 with
                | .output _ _ _ => tr1.2.1
                | .request _ next0 =>
                  (traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
                    (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
              out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true] =
          Pr{let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let rest ← $ᵗ ((Bytes32 × UInt64 → BitVec 256) × (Bytes32 × UInt64 → BitVec 32) ×
                            (BoundedBytes maxLen → Bytes32) × (BoundedBytes maxLen → Fin (2 ^ 256)) × Bytes32)}[
            let mp := modeFresh (X := X) (V := V) spec hKdfBound (hSigBound pk) (hSeqNonZero pk) toMsg hPrev hSeq Haux
            let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
              { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1, Hsig := rest.2.2.2.1 }
            let aL2 := singleFreshToLayer2Tree dom Haux simA
            let chal := layer2Chal dom.toLayer2Encoding red o.Hout o.Hsig
            match aL2.run o with
            | .output m ρ g =>
              verifyWith c (checkSigOfMode (by omega) (isKdfFresh hKdfBound) spec (hSigBound pk)
                dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
                o.HkdfSalt o.HkdfMask o.Hout o.Hsig none) o.H chal pk m ρ g = true
            | .request m next =>
              let ss : Fin T → BitVec 256 := fun e => o.HkdfSalt (rest.2.2.2.2, embedIdx e)
              let μs : Fin T → BitVec 32 := fun e => o.HkdfMask (rest.2.2.2.2, embedIdx e)
              let rep := (freshSpec c ι T).sign o.H chal k m ss μs
              let out := (next rep).run o
              changedMessageRule m rep out ∧
                verifyWith c (checkSigOfMode (by omega) (isKdfFresh hKdfBound) spec (hSigBound pk)
                  dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
                  o.HkdfSalt o.HkdfMask o.Hout o.Hsig rep) o.H chal pk out.1 out.2.1 out.2.2 = true] := by
        rw [pr_swap ($ᵗ (BoundedBytes maxLen → Bytes32)) ($ᵗ Bytes32)]
        have h1 : ∀ seed : Bytes32,
            Pr{let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)}[
              let chal := singleROChal dom.encOut dom.encSig red RO
              let tr1 := traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
                (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
              let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
                checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
                  hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
              match simA.run H RO with
              | .output m ρ g =>
                verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
              | .request m next =>
                let ρs : Fin T → BitVec 256 × BitVec 32 := fun j =>
                  ι (dom.saltEquiv (RO (dom.encKdf (seed, embedIdx j))))
                let rep := c.sign H chal k m ρs
                let out := (next rep).run H RO
                let tr2 := match tr1.1 with
                  | .output _ _ _ => tr1.2.1
                  | .request _ next0 =>
                    (traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
                      (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
                out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true] =
            Pr{let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
               let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
               let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
               let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
               let Hsig ← $ᵗ (BoundedBytes maxLen → Fin (2 ^ 256))}[
              let mp := modeFresh (X := X) (V := V) spec hKdfBound (hSigBound pk) (hSeqNonZero pk) toMsg hPrev hSeq Haux
              let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
                { H, HkdfSalt, HkdfMask, Hout, Hsig }
              let aL2 := singleFreshToLayer2Tree dom Haux simA
              let chal := layer2Chal dom.toLayer2Encoding red o.Hout o.Hsig
              match aL2.run o with
              | .output m ρ g =>
                verifyWith c (checkSigOfMode (by omega) (isKdfFresh hKdfBound) spec (hSigBound pk)
                  dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
                  o.HkdfSalt o.HkdfMask o.Hout o.Hsig none) o.H chal pk m ρ g = true
              | .request m next =>
                let ss : Fin T → BitVec 256 := fun e => o.HkdfSalt (seed, embedIdx e)
                let μs : Fin T → BitVec 32 := fun e => o.HkdfMask (seed, embedIdx e)
                let rep := (freshSpec c ι T).sign o.H chal k m ss μs
                let out := (next rep).run o
                changedMessageRule m rep out ∧
                  verifyWith c (checkSigOfMode (by omega) (isKdfFresh hKdfBound) spec (hSigBound pk)
                    dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
                    o.HkdfSalt o.HkdfMask o.Hout o.Hsig rep) o.H chal pk out.1 out.2.1 out.2.2 = true] := by
          intro seed
          let P_RO (RO : BoundedBytes maxLen → Bytes32) : Prop :=
            let chal := singleROChal dom.encOut dom.encSig red RO
            let tr1 := traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
              (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
            let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
              checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
                hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
            match simA.run H RO with
            | .output m ρ g =>
              verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
            | .request m next =>
              let ρs : Fin T → BitVec 256 × BitVec 32 := fun j =>
                ι (dom.saltEquiv (RO (dom.encKdf (seed, embedIdx j))))
              let rep := c.sign H chal k m ρs
              let out := (next rep).run H RO
              let tr2 := match tr1.1 with
                | .output _ _ _ => tr1.2.1
                | .request _ next0 =>
                  (traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
                    (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
              out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true
          refine (SampleableType.prEvent_uniformSample_inst_irrel _ _ P_RO).trans
            ((prEvent_singleRO_eq_glueROFresh dom hd P_RO).trans ?_)
          refine (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun Haux =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun HkdfSalt => ?_
          symm
          rw [prEvent_swap ($ᵗ (Bytes32 × UInt64 → BitVec 32)) ($ᵗ (BoundedBytes maxLen → Bytes32))]
          refine (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun Hout => ?_
          have hconst : ∀ (Hsig : BoundedBytes maxLen → Fin (2 ^ 256)) (HkdfMask : Bytes32 × UInt64 → BitVec 32),
              (let mp := modeFresh (X := X) (V := V) spec hKdfBound (hSigBound pk) (hSeqNonZero pk) toMsg hPrev hSeq Haux
               let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
                 { H, HkdfSalt, HkdfMask, Hout, Hsig }
               let aL2 := singleFreshToLayer2Tree dom Haux simA
               let chal := layer2Chal dom.toLayer2Encoding red o.Hout o.Hsig
               match aL2.run o with
               | .output m ρ g =>
                 verifyWith c (checkSigOfMode (by omega) (isKdfFresh hKdfBound) spec (hSigBound pk)
                   dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
                   o.HkdfSalt o.HkdfMask o.Hout o.Hsig none) o.H chal pk m ρ g = true
               | .request m next =>
                 let ss : Fin T → BitVec 256 := fun e => o.HkdfSalt (seed, embedIdx e)
                 let μs : Fin T → BitVec 32 := fun e => o.HkdfMask (seed, embedIdx e)
                 let rep := (freshSpec c ι T).sign o.H chal k m ss μs
                 let out := (next rep).run o
                 changedMessageRule m rep out ∧
                   verifyWith c (checkSigOfMode (by omega) (isKdfFresh hKdfBound) spec (hSigBound pk)
                     dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
                     o.HkdfSalt o.HkdfMask o.Hout o.Hsig rep) o.H chal pk out.1 out.2.1 out.2.2 = true) ↔
              P_RO (glueROFresh dom HkdfSalt Hout Hsig Haux) := by
            intro Hsig HkdfMask
            symm
            dsimp only [P_RO]
            let RO := glueROFresh dom HkdfSalt Hout Hsig Haux
            let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
              { H, HkdfSalt, HkdfMask, Hout, Hsig }
            have hchal_eq : singleROChal dom.encOut dom.encSig red RO =
                layer2Chal dom.toLayer2Encoding red Hout Hsig := by
              funext l i
              simp only [singleROChal, layer2Chal, SingleROFreshDomain.toLayer2Encoding, RO]
              rw [glueROFresh_encOut dom hd, glueROFresh_encSig dom hd]; simp
            have hss_eq : (fun j => dom.saltEquiv (RO (dom.encKdf (seed, embedIdx j)))) =
                fun j => HkdfSalt (seed, embedIdx j) := by
              funext j; dsimp only [RO]; rw [glueROFresh_encKdf dom hd]; simp
            have hrun1 : (singleFreshToLayer2Tree dom Haux simA).run o =
                match simA.run H RO with
                | SingleROMove.output m ρ g => Layer2Move.output m ρ g
                | SingleROMove.request m next => Layer2Move.request m fun rep => singleFreshToLayer2Strat dom Haux id (next rep) := by
              have h := singleFreshToLayer2Strat_run dom H HkdfSalt HkdfMask Hout Hsig Haux
                (fun mv => match mv with
                  | SingleROMove.output m ρ g => Layer2Move.output m ρ g
                  | SingleROMove.request m next => Layer2Move.request m fun rep => singleFreshToLayer2Strat dom Haux id (next rep))
                simA
              have heqTree : singleFreshToLayer2Tree dom Haux simA =
                  singleFreshToLayer2Strat dom Haux
                    (fun mv => match mv with
                      | SingleROMove.output m ρ g => Layer2Move.output m ρ g
                      | SingleROMove.request m next => Layer2Move.request m fun rep => singleFreshToLayer2Strat dom Haux id (next rep))
                    simA := by
                unfold singleFreshToLayer2Tree; congr 1; funext mv; cases mv <;> rfl
              rw [heqTree]; exact h
            let tr1 := traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
              (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
            have htr1_run := simSha256Strat_run_eq_trace (by omega) (isKdfFresh hKdfBound) isSig
              toMsg p_prev p_seq H R_in RO hPrev hSeq
              (fun mv cache => match mv with
                | SingleROMove.output m ρ g => .done (SingleROMove.output m ρ g)
                | SingleROMove.request m next => .done (SingleROMove.request m fun rep =>
                    simSha256Strat (by omega) (isKdfFresh hKdfBound) isSig p_prev p_seq R_in hPrev hSeq
                      (fun o _ => .done o) cache (next rep)))
              [] [] a
            have hchkNonAll : ∀ cPre m' (ρ' : BitVec 256 × BitVec 32) z' g',
                checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
                  hPrev hSeq cPre toMsg m' ρ'.1 ρ'.2 i v) pk z' g' =
                checkOfNonAll (fun i v => if v = 1 then 0 else bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
                  hPrev hSeq cPre toMsg m' ρ'.1 ρ'.2 i v) pk z' g' := fun cPre m' ρ' z' g' =>
              hcheckNonAllOnly _ _ pk z' g' fun i v hv => by rw [ite_eq_right hv]
            dsimp only [freshSpec, changedMessageRule]
            rw [hchal_eq, hrun1]
            dsimp only [simA, simSha256Tree]
            rw [htr1_run]
            cases hmv : (traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
                (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a).1 with
            | output m ρ g =>
              dsimp only [SingleROStrategy.run, verifyWith, checkSigOfMode, modeFresh]
              dsimp only [RO] at hmv hchkNonAll ⊢
              rw [hmv]
              dsimp only [SingleROStrategy.run]
              rw [hchkNonAll]
            | request m next0 =>
              dsimp only [RO] at hmv hchkNonAll ⊢
              rw [hmv]
              dsimp only [SingleROStrategy.run]
              have hss_eq' : (fun j => dom.saltEquiv (glueROFresh dom HkdfSalt Hout Hsig Haux (dom.encKdf (seed, embedIdx j)))) =
                  fun j => HkdfSalt (seed, embedIdx j) := hss_eq
              rw [show (fun j => ι (dom.saltEquiv (glueROFresh dom HkdfSalt Hout Hsig Haux (dom.encKdf (seed, embedIdx j))))) =
                  fun j => ι (HkdfSalt (seed, embedIdx j)) from funext fun j => congrArg ι (congrFun hss_eq' j)]
              let rep2 := c.sign H (layer2Chal dom.toLayer2Encoding red Hout Hsig) k m (fun j => ι (HkdfSalt (seed, embedIdx j)))
              have hrun2 := singleFreshToLayer2Strat_run dom H HkdfSalt HkdfMask Hout Hsig Haux id
                (simSha256Strat (by omega) (isKdfFresh hKdfBound) isSig p_prev p_seq R_in hPrev hSeq
                  (fun o _ => .done o) tr1.2.1 (next0 rep2))
              dsimp only [id, tr1, RO] at hrun2
              rw [hrun2]
              refine and_congr_right fun _ => ?_
              dsimp only [verifyWith, checkSigOfMode, modeFresh]
              rw [hmv]
              dsimp only
              rw [hchkNonAll]
          calc _ = Pr{let _ ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
                      let Hsig ← $ᵗ (BoundedBytes maxLen → Fin (2 ^ 256))}[
                        P_RO (glueROFresh dom HkdfSalt Hout Hsig Haux)] :=
                prEvent_bind_congr' _ _ _ fun HkdfMask =>
                  prEvent_iff _ _ _ fun Hsig => hconst Hsig HkdfMask
            _ = _ := by
                rw [OracleComp.prEvent_bind_const]
                exact SampleableType.prEvent_uniformSample_inst_irrel _ _ _
        rw [prEvent_bind_congr' ($ᵗ Bytes32) _ _ h1]
        rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ (BoundedBytes maxLen → Bytes32))]
        refine prEvent_bind_congr' _ _ _ fun Haux => ?_
        rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ (Bytes32 × UInt64 → BitVec 256))]
        symm; rw [SampleableType.prEvent_uniformSample_prod]
        refine prEvent_bind_congr' _ _ _ fun HkdfSalt => ?_
        symm; rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ (Bytes32 × UInt64 → BitVec 32))]
        symm; rw [SampleableType.prEvent_uniformSample_prod]
        refine prEvent_bind_congr' _ _ _ fun HkdfMask => ?_
        symm; rw [prEvent_swap ($ᵗ Bytes32) ($ᵗ (BoundedBytes maxLen → Bytes32))]
        symm; rw [SampleableType.prEvent_uniformSample_prod]
        refine prEvent_bind_congr' _ _ _ fun Hout => ?_
        symm; rw [pr_swap ($ᵗ Bytes32) ($ᵗ (BoundedBytes maxLen → Fin (2 ^ 256)))]
        symm; rw [SampleableType.prEvent_uniformSample_prod]
      rw [hpart]
      refine prEvent_bind_le_combo ($ᵗ (BoundedBytes maxLen → Bytes32)) _ _ _ Γ (eL1 + eL2) fun Haux _ => ?_
      let mp := modeFresh (X := X) (V := V) spec hKdfBound (hSigBound pk) (hSeqNonZero pk) toMsg hPrev hSeq Haux
      have hsimB := simSha256Tree_budgets (by omega) (isKdfFresh hKdfBound) isSig hKdfNot32
        p_prev p_seq R_in hPrev hSeq a qH qR hH hR
      have hL2b := singleFreshToLayer2Tree_budgets dom Haux simA ⟨qH, qR, qR, qR⟩
        (hsimB (fun _ => True)).1 (hsimB dom.isKdf).2.2 (hsimB dom.isOut).2.2 (hsimB dom.isSig).2.2
      have hOutNot32 : ∀ ms, (dom.toLayer2Encoding.encodeOut ms).1.val ≠ 32 := fun ms => by
        have := encOutB_len_ge toMsg ms.1 ms.2
        change (encOutB toMsg ms.1 ms.2).1.val ≠ 32; omega
      have hSigNot32 : ∀ x, (dom.toLayer2Encoding.encodeSig x).1.val ≠ 32 := fun x => by
        have := generalSigB_len_ge spec (hSigBound pk) hPrev hSeq x.1 x.2.1 x.2.2 1
        rw [generalSigB_one spec (hHashType pk)] at this
        change (encSigB spec (hSigBound pk) hPrev hSeq x.1 x.2.1 x.2.2).1.val ≠ 32; omega
      have htreeEq_mp : mp.toL2 (fun
          | SingleROMove.output m ρ g => Layer2Move.output m ρ g
          | SingleROMove.request m next => Layer2Move.request m fun rep => mp.toL2 id (next rep)) simA =
          singleFreshToLayer2Tree dom Haux simA := by
        unfold singleFreshToLayer2Tree mp modeFresh; dsimp only; congr 1; funext mv; cases mv <;> rfl
      have hstepB := layer2_fixed_bound_full c dom.toLayer2Encoding red hd.2.1 hd.2.2.1
        (checkSigOfMode (by omega) (isKdfFresh hKdfBound) spec (hSigBound pk) dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a)
        (checkL1OfMode (by omega) (isKdfFresh hKdfBound) spec (hSigBound pk) dom.toLayer2Encoding red toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a)
        changedMessageRule (freshSpec c ι T) embedIdx ⟨qH, qR, qR, qR⟩ H k
        (singleFreshToLayer2Tree dom Haux simA) hL2b.2.1 hL2b.2.2.1 hL2b.2.2.2
        (fun Hs Hm Ho sd Hg1 Hg2 => by
          have h := checkSigOfMode_congr_hsig (by omega) c (freshSpec c ι T) embedIdx
            (isKdfFresh hKdfBound) spec (hHashType pk) (hSigBound pk) dom.toLayer2Encoding red toMsg p_prev p_seq
            checkOfNonAll H k R_in Haux mp hPrev hSeq (fun _ _ => rfl) (fun _ _ _ => rfl) (hSeqNonZero pk)
            hKdfNot32 hOutNot32 hSigNot32 (fun ms x => hd.2.2.2.2.2 ms x)
            (fresh_out_not_kdf hKdfBound toMsg) (fresh_sig_not_kdf hKdfBound spec (hSigBound pk))
            (fresh_singlePre_not_kdf hKdfBound toMsg (fun m o ho => (hmSpk m o ho).2))
            (fun m o ho => (hmSpk m o ho).1) a Hs Hm Ho sd Hg1 Hg2
          dsimp only at h
          have htreeEq' : mp.toL2 (fun
              | SingleROMove.output m ρ g => Layer2Move.output m ρ g
              | SingleROMove.request m next => Layer2Move.request m fun rep => mp.toL2 id (next rep))
              (simSha256Tree (by omega) (isKdfFresh hKdfBound)
                (fun p => ∃ x, dom.toLayer2Encoding.encodeSig x = p) p_prev p_seq R_in hPrev hSeq a) =
              singleFreshToLayer2Tree dom Haux simA := htreeEq_mp
          rw [htreeEq'] at h
          dsimp only
          cases htr : Layer2Strategy.trace { H := H, HkdfSalt := Hs, HkdfMask := Hm, Hout := Ho, Hsig := Hg1 } []
              (singleFreshToLayer2Tree dom Haux simA) with
          | mk mv rest =>
            rw [htr] at h
            cases mv <;> exact h)
        (fun Hs Hs1 Hm Hm1 Ho Hf Hsg Hsg1 ch sd => by
          have h := checkSigOfMode_match_checkL1 (by omega) c (freshSpec c ι T) embedIdx
            (isKdfFresh hKdfBound) spec (hHashType pk) (hSigBound pk) dom.toLayer2Encoding red toMsg p_prev p_seq
            checkOfNonAll H k R_in Haux mp hPrev hSeq (fun _ _ => rfl) (fun _ _ _ => rfl) (hSeqNonZero pk)
            hKdfNot32 hOutNot32 hSigNot32 (fun ms x => hd.2.2.2.2.2 ms x)
            (fresh_out_not_kdf hKdfBound toMsg) (fresh_sig_not_kdf hKdfBound spec (hSigBound pk))
            (fresh_singlePre_not_kdf hKdfBound toMsg (fun m o ho => (hmSpk m o ho).2))
            (fun m o ho => (hmSpk m o ho).1) a Hs Hs1 Hm Hm1 Ho Hf Hsg Hsg1 ch sd
          dsimp only at h
          have htreeEq' : mp.toL2 (fun
              | SingleROMove.output m ρ g => Layer2Move.output m ρ g
              | SingleROMove.request m next => Layer2Move.request m fun rep => mp.toL2 id (next rep))
              (simSha256Tree (by omega) (isKdfFresh hKdfBound)
                (fun p => ∃ x, dom.toLayer2Encoding.encodeSig x = p) p_prev p_seq R_in hPrev hSeq a) =
              singleFreshToLayer2Tree dom Haux simA := htreeEq_mp
          rw [htreeEq'] at h
          dsimp only
          intro h1 h2 h3 h4 h5
          specialize h h1 h2 h3 h4 h5
          cases hrun : Layer2Strategy.run { H := H, HkdfSalt := Hs, HkdfMask := Hm, Hout := Ho, Hsig := fun sp => red.lift (Hf sp) (Hsg sp) }
              (singleFreshToLayer2Tree dom Haux simA) with
          | output m ρ g => rw [hrun] at h; exact h
          | request m next => rw [hrun] at h; exact h)
      have hstepC :
          Pr{let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
             let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
             let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
             let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
             let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
             let ss ← $ᵗ (Fin T → BitVec 256)
             let μs ← $ᵗ (Fin T → BitVec 32)}[
            let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleFreshToLayer2Tree dom Haux simA)
            let chkL := checkL1OfMode (by omega) (isKdfFresh hKdfBound) spec (hSigBound pk) dom.toLayer2Encoding red
              toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a HkdfSalt HkdfMask Hout Hfib HsigS
            match t.run H chal with
            | .output m ρ g => verifyWith c (chkL chal none) H chal pk m ρ g = true
            | .request m next =>
              let rep := (freshSpec c ι T).sign H chal k m ss μs
              let out := (next rep).run H chal
              changedMessageRule m rep out ∧ verifyWith c (chkL chal rep) H chal pk out.1 out.2.1 out.2.2 = true] ≤
          Γ * Pr{let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
                 let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
                 let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
                 let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
                 let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
                 let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
                 let r₀ ← $ᵗ (BitVec 256)
                 let s ← sim pk}[
                let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
                  (singleFreshToLayer2Tree dom Haux simA)
                Malleable.wins c.base H k (c.simTree chal (ι r₀) s t)] +
          Pr{let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
             let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
             let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
             let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
             let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))}[
            let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleFreshToLayer2Tree dom Haux simA)
            Malleable.wins c.base H k (c.botTree chal t)] + eL1 := by
        refine prEvent_bind_le_combo _ _ _ _ Γ eL1 fun HkdfSalt _ =>
          prEvent_bind_le_combo _ _ _ _ Γ eL1 fun HkdfMask _ =>
          prEvent_bind_le_combo _ _ _ _ Γ eL1 fun Hout _ =>
          prEvent_bind_le_combo _ _ _ _ Γ eL1 fun Hfib _ =>
          prEvent_bind_le_combo _ _ _ _ Γ eL1 fun HsigS _ => ?_
        let chkStep3 : Option ((BitVec 256 × BitVec 32) × G × (Fin d → Scalar)) →
            (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar)) →
            P → M × (BitVec 256 × BitVec 32) → (Fin d → Scalar) → G → Bool := fun r chal pk' l z g =>
          let vc := vcacheStep3 (by omega) (isKdfFresh hKdfBound) dom.toLayer2Encoding red toMsg p_prev p_seq
            H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq a
            (fun ch m r' => patch ch m r') pub r chal l
          checkOfNonAll (bip143NonAllValDigest (by omega) spec (hSigBound pk) dom.toLayer2Encoding p_prev p_seq
            R_in Hout Haux hPrev hSeq vc toMsg l.1 l.2.1 l.2.2) pk' z g
        have hwithin : (translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
            (singleFreshToLayer2Tree dom Haux simA)).Within qR :=
          translateTree_within _ _ _ _ _ _ _ _ _ hL2b.2.2.2
        have h13 := fresh_fixed_bound_checkChal c
          (checkL1OfMode (by omega) (isKdfFresh hKdfBound) spec (hSigBound pk) dom.toLayer2Encoding red
            toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a HkdfSalt HkdfMask Hout Hfib HsigS)
          chkStep3 ι sim α Γ hΓ T qR H k hk _ hwithin
          (fun ch1 ch2 rep m next hrun hl1 hl2 => by
            dsimp only [checkL1OfMode]
            rw [vcacheOfRunBeforeOut_congr (by omega) (isKdfFresh hKdfBound) isSig dom.toLayer2Encoding red toMsg p_prev p_seq
              H R_in Haux mp HkdfSalt HkdfMask Hout Hfib HsigS hPrev hSeq hKdfNot32 hOutNot32 hSigNot32
              (fun ms x => hd.2.2.2.2.2 ms x) rfl a ch1 ch2 rep m next _ (by rw [htreeEq_mp]; exact hrun) (by rw [htreeEq_mp]; exact hl1) hl2])
          (fun ρ g₀ w₀ ch m next hrun hfr hne hchk => by
            have hfr' : ∀ l' ∈ (translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
                (singleFreshToLayer2Tree dom Haux simA)).labels H ch,
                ch l' = patch ch m (some (ρ, g₀, w₀)) l' := by
              intro l' hl'
              dsimp only [patch]
              exact (Function.update_of_ne (hfr l' hl') w₀ ch).symm
            dsimp only [chkStep3, checkL1OfMode] at hchk ⊢
            rw [vcacheStep3_eq_runBeforeOut (by omega) (isKdfFresh hKdfBound) isSig dom.toLayer2Encoding red toMsg p_prev p_seq
              H R_in Haux mp HkdfSalt HkdfMask Hout Hfib HsigS hPrev hSeq hKdfNot32 hOutNot32 hSigNot32
              (fun ms x => hd.2.2.2.2.2 ms x) rfl a (fun ch' m' r' => patch ch' m' r') pub
              (some (ρ, g₀, w₀)) ch m next _ hne (by rw [htreeEq_mp]; exact hrun) (by rw [htreeEq_mp]; exact hfr')]
            exact hchk)
          (fun ρ g₀ w₀ l ch hsearch => by
            let vcFixed := vcacheStep3 (by omega) (isKdfFresh hKdfBound) dom.toLayer2Encoding red toMsg p_prev p_seq
              H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq a
              (fun ch' m' r' => patch ch' m' r') pub (some (ρ, g₀, w₀)) ch l
            let fFixed := bip143NonAllValDigest (by omega) spec (hSigBound pk) dom.toLayer2Encoding p_prev p_seq
              R_in Hout Haux hPrev hSeq vcFixed toMsg l.1 l.2.1 l.2.2
            have heq : ∀ u g, chkStep3 (some (ρ, g₀, w₀)) (Function.update ch l u) (c.base.pk k) l u g =
                checkOfNonAll fFixed (c.base.pk k) u g := by
              intro u g
              dsimp only [chkStep3, fFixed, vcFixed]
              rw [vcacheStep3_indep_update (by omega) (isKdfFresh hKdfBound) dom.toLayer2Encoding red toMsg
                (fun _ _ => rfl) p_prev p_seq H R_in (mp.evalKdf HkdfSalt HkdfMask) Hout Haux Hfib HsigS hPrev hSeq a
                (fun ch' m' r' => patch ch' m' r') pub
                (fun ch' m' r' l0 u0 l' _ hne => by
                  have hne' : l' ≠ l0 := fun h => hne (by rw [h])
                  rcases r' with _ | ⟨ρ', g', w'⟩
                  · exact Function.update_of_ne hne' u0 ch'
                  · dsimp only [patch]
                    by_cases hmp : l' = (m', ρ')
                    · subst hmp; simp [Function.update_self]
                    · rw [Function.update_of_ne hmp, Function.update_of_ne hmp, Function.update_of_ne hne'])
                (some (ρ, g₀, w₀)) ch l u]
            refine (le_of_eq (prEvent_iff _ _ _ fun u => exists_congr fun g => by rw [heq u g])).trans ?_
            exact (le_of_eq (SampleableType.prEvent_uniformSample_inst_irrel _ _ _)).trans
              (hα fFixed H k hk l g₀ hsearch))
        refine (le_of_eq ?_).trans (h13.trans (le_of_eq ?_))
        · refine (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun chal => ?_
          rw [pr_swap ($ᵗ (Fin T → BitVec 256)) ($ᵗ (Fin T → BitVec 32))]
          dsimp only [freshSpec]
          rw [OracleComp.prEvent_bind_const]
          refine (SampleableType.prEvent_uniformSample_inst_irrel _ _ _).trans <|
            prEvent_iff _ _ _ fun ss => ?_
          dsimp only [changedMessageRule, pk]
          cases Strategy.run H chal _ <;> rfl
        · dsimp only [eL1]; rw [add_assoc]
      have hstepB' :
          Pr{let rest ← $ᵗ ((Bytes32 × UInt64 → BitVec 256) × (Bytes32 × UInt64 → BitVec 32) ×
                            (BoundedBytes maxLen → Bytes32) × (BoundedBytes maxLen → Fin (2 ^ 256)) × Bytes32)}[
            let o : Layer2Oracles X V Bytes32 UInt64 (BoundedBytes maxLen) Bytes32 (BoundedBytes maxLen) (Fin (2 ^ 256)) (BitVec 256) (BitVec 32) :=
              { H, HkdfSalt := rest.1, HkdfMask := rest.2.1, Hout := rest.2.2.1, Hsig := rest.2.2.2.1 }
            let aL2 := singleFreshToLayer2Tree dom Haux simA
            let chal := layer2Chal dom.toLayer2Encoding red o.Hout o.Hsig
            match aL2.run o with
            | .output m ρ g =>
              verifyWith c (checkSigOfMode (by omega) (isKdfFresh hKdfBound) spec (hSigBound pk)
                dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
                o.HkdfSalt o.HkdfMask o.Hout o.Hsig none) o.H chal pk m ρ g = true
            | .request m next =>
              let ss : Fin T → BitVec 256 := fun e => o.HkdfSalt (rest.2.2.2.2, embedIdx e)
              let μs : Fin T → BitVec 32 := fun e => o.HkdfMask (rest.2.2.2.2, embedIdx e)
              let rep := (freshSpec c ι T).sign o.H chal k m ss μs
              let out := (next rep).run o
              changedMessageRule m rep out ∧
                verifyWith c (checkSigOfMode (by omega) (isKdfFresh hKdfBound) spec (hSigBound pk)
                  dom.toLayer2Encoding toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a
                  o.HkdfSalt o.HkdfMask o.Hout o.Hsig rep) o.H chal pk out.1 out.2.1 out.2.2 = true] ≤
          Pr{let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
             let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
             let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
             let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
             let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
             let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
             let ss ← $ᵗ (Fin T → BitVec 256)
             let μs ← $ᵗ (Fin T → BitVec 32)}[
            let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
              (singleFreshToLayer2Tree dom Haux simA)
            let chkL := checkL1OfMode (by omega) (isKdfFresh hKdfBound) spec (hSigBound pk) dom.toLayer2Encoding red
              toMsg p_prev p_seq checkOfNonAll H R_in Haux mp hPrev hSeq a HkdfSalt HkdfMask Hout Hfib HsigS
            match t.run H chal with
            | .output m ρ g => verifyWith c (chkL chal none) H chal pk m ρ g = true
            | .request m next =>
              let rep := (freshSpec c ι T).sign H chal k m ss μs
              let out := (next rep).run H chal
              changedMessageRule m rep out ∧ verifyWith c (chkL chal rep) H chal pk out.1 out.2.1 out.2.2 = true] + eL2 := by
        refine (le_of_eq ?_).trans (hstepB.trans (le_of_eq ?_))
        · exact (SampleableType.prEvent_uniformSample_inst_irrel _ _ _).trans <|
            prEvent_iff _ _ _ fun _ => by dsimp only [pk]; cases Layer2Strategy.run _ _ <;> rfl
        · dsimp only [freshSpec, eL2, nOut]
          rw [add_assoc, add_assoc]
          refine congrArg₂ (· + ·) ?_ (by ac_rfl)
          exact (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun _ =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun _ =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun _ =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun _ =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun _ =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun chal =>
            (prEvent_uniformSample_bind_inst_irrel _ _ _).trans <|
            prEvent_bind_congr' _ _ _ fun _ =>
            (SampleableType.prEvent_uniformSample_inst_irrel _ _ _).trans <|
            prEvent_iff _ _ _ fun _ => by cases Strategy.run H chal _ <;> rfl
      exact hstepB'.trans (by calc _ ≤ (_ + eL1) + eL2 := add_le_add hstepC le_rfl
        _ = _ + (eL1 + eL2) := by rw [add_assoc])
    have havg3 :
        Pr{let hPrev ← $ᵗ Bytes32
           let hSeq ← $ᵗ Bytes32
           let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let RO ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let seed ← $ᵗ Bytes32}[
          let ctx := spec.toContext hPrev hSeq
          let dom := (bip143FreshDomain ctx hKdfBound
            (bip143EncodeSig_toContext_le spec (hSigBound pk) hPrev hSeq)).comapMsg toMsg
          let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
          let simA := simSha256Tree (by omega) (isKdfFresh hKdfBound) isSig p_prev p_seq R_in hPrev hSeq a
          let chal := singleROChal dom.encOut dom.encSig red RO
          let tr1 := traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
            (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) [] [] a
          let chk cPre (pk' : P) (l : M × (BitVec 256 × BitVec 32)) (z : Fin d → Scalar) (g : G) : Bool :=
            checkOfNonAll (fun i v => bip143NonAllSimDigest (by omega) spec (hSigBound pk) p_prev p_seq R_in RO
              hPrev hSeq cPre toMsg l.1 l.2.1 l.2.2 i v) pk' z g
          match simA.run H RO with
          | .output m ρ g =>
            verifyWith c (chk (cacheBefore (encOutB toMsg m ρ.1) tr1.2.1)) H chal pk m ρ g = true
          | .request m next =>
            let ρs : Fin T → BitVec 256 × BitVec 32 := fun j =>
              ι (dom.saltEquiv (RO (dom.encKdf (seed, embedIdx j))))
            let rep := c.sign H chal k m ρs
            let out := (next rep).run H RO
            let tr2 := match tr1.1 with
              | .output _ _ _ => tr1.2.1
              | .request _ next0 =>
                (traceSha256Strat (isKdfFresh hKdfBound) toMsg p_prev p_seq H RO R_in
                  (resolve32 (by omega) p_prev p_seq R_in RO hPrev hSeq) tr1.2.1 tr1.2.2 (next0 rep)).2.1
            out.1 ≠ m ∧ verifyWith c (chk (cacheBefore (encOutB toMsg out.1 out.2.1.1) tr2)) H chal pk out.1 out.2.1 out.2.2 = true] ≤
        _ + (eL1 + eL2) :=
      prEvent_bind_le_combo _ _ _ _ Γ (eL1 + eL2) fun hPrev _ =>
        prEvent_bind_le_combo _ _ _ _ Γ (eL1 + eL2) fun hSeq _ =>
          prEvent_bind_le_combo _ _ _ _ Γ (eL1 + eL2) fun R_in _ => hinner hPrev hSeq R_in
    exact hsha.trans (by calc _ ≤ (_ + (eL1 + eL2)) + eSha := add_le_add havg3 le_rfl
      _ = _ + (eL1 + eL2 + eSha) := by rw [add_assoc])
  -- Step 3: Average `hfixed_a` over `(H, k, a)` and plug in `hB1`, `hB2`.
  have hreorder :
      advSha256Fresh c hKdfBound specOfPk hSigBound toMsg red checkOfNonAll changedMessageRule ι embedIdx adv =
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let R ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let seed ← $ᵗ Bytes32}[
        let pk := c.base.pk k
        let chal := sha256dChal (by omega) (specOfPk pk) (hSigBound pk) toMsg red R
        let chk := checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R
        match a.run H R with
        | .output m ρ g => verifyWith c chk H chal pk m ρ g = true
        | .request m next =>
          let ρs : Fin T → BitVec 256 × BitVec 32 := fun j =>
            ι (bytes32EquivBitVec256 (R (toBoundedBytes (kdfFreshPreimage (seed, embedIdx j))
              (by rw [kdfFreshPreimage_length]; exact hKdfBound))))
          let rep := c.sign H chal k m ρs
          let out := (next rep).run H R
          out.1 ≠ m ∧ verifyWith c chk H chal pk out.1 out.2.1 out.2.2 = true] := by
    unfold advSha256Fresh changedMessageRule
    refine prEvent_bind_congr' _ _ _ fun H =>
      prEvent_bind_congr' _ _ _ fun k => ?_
    rw [prEvent_swap ($ᵗ (BoundedBytes maxLen → Bytes32)) (adv (c.base.pk k))]
  rw [hreorder]
  have havg :
      Pr{let H ← $ᵗ (X → V)
         let k ← c.base.keygen H
         let a ← adv (c.base.pk k)
         let R ← $ᵗ (BoundedBytes maxLen → Bytes32)
         let seed ← $ᵗ Bytes32}[
        let pk := c.base.pk k
        let chal := sha256dChal (by omega) (specOfPk pk) (hSigBound pk) toMsg red R
        let chk := checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R
        match a.run H R with
        | .output m ρ g => verifyWith c chk H chal pk m ρ g = true
        | .request m next =>
          let ρs : Fin T → BitVec 256 × BitVec 32 := fun j =>
            ι (bytes32EquivBitVec256 (R (toBoundedBytes (kdfFreshPreimage (seed, embedIdx j))
              (by rw [kdfFreshPreimage_length]; exact hKdfBound))))
          let rep := c.sign H chal k m ρs
          let out := (next rep).run H R
          out.1 ≠ m ∧ verifyWith c chk H chal pk out.1 out.2.1 out.2.2 = true] ≤
      Γ * Malleable.advantage c.base (simReductionVia c ι sim A₁) +
      Malleable.advantage c.base (c.botReduction A₁) + (eL1 + eL2 + eSha) := by
    rw [hsim_eq, hbot_eq]
    refine prEvent_bind_le_combo ($ᵗ (X → V)) _ _ _ Γ (eL1 + eL2 + eSha) fun H _ =>
      prEvent_bind_le_combo (c.base.keygen H) _ _ _ Γ (eL1 + eL2 + eSha) fun k hk => ?_
    have hSimExp :
        Pr{let a₁ ← A₁ (c.base.pk k)
           let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
           let r₀ ← $ᵗ (BitVec 256)
           let s ← sim (c.base.pk k)}[
          Malleable.wins c.base H k (c.simTree chal (ι r₀) s a₁)] =
        Pr{let a ← adv (c.base.pk k)
           let hPrev ← $ᵗ Bytes32
           let hSeq ← $ᵗ Bytes32
           let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
           let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
           let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
           let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
           let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))
           let r₀ ← $ᵗ (BitVec 256)
           let s ← sim (c.base.pk k)}[
          let pk := c.base.pk k
          let ctx := (specOfPk pk).toContext hPrev hSeq
          let dom := (bip143FreshDomain ctx hKdfBound
            (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) hPrev hSeq)).comapMsg toMsg
          let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
          let simA := simSha256Tree (by omega) (isKdfFresh hKdfBound) isSig
            (prevoutsPre (specOfPk pk) (by omega)) (sequencePre (specOfPk pk) (by omega)) R_in hPrev hSeq a
          let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
            (singleFreshToLayer2Tree dom Haux simA)
          Malleable.wins c.base H k (c.simTree chal (ι r₀) s t)] := by
      simp only [A₁, sha256FreshToLayer1Adv, prEvent_norm]
    have hBotExp :
        Pr{let a₁ ← A₁ (c.base.pk k)
           let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))}[
          Malleable.wins c.base H k (c.botTree chal a₁)] =
        Pr{let a ← adv (c.base.pk k)
           let hPrev ← $ᵗ Bytes32
           let hSeq ← $ᵗ Bytes32
           let R_in ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let Haux ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let HkdfSalt ← $ᵗ (Bytes32 × UInt64 → BitVec 256)
           let HkdfMask ← $ᵗ (Bytes32 × UInt64 → BitVec 32)
           let Hout ← $ᵗ (BoundedBytes maxLen → Bytes32)
           let Hfib ← $ᵗ (BoundedBytes maxLen → red.Fiber)
           let HsigS ← $ᵗ (BoundedBytes maxLen → Scalar)
           let chal ← $ᵗ (M × (BitVec 256 × BitVec 32) → (Fin d → Scalar))}[
          let pk := c.base.pk k
          let ctx := (specOfPk pk).toContext hPrev hSeq
          let dom := (bip143FreshDomain ctx hKdfBound
            (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) hPrev hSeq)).comapMsg toMsg
          let isSig : BoundedBytes maxLen → Prop := fun p => ∃ x, dom.encSig x = p
          let simA := simSha256Tree (by omega) (isKdfFresh hKdfBound) isSig
            (prevoutsPre (specOfPk pk) (by omega)) (sequencePre (specOfPk pk) (by omega)) R_in hPrev hSeq a
          let t := translateTree dom.toLayer2Encoding red HkdfSalt HkdfMask Hout Hfib HsigS
            (singleFreshToLayer2Tree dom Haux simA)
          Malleable.wins c.base H k (c.botTree chal t)] := by
      simp only [A₁, sha256FreshToLayer1Adv, prEvent_norm]
    rw [hSimExp, hBotExp]
    exact prEvent_bind_le_combo (adv (c.base.pk k)) _ _ _ Γ (eL1 + eL2 + eSha) fun a ha => hfixed_a H k hk a ha
  have hfin := havg.trans (add_le_add (add_le_add (mul_le_mul' le_rfl hB1) hB2) le_rfl)
  have hcardBV : Fintype.card (BitVec 256) = 2 ^ 256 :=
    (Fintype.card_congr bytes32EquivBitVec256.symm).trans card_bytes32
  simp only [eL1, eL2, eSha, card_bytes32, hcardBV, nOut, nIn, add_assoc] at hfin ⊢
  exact hfin

end Sha256ROMaster

end Introspection.Script.TwoLevel

