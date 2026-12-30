import Introspection.Script.TwoLevel.Sha256RO
import Introspection.Script.TwoLevel.LockCommon
import PQSB.Script.Segwit

/-! ## Concrete Changed-Payment Experiment, Adversary Translation, and Named Refinement Obligations

    Replaces the unconstrained `BitcoinRefinementAssumptions` (`realForgeProb ≤ singleROAdv + epsCore + epsImpl`)
    with:
    1. A concrete changed-payment Bitcoin spend experiment (`realChangedPaymentAdv`) where a
       bounded adversary (`ConcreteSpendAdversary`) interacts adaptively with `(H, R)` within
       explicit query budgets `(qH, qR)`, optionally invokes the real Rust signer on one payment
       `m`, and outputs a concrete Bitcoin spend transaction `(m', (s', lt'), w')` carrying a
       SegWit witness stack `w' : List ByteArray`.
    2. A budget-preserving translation (`translateConcreteAdv`, `translateConcreteAdv_budget`)
       mapping any `ConcreteSpendAdversary` to a `SingleROAdversary` with the exact same `(qH, qR)`
       budgets (zero extra oracle queries) using a deterministic, zero-oracle-query witness
       extractor `extractPayload : List ByteArray → Option G`.
    3. Two explicit, precise, zero-free-epsilon refinement obligations separating:
       - (a) `BitcoinCoreConsensusObligation`: Bitcoin Core P2WSH consensus acceptance refines to
         Lean's `evalSegwitV0` under `CryptoSpec` with literal BIP-143 double-SHA-256 digests from
         the shared public table `R` and `HASH160`/`RIPEMD160` consistency with `H` on the witness
         openings;
       - (b) `RustSignerKeygenObligation`: the Rust `lygos-qsb` key generator and signer implement
         the modelled bucketed keygen, KDF/BIP-143 scan, and witness assembly.
    4. Master refinement theorems (`realChangedPayment_le_sha256TwoLevel` and
       `realChangedPayment_le_sha256Fresh`) composing those named obligations with each lock's
       **proved** `evalSegwitV0 → verifyWith` soundness bridge to bound `realChangedPaymentAdv`
       directly by `advSha256TwoLevel` / `advSha256Fresh` with zero free epsilons. -/

namespace Introspection.Script.TwoLevel.ConcreteRefinement

open OracleComp OracleSpec Malleable Introspection.Script Introspection.Script.TwoLevel
open Introspection.Script.TwoLevel.Locks
open scoped ENNReal

set_option linter.concreteInstances false

/-! ## 1. Canonical 20-Byte Commitment Encoding (`BitVec 160 ↪ ByteArray`) -/

/-- Canonical little-endian 20-byte encoding of a 160-bit commitment/tag digest. -/
def bitVec160ToByteArray (x : BitVec 160) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin 20 => UInt8.ofNat ((x.toNat / 256 ^ i.val) % 256))

/-- Little-endian 20-byte decoder inverse to `bitVec160ToByteArray`. -/
def byteArrayToBitVec160 (b : ByteArray) : BitVec 160 :=
  BitVec.ofNat 160 (Finset.univ.sum fun i : Fin 20 =>
    (if hi : i.val < b.data.size then b.data[i.val] else 0).toNat * 256 ^ i.val)

theorem bitVec160ToByteArray_size (x : BitVec 160) : (bitVec160ToByteArray x).size = 20 := by
  simp [bitVec160ToByteArray, ByteArray.size]

private theorem sum_base256_digits (n : Nat) :
    ∀ k : Nat, (Finset.range k).sum (fun i => ((n / 256 ^ i) % 256) * 256 ^ i) = n % 256 ^ k
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_base256_digits n k]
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

theorem byteArrayToBitVec160_toByteArray (x : BitVec 160) :
    byteArrayToBitVec160 (bitVec160ToByteArray x) = x := by
  apply BitVec.eq_of_toNat_eq
  have hget : ∀ i : Fin 20,
      (if hi : i.val < (bitVec160ToByteArray x).data.size
        then (bitVec160ToByteArray x).data[i.val]
        else 0).toNat =
        (x.toNat / 256 ^ i.val) % 256 := by
    intro i
    have hi : i.val < (bitVec160ToByteArray x).data.size := by
      simp [bitVec160ToByteArray, i.isLt]
    rw [dite_eq_left hi]
    change ((Array.ofFn fun j : Fin 20 => UInt8.ofNat ((x.toNat / 256 ^ j.val) % 256))[i.val]'(by simp [i.isLt])).toNat = _
    rw [Array.getElem_ofFn, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 256))
  have hsum : (Finset.univ.sum fun i : Fin 20 =>
      (if hi : i.val < (bitVec160ToByteArray x).data.size
        then (bitVec160ToByteArray x).data[i.val] else 0).toNat * 256 ^ i.val) =
      (Finset.univ.sum fun i : Fin 20 => ((x.toNat / 256 ^ i.val) % 256) * 256 ^ i.val) :=
    Finset.sum_congr rfl fun i _ => congrArg (· * 256 ^ i.val) (hget i)
  unfold byteArrayToBitVec160
  rw [hsum, BitVec.toNat_ofNat]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((x.toNat / 256 ^ i) % 256) * 256 ^ i) 20,
    sum_base256_digits x.toNat 20]
  have hpow : (256 : Nat) ^ 20 = 2 ^ 160 := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]
  rw [hpow, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x.isLt]

theorem bitVec160ToByteArray_injective : Function.Injective bitVec160ToByteArray := by
  intro x y h
  have := congrArg byteArrayToBitVec160 h
  simpa only [byteArrayToBitVec160_toByteArray] using this

/-- Embedding form of `bitVec160ToByteArray`. -/
def bitVec160ToByteArrayEmb : BitVec 160 ↪ ByteArray :=
  ⟨bitVec160ToByteArray, bitVec160ToByteArray_injective⟩

/-! ## 2. BIP-143 Digest Agreement at `SIGHASH_ALL` (`v = 1`) -/

/-- At `v = 1` (`SIGHASH_ALL`) and `spec.hashType = 1`, `bip143NonAllSha256dDigest` under
    `spec.toContextWithR h36 R` reduced by `red` coincides literally with `sha256dChal`. -/
theorem bip143NonAllSha256dDigest_one_eq_sha256dChal {M Scalar : Type} {d maxLen : Nat}
    [SampleableType Scalar]
    (h36 : 36 ≤ maxLen) (spec : Bip143VaultSpec d) (hht : spec.hashType = 1)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (R : BoundedBytes maxLen → Bytes32)
    (m : M) (s : BitVec 256) (lt : BitVec 32) (i : Fin d) :
    red.reduce (bip143NonAllSha256dDigest (by omega) (spec.toContextWithR h36 R)
      (bip143EncodeSig_toContext_le spec hSigBound _ _) R (toMsg m) s lt i 1) =
    sha256dChal h36 spec hSigBound toMsg red R (m, s, lt) i := by
  unfold bip143NonAllSha256dDigest sha256dChal
  dsimp only
  have hout : bip143GeneralOutputsSha256d (by omega) R (toMsg m) (bytes32EquivBitVec256.symm s) 1 =
      sha256d (by omega) R (toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm s))
        (by have h := (toMsg m).2; simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)) := by
    unfold bip143GeneralOutputsSha256d
    have h12 : (1 : Fin 256).val % 32 ≠ 2 ∧ (1 : Fin 256).val % 32 ≠ 3 := by decide
    rw [ite_eq_left h12]
  have hpre : bip143GeneralPreimage (spec.toContextWithR h36 R) i
      (bip143GeneralOutputsSha256d (by omega) R (toMsg m) (bytes32EquivBitVec256.symm s) 1)
      (uint32EquivBitVec32.symm lt) 1 =
      bip143EncodeSig (spec.toContextWithR h36 R)
        (i, sha256d (by omega) R (toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm s))
          (by have h := (toMsg m).2; simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h)),
          uint32EquivBitVec32.symm lt) := by
    rw [hout]
    unfold bip143GeneralPreimage bip143EncodeSig
    simp [Bip143VaultSpec.toContextWithR, Bip143VaultSpec.toContext, hht]
  have htb : ∀ {xs ys : List UInt8} (hx : xs.length ≤ maxLen) (hy : ys.length ≤ maxLen),
      xs = ys → toBoundedBytes xs hx = toBoundedBytes ys hy := by
    intro xs ys hx hy hxy; subst hxy; exact toBoundedBytes_proof_irrel xs hx hy
  exact congrArg red.reduce (congrArg bytes32EquivFin256
    (congrArg (sha256d (by omega) R) (htb _ _ hpre)))

/-! ## 3. Real Changed-Payment Bitcoin Experiment & Bounded Concrete Adversary -/

/-- One move of a concrete Bitcoin changed-payment adversary: either immediately outputs a concrete
    spend transaction `(m, (s, lt), w)` carrying a SegWit witness stack `w : List ByteArray`, or
    submits one payment `m` to the real signer and continues adaptively after receiving the signed
    nonce/locktime and witness stack. -/
inductive ConcreteSpendMove (X V M RawPreimage : Type) : Type
  | output (m : M) (ρ : BitVec 256 × BitVec 32) (w : List ByteArray)
  | request (m : M)
      (next : Option ((BitVec 256 × BitVec 32) × List ByteArray) →
        SingleROStrategy X V RawPreimage (M × (BitVec 256 × BitVec 32) × List ByteArray))

/-- Decision tree of a concrete Bitcoin changed-payment adversary with adaptive `(H, R)` access. -/
abbrev ConcreteSpendTree (X V M RawPreimage : Type) : Type :=
  SingleROStrategy X V RawPreimage (ConcreteSpendMove X V M RawPreimage)

/-- Randomized concrete changed-payment adversary parameterized by the vault public key `pk : P`. -/
abbrev ConcreteSpendAdversary (X V P M RawPreimage : Type) : Type :=
  P → ProbComp (ConcreteSpendTree X V M RawPreimage)

/-- Total `H`-query budget predicate on a `ConcreteSpendMove`. -/
def ConcreteSpendMove.HashWithin {X V M RawPreimage : Type} :
    ConcreteSpendMove X V M RawPreimage → Nat → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).HashWithin (fun _ _ => True) q

/-- Total `R`-query budget predicate on a `ConcreteSpendMove`. -/
def ConcreteSpendMove.ROWithin {X V M RawPreimage : Type} :
    ConcreteSpendMove X V M RawPreimage → Nat → Prop
  | .output _ _ _, _ => True
  | .request _ next, q => ∀ r, (next r).PredROWithin (fun _ => True) (fun _ _ => True) q

/-- Explicit total `(qH, qR)` primitive-query budget for a concrete changed-payment adversary. -/
def ConcreteSpendBudgetOK {X V P M RawPreimage : Type}
    (adv : ConcreteSpendAdversary X V P M RawPreimage) (qH qR : Nat) : Prop :=
  ∀ pk, ∀ a ∈ support (adv pk),
    a.HashWithin ConcreteSpendMove.HashWithin qH ∧
    a.PredROWithin (fun _ => True) ConcreteSpendMove.ROWithin qR

/-- **Real Changed-Payment Bitcoin Spend Experiment.**
    Samples the commitment hash oracle `H`, runs `realKeygen H`, gives `realPk k` to the bounded
    concrete adversary `adv`, samples the shared public SHA-256 oracle `R` and secret signer seed
    `seed`, allows at most one call to `realSign H R k seed m`, and checks whether the adversary
    outputs a spend `(m', (s', lt'), w')` with `m' ≠ m` (if a signature was requested) accepted by
    Bitcoin Core consensus (`coreAccepts`). -/
noncomputable def realChangedPaymentAdv {X V K P M : Type} {maxLen : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    (realKeygen : (X → V) → ProbComp K)
    (realPk : K → P)
    (realSign : (X → V) → (BoundedBytes maxLen → Bytes32) → K → Bytes32 → M →
      Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (X → V) → (BoundedBytes maxLen → Bytes32) → P →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (adv : ConcreteSpendAdversary X V P M (BoundedBytes maxLen)) : ℝ≥0∞ :=
  Pr{let H ← $ᵗ (X → V)
     let k ← realKeygen H
     let R ← $ᵗ (BoundedBytes maxLen → Bytes32)
     let a ← adv (realPk k)
     let seed ← $ᵗ Bytes32}[
    match a.run H R with
    | .output m ρ w => coreAccepts H R (realPk k) m ρ.1 ρ.2 w = true
    | .request m next =>
      let rep := realSign H R k seed m
      let out := (next rep).run H R
      out.1 ≠ m ∧ coreAccepts H R (realPk k) out.1 out.2.1.1 out.2.1.2 out.2.2 = true]

/-! ## 4. Budget-Preserving Adversary and Transcript Translation -/

/-- Map a `SingleROStrategy`'s output leaves via a pure function `f`, forwarding every `H` and `R`
    query identically (zero extra queries). -/
def mapSingleROStrategy {X V RawPreimage α β : Type} (f : α → β) :
    SingleROStrategy X V RawPreimage α → SingleROStrategy X V RawPreimage β
  | .done a => .done (f a)
  | .hash x k => .hash x fun v => mapSingleROStrategy f (k v)
  | .ro p k => .ro p fun r => mapSingleROStrategy f (k r)

theorem mapSingleROStrategy_run {X V RawPreimage α β : Type} (f : α → β)
    (H : X → V) (R : RawPreimage → Bytes32) (st : SingleROStrategy X V RawPreimage α) :
    (mapSingleROStrategy f st).run H R = f (st.run H R) := by
  induction st with
  | done a => rfl
  | hash x k ih => exact ih (H x)
  | ro p k ih => exact ih (R p)

theorem mapSingleROStrategy_hashWithin {X V RawPreimage α β : Type} (f : α → β)
    {Pα : α → Nat → Prop} {Pβ : β → Nat → Prop}
    (hf : ∀ a q, Pα a q → Pβ (f a) q)
    (st : SingleROStrategy X V RawPreimage α) (q : Nat)
    (h : st.HashWithin Pα q) :
    (mapSingleROStrategy f st).HashWithin Pβ q := by
  induction h with
  | done out q hl => exact .done (f out) q (hf out q hl)
  | hash x next q _ ih => exact .hash x (fun v => mapSingleROStrategy f (next v)) q ih
  | ro p next q _ ih => exact .ro p (fun d => mapSingleROStrategy f (next d)) q ih

theorem mapSingleROStrategy_predROWithin {X V RawPreimage α β : Type} (f : α → β)
    (pred : RawPreimage → Prop) {Pα : α → Nat → Prop} {Pβ : β → Nat → Prop}
    (hf : ∀ a q, Pα a q → Pβ (f a) q)
    (st : SingleROStrategy X V RawPreimage α) (q : Nat)
    (h : st.PredROWithin pred Pα q) :
    (mapSingleROStrategy f st).PredROWithin pred Pβ q := by
  induction h with
  | done out q hl => exact .done (f out) q (hf out q hl)
  | hash x next q _ ih => exact .hash x (fun v => mapSingleROStrategy f (next v)) q ih
  | roHit p next q hp _ ih => exact .roHit p (fun d => mapSingleROStrategy f (next d)) q hp ih
  | roMiss p next q hnp _ ih => exact .roMiss p (fun d => mapSingleROStrategy f (next d)) q hnp ih

/-- Translate a concrete spend move into a `SingleROMove` using deterministic witness assembly
    (for the signer's reply) and deterministic, zero-oracle-query witness extraction (for the
    adversary's output). -/
def translateConcreteMove {X V M G RawPreimage : Type}
    (assembleWitness : M → (BitVec 256 × BitVec 32) → G → List ByteArray)
    (extractPayload : List ByteArray → Option G) (defaultG : G) :
    ConcreteSpendMove X V M RawPreimage → SingleROMove X V M (BitVec 256) (BitVec 32) G RawPreimage
  | .output m ρ w => .output m ρ ((extractPayload w).getD defaultG)
  | .request m next =>
    .request m fun rep =>
      let wRep := rep.map fun x => (x.1, assembleWitness m x.1 x.2)
      mapSingleROStrategy (fun out => (out.1, out.2.1, (extractPayload out.2.2).getD defaultG))
        (next wRep)

/-- Translate a `ConcreteSpendTree` into a `SingleROTree` with identical `(H, R)` queries. -/
def translateConcreteTree {X V M G RawPreimage : Type}
    (assembleWitness : M → (BitVec 256 × BitVec 32) → G → List ByteArray)
    (extractPayload : List ByteArray → Option G) (defaultG : G)
    (t : ConcreteSpendTree X V M RawPreimage) :
    SingleROTree X V M (BitVec 256) (BitVec 32) G RawPreimage :=
  mapSingleROStrategy (translateConcreteMove assembleWitness extractPayload defaultG) t

/-- Translate a randomized `ConcreteSpendAdversary` into a `SingleROAdversary`. -/
def translateConcreteAdv {X V P M G RawPreimage : Type}
    (assembleWitness : P → M → (BitVec 256 × BitVec 32) → G → List ByteArray)
    (extractPayload : List ByteArray → Option G) (defaultG : G)
    (adv : ConcreteSpendAdversary X V P M RawPreimage) :
    SingleROAdversary X V P M (BitVec 256) (BitVec 32) G RawPreimage :=
  fun pk => translateConcreteTree (assembleWitness pk) extractPayload defaultG <$> adv pk

/-- **Exact Budget Preservation:** translating a concrete spend adversary preserves its `(qH, qR)`
    query budgets identically (zero extra `H` or `R` queries). -/
theorem translateConcreteAdv_budget {X V P M G RawPreimage : Type}
    (assembleWitness : P → M → (BitVec 256 × BitVec 32) → G → List ByteArray)
    (extractPayload : List ByteArray → Option G) (defaultG : G)
    (adv : ConcreteSpendAdversary X V P M RawPreimage) (qH qR : Nat)
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    SingleROTotalBudgetOK (translateConcreteAdv assembleWitness extractPayload defaultG adv) qH qR := by
  intro pk a' ha'
  unfold translateConcreteAdv at ha'
  rw [support_map] at ha'
  obtain ⟨a, ha, rfl⟩ := ha'
  obtain ⟨hH, hR⟩ := hb pk a ha
  refine ⟨?_, ?_⟩
  · exact mapSingleROStrategy_hashWithin _ (fun mv q hmv => by
      cases mv with
      | output m ρ w => trivial
      | request m next =>
        intro rep
        exact mapSingleROStrategy_hashWithin _ (fun _ _ _ => trivial) _ q (hmv _)) a qH hH
  · exact mapSingleROStrategy_predROWithin _ (fun _ => True) (fun mv q hmv => by
      cases mv with
      | output m ρ w => trivial
      | request m next =>
        intro rep
        exact mapSingleROStrategy_predROWithin _ (fun _ => True) (fun _ _ _ => trivial) _ q (hmv _)) a qR hR

/-! ## 5. Named Concrete Refinement Obligations (No Free Epsilons) -/

/-- **Obligation (a): Bitcoin Core P2WSH Consensus Refinement.**
    Names the exact consensus-level claim linking Bitcoin Core's acceptance predicate `coreAccepts`
    on the funded witness script `lockScript pk` to Lean's SegWit v0 interpreter `evalSegwitV0`
    under `CryptoSpec`, with literal BIP-143 double-SHA-256 digests derived from the shared public
    SHA-256 random oracle `R` and `HASH160`/`RIPEMD160` consistency (`witnessHashChainOK`) on the
    witness openings. No unconstrained additive error `epsCore` is permitted. -/
structure BitcoinCoreConsensusObligation {X V P M : Type} {q d maxLen : Nat}
    [Fact q.Prime] [SampleableType (ZMod q)] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : PQSB.CurveData q E)
    (h36 : 36 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) (ZMod q))
    (lockScript : P → ByteArray)
    (codeAfterSep : P → Fin d → ByteArray)
    (witnessHashChainOK : PQSB.Script.CryptoOps → (X → V) → P → List ByteArray → Prop)
    (coreAccepts : (X → V) → (BoundedBytes maxLen → Bytes32) → P →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool) : Prop where
  accepts_refines :
    ∀ H R pk m s lt w,
      coreAccepts H R pk m s lt w = true →
      ∃ (ops : PQSB.Script.CryptoOps)
        (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod q)
        (decodePt : ByteArray → Option E),
        PQSB.Script.CryptoSpec ops C dig decodePt ∧
        PQSB.Script.evalSegwitV0 ops (lockScript pk) w = true ∧
        (∀ (k : Fin d) (v : Fin 256),
          dig .witnessV0 (codeAfterSep pk k) v =
            red.reduce
              (bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
                (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
                R (toMsg m) s lt k v)) ∧
        witnessHashChainOK ops H pk w

/-- **Obligation (b): Rust Signer and Keygen Implementation Refinement.**
    Names the exact software-implementation claim that the concrete Rust `lygos-qsb` key generator
    and signer match the modelled bucketed key distribution, key-retry checks, BIP-143 preimage
    serialization, KDF calls, complete ordered scan, and deterministic witness assembly
    `assembleWitness`. No unconstrained additive error `epsImpl` is permitted. -/
structure RustSignerKeygenObligation {X V K P M G : Type} {maxLen : Nat}
    (c_keygen : (X → V) → ProbComp K)
    (c_pk : K → P)
    (modelSign : (X → V) → (BoundedBytes maxLen → Bytes32) → K → Bytes32 → M →
      Option ((BitVec 256 × BitVec 32) × G))
    (realKeygen : (X → V) → ProbComp K)
    (realPk : K → P)
    (realSign : (X → V) → (BoundedBytes maxLen → Bytes32) → K → Bytes32 → M →
      Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (assembleWitness : P → M → (BitVec 256 × BitVec 32) → G → List ByteArray) : Prop where
  keygen_eq : ∀ H, realKeygen H = c_keygen H
  pk_eq : realPk = c_pk
  sign_eq : ∀ H k, k ∈ support (c_keygen H) → ∀ R seed m,
    realSign H R k seed m =
      (modelSign H R k seed m).map (fun x => (x.1, assembleWitness (c_pk k) m x.1 x.2))

/-! ## 6. Master Concrete-to-Model Refinement Theorems (Two-Level `2×` and Normal `fresh`) -/

/-- Modelled two-level signing function in the public SHA-256 ROM experiment. -/
noncomputable def sha256TwoLevelModelSign {X V K P N S_sig M G Scalar : Type} {t d E maxLen : Nat}
    [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (act : BitVec 32 → BitVec 32 → BitVec 32) (sched : EpochSchedule (BitVec 32) E)
    (embedIdx : Fin E ↪ UInt64)
    (H : X → V) (R : BoundedBytes maxLen → Bytes32) (k : K) (seed : Bytes32) (m : M) :
    Option ((BitVec 256 × BitVec 32) × G) :=
  let chal := sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R
  let ss : Fin E → BitVec 256 := fun e =>
    bytes32EquivBitVec256 (R (toBoundedBytes (kdfSaltPreimage (seed, embedIdx e))
      (by rw [kdfSaltPreimage_length]; exact hKdfBound)))
  let μs : Fin E → BitVec 32 := fun e =>
    (bytes32MaskEquiv (R (toBoundedBytes (kdfMaskPreimage (seed, embedIdx e))
      (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1
  signTwoLevel c act sched H chal k m ss μs

/-- Modelled Normal (`fresh`) signing function in the public SHA-256 ROM experiment. -/
noncomputable def sha256FreshModelSign {X V K P N S_sig M G Scalar : Type} {t d T maxLen : Nat}
    [SampleableType Scalar]
    (c : Construction X V K P N S_sig t (Fin d → Scalar) G)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) Scalar)
    (ι : BitVec 256 ↪ BitVec 256 × BitVec 32) (embedIdx : Fin T ↪ UInt64)
    (H : X → V) (R : BoundedBytes maxLen → Bytes32) (k : K) (seed : Bytes32) (m : M) :
    Option ((BitVec 256 × BitVec 32) × G) :=
  let chal := sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R
  let ρs : Fin T → BitVec 256 × BitVec 32 := fun j =>
    ι (bytes32EquivBitVec256 (R (toBoundedBytes (kdfFreshPreimage (seed, embedIdx j))
      (by rw [kdfFreshPreimage_length]; exact hKdfBound))))
  c.sign H chal k m ρs

private theorem prEvent_uniformSample_bind_inst_irrel {α : Type}
    (s₁ s₂ : SampleableType α) (P : α → ProbComp Prop) :
    prEvent (@uniformSample α s₁ >>= P) = prEvent (@uniformSample α s₂ >>= P) := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    SampleableType.evalDist_uniformSample_inst_irrel s₁ s₂]

/-- **Concrete-to-Model Refinement for Two-Level (`2×`) Signing (Zero Free Epsilons):**
    Under `BitcoinCoreConsensusObligation`, `RustSignerKeygenObligation`, and the lock's proved
    witness-to-`verifyWith` soundness bridge `hbridge`, any concrete changed-payment adversary's
    winning probability is bounded directly by `advSha256TwoLevel` of its translated adversary. -/
theorem realChangedPayment_le_sha256TwoLevel
    {X V K P N S_sig M G : Type} {q t d E_ep maxLen : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fact q.Prime] [SampleableType (ZMod q)] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : PQSB.CurveData q E)
    (c : Construction X V K P N S_sig t (Fin d → ZMod q) G)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) (ZMod q))
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → ZMod q) → G → Bool)
    (act : BitVec 32 → BitVec 32 → BitVec 32) (sched : EpochSchedule (BitVec 32) E_ep)
    (embedIdx : Fin E_ep ↪ UInt64)
    (lockScript : P → ByteArray) (codeAfterSep : P → Fin d → ByteArray)
    (witnessHashChainOK : PQSB.Script.CryptoOps → (X → V) → P → List ByteArray → Prop)
    (realKeygen : (X → V) → ProbComp K) (realPk : K → P)
    (realSign : (X → V) → (BoundedBytes maxLen → Bytes32) → K → Bytes32 → M →
      Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (X → V) → (BoundedBytes maxLen → Bytes32) → P →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : P → M → (BitVec 256 × BitVec 32) → G → List ByteArray)
    (extractPayload : List ByteArray → Option G) (defaultG : G)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg red
      lockScript codeAfterSep witnessHashChainOK coreAccepts)
    (himpl : RustSignerKeygenObligation c.base.keygen c.base.pk
      (sha256TwoLevelModelSign c hKdfBound specOfPk hSigBound toMsg red act sched embedIdx)
      realKeygen realPk realSign assembleWitness)
    (hbridge : ∀ H R pk m s lt w ops dig decodePt,
      PQSB.Script.CryptoSpec ops C dig decodePt →
      PQSB.Script.evalSegwitV0 ops (lockScript pk) w = true →
      (∀ (k : Fin d) (v : Fin 256),
        dig .witnessV0 (codeAfterSep pk k) v =
          red.reduce
            (bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR (by omega) R)
              (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
              R (toMsg m) s lt k v)) →
      witnessHashChainOK ops H pk w →
      ∃ g, extractPayload w = some g ∧
        verifyWith c
          (checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R)
          H (sha256dChal (by omega) (specOfPk pk) (hSigBound pk) toMsg red R)
          pk m (s, lt) g = true)
    (adv : ConcreteSpendAdversary X V P M (BoundedBytes maxLen)) :
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      advSha256TwoLevel c hKdfBound specOfPk hSigBound toMsg red checkOfNonAll
        changedMessageRule act sched embedIdx
        (translateConcreteAdv assembleWitness extractPayload defaultG adv) := by
  unfold realChangedPaymentAdv advSha256TwoLevel translateConcreteAdv
  refine (le_of_eq (prEvent_uniformSample_bind_inst_irrel _ _ _)).trans <|
    prEvent_bind_mono' _ _ _ fun H _ => ?_
  rw [himpl.keygen_eq H, himpl.pk_eq]
  refine prEvent_bind_mono' (c.base.keygen H) _ _ fun k hk => ?_
  refine (le_of_eq (prEvent_uniformSample_bind_inst_irrel _ _ _)).trans <|
    prEvent_bind_mono' _ _ _ fun R _ => ?_
  simp only [map_eq_bind_pure_comp, bind_assoc]
  refine prEvent_bind_mono' (adv (c.base.pk k)) _ _ fun a _ => ?_
  simp only [Function.comp_apply, pure_bind, ← map_eq_bind_pure_comp]
  refine (le_of_eq (SampleableType.prEvent_uniformSample_inst_irrel _ _ _)).trans <|
    prEvent_mono _ _ _ fun seed hwin => ?_
  dsimp only [translateConcreteTree] at hwin ⊢
  rw [mapSingleROStrategy_run]
  cases hmv : a.run H R with
  | output m ρ w =>
    rw [hmv] at hwin
    dsimp only [translateConcreteMove]
    obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ := hcore.accepts_refines H R (c.base.pk k) m ρ.1 ρ.2 w hwin
    obtain ⟨g, hg, hver⟩ := hbridge H R (c.base.pk k) m ρ.1 ρ.2 w ops dig decodePt hspec hacc hdig hhc
    rw [hg, Option.getD_some]
    exact hver
  | request m next =>
    rw [hmv] at hwin
    dsimp only [translateConcreteMove, changedMessageRule] at hwin ⊢
    rw [mapSingleROStrategy_run]
    have hsign := himpl.sign_eq H k hk R seed m
    dsimp only [sha256TwoLevelModelSign] at hsign
    rw [hsign] at hwin
    refine ⟨hwin.1, ?_⟩
    set out := (next ((signTwoLevel c act sched H
      (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
      k m
      (fun e => bytes32EquivBitVec256 (R (toBoundedBytes (kdfSaltPreimage (seed, embedIdx e))
        (by rw [kdfSaltPreimage_length]; exact hKdfBound))))
      (fun e => (bytes32MaskEquiv (R (toBoundedBytes (kdfMaskPreimage (seed, embedIdx e))
        (by rw [kdfMaskPreimage_length]; exact hKdfBound)))).1)).map
      fun x => (x.1, assembleWitness (c.base.pk k) m x.1 x.2))).run H R with hout
    obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ :=
      hcore.accepts_refines H R (c.base.pk k) out.1 out.2.1.1 out.2.1.2 out.2.2 hwin.2
    obtain ⟨g, hg, hver⟩ :=
      hbridge H R (c.base.pk k) out.1 out.2.1.1 out.2.1.2 out.2.2 ops dig decodePt hspec hacc hdig hhc
    rw [hg, Option.getD_some]
    exact hver

/-- **Concrete-to-Model Refinement for Normal (`fresh`) Signing (Zero Free Epsilons):**
    Exact twin of `realChangedPayment_le_sha256TwoLevel` for Normal (`fresh`) mode. -/
theorem realChangedPayment_le_sha256Fresh
    {X V K P N S_sig M G : Type} {q t d T maxLen : Nat}
    [Fintype X] [DecidableEq X] [SampleableType V]
    [Fact q.Prime] [SampleableType (ZMod q)] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : PQSB.CurveData q E)
    (c : Construction X V K P N S_sig t (Fin d → ZMod q) G)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : P → Bip143VaultSpec d)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (red : DigestReduction (Fin (2 ^ 256)) (ZMod q))
    (checkOfNonAll : (Fin d → Fin 256 → Fin (2 ^ 256)) → P → (Fin d → ZMod q) → G → Bool)
    (ι : BitVec 256 ↪ BitVec 256 × BitVec 32) (embedIdx : Fin T ↪ UInt64)
    (lockScript : P → ByteArray) (codeAfterSep : P → Fin d → ByteArray)
    (witnessHashChainOK : PQSB.Script.CryptoOps → (X → V) → P → List ByteArray → Prop)
    (realKeygen : (X → V) → ProbComp K) (realPk : K → P)
    (realSign : (X → V) → (BoundedBytes maxLen → Bytes32) → K → Bytes32 → M →
      Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (X → V) → (BoundedBytes maxLen → Bytes32) → P →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : P → M → (BitVec 256 × BitVec 32) → G → List ByteArray)
    (extractPayload : List ByteArray → Option G) (defaultG : G)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg red
      lockScript codeAfterSep witnessHashChainOK coreAccepts)
    (himpl : RustSignerKeygenObligation c.base.keygen c.base.pk
      (sha256FreshModelSign c hKdfBound specOfPk hSigBound toMsg red ι embedIdx)
      realKeygen realPk realSign assembleWitness)
    (hbridge : ∀ H R pk m s lt w ops dig decodePt,
      PQSB.Script.CryptoSpec ops C dig decodePt →
      PQSB.Script.evalSegwitV0 ops (lockScript pk) w = true →
      (∀ (k : Fin d) (v : Fin 256),
        dig .witnessV0 (codeAfterSep pk k) v =
          red.reduce
            (bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR (by omega) R)
              (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
              R (toMsg m) s lt k v)) →
      witnessHashChainOK ops H pk w →
      ∃ g, extractPayload w = some g ∧
        verifyWith c
          (checkOfNonAllSha256 (by omega) specOfPk hSigBound toMsg checkOfNonAll R)
          H (sha256dChal (by omega) (specOfPk pk) (hSigBound pk) toMsg red R)
          pk m (s, lt) g = true)
    (adv : ConcreteSpendAdversary X V P M (BoundedBytes maxLen)) :
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      advSha256Fresh c hKdfBound specOfPk hSigBound toMsg red checkOfNonAll
        changedMessageRule ι embedIdx
        (translateConcreteAdv assembleWitness extractPayload defaultG adv) := by
  unfold realChangedPaymentAdv advSha256Fresh translateConcreteAdv
  refine (le_of_eq (prEvent_uniformSample_bind_inst_irrel _ _ _)).trans <|
    prEvent_bind_mono' _ _ _ fun H _ => ?_
  rw [himpl.keygen_eq H, himpl.pk_eq]
  refine prEvent_bind_mono' (c.base.keygen H) _ _ fun k hk => ?_
  refine (le_of_eq (prEvent_uniformSample_bind_inst_irrel _ _ _)).trans <|
    prEvent_bind_mono' _ _ _ fun R _ => ?_
  simp only [map_eq_bind_pure_comp, bind_assoc]
  refine prEvent_bind_mono' (adv (c.base.pk k)) _ _ fun a _ => ?_
  simp only [Function.comp_apply, pure_bind, ← map_eq_bind_pure_comp]
  refine (le_of_eq (SampleableType.prEvent_uniformSample_inst_irrel _ _ _)).trans <|
    prEvent_mono _ _ _ fun seed hwin => ?_
  dsimp only [translateConcreteTree] at hwin ⊢
  rw [mapSingleROStrategy_run]
  cases hmv : a.run H R with
  | output m ρ w =>
    rw [hmv] at hwin
    dsimp only [translateConcreteMove]
    obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ := hcore.accepts_refines H R (c.base.pk k) m ρ.1 ρ.2 w hwin
    obtain ⟨g, hg, hver⟩ := hbridge H R (c.base.pk k) m ρ.1 ρ.2 w ops dig decodePt hspec hacc hdig hhc
    rw [hg, Option.getD_some]
    exact hver
  | request m next =>
    rw [hmv] at hwin
    dsimp only [translateConcreteMove, changedMessageRule] at hwin ⊢
    rw [mapSingleROStrategy_run]
    have hsign := himpl.sign_eq H k hk R seed m
    dsimp only [sha256FreshModelSign] at hsign
    rw [hsign] at hwin
    refine ⟨hwin.1, ?_⟩
    set out := (next ((c.sign H
      (sha256dChal (by omega) (specOfPk (c.base.pk k)) (hSigBound (c.base.pk k)) toMsg red R)
      k m
      (fun j => ι (bytes32EquivBitVec256 (R (toBoundedBytes (kdfFreshPreimage (seed, embedIdx j))
        (by rw [kdfFreshPreimage_length]; exact hKdfBound)))))).map
      fun x => (x.1, assembleWitness (c.base.pk k) m x.1 x.2))).run H R with hout
    obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ :=
      hcore.accepts_refines H R (c.base.pk k) out.1 out.2.1.1 out.2.1.2 out.2.2 hwin.2
    obtain ⟨g, hg, hver⟩ :=
      hbridge H R (c.base.pk k) out.1 out.2.1.1 out.2.1.2 out.2.2 ops dig decodePt hspec hacc hdig hhc
    rw [hg, Option.getD_some]
    exact hver

end Introspection.Script.TwoLevel.ConcreteRefinement
