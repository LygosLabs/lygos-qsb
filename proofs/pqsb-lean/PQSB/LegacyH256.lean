/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Pure-SHA-256 bare legacy lock (`legacy-124-h256`, `v0.5.0`), matching `src/legacy_h256.rs`:
`K = 166`, `n = [17, 18, 19, 19]`, `t = [4, 4, 4]`, `d = [56, 56, 56, 56]`.

Replaces every 160-bit hash (`OP_SHA1`, `OP_HASH160`, `OP_RIPEMD160`) of `legacy-124` with
pure 256-bit SHA-256 (`OP_SHA256`, `OP_HASH256`), lifting bare-script at-rest Grover preimage
resistance across all `239` commitments (`166` list + `73` scalar) from `~76 b` to
**`> 124.049 b`** (`128 - 0.5 · log₂ 239 ≈ 124.0496 b`) while preserving `124.0 b` in-flight
forgery resistance (`Legacy.legacy_search_bound` + `Params.legacy_target_124`), exact
`9,997 B ≤ 10,000 B` bare script length, and `199 ≤ 201` consensus ops.

This file certifies:
1. Resource counts, depth invariants (`U = 405`, `C = 394`, `(a_i, c_i, b_i)` triples), peak
   stack (`459 ≤ 460 ≤ 1000`), subset counts (`C(166,4), C(162,4), C(158,4)`), spend size
   (`1,794 B`), funding output (`10,008 B`), and scalar packing (`4 · 19 · (L_31 + 1) < q`).
2. Byte-exact bare-script builder `legacyH256Script` with kernel-checked consensus certificate
   `legacyH256Script_cert`: for ANY valid 32-byte commitments (`73` scalar + `166` list),
   `166` 9-byte dummy signatures, and 33-byte pubkey, `(legacyH256Script ...).size = 9997`,
   `countOpsScript = some 199`, and **zero `OP_SHA1`, zero `OP_RIPEMD160`, zero `OP_HASH160`**
   on instruction boundaries.
3. In-flight 124-bit security (`legacyH256_inflight_soundness`: `μ = 1` fixed selections and
   `(Q + 1) · ∏ (p_56 + Δ_56)` with `∏ (p_56 + Δ_56) < 2^(-123.999)`).
4. Bare at-rest multi-target Grover bound (`legacyH256_grover_at_rest_124`:
   `239 / 2^256 < 2^(-248.099)`, i.e., `√(2^256 / 239) > 2^124.0495`).
-/
module

public import PQSB.Legacy
public import PQSB.Params
public import PQSB.PinsParams
public import PQSB.Resources
public import PQSB.Script.StarCore

@[expose] public section

set_option exponentiation.threshold 600
set_option linter.concreteInstances false

namespace PQSB

open Finset
open PQSB.Script

/-! ### Parameters and resource certificates for `legacy-124-h256` -/

/-- List length `K = 166` (`src/legacy_h256.rs::LIST_LEN`). -/
def legacyH256K : ℕ := 166

/-- Scalar vector lengths `n = [17, 18, 19, 19]` (`src/legacy_h256.rs::SCALAR_COUNTS`). -/
def legacyH256N : Fin 4 → ℕ := ![17, 18, 19, 19]

/-- Auxiliary subset sizes `t = [4, 4, 4]`. -/
def legacyH256T : Fin 3 → ℕ := ![4, 4, 4]

/-- Byte limits `d = [56, 56, 56, 56]`. -/
def legacyH256D : Fin 4 → ℕ := ![56, 56, 56, 56]

/-- Total 32-byte SHA-256 commitments (`166` list + `73` scalar = `239`). -/
def legacyH256Commitments : ℕ := legacyH256K + (17 + 18 + 19 + 19)

theorem legacyH256_ops :
    21 + ((22 + 9 * 4) + (22 + 9 * 4) + (22 + 9 * 4)) + 4 = 199 ∧ 199 ≤ MAX_OPS := by
  decide

theorem legacyH256_stack_items :
    21 + 3 * (4 + 4 + 4) = 57 := by decide

/-- Exact depth invariants for `legacy-124-h256` (`U = 405`, `C = 394`, `(a_i, c_i, b_i)` triples
`(423, 350, 422)`, `(422, 364, 421)`, `(421, 378, 420)`). -/
theorem legacyH256_depths :
    let K := 166
    let N : ℕ → ℕ := fun i => if i = 0 then 17 else if i = 1 then 18 else 19
    let t := 4
    let U := 2 * K + (N 0 + N 1 + N 2 + N 3)
    let G : ℕ → ℕ := fun i => t * (i - 1)
    let H : ℕ → ℕ := fun i => U + 2 + 3 * (i - 1) - G i
    let a : ℕ → ℕ := fun i => H i + 3 * t + 4
    let b : ℕ → ℕ := fun i => H i + 3 * t + 3
    U = 405
    ∧ (a 1, 2 * K + N 1 - G 1 - 0, b 1) = (423, 350, 422)
    ∧ (a 2, 2 * K + (N 1 + N 2) - G 2 - 1, b 2) = (422, 364, 421)
    ∧ (a 3, 2 * K + (N 1 + N 2 + N 3) - G 3 - 2, b 3) = (421, 378, 420)
    ∧ U + 1 - 12 = 394 := by
  decide

/-- Commitments (`239`), scalar sum (`73`), and peak stack (`459 ≤ U + 55 = 460 ≤ 1000`). -/
theorem legacyH256_commitments :
    legacyH256Commitments = 239
    ∧ 17 + 18 + 19 + 19 = 73
    ∧ 405 + 55 = 460
    ∧ 460 ≤ MAX_STACK := by
  decide

/-- ScriptSig bound (`1,667 B`, 1 B smaller than `legacy-124` because `c_0 = 16` encodes as `OP_16`),
worst-case spend size (`1,794 B`), and bare funding output (`10,008 B`). -/
theorem legacyH256_scriptsig :
    4 * 61 + 4 * (56 + 1) + 20 * 34 + 12 * 33 + (1 + 15 * 3) + 73 = 1667
    ∧ 1667 + 84 + 43 = 1794
    ∧ 11 + 9997 = 10008 := by
  norm_num

/-- Auxiliary subset search space counts for repetitions 1, 2, 3 (`K = 166`, `t = [4, 4, 4]`). -/
theorem legacyH256_subset_counts :
    Nat.choose 166 4 = 30507895
    ∧ Nat.choose 162 4 = 27646920
    ∧ Nat.choose 158 4 = 24992045 := by
  decide +kernel

/-- Scalar packing condition for the largest vector (`N_2 = N_3 = 19`) at `D = 59` (`L_31`). -/
theorem legacyH256_packing_condition :
    4 * 19 * (Lmax 31 + 1) < secpQ ∧ 4 * 19 * (Lmax 31 + 1) = 4 * 19 * 2 ^ 247 := by
  decide +kernel


/-! ### Bare-script bytecode certificate (`9,997 B`, `199 ops`, zero weak-hash opcodes) -/

section BareScriptCert

/-- Instruction-level weak-hash cleanliness predicate: forbids `OP_SHA1`, `OP_RIPEMD160`, and
`OP_HASH160` on every parsed script instruction. -/
def cleanH256Item (i : ScriptItem) : Bool :=
  i.opcode != OP_SHA1 && i.opcode != OP_RIPEMD160 && i.opcode != OP_HASH160

def auditH256 (s : ByteArray) : Option (ℕ × Bool × Option ℕ) :=
  (parseScript s).map fun xs => (countOpsItemsAux xs none, xs.all cleanH256Item, lastSmallAfter xs none)

/-- `CertifiedH256 s n` certifies that `s` parses cleanly, uses exactly `n` consensus ops,
contains ZERO `OP_SHA1`/`OP_RIPEMD160`/`OP_HASH160`, and ends with no pending small-int push. -/
abbrev CertifiedH256 (s : ByteArray) (n : ℕ) : Prop := auditH256 s = some (n, true, none)

theorem CertifiedH256.spec {s : ByteArray} {n : ℕ} (h : CertifiedH256 s n) :
    countOpsScript s = some n ∧
    ∃ xs, parseScript s = some xs ∧
      ∀ i ∈ xs, i.opcode ≠ OP_SHA1 ∧ i.opcode ≠ OP_RIPEMD160 ∧ i.opcode ≠ OP_HASH160 := by
  unfold CertifiedH256 auditH256 at h
  cases hp : parseScript s with
  | none => simp [hp] at h
  | some xs =>
    simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    refine ⟨by simp [countOpsScript, hp, h.1], xs, rfl, ?_⟩
    have hall : ∀ i ∈ xs, cleanH256Item i = true := List.all_eq_true.mp h.2.1
    intro i hi
    have hci := hall i hi
    simp only [cleanH256Item, Bool.and_eq_true, bne_iff_ne] at hci
    exact ⟨hci.1.1, hci.1.2, hci.2⟩

theorem CertifiedH256.append {a b : ByteArray} {m n : ℕ}
    (ha : CertifiedH256 a m) (hb : CertifiedH256 b n) : CertifiedH256 (a ++ b) (m + n) := by
  unfold CertifiedH256 auditH256 at *
  cases pa : parseScript a with
  | none => simp [pa] at ha
  | some xs =>
    cases pb : parseScript b with
    | none => simp [pb] at hb
    | some ys =>
      simp only [pa, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
      simp only [pb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      rw [parseScript_append pa pb, Option.map_some]
      simp only [countOpsItemsAux_append, lastSmallAfter_append, List.all_append,
        ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, Bool.and_self]

theorem certifiedH256Push {b : ByteArray} (h : b.size ≤ MAX_PUSH) :
    CertifiedH256 (encodePush b) 0 := by
  obtain ⟨op, hop, hp⟩ := parseScript_encodePush h
  have clean : ∀ x : UInt8, x ≤ 0x4e →
      (x != OP_SHA1 && x != OP_RIPEMD160 && x != OP_HASH160) = true := by decide
  unfold CertifiedH256 auditH256
  rw [hp, Option.map_some]
  simp only [countOpsItemsAux, lastSmallAfter, List.all_cons, List.all_nil, cleanH256Item,
    clean op hop, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem certifiedH256Pushes {bs : List ByteArray} (h : ∀ b ∈ bs, b.size ≤ MAX_PUSH) :
    CertifiedH256 (concatBytes (bs.map encodePush)) 0 := by
  induction bs with
  | nil => decide +kernel
  | cons b bs ih =>
    rw [List.map_cons, concatBytes_cons]
    exact (certifiedH256Push (h b (by simp))).append (ih fun c hc => h c (by simp [hc]))

private theorem encodePush_size_small {b : ByteArray} (h0 : 0 < b.size) (h75 : b.size ≤ 75) :
    (encodePush b).size = 1 + b.size := by
  have he : encodePush b = ByteArray.mk #[UInt8.ofNat b.size] ++ b := by
    simp [encodePush, Nat.ne_of_gt h0, h75]
  rw [he, ByteArray.size_append]
  rfl

private theorem concatBytes_size_map {α : Type*} (xs : List α) (f : α → ByteArray) (k : ℕ)
    (hf : ∀ x ∈ xs, (f x).size = k) :
    (concatBytes (xs.map f)).size = xs.length * k := by
  induction xs with
  | nil => simp [concatBytes]
  | cons x xs ih =>
    rw [List.map_cons, concatBytes_cons, ByteArray.size_append, hf x (by simp),
      ih fun y hy => hf y (by simp [hy]), List.length_cons]
    ring

/-- Encode a small non-negative integer (`encodeNum` pushed as minimal Bitcoin Script int). -/
def legacyNum (v : ℕ) : ByteArray :=
  if v = 0 then ByteArray.mk #[OP_0]
  else if v ≤ 16 then ByteArray.mk #[UInt8.ofNat (0x50 + v)]
  else encodePush (encodeNum v)

/-- Scalar selector fragment (`<d_mi> OP_ROLL <c> OP_MIN OP_ROLL <d_s> OP_PICK OP_SHA256 OP_EQUALVERIFY`). -/
def legacyH256SelectScalar (dMi c dS : ℕ) : ByteArray :=
  legacyNum dMi ++ ByteArray.mk #[OP_ROLL] ++ legacyNum c ++
    ByteArray.mk #[OP_MIN, OP_ROLL] ++ legacyNum dS ++
    ByteArray.mk #[OP_PICK, OP_SHA256, OP_EQUALVERIFY]

/-- One list entry selection inside repetition `i` (`openOps` = `OP_SHA256 OP_HASH256` /
`OP_HASH256` / `OP_SHA256`). -/
def legacyH256SelectEntry (dIdx dOpen : ℕ) (openOps : ByteArray) : ByteArray :=
  legacyNum dIdx ++ ByteArray.mk #[OP_ROLL, OP_DUP, OP_PICK] ++
    legacyNum dOpen ++ ByteArray.mk #[OP_ROLL] ++ openOps ++
    ByteArray.mk #[OP_EQUALVERIFY, OP_ROLL]

/-- One full repetition body `i ∈ {1, 2, 3}` (scalar selection + 4 list selections + `6-of-6`
`OP_CHECKMULTISIGVERIFY`). -/
def legacyH256RepBody (dMi c dS dSi : ℕ) (entries : List (ℕ × ℕ)) (openOps : ByteArray)
    (dTi dAi : ℕ) (pubs : List ℕ) (dBi : ℕ) : ByteArray :=
  legacyH256SelectScalar dMi c dS ++
    ByteArray.mk #[OP_0] ++ legacyNum dSi ++ ByteArray.mk #[OP_PICK] ++
    concatBytes (entries.map fun e => legacyH256SelectEntry e.1 e.2 openOps) ++
    legacyNum dTi ++ ByteArray.mk #[OP_PICK, OP_SIZE] ++ legacyNum 56 ++
    ByteArray.mk #[OP_EQUALVERIFY] ++ legacyNum 6 ++
    legacyNum dAi ++ ByteArray.mk #[OP_PICK] ++
    concatBytes (pubs.map fun dp => legacyNum dp ++ ByteArray.mk #[OP_ROLL]) ++
    legacyNum dBi ++ ByteArray.mk #[OP_PICK] ++
    legacyNum 6 ++ ByteArray.mk #[OP_CHECKMULTISIGVERIFY]

/-- Tail signature-check fragment for repetition `i ∈ {1, 2, 3}` after its `OP_CODESEPARATOR`. -/
def legacyH256Tail (isLast : Bool) : ByteArray :=
  ByteArray.mk #[OP_CODESEPARATOR] ++
    legacyNum 394 ++ ByteArray.mk #[OP_ROLL] ++
    legacyNum 394 ++ ByteArray.mk #[OP_ROLL] ++
    legacyNum 395 ++ ByteArray.mk #[OP_ROLL] ++
    legacyNum 395 ++ ByteArray.mk #[OP_ROLL] ++
    ByteArray.mk #[OP_CHECKSIGVERIFY, if isLast then OP_CHECKSIG else OP_CHECKSIGVERIFY]

/-- Prefix before the owner pubkey (`OP_DEPTH <57> OP_EQUALVERIFY`, `4 B`, `2 ops`). -/
def legacyH256Pre0 : ByteArray :=
  ByteArray.mk #[OP_DEPTH] ++ legacyNum 57 ++ ByteArray.mk #[OP_EQUALVERIFY]

/-- Repetition-0 checks between the owner pubkey push and `scoms[0]` (`17 B`, `13 ops`). -/
def legacyH256Mid0 : ByteArray :=
  ByteArray.mk #[OP_CHECKSIGVERIFY] ++
    legacyNum 3 ++ ByteArray.mk #[OP_PICK, OP_OVER, OP_CHECKSIGVERIFY, OP_OVER, OP_SIZE] ++
    legacyNum 56 ++ ByteArray.mk #[OP_EQUALVERIFY] ++
    legacyNum 3 ++ ByteArray.mk #[OP_PICK, OP_CHECKSIGVERIFY, OP_CODESEPARATOR,
      OP_CHECKSIGVERIFY, OP_2DUP, OP_CHECKSIGVERIFY]

/-- Repetition-0 scalar selector (`d_mi = 19, c = 16, d_s = 18`; `11 B`, `6 ops`). -/
def legacyH256Sc0 : ByteArray := legacyH256SelectScalar 19 16 18

/-- Floor push `[0x01, 0x42]` (`2 B`, `0 ops`). -/
def legacyH256Floor : ByteArray := encodePush (ByteArray.mk #[0x42])

/-- Complete static suffix after all `166` `(J_e, C_e)` pushes (`repetitions 1..3` + `3` tails). -/
def legacyH256Suffix : ByteArray :=
  legacyH256RepBody 423 350 422 422 [(411, 416), (410, 414), (409, 412), (408, 410)]
    (ByteArray.mk #[OP_SHA256, OP_HASH256]) 414 415 [414, 414, 414, 414] 415 ++
  legacyH256RepBody 422 364 421 421 [(410, 415), (409, 413), (408, 411), (407, 409)]
    (ByteArray.mk #[OP_HASH256]) 413 414 [413, 413, 413, 413] 414 ++
  legacyH256RepBody 421 378 420 420 [(409, 414), (408, 412), (407, 410), (406, 408)]
    (ByteArray.mk #[OP_SHA256]) 412 413 [412, 412, 412, 412] 413 ++
  legacyH256Tail false ++ legacyH256Tail false ++ legacyH256Tail true

/-- Interleaved reverse-order `(J_e, C_e)` pushes for `e = K, …, 1`. -/
def legacyH256ListPushes (dummies coms : Fin 166 → ByteArray) : ByteArray :=
  concatBytes ((List.finRange 166).reverse.flatMap fun e => [encodePush (dummies e), encodePush (coms e)])

/-- Full bare `legacy-124-h256` locking script matching `src/legacy_h256.rs::LegacyH256Public`
byte-for-byte. -/
def legacyH256Script (pubkey : ByteArray)
    (s0 : Fin 17 → ByteArray) (s1 : Fin 18 → ByteArray)
    (s2 : Fin 19 → ByteArray) (s3 : Fin 19 → ByteArray)
    (dummies coms : Fin 166 → ByteArray) : ByteArray :=
  legacyH256Pre0 ++
  encodePush pubkey ++
  legacyH256Mid0 ++
  concatBytes (((List.finRange 17).reverse.map s0).map encodePush) ++
  legacyH256Sc0 ++
  concatBytes (((List.finRange 19).reverse.map s3 ++
                (List.finRange 19).reverse.map s2 ++
                (List.finRange 18).reverse.map s1).map encodePush) ++
  legacyH256Floor ++
  legacyH256ListPushes dummies coms ++
  legacyH256Suffix

private theorem legacyH256_static_parts_cert :
    (legacyH256Pre0.size = 4 ∧ CertifiedH256 legacyH256Pre0 2)
    ∧ (legacyH256Mid0.size = 17 ∧ CertifiedH256 legacyH256Mid0 13)
    ∧ (legacyH256Sc0.size = 11 ∧ CertifiedH256 legacyH256Sc0 6)
    ∧ (legacyH256Floor.size = 2 ∧ CertifiedH256 legacyH256Floor 0)
    ∧ (legacyH256Suffix.size = 382 ∧ CertifiedH256 legacyH256Suffix 178) := by
  decide +kernel

private theorem legacyH256ListPushes_cert {dummies coms : Fin 166 → ByteArray}
    (hd : ∀ e, (dummies e).size = 9) (hc : ∀ e, (coms e).size = 32) :
    (legacyH256ListPushes dummies coms).size = 166 * 43 ∧
    CertifiedH256 (legacyH256ListPushes dummies coms) 0 := by
  unfold legacyH256ListPushes
  have hgen : ∀ (xs : List (Fin 166)),
      (concatBytes (xs.flatMap fun e => [encodePush (dummies e), encodePush (coms e)])).size
        = xs.length * 43 ∧
      CertifiedH256
        (concatBytes (xs.flatMap fun e => [encodePush (dummies e), encodePush (coms e)])) 0 := by
    intro xs
    induction xs with
    | nil => exact ⟨by simp [concatBytes],
        by simpa [concatBytes] using (show CertifiedH256 ByteArray.empty 0 by decide +kernel)⟩
    | cons e xs ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, concatBytes_cons,
        List.length_cons]
      have hde : (encodePush (dummies e)).size = 10 := by
        rw [encodePush_size_small (by rw [hd e]; omega) (by rw [hd e]; omega), hd e]
      have hce : (encodePush (coms e)).size = 33 := by
        rw [encodePush_size_small (by rw [hc e]; omega) (by rw [hc e]; omega), hc e]
      have hcd : CertifiedH256 (encodePush (dummies e)) 0 :=
        certifiedH256Push (by rw [hd e]; decide)
      have hcc : CertifiedH256 (encodePush (coms e)) 0 :=
        certifiedH256Push (by rw [hc e]; decide)
      refine ⟨?_, ?_⟩
      · rw [ByteArray.size_append, ByteArray.size_append, hde, hce, ih.1]; ring
      · simpa using hcd.append (hcc.append ih.2)
  have h := hgen (List.finRange 166).reverse
  simpa [List.length_reverse, List.length_finRange] using h

/-- **Universal bare-script certificate for `legacy-124-h256`:** for EVERY valid 33-byte pubkey,
`17 + 18 + 19 + 19 = 73` 32-byte scalar commitments, `166` 9-byte dummy signatures, and `166`
32-byte list commitments:
1. Exact script length is `9,997 B ≤ 10,000 B` (`MAX_SCRIPT`);
2. Exact consensus opcode count is `199 ≤ 201` (`MAX_OPS`);
3. Every parsed instruction has `opcode ∉ {OP_SHA1, OP_RIPEMD160, OP_HASH160}` (pure SHA-256). -/
theorem legacyH256Script_cert (pubkey : ByteArray)
    (s0 : Fin 17 → ByteArray) (s1 : Fin 18 → ByteArray)
    (s2 : Fin 19 → ByteArray) (s3 : Fin 19 → ByteArray)
    (dummies coms : Fin 166 → ByteArray)
    (hpub : pubkey.size = 33)
    (hs0 : ∀ j, (s0 j).size = 32) (hs1 : ∀ j, (s1 j).size = 32)
    (hs2 : ∀ j, (s2 j).size = 32) (hs3 : ∀ j, (s3 j).size = 32)
    (hd : ∀ e, (dummies e).size = 9) (hc : ∀ e, (coms e).size = 32) :
    (legacyH256Script pubkey s0 s1 s2 s3 dummies coms).size = 9997 ∧
    (legacyH256Script pubkey s0 s1 s2 s3 dummies coms).size ≤ MAX_SCRIPT ∧
    countOpsScript (legacyH256Script pubkey s0 s1 s2 s3 dummies coms) = some 199 ∧
    ∃ xs, parseScript (legacyH256Script pubkey s0 s1 s2 s3 dummies coms) = some xs ∧
      ∀ i ∈ xs, i.opcode ≠ OP_SHA1 ∧ i.opcode ≠ OP_RIPEMD160 ∧ i.opcode ≠ OP_HASH160 := by
  have hst := legacyH256_static_parts_cert
  have hlist := legacyH256ListPushes_cert hd hc
  have hpubSz : (encodePush pubkey).size = 34 := by
    rw [encodePush_size_small (by rw [hpub]; omega) (by rw [hpub]; omega), hpub]
  have hpubCert : CertifiedH256 (encodePush pubkey) 0 :=
    certifiedH256Push (by rw [hpub]; decide)
  have hs0Mem : ∀ b ∈ (List.finRange 17).reverse.map s0, b.size = 32 := by
    intro b hb; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb; exact hs0 j
  have hs123Mem : ∀ b ∈ (List.finRange 19).reverse.map s3 ++
      (List.finRange 19).reverse.map s2 ++ (List.finRange 18).reverse.map s1, b.size = 32 := by
    intro b hb
    simp only [List.mem_append, List.mem_map] at hb
    rcases hb with (⟨j, -, rfl⟩ | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩
    · exact hs3 j
    · exact hs2 j
    · exact hs1 j
  have hs0Sz : (concatBytes (((List.finRange 17).reverse.map s0).map encodePush)).size = 17 * 33 := by
    rw [concatBytes_size_map _ encodePush 33 (fun b hb => by
      have h32 := hs0Mem b hb
      rw [encodePush_size_small (by omega) (by omega), h32])]
    simp
  have hs123Sz : (concatBytes (((List.finRange 19).reverse.map s3 ++
      (List.finRange 19).reverse.map s2 ++ (List.finRange 18).reverse.map s1).map encodePush)).size
      = 56 * 33 := by
    rw [concatBytes_size_map _ encodePush 33 (fun b hb => by
      have h32 := hs123Mem b hb
      rw [encodePush_size_small (by omega) (by omega), h32])]
    simp
  have hs0Cert : CertifiedH256 (concatBytes (((List.finRange 17).reverse.map s0).map encodePush)) 0 :=
    certifiedH256Pushes fun b hb => by rw [hs0Mem b hb]; decide
  have hs123Cert : CertifiedH256 (concatBytes (((List.finRange 19).reverse.map s3 ++
      (List.finRange 19).reverse.map s2 ++ (List.finRange 18).reverse.map s1).map encodePush)) 0 :=
    certifiedH256Pushes fun b hb => by rw [hs123Mem b hb]; decide
  have hcert : CertifiedH256 (legacyH256Script pubkey s0 s1 s2 s3 dummies coms) 199 := by
    unfold legacyH256Script
    have hsum : 2 + 0 + 13 + 0 + 6 + 0 + 0 + 0 + 178 = 199 := by decide
    rw [← hsum]
    exact (((((((hst.1.2.append hpubCert).append hst.2.1.2).append hs0Cert).append
      hst.2.2.1.2).append hs123Cert).append hst.2.2.2.1.2).append hlist.2).append hst.2.2.2.2.2
  have hsz : (legacyH256Script pubkey s0 s1 s2 s3 dummies coms).size = 9997 := by
    unfold legacyH256Script
    simp only [ByteArray.size_append, hst.1.1, hpubSz, hst.2.1.1, hs0Sz, hst.2.2.1.1, hs123Sz,
      hst.2.2.2.1.1, hlist.1, hst.2.2.2.2.1]
  exact ⟨hsz, by rw [hsz]; decide, hcert.spec.1, hcert.spec.2⟩

end BareScriptCert


/-! ### In-flight 124-bit soundness and bare at-rest Grover security (`124.05 b`) -/

set_option maxRecDepth 100000 in
/-- **Bare at-rest multi-target Grover bound for `legacy-124-h256`:**
With `239` 32-byte SHA-256 commitments (`166` list + `73` scalar), the single-query hit
probability is `239 / 2^256 < 2^(-248.099)` (`≈ 2^(-248.0993)`), yielding
`> 124.0495` bits of Grover preimage security (`248.099 / 2 = 124.0495 b`, vs `~76 b` for
160-bit `legacy-124`). -/
theorem legacyH256_grover_at_rest_124 :
    legacyH256Commitments ^ 1000 * 2 ^ 248099 < (2 ^ 256) ^ 1000
    ∧ (2 ^ 256) ^ 1000 < legacyH256Commitments ^ 1000 * 2 ^ 248100 := by
  decide +kernel

/-- Rational form of the bare at-rest multi-target hit probability:
`(239 / 2^256)^1000 * 2^248099 < 1`. -/
theorem legacyH256_grover_at_rest_124_rat :
    ((legacyH256Commitments : ℚ) / (2 ^ 256 : ℕ)) ^ 1000 * 2 ^ 248099 < 1 :=
  ratio_pow_lt_one (by positivity) legacyH256_grover_at_rest_124.1

section InFlightSoundness

variable [Fact secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]

open scoped Classical in
/-- **In-flight 124-bit forgery soundness for `legacy-124-h256`:**
Under the fixed-selection property (`Legacy.scalar_selection_fixed`, `Legacy.aux_selection_fixed`,
`μ = 1`), any `Q`-query adaptive adversary against `legacy-124-h256` (`d = [56, 56, 56, 56]`)
succeeds with probability at most `(Q + 1) · (accNum 56 / secpQ^2)^4`, where
`(accNum 56^4 / secpQ^8)^1000 * 2^123999 < 1` (`< 2^(-123.999)` per query). -/
theorem legacyH256_inflight_soundness
    (C : CurveData secpQ E) (hr : C.r.val = secpR) (hc : C.c = secpP - secpQ)
    (s : Fin 4 → ZMod secpQ)
    {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [Nonempty W]
    (y0 y1 : W → Fin 4 → Fin 256 → ZMod secpQ)
    (strat : Strategy X ((Fin 4 → ZMod secpQ × ZMod secpQ) × W)) (Q : ℕ) (hQ : strat.depth ≤ Q) :
    ((univ.filter fun H : X → (Fin 4 → ZMod secpQ × ZMod secpQ) × W =>
        Strategy.hits (fun _ => legacyAccept C legacyH256D s y0 y1) H strat).card : ℚ)
        / Fintype.card (X → (Fin 4 → ZMod secpQ × ZMod secpQ) × W)
      ≤ (Q + 1) * ((accNum 56 ^ 4 : ℕ) : ℚ) / ((secpQ ^ 8 : ℕ) : ℚ)
    ∧ (((accNum 56 ^ 4 : ℕ) : ℚ) / ((secpQ ^ 8 : ℕ) : ℚ)) ^ 1000 * 2 ^ 123999 < 1 := by
  have hfr := C.fiber_r secpQ_ne_two (by rw [hc, hr]; exact secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, neg_r_val C hr]; exact secpR_ge.2
  have hsearch := legacy_search_bound C secpQ_ne_two hfr hneg legacyH256D s y0 y1 strat Q hQ
  have hprod : ∏ i : Fin 4, (pD C (legacyH256D i) + DeltaD C (legacyH256D i))
      = ((accNum 56 ^ 4 : ℕ) : ℚ) / ((secpQ ^ 8 : ℕ) : ℚ) := by
    have hterm : ∀ i : Fin 4, pD C (legacyH256D i) + DeltaD C (legacyH256D i)
        = (accNum 56 : ℚ) / (secpQ : ℚ) ^ 2 := by
      intro i
      have hi : legacyH256D i = 56 := by fin_cases i <;> rfl
      rw [hi, ← accCount_div C 56, accCount_secp C hr hc 56]
    simp_rw [hterm, Finset.prod_const, card_univ, Fintype.card_fin, div_pow]
    push_cast; ring
  rw [hprod, ← mul_div_assoc] at hsearch
  exact ⟨hsearch, ratio_pow_lt_one (pow_pos secpQ_pos 8) legacy_target_124.1⟩

end InFlightSoundness

end PQSB
