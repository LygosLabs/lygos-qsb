import Introspection.Script.TwoLevel.LockCommon
import Introspection.Script.TwoLevel.Sha256RO
import Introspection.Script.TwoLevel.ConcreteRefinement
import PQSB.MultiPins113
import PQSB.Script.Tag113Main

/-! Concrete specialization of the generic two-level signing theorem
    (`Introspection.Script.TwoLevel.Main`) to the Fast (`tags-80`) SegWit lock:
    `N = 113` commitments, `h = 8` positions, `c = 3` multi-position tag pins (`AllBlCllllf` /
    `422`), byte limits `D = pptD80 = tag113D80 = [56, 59, …, 59]`, arrangement cutoff `μ = 1`,
    and `t = 11` base-signature components (`8` depth-0 gate openings + `3` depth-1 `SHA256`
    tag inputs under `HASH160`).

    ## What is proved unconditionally (zero `sorry`, zero extra mathematical hypotheses)
    1. **Concrete construction `tags80Construction`** matching the lock's per-try acceptance
       predicate: exact-length distance test `DistPredExact` at `pptD80`, deterministic tag
       selection (`tags80TagsOf`) satisfying `PQSB.TagAccepts 113 es ts` and arrangement cutoff
       `PQSB.tagArrangementCount 113 G Tg ≤ 1`, ECDSA key-retry non-degeneracy
       `A_i ≠ 0 ∧ B_i ≠ 0` (`keysNonDegen`), and distinct-commitment guard; verifier `verify`
       checking the two-link `HashChain` openings, pool admissibility (`TagAccepts`), and
       `RelaxedAccepts` across all `256` sighash types (parameterized by arbitrary worst-case
       non-`0x01` digests `y0, y1`).
    2. **Unconditional per-key success bound (`tags80_successProb_le_pMax`):** for *every* oracle
       `H` and *every* key `k` (no exceptional keys), `successProb ≤ tags80RawP < tags80PMax`
       (`710419 / (10^4 · 2^32) < 2^(-25.849)`).
    3. **Tight `EpochRatioBound` directly from `PQSB.TwoLevelParams` certificates:**
       - at `B = 2^32`: `C = 3622 / 100` (`< 5.179` bits, via `PQSB.tags80_twoLevel_ratio_valid_B32_le`),
       - at `B = 2^30`: `C = 9056 / 1000` (`< 3.179` bits, via `PQSB.tags80_twoLevel_ratio_valid_B30_le`),
       - at `B = 2^28`: `C = 25264 / 10000` (`< 1.338` bits, via `PQSB.tags80_twoLevel_ratio_valid_B28_le`).
    4. **Forger bound (`tags80_forgerBound`):** `ForgerBoundOnKeygen` with
       `α = arrNum 1 pptD80 / secpQ^9` (`< 2^(-79.999)` via `PQSB.ppt_target_80`).
    5. **Search simulator (`tags80_simulatable`, `tags80_simBudget`):** `SimulatableOnKeygen` with
       `Γ = secpQ / (secpQ - 16)` (exact key-retry factor `1 / (1 - 16/q)`, tag selection and
       `μ = 1` cutoff included at factor `1`) and `SimBudget = 0` (`Qs = 0` hash queries).
    6. **Base hash-chain bound:** `hashChainBaseBound 113 q` from
       `HashChain.advantage_uniform_le_of_disjoint` with bucketed keygen (`bucketSpan 113 > 2^244`).
    7. **Script soundness bridge (`tags80_script_soundness_bridge`):** any `evalSegwitV0`-accepted
       witness on `PQSB.Script.tag113Script` at `tag113D80` with `Tag113OpeningBound` satisfies
       `tags80Construction.check = true` and `PQSB.IsTagArrangement 113 G Tg`.
    8. **Headline corollaries:** `unforgeable_twoLevel_tags80` (`B = 2^32`),
       `unforgeable_twoLevel_tags80_B28` (`B = 2^28`), capped-schedule versions
       `unforgeable_twoLevel_tags80_cap` / `_B28_cap`, changed-label Theorem C
       `strong_unforgeable_twoLevel_tags80` / `_B28`, the legacy single-RO theorems
       `unforgeable_twoLevel_tags80_singleRO` / `unforgeable_fresh_tags80_singleRO`, and the
       public SHA-256 ROM Bitcoin corollaries `unforgeable_twoLevel_tags80_sha256RO` /
       `unforgeable_twoLevel_tags80_bitcoin` (`B = 2^32` and `B = 2^28`) and
       `unforgeable_fresh_tags80_sha256RO` / `unforgeable_fresh_tags80_bitcoin` (modeling public
       SHA-256 as a single random oracle `R` with single `R` for KDF and double `R(R(·))` for
       every BIP-143 hash including `hashPrevouts` and `hashSequence`). -/

namespace Introspection.Script.TwoLevel.Tags80
open OracleComp OracleSpec Malleable Introspection.Script Introspection.Script.TwoLevel
open Introspection.Script.TwoLevel.Locks
open Introspection.Script.TwoLevel.ConcreteRefinement
open Finset
open scoped ENNReal

set_option linter.concreteInstances false

/-! ## 1. Lock Constants, Bucket Span, and Annulus Nonemptiness -/

/-- Kernel-checked bucket span positivity and bit bound (`bucketSpan 113 > 2^244`). -/
theorem tags80_bucketSpan_pos : 0 < bucketSpan 113 := by decide +kernel
theorem tags80_bucketSpan_gt_pow2 : 2 ^ 244 < bucketSpan 113 := by decide +kernel

instance instNeZeroTags80BucketSpan : NeZero (bucketSpan 113) := ⟨tags80_bucketSpan_pos.ne'⟩

theorem tags80_D_le_59 (i : Fin 8) : PQSB.pptD80 i ≤ 59 := by
  fin_cases i <;> decide

theorem tags80_D_ge_29 (i : Fin 8) : 29 ≤ PQSB.pptD80 i := by
  fin_cases i <;> decide

theorem tags80_2h_lt_secpQ : 2 * 8 < PQSB.secpQ := by decide +kernel

/-- Exact rational-count forgery bound for `tags-80`:
    `α = arrNum 1 pptD80 / secpQ^9 < 2^(-79.999)`. -/
noncomputable def tags80Alpha : ℝ≥0∞ :=
  (PQSB.arrNum 1 PQSB.pptD80 : ℝ≥0∞) / ((PQSB.secpQ ^ 9 : ℕ) : ℝ≥0∞)

/-- Kernel-checked bit-security certificate for `tags80Alpha`: `α_ℚ^1000 * 2^79999 < 1`. -/
theorem tags80Alpha_bits :
    ((PQSB.arrNum 1 PQSB.pptD80 : ℚ) / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 < 1 := by
  rw [← Nat.cast_pow]
  exact PQSB.ratio_pow_lt_one (pow_pos PQSB.secpQ_pos 9) PQSB.ppt_target_80.1

private theorem tags80PMax_nonneg : (0 : ℚ) ≤ PQSB.tags80PMax := by
  unfold PQSB.tags80PMax; norm_num

private theorem tags80PMax_lt_one : PQSB.tags80PMax < 1 := by
  unfold PQSB.tags80PMax; norm_num

private theorem tags80ValidPMax_nonneg : (0 : ℚ) ≤ PQSB.tags80ValidPMax := by
  unfold PQSB.tags80ValidPMax; norm_num

private theorem tags80ValidPMax_lt_one : PQSB.tags80ValidPMax < 1 := by
  unfold PQSB.tags80ValidPMax; norm_num

/-- Each position's exact-length annulus `W_{L_i} \ W_{L'_i}` is nonempty. -/
theorem tags80_annulus_nonempty (i : Fin 8) :
    (annulus PQSB.secpQ (PQSB.Lmax (PQSB.pptD80 i - 29))
      (PQSB.Lmax (PQSB.pptD80 i - 28))).Nonempty := by
  rw [← card_pos]
  rw [card_annulus (PQSB.two_Lmax_lt_secpQ (tags80_D_le_59 i))
    (PQSB.Lmax_mono (by have := tags80_D_ge_29 i; omega))]
  fin_cases i <;> decide +kernel

/-- Annulus subtype at position `i : Fin 8`. -/
abbrev Tags80Ann (i : Fin 8) : Type :=
  {w : ZMod PQSB.secpQ //
    w ∈ annulus PQSB.secpQ (PQSB.Lmax (PQSB.pptD80 i - 29))
          (PQSB.Lmax (PQSB.pptD80 i - 28))}

noncomputable instance instSampleableTags80Ann (i : Fin 8) : SampleableType (Tags80Ann i) :=
  letI : Nonempty (Tags80Ann i) :=
    ⟨⟨(tags80_annulus_nonempty i).choose, (tags80_annulus_nonempty i).choose_spec⟩⟩
  SampleableType.ofFintype (Tags80Ann i)

/-! ## 2. Pool Rule, Deterministic Tag Selection, and Released Assignment Set (`μ = 1`) -/

/-- Public released assignment predicate for `tags-80`: sequences `es : Fin 8 → Fin 113` admitting
    3 pin tags `ts : Fin 3 → Fin 113` such that `PQSB.TagAccepts 113 es ts` and the disclosure
    `(G, Tg)` has at most `μ = 1` arrangement (`tagArrangementCount ≤ 1`). -/
def Tags80RelPred (es : Fin 8 → Fin 113) : Prop :=
  ∃ ts : Fin 3 → Fin 113, PQSB.TagAccepts 113 es ts ∧
    PQSB.tagArrangementCount 113 (univ.image es) (univ.image ts) ≤ 1

open scoped Classical in
/-- Deterministic tag selector matching the signer's `solve_tags` + `μ = 1` filter: returns a
    valid `ts` with `TagAccepts 113 es ts` and `tagArrangementCount ≤ 1` when one exists, and
    `fun _ => 0` otherwise. -/
noncomputable def tags80TagsOf (es : Fin 8 → Fin 113) : Fin 3 → Fin 113 :=
  if h : Tags80RelPred es then h.choose else fun _ => 0

theorem tags80TagsOf_spec {es : Fin 8 → Fin 113} (h : Tags80RelPred es) :
    PQSB.TagAccepts 113 es (tags80TagsOf es) ∧
    PQSB.tagArrangementCount 113 (univ.image es) (univ.image (tags80TagsOf es)) ≤ 1 := by
  unfold tags80TagsOf
  split_ifs
  exact h.choose_spec

open scoped Classical in
/-- Public released assignment set for `tags-80` (irreducible so `Finset` unification never
    unfolds `univ : Finset (Fin 8 → Fin 113)`). -/
noncomputable irreducible_def tags80Rel : Finset (Fin 8 → Fin 113) :=
  univ.filter Tags80RelPred

theorem mem_tags80Rel {es : Fin 8 → Fin 113} :
    es ∈ tags80Rel ↔ Tags80RelPred es := by
  classical
  rw [tags80Rel_def]
  simp

/-- `tags80Rel` is nonempty, witnessed by `PQSB.tagVec16` and `PQSB.tagVec16Tags`
    (`tagArrangementCount = 1`). -/
theorem tags80Rel_nonempty : tags80Rel.Nonempty := by
  refine ⟨PQSB.tagVec16, mem_tags80Rel.mpr ⟨PQSB.tagVec16Tags, PQSB.tagVec16_accepts, ?_⟩⟩
  rw [PQSB.tagVec16_count]

noncomputable instance instSampleableTags80Rel : SampleableType {es // es ∈ tags80Rel} :=
  letI : Nonempty {es // es ∈ tags80Rel} :=
    ⟨⟨tags80Rel_nonempty.choose, tags80Rel_nonempty.choose_spec⟩⟩
  SampleableType.ofFintype _

open scoped Classical in
/-- Candidate set of all injective 8-tuples in `Fin 113` (irreducible so `Finset` unification
    never unfolds `univ : Finset (Fin 8 → Fin 113)`). -/
noncomputable irreducible_def tags80CandSet : Finset (Fin 8 → Fin 113) :=
  univ.filter Function.Injective

theorem mem_tags80CandSet {es : Fin 8 → Fin 113} :
    es ∈ tags80CandSet ↔ Function.Injective es := by
  classical
  rw [tags80CandSet_def]
  simp

theorem card_tags80CandSet : tags80CandSet.card = Nat.descFactorial 113 8 := by
  classical
  have h1 : tags80CandSet.card = Fintype.card {es : Fin 8 → Fin 113 // es ∈ tags80CandSet} :=
    (Fintype.card_coe tags80CandSet).symm
  let e : {es : Fin 8 → Fin 113 // es ∈ tags80CandSet} ≃ (Fin 8 ↪ Fin 113) :=
    { toFun := fun x => ⟨x.1, mem_tags80CandSet.mp x.2⟩
      invFun := fun f => ⟨f.toFun, mem_tags80CandSet.mpr f.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [h1, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-! ## 3. Base Scheme (`HashChain`, `d = 1`, `N = 113`, `t = 11`) and Concrete Construction -/

abbrev Tags80In := HashChain.In (ZMod PQSB.secpQ) (BitVec 160) 1
abbrev Tags80Val := HashChain.Val (ZMod PQSB.secpQ) (BitVec 160)
abbrev Tags80Sel := HashChain.Sel 113 1
abbrev Tags80Key := (Fin 113 → ZMod PQSB.secpQ) × (Fin 113 → BitVec 160)
abbrev Tags80Pk := Fin 113 → BitVec 160
abbrev Tags80Chal := Fin 9 → ZMod PQSB.secpQ

/-- Pack 8 gate selections (depth 0) and 3 pin tag selections (depth 1) into `Fin 11 → Sel 113 1`. -/
def tags80SelOf (es : Fin 8 → Fin 113) (ts : Fin 3 → Fin 113) : Fin 11 → Tags80Sel := fun i =>
  if hi : i.val < 8 then (es ⟨i.val, hi⟩, 0)
  else (ts ⟨i.val - 8, by omega⟩, 1)

/-- Admissibility predicate on `Fin 11 → Sel 113 1`: positions `0..7` open at depth 0, positions
    `8..10` open at depth 1, and `PQSB.TagAccepts 113 es ts`. -/
def tags80Adm (n : Fin 11 → Tags80Sel) : Bool :=
  decide ((∀ i : Fin 8, (n ⟨i.val, by omega⟩).2 = 0) ∧
          (∀ k : Fin 3, (n ⟨8 + k.val, by omega⟩).2 = 1) ∧
          PQSB.TagAccepts 113 (fun i : Fin 8 => (n ⟨i.val, by omega⟩).1)
            (fun k : Fin 3 => (n ⟨8 + k.val, by omega⟩).1))

/-- Base malleable `11`-time signature scheme for `tags-80`: 113 two-link (`HASH160`) chains
    with independent bucketed key generation. -/
noncomputable def tags80Base :
    Malleable.Scheme Tags80In (BitVec 160) Tags80Key Tags80Pk Tags80Sel Tags80Val 11 :=
  HashChain.scheme (V := BitVec 160) (d := 1) (bucketedSecrets 113)
    (fun _ _ _ => true) tags80Adm (by decide)

/-- Signature payload for `tags-80`: gate indices `es`, pin tag indices `ts`, the 8 opened
    scalars `sVals`, and the 3 revealed pin tags `tVals`. -/
structure Tags80Payload where
  es : Fin 8 → Fin 113
  ts : Fin 3 → Fin 113
  sVals : Fin 8 → ZMod PQSB.secpQ
  tVals : Fin 3 → BitVec 160
deriving DecidableEq

/-- Honest payload assembled from `(H, k, es, ts)`. -/
def mkTags80Payload (H : Tags80In → BitVec 160) (k : Tags80Key)
    (es : Fin 8 → Fin 113) (ts : Fin 3 → Fin 113) : Tags80Payload where
  es := es
  ts := ts
  sVals := fun i => k.1 (es i)
  tVals := fun j => HashChain.chainOut H k.1 (ts j) 0

/-- Extract the 11-component `HashChain` base signature from a `Tags80Payload`. -/
def tags80BaseOf (g : Tags80Payload) : (Fin 11 → Tags80Sel) × (Fin 11 → Tags80Val) :=
  (tags80SelOf g.es g.ts, fun i =>
    if hi : i.val < 8 then .inl (g.sVals ⟨i.val, hi⟩)
    else .inr (g.tVals ⟨i.val - 8, by omega⟩))

theorem tags80BaseOf_mkPayload (H : Tags80In → BitVec 160) (k : Tags80Key)
    (es : Fin 8 → Fin 113) (ts : Fin 3 → Fin 113) :
    ∀ i : Fin 11, (tags80BaseOf (mkTags80Payload H k es ts)).2 i =
      tags80Base.sign H k i ((tags80BaseOf (mkTags80Payload H k es ts)).1 i) := by
  intro i
  simp only [tags80BaseOf, mkTags80Payload, tags80SelOf, tags80Base, HashChain.sign_eq]
  split_ifs with hi <;> rfl

section ConcreteLock

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)
variable (y0 y1 : Fin 8 → Fin 256 → ZMod PQSB.secpQ)

/-- Per-try signer search predicate for `tags-80`: checks that the 113 commitments are distinct,
    finds an assignment `es ∈ tags80Rel` (so `tags80TagsOf es` satisfies `TagAccepts` and
    `tagArrangementCount ≤ 1`) whose 8 differences `dAt z i` land in the exact-length annuli at
    `pptD80` and whose ECDSA keys satisfy `A_i ≠ 0 ∧ B_i ≠ 0`, and emits the honest payload. -/
noncomputable def tags80Search (H : Tags80In → BitVec 160) (k : Tags80Key)
    (z : Tags80Chal) : Option Tags80Payload := by
  classical
  exact if h : Function.Injective k.2 ∧
      ∃ es ∈ tags80Rel,
        (∀ i : Fin 8,
          PQSB.DistPredExact (PQSB.Lmax (PQSB.pptD80 i - 29))
            (PQSB.Lmax (PQSB.pptD80 i - 28)) (PQSB.dAt z i) (k.1 (es i))) ∧
        keysNonDegen z k.1 es then
    let es := h.2.choose
    some (mkTags80Payload H k es (tags80TagsOf es))
  else none

/-- Verifier's ECDSA gate predicate for `tags-80`: every position `i : Fin 8` passes
    `PQSB.RelaxedAccepts` at `pptD80 i` (allowing all 256 sighash types for `T`). -/
noncomputable def tags80Check (_ : Tags80Pk) (z : Tags80Chal) (g : Tags80Payload) : Bool := by
  classical
  exact decide (∀ i : Fin 8,
    PQSB.RelaxedAccepts C (PQSB.pptD80 i) (g.sVals i) (y0 i) (y1 i) (z i.succ) (z i.castSucc))

/-- Concrete `TwoLevel.Construction` for the Fast `tags-80` lock. -/
noncomputable def tags80Construction :
    Construction Tags80In (BitVec 160) Tags80Key Tags80Pk Tags80Sel Tags80Val 11
      Tags80Chal Tags80Payload where
  base := tags80Base
  search := tags80Search
  baseOf := tags80BaseOf
  check := tags80Check C y0 y1
  search_sign := by
    classical
    intro H k z g hg
    unfold tags80Search at hg
    split_ifs at hg with hok
    cases Option.some.inj hg
    funext i
    exact tags80BaseOf_mkPayload H k _ _ i

/-! ## 4. Unconditional Per-Key `successProb ≤ tags80RawP < tags80PMax` and Tight `EpochRatioBound` -/

/-- Unconditional upper bound `successProb ≤ tags80RawP` for **every** `(H, k)`
    (no separation or exceptional-key exclusions required). -/
theorem tags80_successProb_le_raw (H : Tags80In → BitVec 160) (k : Tags80Key) :
    successProb (tags80Construction C y0 y1) H k ≤
      ENNReal.ofReal (PQSB.tags80RawP : ℝ) := by
  have hsub : ∀ z : Tags80Chal, ((tags80Construction C y0 y1).search H k z).isSome = true →
      ∃ es ∈ tags80CandSet, ∀ i : Fin 8,
        PQSB.DistPredExact (PQSB.Lmax (PQSB.pptD80 i - 29))
          (PQSB.Lmax (PQSB.pptD80 i - 28)) (PQSB.dAt z i) (k.1 (es i)) := by
    intro z hz
    simp only [tags80Construction, tags80Search] at hz
    split_ifs at hz with hok
    · obtain ⟨es, hes, hdist, -⟩ := hok.2
      obtain ⟨ts, hacc, -⟩ := mem_tags80Rel.mp hes
      exact ⟨es, mem_tags80CandSet.mpr (PQSB.injective_of_tagAccepts hacc), hdist⟩
    · simp at hz
  have hpr := prEvent_success_le_of_candSet PQSB.pptD80 tags80_D_le_59 tags80_D_ge_29
    tags80CandSet k.1 (fun z => ((tags80Construction C y0 y1).search H k z).isSome = true) hsub
  refine hpr.trans (le_of_eq ?_)
  rw [card_tags80CandSet]
  have htheta : Nat.descFactorial 113 8 * ∏ i : Fin 8, exactPosCount PQSB.pptD80 i =
      PQSB.tag113RawThetaNum PQSB.pptD80 := rfl
  rw [htheta]
  unfold PQSB.tags80RawP
  rw [← Nat.cast_pow, ofReal_rat_div _ _ (pow_pos PQSB.secpQ_pos 8)]

/-- Unconditional upper bound `successProb ≤ tags80PMax` for **every** `(H, k)`. -/
theorem tags80_successProb_le_pMax (H : Tags80In → BitVec 160) (k : Tags80Key) :
    successProb (tags80Construction C y0 y1) H k ≤
      ENNReal.ofReal (PQSB.tags80PMax : ℝ) :=
  (tags80_successProb_le_raw C y0 y1 H k).trans
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast PQSB.tags80RawP_lt_pMax.le))

/-- Exact combinatorial valid-tuple upper bound `successProb ≤ tags80ValidP` (`50.9826%` of
    raw `(113)_8`) for **every** `(H, k)`. -/
theorem tags80_successProb_le_valid (H : Tags80In → BitVec 160) (k : Tags80Key) :
    successProb (tags80Construction C y0 y1) H k ≤
      ENNReal.ofReal (PQSB.tags80ValidP : ℝ) := by
  have hsub : ∀ z : Tags80Chal, ((tags80Construction C y0 y1).search H k z).isSome = true →
      ∃ es ∈ PQSB.tag113ValidSet, ∀ i : Fin 8,
        PQSB.DistPredExact (PQSB.Lmax (PQSB.pptD80 i - 29))
          (PQSB.Lmax (PQSB.pptD80 i - 28)) (PQSB.dAt z i) (k.1 (es i)) := by
    intro z hz
    simp only [tags80Construction, tags80Search] at hz
    split_ifs at hz with hok
    · obtain ⟨es, hes, hdist, -⟩ := hok.2
      obtain ⟨ts, hacc, -⟩ := mem_tags80Rel.mp hes
      exact ⟨es, PQSB.mem_tag113ValidSet.mpr ⟨ts, hacc⟩, hdist⟩
    · simp at hz
  have hpr := prEvent_success_le_of_candSet PQSB.pptD80 tags80_D_le_59 tags80_D_ge_29
    PQSB.tag113ValidSet k.1
    (fun z => ((tags80Construction C y0 y1).search H k z).isSome = true) hsub
  have hcard : PQSB.tag113ValidSet.card * ∏ i : Fin 8, exactPosCount PQSB.pptD80 i ≤
      PQSB.tag113ValidThetaNum PQSB.pptD80 := by
    unfold PQSB.tag113ValidThetaNum exactPosCount
    exact Nat.mul_le_mul_right _ PQSB.card_tag113ValidSet_le
  have hdiv :
      ((PQSB.tag113ValidSet.card * ∏ i : Fin 8, exactPosCount PQSB.pptD80 i : ℕ) : ℝ≥0∞) /
        ((PQSB.secpQ ^ 8 : ℕ) : ℝ≥0∞) ≤
      ((PQSB.tag113ValidThetaNum PQSB.pptD80 : ℕ) : ℝ≥0∞) / ((PQSB.secpQ ^ 8 : ℕ) : ℝ≥0∞) :=
    ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _
  have heq :
      ((PQSB.tag113ValidThetaNum PQSB.pptD80 : ℕ) : ℝ≥0∞) / ((PQSB.secpQ ^ 8 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (PQSB.tags80ValidP : ℝ) := by
    unfold PQSB.tags80ValidP
    rw [← Nat.cast_pow, ofReal_rat_div _ _ (pow_pos PQSB.secpQ_pos 8)]
  exact hpr.trans (hdiv.trans (le_of_eq heq))

/-- Exact combinatorial upper bound `successProb ≤ tags80ValidPMax` for **every** `(H, k)`. -/
theorem tags80_successProb_le_validPMax (H : Tags80In → BitVec 160) (k : Tags80Key) :
    successProb (tags80Construction C y0 y1) H k ≤
      ENNReal.ofReal (PQSB.tags80ValidPMax : ℝ) :=
  (tags80_successProb_le_valid C y0 y1 H k).trans
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast PQSB.tags80ValidP_lt_pMax.le))

/-- **Tight `EpochRatioBound` for `tags-80` at `B = 2^32`:** `C = 3622 / 100` (`< 5.179` bits),
    transported directly from `PQSB.tags80_twoLevel_ratio_valid_B32_le`. -/
theorem tags80_epochRatioBound_B32 :
    EpochRatioBound (tags80Construction C y0 y1) (2 ^ 32) ((3622 : ℝ≥0∞) / 100) :=
  epochRatioBound_of_rat_cert (tags80Construction C y0 y1) (by decide)
    tags80ValidPMax_nonneg tags80ValidPMax_lt_one.le
    (PQSB.tags80_twoLevel_ratio_valid_B32_le tags80ValidPMax_nonneg le_rfl)
    (fun H k _ => tags80_successProb_le_validPMax C y0 y1 H k)

/-- **Tight `EpochRatioBound` for `tags-80` at `B = 2^30`:** `C = 9056 / 1000` (`< 3.179` bits),
    transported directly from `PQSB.tags80_twoLevel_ratio_valid_B30_le`. -/
theorem tags80_epochRatioBound_B30 :
    EpochRatioBound (tags80Construction C y0 y1) (2 ^ 30) ((9056 : ℝ≥0∞) / 1000) :=
  epochRatioBound_of_rat_cert (tags80Construction C y0 y1) (by decide)
    tags80ValidPMax_nonneg tags80ValidPMax_lt_one.le
    (PQSB.tags80_twoLevel_ratio_valid_B30_le tags80ValidPMax_nonneg le_rfl)
    (fun H k _ => tags80_successProb_le_validPMax C y0 y1 H k)

/-- **Tight `EpochRatioBound` for `tags-80` at `B = 2^28`:** `C = 25264 / 10000` (`< 1.338` bits),
    transported directly from `PQSB.tags80_twoLevel_ratio_valid_B28_le`. -/
theorem tags80_epochRatioBound_B28 :
    EpochRatioBound (tags80Construction C y0 y1) (2 ^ 28) ((25264 : ℝ≥0∞) / 10000) :=
  epochRatioBound_of_rat_cert (tags80Construction C y0 y1) (by decide)
    tags80ValidPMax_nonneg tags80ValidPMax_lt_one.le
    (PQSB.tags80_twoLevel_ratio_valid_B28_le tags80ValidPMax_nonneg le_rfl)
    (fun H k _ => tags80_successProb_le_validPMax C y0 y1 H k)

/-! ## 5. Forger Bound (`α < 2^(-79.999)`) -/

/-- **`ForgerBoundOnKeygen` for `tags-80`:** proved unconditionally from `PQSB.tagged_secp`,
    `PQSB.isTagArrangement_iff_union`, and `mall_extract_depth0` / `mall_extract_depth1`. -/
theorem tags80_forgerBound
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ) :
    ForgerBoundOnKeygen (tags80Construction C y0 y1) tags80Alpha := by
  classical
  intro H k hk g₀ ⟨w₀, hw₀⟩
  simp only [tags80Construction, tags80Search] at hw₀
  split_ifs at hw₀ with hok
  cases Option.some.inj hw₀
  obtain ⟨hinjPk, hExists⟩ := hok
  set es₀ : Fin 8 → Fin 113 := hExists.choose
  have hes₀ : es₀ ∈ tags80Rel := hExists.choose_spec.1
  have ⟨hacc₀, hA₀⟩ := tags80TagsOf_spec (mem_tags80Rel.mp hes₀)
  set ts₀ : Fin 3 → Fin 113 := tags80TagsOf es₀
  set G₀ : Finset (Fin 113) := univ.image es₀
  set Tg₀ : Finset (Fin 113) := univ.image ts₀
  have hG₀_card : G₀.card = 8 := PQSB.card_gates_of_tagAccepts hacc₀
  have hk2 : k.2 = HashChain.commit H k.1 := by
    simp only [GeneratedKey, tags80Construction, tags80Base, HashChain.keygen_eq,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hk
    obtain ⟨x, -, rfl⟩ := hk
    rfl
  have hinjCom : Function.Injective (HashChain.commit H k.1) := hk2 ▸ hinjPk
  set τ₀ := (tags80Construction C y0 y1).full (mkTags80Payload H k es₀ ts₀)
  have hτ0 : ∀ j e v, τ₀ j = some ((e, 0), v) → e ∈ G₀ ∧ v = HashChain.honestVal H k.1 e 0 := by
    intro j e v hj
    simp only [τ₀, Construction.full, tags80Construction, tags80BaseOf, tags80SelOf,
      mkTags80Payload, Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨⟨rfl, -⟩, rfl⟩ := hj
      exact ⟨mem_image_of_mem es₀ (mem_univ _), rfl⟩
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      exact absurd (congrArg Prod.snd hj.1) hne
  have hτAll : ∀ j m v, τ₀ j = some (m, v) →
      m.1 ∈ G₀ ∪ Tg₀ ∧ v = HashChain.honestVal H k.1 m.1 m.2 := by
    intro j m v hj
    simp only [τ₀, Construction.full, tags80Construction, tags80BaseOf, tags80SelOf,
      mkTags80Payload, Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_left _ (mem_image_of_mem es₀ (mem_univ _)), rfl⟩
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_right _ (mem_image_of_mem ts₀ (mem_univ _)), rfl⟩
  have hsub : ∀ z : Tags80Chal,
      (∃ g : Tags80Payload,
        (tags80Construction C y0 y1).check ((tags80Construction C y0 y1).base.pk k) z g = true ∧
        (tags80Construction C y0 y1).base.verify H ((tags80Construction C y0 y1).base.pk k)
          ((tags80Construction C y0 y1).baseOf g).1
          ((tags80Construction C y0 y1).baseOf g).2 = true ∧
        (tags80Construction C y0 y1).baseOf g ∈
          (tags80Construction C y0 y1).base.mall H ((tags80Construction C y0 y1).base.pk k) τ₀) →
      ∃ f : Fin 8 → Fin 113, ∃ gt : Fin 3 → Fin 113, PQSB.IsTagArrangement 113 G₀ Tg₀ f gt ∧
        ∀ i : Fin 8, PQSB.RelaxedAccepts C (PQSB.pptD80 i) (k.1 (f i))
          (y0 i) (y1 i) (z i.succ) (z i.castSucc) := by
    rintro z ⟨g, hchk, hver, hmall⟩
    simp only [tags80Construction, tags80Check, decide_eq_true_eq] at hchk
    have hder : ∀ i : Fin 11, HashChain.Derivable' H τ₀ ((tags80BaseOf g).1 i).2 ((tags80BaseOf g).2 i) :=
      hmall.2
    have hvf : tags80Base.verify H (HashChain.commit H k.1) (tags80BaseOf g).1 (tags80BaseOf g).2 = true := by
      have hpk_eq : (tags80Construction C y0 y1).base.pk k = HashChain.commit H k.1 := hk2
      rw [← hpk_eq]
      exact hver
    obtain ⟨hadm, hopen⟩ := (HashChain.verify_iff (secrets := bucketedSecrets 113)
      (allowed := fun _ _ _ => true) (adm := tags80Adm) (ht := by decide)
      H (HashChain.commit H k.1) (tags80BaseOf g).1 (tags80BaseOf g).2).mp hvf
    simp only [tags80Adm, decide_eq_true_eq] at hadm
    have hacc : PQSB.TagAccepts 113 g.es g.ts := by
      have h1 := hadm.2.2
      have hes_eq : (fun i : Fin 8 => ((tags80BaseOf g).1 ⟨i.val, by omega⟩).1) = g.es := by
        funext i; simp [tags80BaseOf, tags80SelOf, i.isLt]
      have hts_eq : (fun k' : Fin 3 => ((tags80BaseOf g).1 ⟨8 + k'.val, by omega⟩).1) = g.ts := by
        funext k'
        have hnlt : ¬ 8 + k'.val < 8 := by omega
        simp [tags80BaseOf, tags80SelOf, hnlt]
      rwa [hes_eq, hts_eq] at h1
    have hgate : ∀ i : Fin 8, g.es i ∈ G₀ ∧ g.sVals i = k.1 (g.es i) := by
      intro i
      let idx : Fin 11 := ⟨i.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hsel : (tags80BaseOf g).1 idx = (g.es i, 0) := by
        simp [tags80BaseOf, tags80SelOf, idx, i.isLt]
      have hval : (tags80BaseOf g).2 idx = .inl (g.sVals i) := by
        simp [tags80BaseOf, idx, i.isLt]
      rw [hsel, hval] at ho hd
      obtain ⟨heG, hsEq⟩ := mall_extract_depth0 H k.1 hinjCom τ₀ G₀ hτ0 ho hd
      exact ⟨heG, Sum.inl.inj hsEq⟩
    have hinj_es : Function.Injective g.es := PQSB.injective_of_tagAccepts hacc
    have hinj_ts : Function.Injective g.ts := PQSB.injective_tags_of_tagAccepts hacc
    have himg_es : univ.image g.es = G₀ := by
      apply eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨i, -, rfl⟩ := mem_image.mp ha
        exact (hgate i).1
      · rw [card_image_of_injective _ hinj_es, card_univ, Fintype.card_fin, hG₀_card]
    have htags_union : ∀ k' : Fin 3, g.ts k' ∈ G₀ ∪ Tg₀ := by
      intro k'
      let idx : Fin 11 := ⟨8 + k'.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hnlt : ¬ 8 + k'.val < 8 := by omega
      have hsel : (tags80BaseOf g).1 idx = (g.ts k', 1) := by
        simp [tags80BaseOf, tags80SelOf, idx, hnlt]
      have hval : (tags80BaseOf g).2 idx = .inr (g.tVals k') := by
        simp [tags80BaseOf, idx, hnlt]
      rw [hsel, hval] at ho hd
      exact mall_extract_depth1 H k.1 hinjCom τ₀ G₀ Tg₀ hτAll ho hd
    have harr : PQSB.IsTagArrangement 113 G₀ Tg₀ g.es g.ts :=
      (PQSB.isTagArrangement_iff_union g.es g.ts).mpr
        ⟨hinj_es, himg_es, hinj_ts, htags_union, hacc⟩
    exact ⟨g.es, g.ts, harr, fun i => (hgate i).2 ▸ hchk i⟩
  refine (prEvent_mono _ _ _ hsub).trans ?_
  rw [SampleableType.prEvent_uniformSample]
  have hden : Fintype.card Tags80Chal = PQSB.secpQ ^ 9 := by
    simp [Tags80Chal]
  rw [hden]
  unfold tags80Alpha
  have h1 := PQSB.tagged_secp C hr hc PQSB.pptD80 tags80_D_le_59 k.1 y0 y1 G₀ Tg₀
  have h2 : PQSB.arrNum (PQSB.tagArrangementCount 113 G₀ Tg₀) PQSB.pptD80 ≤
      PQSB.arrNum 1 PQSB.pptD80 := by
    unfold PQSB.arrNum PQSB.arrMain
    gcongr
  have hle : ((univ.filter fun z : Tags80Chal =>
      ∃ f : Fin 8 → Fin 113, ∃ gt : Fin 3 → Fin 113, PQSB.IsTagArrangement 113 G₀ Tg₀ f gt ∧
        ∀ i : Fin 8, PQSB.RelaxedAccepts C (PQSB.pptD80 i) (k.1 (f i))
          (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card : ℝ≥0∞) ≤
      (PQSB.arrNum 1 PQSB.pptD80 : ℝ≥0∞) := by
    exact_mod_cast h1.trans h2
  gcongr

/-! ## 6. Search Simulator (`Qs = 0`, `Γ = secpQ / (secpQ - 16)`) -/

/-- Extract scalar from a depth-0 `Val`, defaulting to `0` on mismatched variant (never hit). -/
def valToScalar (v : Tags80Val) : ZMod PQSB.secpQ :=
  match v with
  | .inl s => s
  | .inr _ => 0

/-- Extract tag from a depth-1 `Val`, defaulting to `0` on mismatched variant (never hit). -/
def valToTag (v : Tags80Val) : BitVec 160 :=
  match v with
  | .inl _ => 0
  | .inr t => t

/-- Exact search simulator for `tags-80`: draws `es ← tags80Rel` (already incorporating tag
    selection `tags80TagsOf es` and the `μ = 1` arrangement cutoff), `z₀ ← ZMod secpQ`, and
    secret-independent annulus offsets `ps ← ∀ i, Bool × Tags80Ann i`; then requests the `11`
    openings of `(es, tags80TagsOf es)` via `requestAll` (`Qs = 0` hash queries) and computes
    `z = diffsInv (z₀, fun i => exactAccParam s_i (ps i))`. -/
noncomputable def tags80Sim :
    Simulator Tags80In (BitVec 160) Tags80Pk Tags80Sel Tags80Val 11 Tags80Payload Tags80Chal :=
  fun _pk => do
    let es ← $ᵗ {es // es ∈ tags80Rel}
    let z0 ← $ᵗ (ZMod PQSB.secpQ)
    let ps ← $ᵗ (∀ i : Fin 8, Bool × Tags80Ann i)
    let ts := tags80TagsOf es.1
    pure <| requestAll (tags80SelOf es.1 ts) fun resp =>
      let sVals : Fin 8 → ZMod PQSB.secpQ := fun i => valToScalar (resp ⟨i.val, by omega⟩)
      let tVals : Fin 3 → BitVec 160 := fun j => valToTag (resp ⟨8 + j.val, by omega⟩)
      let g : Tags80Payload := { es := es.1, ts := ts, sVals := sVals, tVals := tVals }
      let z : Tags80Chal := diffsInv (z0, fun i => exactAccParam (sVals i) (ps i))
      (g, z)

/-- `tags80Sim` makes zero base-hash queries (`Qs = 0`). -/
theorem tags80_simBudget : SimBudget tags80Sim 0 := by
  intro pk s hs
  simp only [tags80Sim, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hs
  exact requestAll_within _ _

/-- Key-retry simulation loss for `tags-80`: `Γ = secpQ / (secpQ - 16)` (`≈ 1 + 2^(-252.0)`). -/
noncomputable def tags80Gamma : ℝ≥0∞ := keyRetryGamma 8

/-- **`SimulatableOnKeygen` for `tags-80`:** proved unconditionally for `Γ = secpQ / (secpQ - 16)`
    (covering tag selection, the `μ = 1` arrangement cutoff, and `A_i ≠ 0 ∧ B_i ≠ 0` key retries). -/
theorem tags80_simulatable :
    SimulatableOnKeygen (tags80Construction C y0 y1) tags80Sim tags80Gamma := by
  classical
  have hrun_req : ∀ (H : Tags80In → BitVec 160) (k : Tags80Key)
      (es : Fin 8 → Fin 113) (z0 : ZMod PQSB.secpQ) (ps : ∀ i : Fin 8, Bool × Tags80Ann i),
      let ts := tags80TagsOf es
      let tree : SimTree Tags80In (BitVec 160) Tags80Sel Tags80Val 11 (Tags80Payload × Tags80Chal) :=
        requestAll (tags80SelOf es ts) fun resp =>
          let sVals : Fin 8 → ZMod PQSB.secpQ := fun i => valToScalar (resp ⟨i.val, by omega⟩)
          let tVals : Fin 3 → BitVec 160 := fun j => valToTag (resp ⟨8 + j.val, by omega⟩)
          ({ es := es, ts := ts, sVals := sVals, tVals := tVals },
           diffsInv (z0, fun i => exactAccParam (sVals i) (ps i)))
      tree.run tags80Base H k Requests.empty =
        some ((mkTags80Payload H k es ts,
               diffsInv (z0, fun i => exactAccParam (k.1 (es i)) (ps i))),
              (tags80Construction C y0 y1).full (mkTags80Payload H k es ts)) := by
    intro H k es z0 ps
    dsimp only
    rw [requestAll_run tags80Base (fun _ _ _ => rfl) H k]
    have hrespS : (fun i : Fin 8 =>
        valToScalar (tags80Base.sign H k ⟨i.val, by omega⟩
          (tags80SelOf es (tags80TagsOf es) ⟨i.val, by omega⟩))) = fun i => k.1 (es i) := by
      funext i
      simp [tags80Base, tags80SelOf, i.isLt, HashChain.sign_eq, HashChain.honestVal,
        HashChain.honestIn, HashChain.In.toVal, valToScalar]
    have hrespT : (fun j : Fin 3 =>
        valToTag (tags80Base.sign H k ⟨8 + j.val, by omega⟩
          (tags80SelOf es (tags80TagsOf es) ⟨8 + j.val, by omega⟩))) =
        fun j => HashChain.chainOut H k.1 (tags80TagsOf es j) 0 := by
      funext j
      have hnlt : ¬ 8 + j.val < 8 := by omega
      simp [tags80Base, tags80SelOf, hnlt, HashChain.sign_eq, HashChain.honestVal,
        HashChain.honestIn, HashChain.In.toVal, valToTag]
    refine congrArg some (Prod.ext (Prod.ext ?_ ?_) ?_)
    · simp only [mkTags80Payload, hrespS, hrespT]
    · exact congrArg diffsInv (Prod.ext rfl (funext fun i => by dsimp only; rw [congrFun hrespS i]))
    · funext i
      simp only [Construction.full, tags80Construction, tags80BaseOf, tags80SelOf,
        mkTags80Payload, tags80Base, HashChain.sign_eq]
      split_ifs with hi <;> rfl
  refine ⟨?_, ?_⟩
  · intro H k _ s hs
    simp only [tags80Sim, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨es, -, z0, -, ps, -, rfl⟩ := hs
    exact ⟨mkTags80Payload H k es.1 (tags80TagsOf es.1),
      diffsInv (z0, fun i => exactAccParam (k.1 (es.1 i)) (ps i)),
      hrun_req H k es.1 z0 ps⟩
  · intro H k hk E
    by_cases hinjPk : Function.Injective k.2
    · have hsep : IsSeparated 113 k.1 := by
        simp only [GeneratedKey, tags80Construction, tags80Base, HashChain.keygen_eq,
          support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hk
        obtain ⟨x, hx, rfl⟩ := hk
        exact mem_support_bucketedSecrets_isSeparated tags80_bucketSpan_pos hx
      have hL : ∀ i : Fin 8, 2 * PQSB.Lmax (PQSB.pptD80 i - 28) < PQSB.secpQ :=
        fun i => PQSB.two_Lmax_lt_secpQ (tags80_D_le_59 i)
      have hle : ∀ i : Fin 8, PQSB.Lmax (PQSB.pptD80 i - 29) ≤
          PQSB.Lmax (PQSB.pptD80 i - 28) :=
        fun i => PQSB.Lmax_mono (by have := tags80_D_ge_29 i; omega)
      have hLleMax : ∀ i : Fin 8, PQSB.Lmax (PQSB.pptD80 i - 28) ≤ segwitLMax :=
        fun i => PQSB.Lmax_mono (by have := tags80_D_le_59 i; omega)
      let gOf : (Fin 8 → Fin 113) → Tags80Payload :=
        fun es => mkTags80Payload H k es (tags80TagsOf es)
      let A : Fin 8 → Fin 113 → Finset (ZMod PQSB.secpQ) := fun i j =>
        exactAccSet PQSB.secpQ (PQSB.Lmax (PQSB.pptD80 i - 29))
          (PQSB.Lmax (PQSB.pptD80 i - 28)) (k.1 j)
      have hdom := simOne_keyRetry_dominates PQSB.pptD80 tags80_D_le_59 tags80_D_ge_29
        tags80_2h_lt_secpQ tags80Rel k.1 hsep gOf E
      have hlhs_iff : ∀ z : Tags80Chal,
          (∃ g, (tags80Construction C y0 y1).search H k z = some g ∧ (g, z) ∈ E) ↔
          (∃ es ∈ tags80Rel, (∀ i, PQSB.dAt z i ∈ A i (es i)) ∧ keysNonDegen z k.1 es ∧
            (gOf es, z) ∈ E) := by
        intro z
        simp only [tags80Construction, tags80Search, hinjPk, true_and]
        constructor
        · rintro ⟨g, hg, hE⟩
          split_ifs at hg with hex
          cases Option.some.inj hg
          refine ⟨hex.choose, hex.choose_spec.1, fun i => ?_, hex.choose_spec.2.2, hE⟩
          exact (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mp (hex.choose_spec.2.1 i)
        · rintro ⟨es, hes, hda, hnd, hE⟩
          have hex : ∃ es' ∈ tags80Rel,
              (∀ i, PQSB.DistPredExact (PQSB.Lmax (PQSB.pptD80 i - 29))
                (PQSB.Lmax (PQSB.pptD80 i - 28)) (PQSB.dAt z i) (k.1 (es' i))) ∧
              keysNonDegen z k.1 es' :=
            ⟨es, hes, fun i => (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mpr (hda i), hnd⟩
          have heq : hex.choose = es := funext fun i => by
            by_contra hne
            have h1 := (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mp
              (hex.choose_spec.2.1 i)
            exact disjoint_left.mp (hsep.exactPairDisj (hLleMax i) hne) h1 (hda i)
          refine ⟨gOf es, ?_, hE⟩
          split_ifs
          exact congrArg some (congrArg gOf heq)
      have hsucc_iff : ∀ z : Tags80Chal,
          ((tags80Construction C y0 y1).search H k z).isSome = true ↔
          (∃ es ∈ tags80Rel, (∀ i, PQSB.dAt z i ∈ A i (es i)) ∧ keysNonDegen z k.1 es) := by
        intro z
        simp only [tags80Construction, tags80Search, hinjPk, true_and]
        split_ifs with hex
        · simp only [Option.isSome_some, true_iff]
          obtain ⟨es, hes, hdist, hnd⟩ := hex
          exact ⟨es, hes, fun i => (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mp (hdist i), hnd⟩
        · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
          intro es hes hda hnd
          exact hex ⟨es, hes, fun i => (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mpr (hda i), hnd⟩
      have hsim :
          Pr{let s ← tags80Sim ((tags80Construction C y0 y1).base.pk k)}[
              ∃ o ∈ (tags80Construction C y0 y1).simOut H k s, o ∈ E] =
          Pr{let es ← $ᵗ {es // es ∈ tags80Rel}
             let z0 ← $ᵗ (ZMod PQSB.secpQ)
             let ps ← $ᵗ (∀ i : Fin 8, Bool × Tags80Ann i)}[
              (gOf es.1, diffsInv (z0, fun i => exactAccParam (k.1 (es.1 i)) (ps i))) ∈ E] := by
        simp only [tags80Sim, Construction.simOut, prEvent_norm]
        refine prEvent_bind_congr' _ _ _ fun es =>
          prEvent_bind_congr' _ _ _ fun z0 => ?_
        have hps : ∀ ps : ∀ i : Fin 8, Bool × Tags80Ann i,
            (∃ o ∈ ((requestAll (tags80SelOf es.1 (tags80TagsOf es.1)) fun resp =>
              ({ es := es.1, ts := tags80TagsOf es.1,
                 sVals := fun i : Fin 8 => valToScalar (resp ⟨i.val, by omega⟩),
                 tVals := fun j : Fin 3 => valToTag (resp ⟨8 + j.val, by omega⟩) },
               diffsInv (z0, fun i => exactAccParam (valToScalar (resp ⟨i.val, by omega⟩)) (ps i)))).run
              tags80Base H k Requests.empty).map Prod.fst, o ∈ E) ↔
            (gOf es.1, diffsInv (z0, fun i => exactAccParam (k.1 (es.1 i)) (ps i))) ∈ E := by
          intro ps
          have hr := hrun_req H k es.1 z0 ps
          dsimp only at hr
          rw [hr]
          simp [gOf]
        exact le_antisymm
          (prEvent_mono _ _ _ fun ps h => (hps ps).mp h)
          (prEvent_mono _ _ _ fun ps h => (hps ps).mpr h)
      unfold successProb
      simp_rw [hlhs_iff, hsucc_iff]
      rw [hsim]
      exact hdom
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun z hz => ?_) zero_le
      obtain ⟨g, hg, -⟩ := hz
      simp only [tags80Construction, tags80Search, hinjPk, false_and, ↓reduceDIte] at hg
      cases hg

/-! ## 7. Script Soundness Bridge (`PQSB.Script.Tag113Main` → `tags80Construction.check`) -/

/-- Any `evalSegwitV0`-accepted witness on `PQSB.Script.tag113Script` at `tag113D80` whose
    extracted certificate satisfies `Tag113OpeningBound` yields a `Tags80Payload` passing
    `tags80Construction.check = true` and `PQSB.IsTagArrangement 113 G Tg`. -/
theorem tags80_script_soundness_bridge
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (coms : Fin 113 → ByteArray) (pub : ByteArray)
    (G Tg : Finset (Fin 113)) (hGcard : G.card = 8)
    (sTable : Fin 113 → ZMod PQSB.secpQ) (z : Tags80Chal)
    (hz : ∀ k : Fin 9,
      dig .witnessV0 (PQSB.Script.tag113CodeAfterSep coms pub PQSB.Script.tag113D80 k) 1 = z k)
    (hy1 : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (PQSB.Script.tag113CodeAfterSep coms pub PQSB.Script.tag113D80 i.castSucc) v = y1 i v)
    (hy0 : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (PQSB.Script.tag113CodeAfterSep coms pub PQSB.Script.tag113D80 i.succ) v = y0 i v)
    (w : List ByteArray) (cert : PQSB.Script.Tag113Cert)
    (hext : PQSB.Script.Tag113Extracted ops C dig decodePt coms pub PQSB.Script.tag113D80 w cert)
    (hbind : PQSB.Script.Tag113OpeningBound C G Tg sTable w cert)
    (pk : Tags80Pk) (tVals : Fin 3 → BitVec 160) :
    let g : Tags80Payload :=
      { es := cert.es, ts := cert.tags, sVals := fun i => sTable (cert.es i), tVals := tVals }
    PQSB.IsTagArrangement 113 G Tg cert.es cert.tags ∧
    (tags80Construction C y0 y1).check pk z g = true := by
  have ⟨harr, hrel⟩ := PQSB.Script.tag113_extracted_counted ops C dig decodePt coms pub
    PQSB.Script.tag113D80 G Tg hGcard sTable y0 y1 z hz hy1 hy0 w cert hext hbind
  rw [PQSB.Script.tag113D80_eq_pptD80] at hrel
  exact ⟨harr, by simp [tags80Construction, tags80Check, hrel]⟩

/-! ## 8. Headline Corollaries (`B = 2^32`, `B = 2^28`, Capped, Changed-Label, Bitcoin Wrapper) -/

/-- **Headline Corollary — `tags-80` at `B = 2^32` (Changed-Message One-Time Unforgeability):**
    For the Fast `tags-80` lock (`N = 113, h = 8, c = 3, D = pptD80 = tag113D80, μ = 1`),
    32-bit XOR-masked locktimes, 256-bit salts, and any epoch schedule of width `≤ 2^32` over
    `E_ep` epochs, every classical adversary with budgets `(Qc, Qh)` satisfies
    `adv ≤ (3622/100) · (q / (q - 16)) · baseBound(Qh) + baseBound(Qh) + saltError(Qc, E_ep, 2^256) + (Qc + 1) · α`,
    where `3622/100 < 2^5.179` (from `PQSB.tags80_twoLevel_ratio_valid_B32_le`), `α < 2^(-79.999)`
    (from `PQSB.ppt_target_80`), and `baseBound(q) = (q + 1)·226·(2/2^160 + 1/bucketSpan 113) + choose(226, 2)/2^160`. -/
theorem unforgeable_twoLevel_tags80
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 32)
    (Qc Qh : Nat)
    (adv : Adversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256 × BitVec 32)
      Tags80Chal Tags80Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags80Construction C y0 y1) changedMessageRule
        (twoLevelSigner (tags80Construction C y0 y1) BitVec.xor sched) adv ≤
      ((3622 : ℝ≥0∞) / 100) * tags80Gamma * hashChainBaseBound 113 Qh +
      hashChainBaseBound 113 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags80Alpha := by
  have h := unforgeable_twoLevel_resources (tags80Construction C y0 y1) BitVec.xor sched (2 ^ 32)
    tags80Sim tags80Alpha tags80Gamma ((3622 : ℝ≥0∞) / 100) (hashChainBaseBound 113) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags80_forgerBound C y0 y1 hr hc)
    (tags80_simulatable C y0 y1)
    (tags80_epochRatioBound_B32 C y0 y1)
    (fun q B_adv hB => hashChain_baseBound_le tags80_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh tags80_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

/-- **Capped-Try Corollary — `tags-80` at `B = 2^32` for arbitrary try cap `T`:**
    uses `E = (T + 2^32 - 1) / 2^32` epochs via `EpochSchedule.capped`. -/
theorem unforgeable_twoLevel_tags80_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (T Qc Qh : Nat)
    (adv : Adversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256 × BitVec 32)
      Tags80Chal Tags80Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags80Construction C y0 y1) changedMessageRule
        (twoLevelSigner (tags80Construction C y0 y1) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 32) locktimeIdx32 T)) adv ≤
      ((3622 : ℝ≥0∞) / 100) * tags80Gamma * hashChainBaseBound 113 Qh +
      hashChainBaseBound 113 Qh +
      saltError Qc ((T + 2 ^ 32 - 1) / 2 ^ 32) (2 ^ 256) + (Qc + 1) * tags80Alpha :=
  unforgeable_twoLevel_tags80 C y0 y1 hr hc
    (EpochSchedule.capped (by decide : 0 < 2 ^ 32) locktimeIdx32 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

/-- **Second Corollary — `tags-80` at `B = 2^28` (Tight Alternative Width):**
    replaces `3622/100` (`< 5.179` bits) with `25264/10000` (`< 1.338` bits, via
    `PQSB.tags80_twoLevel_ratio_valid_B28_le`). -/
theorem unforgeable_twoLevel_tags80_B28
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (Qc Qh : Nat)
    (adv : Adversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256 × BitVec 32)
      Tags80Chal Tags80Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags80Construction C y0 y1) changedMessageRule
        (twoLevelSigner (tags80Construction C y0 y1) BitVec.xor sched) adv ≤
      ((25264 : ℝ≥0∞) / 10000) * tags80Gamma * hashChainBaseBound 113 Qh +
      hashChainBaseBound 113 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags80Alpha := by
  have h := unforgeable_twoLevel_resources (tags80Construction C y0 y1) BitVec.xor sched (2 ^ 28)
    tags80Sim tags80Alpha tags80Gamma ((25264 : ℝ≥0∞) / 10000) (hashChainBaseBound 113) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags80_forgerBound C y0 y1 hr hc)
    (tags80_simulatable C y0 y1)
    (tags80_epochRatioBound_B28 C y0 y1)
    (fun q B_adv hB => hashChain_baseBound_le tags80_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh tags80_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

/-- **Capped-Try Corollary — `tags-80` at `B = 2^28` for arbitrary try cap `T`.** -/
theorem unforgeable_twoLevel_tags80_B28_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (T Qc Qh : Nat)
    (adv : Adversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256 × BitVec 32)
      Tags80Chal Tags80Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags80Construction C y0 y1) changedMessageRule
        (twoLevelSigner (tags80Construction C y0 y1) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)) adv ≤
      ((25264 : ℝ≥0∞) / 10000) * tags80Gamma * hashChainBaseBound 113 Qh +
      hashChainBaseBound 113 Qh +
      saltError Qc ((T + 2 ^ 28 - 1) / 2 ^ 28) (2 ^ 256) + (Qc + 1) * tags80Alpha :=
  unforgeable_twoLevel_tags80_B28 C y0 y1 hr hc
    (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

/-- **Strong (Changed-Label) Corollary — `tags-80` at `B = 2^32` (Theorem C):**
    excludes same-message witness changes and charges `saltError (Qc + 1) E 2^256` plus
    `(Qc + 1) * (tags80Alpha / (1 - tags80PMax))`. -/
theorem strong_unforgeable_twoLevel_tags80
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 32)
    (Qc Qh : Nat)
    (adv : Adversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256 × BitVec 32)
      Tags80Chal Tags80Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags80Construction C y0 y1) changedLabelRule
        (twoLevelSigner (tags80Construction C y0 y1) BitVec.xor sched) adv ≤
      ((3622 : ℝ≥0∞) / 100) * tags80Gamma * hashChainBaseBound 113 Qh +
      hashChainBaseBound 113 Qh +
      saltError (Qc + 1) E_ep (2 ^ 256) +
      (Qc + 1) * (tags80Alpha / (1 - ENNReal.ofReal (PQSB.tags80ValidPMax : ℝ))) := by
  have hpMaxLt : ENNReal.ofReal (PQSB.tags80ValidPMax : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by exact_mod_cast tags80ValidPMax_lt_one)
  have hC := strong_unforgeable_twoLevel (tags80Construction C y0 y1) BitVec.xor sched (2 ^ 32)
    tags80Sim tags80Alpha tags80Gamma ((3622 : ℝ≥0∞) / 100)
    (ENNReal.ofReal (PQSB.tags80ValidPMax : ℝ)) Qc adv
    bitVecXor_isMaskAction hsched
    (tags80_forgerBound C y0 y1 hr hc)
    (tags80_simulatable C y0 y1)
    (tags80_epochRatioBound_B32 C y0 y1)
    (fun H k _ => tags80_successProb_le_validPMax C y0 y1 H k)
    hpMaxLt hQc
  have hB1 : Malleable.advantage (tags80Construction C y0 y1).base
      ((tags80Construction C y0 y1).simReduction tags80Sim adv) ≤ hashChainBaseBound 113 Qh := by
    have hW := (tags80Construction C y0 y1).simReduction_within tags80Sim adv Qh 0 hQh tags80_simBudget
    have hle := hashChain_baseBound_le tags80_bucketSpan_pos (fun _ _ _ => true) tags80Adm
      (by decide) (Qh + 0) _ hW
    rw [Nat.add_zero] at hle
    exact hle
  have hB2 : Malleable.advantage (tags80Construction C y0 y1).base
      ((tags80Construction C y0 y1).botReduction adv) ≤ hashChainBaseBound 113 Qh := by
    change Malleable.advantage tags80Base _ ≤ _
    exact hashChain_baseBound_le tags80_bucketSpan_pos _ _ (by decide) Qh _
      ((tags80Construction C y0 y1).botReduction_within adv Qh hQh)
  rw [card_bitVec256] at hC
  exact hC.trans (by gcongr)

/-- **Strong (Changed-Label) Corollary — `tags-80` at `B = 2^28` (Theorem C).** -/
theorem strong_unforgeable_twoLevel_tags80_B28
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (Qc Qh : Nat)
    (adv : Adversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256 × BitVec 32)
      Tags80Chal Tags80Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags80Construction C y0 y1) changedLabelRule
        (twoLevelSigner (tags80Construction C y0 y1) BitVec.xor sched) adv ≤
      ((25264 : ℝ≥0∞) / 10000) * tags80Gamma * hashChainBaseBound 113 Qh +
      hashChainBaseBound 113 Qh +
      saltError (Qc + 1) E_ep (2 ^ 256) +
      (Qc + 1) * (tags80Alpha / (1 - ENNReal.ofReal (PQSB.tags80ValidPMax : ℝ))) := by
  have hpMaxLt : ENNReal.ofReal (PQSB.tags80ValidPMax : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by exact_mod_cast tags80ValidPMax_lt_one)
  have hC := strong_unforgeable_twoLevel (tags80Construction C y0 y1) BitVec.xor sched (2 ^ 28)
    tags80Sim tags80Alpha tags80Gamma ((25264 : ℝ≥0∞) / 10000)
    (ENNReal.ofReal (PQSB.tags80ValidPMax : ℝ)) Qc adv
    bitVecXor_isMaskAction hsched
    (tags80_forgerBound C y0 y1 hr hc)
    (tags80_simulatable C y0 y1)
    (tags80_epochRatioBound_B28 C y0 y1)
    (fun H k _ => tags80_successProb_le_validPMax C y0 y1 H k)
    hpMaxLt hQc
  have hB1 : Malleable.advantage (tags80Construction C y0 y1).base
      ((tags80Construction C y0 y1).simReduction tags80Sim adv) ≤ hashChainBaseBound 113 Qh := by
    have hW := (tags80Construction C y0 y1).simReduction_within tags80Sim adv Qh 0 hQh tags80_simBudget
    have hle := hashChain_baseBound_le tags80_bucketSpan_pos (fun _ _ _ => true) tags80Adm
      (by decide) (Qh + 0) _ hW
    rw [Nat.add_zero] at hle
    exact hle
  have hB2 : Malleable.advantage (tags80Construction C y0 y1).base
      ((tags80Construction C y0 y1).botReduction adv) ≤ hashChainBaseBound 113 Qh := by
    change Malleable.advantage tags80Base _ ≤ _
    exact hashChain_baseBound_le tags80_bucketSpan_pos _ _ (by decide) Qh _
      ((tags80Construction C y0 y1).botReduction_within adv Qh hQh)
  rw [card_bitVec256] at hC
  exact hC.trans (by gcongr)

end ConcreteLock

/-! ## 9. Composed Single-RO + Layer-2 Bitcoin Corollaries for `tags-80` (`2×` and Normal) -/

section SingleROBitcoin

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)

/-- Key-independent base construction for `tags-80` used with `verifyWith` and `RO`-derived
    non-`SIGHASH_ALL` checks (its `base`, `search`, and `baseOf` fields do not depend on `y0, y1`). -/
noncomputable def tags80BaseConstruction :
    Construction Tags80In (BitVec 160) Tags80Key Tags80Pk Tags80Sel Tags80Val 11
      Tags80Chal Tags80Payload :=
  tags80Construction C (fun _ _ => 0) (fun _ _ => 0)

/-- Single-RO `tags-80` verifier check: evaluates all non-`SIGHASH_ALL` BIP-143 digests
    (`v ≠ 1`) from the same public random oracle `RO` on the key-dependent vault context
    `ctxOfPk pk` and checks `PQSB.RelaxedAccepts` at `pptD80` across all 8 gates. -/
noncomputable def tags80CheckRO {M : Type} {maxLen : Nat}
    (ctxOfPk : Tags80Pk → Bip143VaultContext 9)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (RO : BoundedBytes maxLen → Bytes32)
    (pk : Tags80Pk) (l : M × (BitVec 256 × BitVec 32))
    (z : Tags80Chal) (g : Tags80Payload) : Bool := by
  classical
  exact decide (∀ i : Fin 8,
    PQSB.RelaxedAccepts C (PQSB.pptD80 i) (g.sVals i)
      (bip143NonAllZModDigest (ctxOfPk pk) (hSigBound pk) RO (toMsg l.1) l.2.1 l.2.2 i.succ)
      (bip143NonAllZModDigest (ctxOfPk pk) (hSigBound pk) RO (toMsg l.1) l.2.1 l.2.2 i.castSucc)
      (z i.succ) (z i.castSucc))

/-- Construction-free form of `tags80_forgerBound` stating the exact variant-forgery bound
    directly in terms of `tags80Base`, `tags80Search`, `tags80BaseOf`, and `tags80Check`. -/
private theorem tags80_forgerBound_check
    (y0 y1 : Fin 8 → Fin 256 → ZMod PQSB.secpQ)
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (H : Tags80In → BitVec 160) (k : Tags80Key) (hk : k ∈ support (tags80Base.keygen H))
    (g₀ : Tags80Payload) (hg₀ : ∃ w, tags80Search H k w = some g₀) :
    Pr{let w ← $ᵗ Tags80Chal}[
      ∃ g, tags80Check C y0 y1 (tags80Base.pk k) w g = true ∧
        tags80Base.verify H (tags80Base.pk k) (tags80BaseOf g).1 (tags80BaseOf g).2 = true ∧
        tags80BaseOf g ∈ tags80Base.mall H (tags80Base.pk k)
          (fun i => some ((tags80BaseOf g₀).1 i, (tags80BaseOf g₀).2 i))] ≤
      tags80Alpha := by
  have hk' : GeneratedKey (tags80Construction C y0 y1) H k := by
    unfold GeneratedKey tags80Construction; dsimp only; exact hk
  have hg₀' : ∃ w, (tags80Construction C y0 y1).search H k w = some g₀ := by
    unfold tags80Construction; dsimp only; exact hg₀
  have hfb := tags80_forgerBound C y0 y1 hr hc H k hk' g₀ hg₀'
  unfold tags80Construction Construction.full at hfb
  dsimp only at hfb
  exact hfb

/-- `tags80CheckRO` coincides with `tags80Check` instantiated at the `RO`-computed non-`SIGHASH_ALL`
    digest tables `(y0, y1)`. -/
private theorem tags80CheckRO_eq_tags80Check {M : Type} {maxLen : Nat}
    (ctxOfPk : Tags80Pk → Bip143VaultContext 9)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (RO : BoundedBytes maxLen → Bytes32)
    (pk : Tags80Pk) (l : M × (BitVec 256 × BitVec 32))
    (z : Tags80Chal) (g : Tags80Payload) :
    tags80CheckRO C ctxOfPk hSigBound toMsg RO pk l z g =
      tags80Check C
        (fun i => bip143NonAllZModDigest (ctxOfPk pk) (hSigBound pk) RO (toMsg l.1) l.2.1 l.2.2 i.succ)
        (fun i => bip143NonAllZModDigest (ctxOfPk pk) (hSigBound pk) RO (toMsg l.1) l.2.1 l.2.2 i.castSucc)
        pk z g := by
  classical
  unfold tags80CheckRO tags80Check
  rfl

/-- Key-dependent two-level single-RO domain for `tags-80` (`d = 9` BIP-143 suffixes). -/
def tags80TwoLevelDom {M : Type} {maxLen : Nat}
    (ctxOfPk : Tags80Pk → Bip143VaultContext 9)
    (hKdfBound : 59 ≤ maxLen)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (pk : Tags80Pk) :
    SingleRODomain M (BitVec 256) (BitVec 32) Bytes32 UInt64 (BoundedBytes maxLen) 9 :=
  (bip143TwoLevelDomain (ctxOfPk pk) hKdfBound (hSigBound pk)).comapMsg toMsg

/-- Key-dependent Normal (`fresh`) single-RO domain for `tags-80` (`d = 9` BIP-143 suffixes). -/
def tags80FreshDom {M : Type} {maxLen : Nat}
    (ctxOfPk : Tags80Pk → Bip143VaultContext 9)
    (hKdfBound : 40 ≤ maxLen)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (pk : Tags80Pk) :
    SingleROFreshDomain M (BitVec 256) (BitVec 32) Bytes32 UInt64 (BoundedBytes maxLen) 9 :=
  (bip143FreshDomain (ctxOfPk pk) hKdfBound (hSigBound pk)).comapMsg toMsg

/-- Generic single-RO two-level bound for `tags-80` at any epoch-width certificate `(B, C_K)`. -/
private theorem unforgeable_twoLevel_tags80_singleRO_of_ratio
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (ctxOfPk : Tags80Pk → Bip143VaultContext 9)
    (hKdfBound : 59 ≤ maxLen)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (hseq : ∀ pk, ((ctxOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hht : ∀ pk, (ctxOfPk pk).hashType = 1)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (B : Nat) (CK : ℝ≥0∞)
    (hsched : ∀ e, sched.size e ≤ B)
    (hratio : EpochRatioBound (tags80BaseConstruction C) B CK)
    (budget : Layer2Budget)
    (adv : SingleROAdversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256) (BitVec 32)
      Tags80Payload (BoundedBytes maxLen))
    (hb : SingleROBudgetOK (tags80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg) adv budget) :
    let nOut := budget.qOut + E_ep + 1
    let nSig := budget.qSig + 9 * sched.totalTries + 9
    advSingleROTwoLevel (tags80BaseConstruction C)
        (tags80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg)
        secp256k1ZModReduction
        (tags80CheckRO C ctxOfPk hSigBound toMsg)
        changedMessageRule BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      CK * tags80Gamma * hashChainBaseBound 113 budget.qH +
      hashChainBaseBound 113 budget.qH +
      saltError budget.qSig E_ep (2 ^ 256) + (budget.qSig + 1) * tags80Alpha +
      (budget.qKdf : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) := by
  let dom := tags80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg
  let checkPart : (BoundedBytes maxLen → Bytes32) → (BoundedBytes maxLen → Bytes32) →
      Tags80Pk → M × (BitVec 256 × BitVec 32) → Tags80Chal → Tags80Payload → Bool :=
    fun Haux Hout pk l z g =>
      tags80CheckRO C ctxOfPk hSigBound toMsg
        (glueRO (dom pk) (fun _ => 0) (fun _ => 0) (fun _ _ => 0) Hout (fun _ => 0) Haux) pk l z g
  have hcheck : ∀ pk, (dom pk).RoleDisjoint →
      ∀ HkdfSalt HkdfMask HmaskTail Hout Hsig Haux l z g,
        tags80CheckRO C ctxOfPk hSigBound toMsg
          (glueRO (dom pk) HkdfSalt HkdfMask HmaskTail Hout Hsig Haux) pk l z g =
        checkPart Haux Hout pk l z g := by
    intro pk _ HkdfSalt HkdfMask HmaskTail Hout Hsig Haux ⟨m, s, lt⟩ z g
    classical
    dsimp only [checkPart]
    unfold tags80CheckRO
    simp only [decide_eq_decide]
    refine forall_congr' fun i => relaxedAccepts_congr_nonAll C (PQSB.pptD80 i) (g.sVals i) _ _ _ _ _ _ ?_ ?_
    · intro v hv
      exact bip143NonAllZModDigest_glueRO_comap_indep (ctxOfPk pk) hKdfBound (hSigBound pk)
        (hseq pk) (hht pk) toMsg m (hmSpk m) s lt i.succ v hv
        HkdfSalt (fun _ => 0) HkdfMask (fun _ => 0) HmaskTail (fun _ _ => 0) Hout Hsig (fun _ => 0) Haux
    · intro v hv
      exact bip143NonAllZModDigest_glueRO_comap_indep (ctxOfPk pk) hKdfBound (hSigBound pk)
        (hseq pk) (hht pk) toMsg m (hmSpk m) s lt i.castSucc v hv
        HkdfSalt (fun _ => 0) HkdfMask (fun _ => 0) HmaskTail (fun _ _ => 0) Hout Hsig (fun _ => 0) Haux
  have hα : ∀ Haux Hout, ForgerBoundLOnKeygen (tags80BaseConstruction C) (checkPart Haux Hout) tags80Alpha := by
    intro Haux Hout H k hk l g₀ hg₀
    let RO₀ := glueRO (dom (tags80Base.pk k)) (fun _ => 0) (fun _ => 0) (fun _ _ => 0) Hout (fun _ => 0) Haux
    let y0 : Fin 8 → Fin 256 → ZMod PQSB.secpQ := fun i =>
      bip143NonAllZModDigest (ctxOfPk (tags80Base.pk k)) (hSigBound _) RO₀ (toMsg l.1) l.2.1 l.2.2 i.succ
    let y1 : Fin 8 → Fin 256 → ZMod PQSB.secpQ := fun i =>
      bip143NonAllZModDigest (ctxOfPk (tags80Base.pk k)) (hSigBound _) RO₀ (toMsg l.1) l.2.1 l.2.2 i.castSucc
    have hchk : ∀ w g, checkPart Haux Hout (tags80Base.pk k) l w g =
        tags80Check C y0 y1 (tags80Base.pk k) w g :=
      fun w g => tags80CheckRO_eq_tags80Check C ctxOfPk hSigBound toMsg RO₀ (tags80Base.pk k) l w g
    unfold GeneratedKey at hk
    unfold tags80BaseConstruction tags80Construction at hk hg₀ ⊢
    unfold Construction.full
    dsimp only at hk hg₀ ⊢
    have hfb := tags80_forgerBound_check C y0 y1 hr hc H k hk g₀ hg₀
    refine (le_of_eq ?_).trans hfb
    exact prEvent_iff _ _ _ fun w => exists_congr fun g => by rw [hchk w g]
  have hdisj : ∀ pk, (dom pk).RoleDisjoint := fun pk =>
    SingleRODomain.comapMsg_roleDisjoint _ toMsg
      (bip143TwoLevelDomain_roleDisjoint (ctxOfPk pk) hKdfBound (hSigBound pk) (hseq pk))
  have hoverlap : prRoleOverlap (tags80BaseConstruction C) dom = 0 :=
    prRoleOverlap_eq_zero_of_forall (tags80BaseConstruction C) dom hdisj
  have hmain := unforgeable_twoLevel_singleRO (tags80BaseConstruction C) dom secp256k1ZModReduction
    (tags80CheckRO C ctxOfPk hSigBound toMsg) checkPart hcheck
    BitVec.xor sched B (kdfIdxUInt64 hE) tags80Sim tags80Alpha tags80Gamma
    CK (hashChainBaseBound 113) 0 budget adv
    bitVecXor_isMaskAction hsched hα
    (tags80_simulatable C (fun _ _ => 0) (fun _ _ => 0))
    hratio
    (fun q B_adv hB => hashChain_baseBound_le tags80_bucketSpan_pos _ _ (by decide) q B_adv hB)
    tags80_simBudget hb
  simpa only [Nat.add_zero, card_bitVec256, card_bytes32_eq, secp256k1ZModReduction_bias,
    hoverlap, add_zero] using hmain

/-- **Single-RO Theorem for `tags-80` Two-Level (`2×`) at `B = 2^32`:**
    SHA-256d is modelled as a random oracle.

    Composes the unified single-RO cross-role partition (`SingleRO.lean`), `layer2_fixed_bound_gen`
    with `secp256k1ZModReduction`, literal key-dependent BIP-143 serialization (`d = 9`),
    `RO`-derived non-`SIGHASH_ALL` digests, and the Layer-1 `tags-80` security theorem.
    Zero cross-role overlap (`prRoleOverlap = 0`) is proved from final sequence (`0xffffffff`)
    and the fixed KDF/BIP-143 byte layouts. -/
theorem unforgeable_twoLevel_tags80_singleRO
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (ctxOfPk : Tags80Pk → Bip143VaultContext 9)
    (hKdfBound : 59 ≤ maxLen)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (hseq : ∀ pk, ((ctxOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hht : ∀ pk, (ctxOfPk pk).hashType = 1)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 32)
    (budget : Layer2Budget)
    (adv : SingleROAdversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256) (BitVec 32)
      Tags80Payload (BoundedBytes maxLen))
    (hb : SingleROBudgetOK (tags80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg) adv budget) :
    let nOut := budget.qOut + E_ep + 1
    let nSig := budget.qSig + 9 * sched.totalTries + 9
    advSingleROTwoLevel (tags80BaseConstruction C)
        (tags80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg)
        secp256k1ZModReduction
        (tags80CheckRO C ctxOfPk hSigBound toMsg)
        changedMessageRule BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((3622 : ℝ≥0∞) / 100) * tags80Gamma * hashChainBaseBound 113 budget.qH +
      hashChainBaseBound 113 budget.qH +
      saltError budget.qSig E_ep (2 ^ 256) + (budget.qSig + 1) * tags80Alpha +
      (budget.qKdf : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) :=
  unforgeable_twoLevel_tags80_singleRO_of_ratio C hr hc ctxOfPk hKdfBound hSigBound hseq hht
    toMsg hmSpk hE sched (2 ^ 32) ((3622 : ℝ≥0∞) / 100) hsched
    (tags80_epochRatioBound_B32 C (fun _ _ => 0) (fun _ _ => 0)) budget adv hb

/-- **Legacy Single-RO Bitcoin Corollary for `tags-80` Two-Level (`2×`) at `B = 2^32`:**
    SHA-256d is modelled as a single random oracle lookup. -/
theorem unforgeable_twoLevel_tags80_singleRO_bitcoin
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (ctxOfPk : Tags80Pk → Bip143VaultContext 9)
    (hKdfBound : 59 ≤ maxLen)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (hseq : ∀ pk, ((ctxOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hht : ∀ pk, (ctxOfPk pk).hashType = 1)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 32)
    (budget : Layer2Budget)
    (adv : SingleROAdversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256) (BitVec 32)
      Tags80Payload (BoundedBytes maxLen))
    (hb : SingleROBudgetOK (tags80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg) adv budget)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSingleROTwoLevel (tags80BaseConstruction C)
        (tags80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg)
        secp256k1ZModReduction
        (tags80CheckRO C ctxOfPk hSigBound toMsg)
        changedMessageRule BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := budget.qOut + E_ep + 1
    let nSig := budget.qSig + 9 * sched.totalTries + 9
    realForgeProb ≤
      ((3622 : ℝ≥0∞) / 100) * tags80Gamma * hashChainBaseBound 113 budget.qH +
      hashChainBaseBound 113 budget.qH +
      saltError budget.qSig E_ep (2 ^ 256) + (budget.qSig + 1) * tags80Alpha +
      (budget.qKdf : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags80_singleRO C hr hc ctxOfPk hKdfBound hSigBound hseq hht
      toMsg hmSpk hE sched hsched budget adv hb
    gcongr)

/-- **Legacy Single-RO Bitcoin Corollary for `tags-80` Two-Level (`2×`) at `B = 2^28`:**
    SHA-256d is modelled as a single random oracle lookup. -/
theorem unforgeable_twoLevel_tags80_singleRO_bitcoin_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (ctxOfPk : Tags80Pk → Bip143VaultContext 9)
    (hKdfBound : 59 ≤ maxLen)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (hseq : ∀ pk, ((ctxOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hht : ∀ pk, (ctxOfPk pk).hashType = 1)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (budget : Layer2Budget)
    (adv : SingleROAdversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256) (BitVec 32)
      Tags80Payload (BoundedBytes maxLen))
    (hb : SingleROBudgetOK (tags80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg) adv budget)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSingleROTwoLevel (tags80BaseConstruction C)
        (tags80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg)
        secp256k1ZModReduction
        (tags80CheckRO C ctxOfPk hSigBound toMsg)
        changedMessageRule BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := budget.qOut + E_ep + 1
    let nSig := budget.qSig + 9 * sched.totalTries + 9
    realForgeProb ≤
      ((25264 : ℝ≥0∞) / 10000) * tags80Gamma * hashChainBaseBound 113 budget.qH +
      hashChainBaseBound 113 budget.qH +
      saltError budget.qSig E_ep (2 ^ 256) + (budget.qSig + 1) * tags80Alpha +
      (budget.qKdf : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags80_singleRO_of_ratio C hr hc ctxOfPk hKdfBound hSigBound
      hseq hht toMsg hmSpk hE sched (2 ^ 28) ((25264 : ℝ≥0∞) / 10000) hsched
      (tags80_epochRatioBound_B28 C (fun _ _ => 0) (fun _ _ => 0)) budget adv hb
    gcongr)

/-- **Single-RO Theorem for `tags-80` Normal (`fresh`) Mode:**
    SHA-256d is modelled as a random oracle.

    Rests on the exact same single public random oracle model as
    `unforgeable_twoLevel_tags80_singleRO`, with `C = 1` (no epoch-ratio factor) and
    `T` tries (fixing `nLockTime = lt₀`). -/
theorem unforgeable_fresh_tags80_singleRO
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (ctxOfPk : Tags80Pk → Bip143VaultContext 9)
    (hKdfBound : 40 ≤ maxLen)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (hseq : ∀ pk, ((ctxOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hht : ∀ pk, (ctxOfPk pk).hashType = 1)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (budget : Layer2Budget)
    (adv : SingleROAdversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256) (BitVec 32)
      Tags80Payload (BoundedBytes maxLen))
    (hb : SingleROFreshBudgetOK (tags80FreshDom ctxOfPk hKdfBound hSigBound toMsg) adv budget) :
    let nOut := budget.qOut + T + 1
    let nSig := budget.qSig + 9 * T + 9
    advSingleROFresh (tags80BaseConstruction C)
        (tags80FreshDom ctxOfPk hKdfBound hSigBound toMsg)
        secp256k1ZModReduction
        (tags80CheckRO C ctxOfPk hSigBound toMsg)
        changedMessageRule (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv ≤
      tags80Gamma * hashChainBaseBound 113 budget.qH +
      hashChainBaseBound 113 budget.qH +
      saltError budget.qSig T (2 ^ 256) + (budget.qSig + 1) * tags80Alpha +
      (budget.qKdf : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) := by
  let dom := tags80FreshDom ctxOfPk hKdfBound hSigBound toMsg
  let checkPart : (BoundedBytes maxLen → Bytes32) → (BoundedBytes maxLen → Bytes32) →
      Tags80Pk → M × (BitVec 256 × BitVec 32) → Tags80Chal → Tags80Payload → Bool :=
    fun Haux Hout pk l z g =>
      tags80CheckRO C ctxOfPk hSigBound toMsg
        (glueROFresh (dom pk) (fun _ => 0) Hout (fun _ => 0) Haux) pk l z g
  have hcheck : ∀ pk, (dom pk).RoleDisjoint →
      ∀ Hkdf Hout Hsig Haux l z g,
        tags80CheckRO C ctxOfPk hSigBound toMsg
          (glueROFresh (dom pk) Hkdf Hout Hsig Haux) pk l z g =
        checkPart Haux Hout pk l z g := by
    intro pk _ Hkdf Hout Hsig Haux ⟨m, s, lt⟩ z g
    classical
    dsimp only [checkPart]
    unfold tags80CheckRO
    simp only [decide_eq_decide]
    refine forall_congr' fun i => relaxedAccepts_congr_nonAll C (PQSB.pptD80 i) (g.sVals i) _ _ _ _ _ _ ?_ ?_
    · intro v hv
      exact bip143NonAllZModDigest_glueROFresh_comap_indep (ctxOfPk pk) hKdfBound (hSigBound pk)
        (hseq pk) (hht pk) toMsg m (hmSpk m) s lt i.succ v hv
        Hkdf (fun _ => 0) Hout Hsig (fun _ => 0) Haux
    · intro v hv
      exact bip143NonAllZModDigest_glueROFresh_comap_indep (ctxOfPk pk) hKdfBound (hSigBound pk)
        (hseq pk) (hht pk) toMsg m (hmSpk m) s lt i.castSucc v hv
        Hkdf (fun _ => 0) Hout Hsig (fun _ => 0) Haux
  have hα : ∀ Haux Hout, ForgerBoundLOnKeygen (tags80BaseConstruction C) (checkPart Haux Hout) tags80Alpha := by
    intro Haux Hout H k hk l g₀ hg₀
    let RO₀ := glueROFresh (dom (tags80Base.pk k)) (fun _ => 0) Hout (fun _ => 0) Haux
    let y0 : Fin 8 → Fin 256 → ZMod PQSB.secpQ := fun i =>
      bip143NonAllZModDigest (ctxOfPk (tags80Base.pk k)) (hSigBound _) RO₀ (toMsg l.1) l.2.1 l.2.2 i.succ
    let y1 : Fin 8 → Fin 256 → ZMod PQSB.secpQ := fun i =>
      bip143NonAllZModDigest (ctxOfPk (tags80Base.pk k)) (hSigBound _) RO₀ (toMsg l.1) l.2.1 l.2.2 i.castSucc
    have hchk : ∀ w g, checkPart Haux Hout (tags80Base.pk k) l w g =
        tags80Check C y0 y1 (tags80Base.pk k) w g :=
      fun w g => tags80CheckRO_eq_tags80Check C ctxOfPk hSigBound toMsg RO₀ (tags80Base.pk k) l w g
    unfold GeneratedKey at hk
    unfold tags80BaseConstruction tags80Construction at hk hg₀ ⊢
    unfold Construction.full
    dsimp only at hk hg₀ ⊢
    have hfb := tags80_forgerBound_check C y0 y1 hr hc H k hk g₀ hg₀
    refine (le_of_eq ?_).trans hfb
    exact prEvent_iff _ _ _ fun w => exists_congr fun g => by rw [hchk w g]
  have hdisj : ∀ pk, (dom pk).RoleDisjoint := fun pk =>
    SingleROFreshDomain.comapMsg_roleDisjoint _ toMsg
      (bip143FreshDomain_roleDisjoint (ctxOfPk pk) hKdfBound (hSigBound pk) (hseq pk))
  have hoverlap : prFreshRoleOverlap (tags80BaseConstruction C) dom = 0 :=
    prFreshRoleOverlap_eq_zero_of_forall (tags80BaseConstruction C) dom hdisj
  have hmain := unforgeable_fresh_singleRO (tags80BaseConstruction C) dom secp256k1ZModReduction
    (tags80CheckRO C ctxOfPk hSigBound toMsg) checkPart hcheck
    (freshLabelAt lt₀) (kdfIdxUInt64 hT) tags80Sim tags80Alpha tags80Gamma
    (hashChainBaseBound 113) 0 budget adv hα
    (tags80_simulatable C (fun _ _ => 0) (fun _ _ => 0))
    (fun q B_adv hB => hashChain_baseBound_le tags80_bucketSpan_pos _ _ (by decide) q B_adv hB)
    tags80_simBudget hb
  simpa only [Nat.add_zero, card_bitVec256, card_bytes32_eq, secp256k1ZModReduction_bias,
    hoverlap, add_zero] using hmain

/-- **Legacy Single-RO Bitcoin Corollary for `tags-80` Normal (`fresh`) Mode:**
    SHA-256d is modelled as a single random oracle lookup. -/
theorem unforgeable_fresh_tags80_singleRO_bitcoin
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (ctxOfPk : Tags80Pk → Bip143VaultContext 9)
    (hKdfBound : 40 ≤ maxLen)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (hseq : ∀ pk, ((ctxOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hht : ∀ pk, (ctxOfPk pk).hashType = 1)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (budget : Layer2Budget)
    (adv : SingleROAdversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256) (BitVec 32)
      Tags80Payload (BoundedBytes maxLen))
    (hb : SingleROFreshBudgetOK (tags80FreshDom ctxOfPk hKdfBound hSigBound toMsg) adv budget)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSingleROFresh (tags80BaseConstruction C)
        (tags80FreshDom ctxOfPk hKdfBound hSigBound toMsg)
        secp256k1ZModReduction
        (tags80CheckRO C ctxOfPk hSigBound toMsg)
        changedMessageRule (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv)) :
    let nOut := budget.qOut + T + 1
    let nSig := budget.qSig + 9 * T + 9
    realForgeProb ≤
      tags80Gamma * hashChainBaseBound 113 budget.qH +
      hashChainBaseBound 113 budget.qH +
      saltError budget.qSig T (2 ^ 256) + (budget.qSig + 1) * tags80Alpha +
      (budget.qKdf : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_fresh_tags80_singleRO C hr hc ctxOfPk hKdfBound hSigBound hseq hht
      toMsg hmSpk lt₀ hT budget adv hb
    gcongr)

end SingleROBitcoin

/-! ## 10. Public SHA-256 ROM + End-to-End Bitcoin Corollaries for `tags-80` (`2×` and Normal) -/

section Sha256ROBitcoin

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)

/-- Non-`SIGHASH_ALL` verifier check for `tags-80` parameterized by a raw 256-bit digest table
    `f : Fin 9 → Fin 256 → Fin (2 ^ 256)`, reducing every entry modulo `secpQ`. -/
noncomputable def tags80CheckOfNonAll (f : Fin 9 → Fin 256 → Fin (2 ^ 256))
    (pk : Tags80Pk) (z : Tags80Chal) (g : Tags80Payload) : Bool :=
  tags80Check C
    (fun i v => secp256k1ZModReduction.reduce (f i.succ v))
    (fun i v => secp256k1ZModReduction.reduce (f i.castSucc v))
    pk z g

private theorem tags80CheckOfNonAll_nonAllOnly
    (f₁ f₂ : Fin 9 → Fin 256 → Fin (2 ^ 256)) (pk : Tags80Pk) (z : Tags80Chal) (g : Tags80Payload)
    (h : ∀ i v, v ≠ 1 → f₁ i v = f₂ i v) :
    tags80CheckOfNonAll C f₁ pk z g = tags80CheckOfNonAll C f₂ pk z g := by
  classical
  unfold tags80CheckOfNonAll tags80Check
  simp only [decide_eq_decide]
  refine forall_congr' fun i =>
    relaxedAccepts_congr_nonAll C (PQSB.pptD80 i) (g.sVals i) _ _ _ _ _ _ ?_ ?_
  · intro v hv; exact congrArg secp256k1ZModReduction.reduce (h i.succ v hv)
  · intro v hv; exact congrArg secp256k1ZModReduction.reduce (h i.castSucc v hv)

private theorem tags80CheckOfNonAll_forgerBound {M : Type}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (f : Fin 9 → Fin 256 → Fin (2 ^ 256)) :
    ForgerBoundLOnKeygen (tags80BaseConstruction C)
      (fun pk (_ : M × (BitVec 256 × BitVec 32)) z g => tags80CheckOfNonAll C f pk z g)
      tags80Alpha := by
  intro H k hk _ g₀ hg₀
  unfold GeneratedKey at hk
  unfold tags80BaseConstruction tags80Construction at hk hg₀ ⊢
  unfold Construction.full
  dsimp only [tags80CheckOfNonAll] at hk hg₀ ⊢
  exact tags80_forgerBound_check C
    (fun i v => secp256k1ZModReduction.reduce (f i.succ v))
    (fun i v => secp256k1ZModReduction.reduce (f i.castSucc v)) hr hc H k hk g₀ hg₀

/-- Generic public SHA-256 ROM two-level bound for `tags-80` at any epoch-width certificate
    `(B, CK)`. -/
private theorem unforgeable_twoLevel_tags80_sha256RO_of_ratio
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80Pk → Bip143VaultSpec 9)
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
    (hratio : EpochRatioBound (tags80BaseConstruction C) B CK)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256) (BitVec 32)
      Tags80Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    advSha256TwoLevel (tags80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      CK * tags80Gamma * hashChainBaseBound 113 qH +
      hashChainBaseBound 113 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  have hmain := unforgeable_twoLevel_sha256RO (tags80BaseConstruction C) hKdfBound specOfPk
    hht hseq hSigBound toMsg hmSpk secp256k1ZModReduction (tags80CheckOfNonAll C)
    (tags80CheckOfNonAll_nonAllOnly C) BitVec.xor sched B (kdfIdxUInt64 hE)
    tags80Sim tags80Alpha tags80Gamma CK (hashChainBaseBound 113) 0 qH qR adv
    bitVecXor_isMaskAction hsched (tags80CheckOfNonAll_forgerBound C hr hc)
    (tags80_simulatable C (fun _ _ => 0) (fun _ _ => 0)) hratio
    (fun q B_adv hB => hashChain_baseBound_le tags80_bucketSpan_pos _ _ (by decide) q B_adv hB)
    tags80_simBudget hb
  simpa only [Nat.add_zero, secp256k1ZModReduction_bias] using hmain

/-- **Public SHA-256 ROM Theorem for `tags-80` Two-Level (`2×`) at `B = 2^32`:**
    Models public SHA-256 itself as a single random oracle `R` over byte strings (`Bytes32` output):
    single `R(p)` for the two-level KDF, double `R(R(p))` for `hashPrevouts`, `hashSequence`,
    `hashOutputs`, and every ALL and non-ALL BIP-143 sighash, with explicit total query budget
    `(qH, qR)` and explicit stage-1 inner-digest collision and unrevealed-inner-digest terms. -/
theorem unforgeable_twoLevel_tags80_sha256RO
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 32)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256) (BitVec 32)
      Tags80Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    advSha256TwoLevel (tags80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((3622 : ℝ≥0∞) / 100) * tags80Gamma * hashChainBaseBound 113 qH +
      hashChainBaseBound 113 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags80_sha256RO_of_ratio C hr hc hKdfBound specOfPk hht hseq hSigBound
    toMsg hmSpk hE sched (2 ^ 32) ((3622 : ℝ≥0∞) / 100) hsched
    (tags80_epochRatioBound_B32 C (fun _ _ => 0) (fun _ _ => 0)) qH qR adv hb

/-- **Public SHA-256 ROM Theorem for `tags-80` Two-Level (`2×`) at `B = 2^28`:**
    Models public SHA-256 itself as a single random oracle `R`. -/
theorem unforgeable_twoLevel_tags80_sha256RO_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80Pk → Bip143VaultSpec 9)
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
    (adv : SingleROAdversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256) (BitVec 32)
      Tags80Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    advSha256TwoLevel (tags80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((25264 : ℝ≥0∞) / 10000) * tags80Gamma * hashChainBaseBound 113 qH +
      hashChainBaseBound 113 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags80_sha256RO_of_ratio C hr hc hKdfBound specOfPk hht hseq hSigBound
    toMsg hmSpk hE sched (2 ^ 28) ((25264 : ℝ≥0∞) / 10000) hsched
    (tags80_epochRatioBound_B28 C (fun _ _ => 0) (fun _ _ => 0)) qH qR adv hb

/-- **Headline End-to-End Bitcoin Corollary for `tags-80` Two-Level (`2×`) at `B = 2^32`:**
    Models public SHA-256 itself as a single random oracle `R` (single `R` for KDF, double
    `R(R(·))` for every BIP-143 hash including `hashPrevouts` and `hashSequence`), composed with
    `BitcoinRefinementAssumptions`. -/
theorem unforgeable_twoLevel_tags80_bitcoin
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 32)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256) (BitVec 32)
      Tags80Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (tags80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    realForgeProb ≤
      ((3622 : ℝ≥0∞) / 100) * tags80Gamma * hashChainBaseBound 113 qH +
      hashChainBaseBound 113 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags80_sha256RO C hr hc hKdfBound specOfPk hht hseq hSigBound
      toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

/-- **Headline End-to-End Bitcoin Corollary for `tags-80` Two-Level (`2×`) at `B = 2^28`:**
    Models public SHA-256 itself as a single random oracle `R`. -/
theorem unforgeable_twoLevel_tags80_bitcoin_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80Pk → Bip143VaultSpec 9)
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
    (adv : SingleROAdversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256) (BitVec 32)
      Tags80Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (tags80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    realForgeProb ≤
      ((25264 : ℝ≥0∞) / 10000) * tags80Gamma * hashChainBaseBound 113 qH +
      hashChainBaseBound 113 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags80_sha256RO_B28 C hr hc hKdfBound specOfPk hht hseq hSigBound
      toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

/-- **Public SHA-256 ROM Theorem for `tags-80` Normal (`fresh`) Mode:**
    Rests on the exact same public SHA-256 primitive model as
    `unforgeable_twoLevel_tags80_sha256RO`, with `C = 1` (no epoch-ratio factor) and `T` tries
    at fixed `nLockTime = lt₀`. -/
theorem unforgeable_fresh_tags80_sha256RO
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : Tags80Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256) (BitVec 32)
      Tags80Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 9 * T + 9
    let nIn := qR + T + 9 * T + 256 * 9 + 4
    advSha256Fresh (tags80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80CheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv ≤
      tags80Gamma * hashChainBaseBound 113 qH +
      hashChainBaseBound 113 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  have hmain := unforgeable_fresh_sha256RO (tags80BaseConstruction C) hKdfBound specOfPk
    hht hseq hSigBound toMsg hmSpk secp256k1ZModReduction (tags80CheckOfNonAll C)
    (tags80CheckOfNonAll_nonAllOnly C) (freshLabelAt lt₀) (kdfIdxUInt64 hT)
    tags80Sim tags80Alpha tags80Gamma (hashChainBaseBound 113) 0 qH qR adv
    (tags80CheckOfNonAll_forgerBound C hr hc)
    (tags80_simulatable C (fun _ _ => 0) (fun _ _ => 0))
    (fun q B_adv hB => hashChain_baseBound_le tags80_bucketSpan_pos _ _ (by decide) q B_adv hB)
    tags80_simBudget hb
  simpa only [Nat.add_zero, secp256k1ZModReduction_bias] using hmain

/-- **Headline End-to-End Bitcoin Corollary for `tags-80` Normal (`fresh`) Mode:**
    Rests on the identical public SHA-256 random-oracle primitive model as
    `unforgeable_twoLevel_tags80_bitcoin` and `unforgeable_twoLevel_tags80_bitcoin_B28`,
    enabling a direct line-by-line Normal vs `2×` comparison. -/
theorem unforgeable_fresh_tags80_bitcoin
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : Tags80Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags80In (BitVec 160) Tags80Pk M (BitVec 256) (BitVec 32)
      Tags80Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256Fresh (tags80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80CheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv)) :
    let nOut := qR + T + 1
    let nSig := qR + 9 * T + 9
    let nIn := qR + T + 9 * T + 256 * 9 + 4
    realForgeProb ≤
      tags80Gamma * hashChainBaseBound 113 qH +
      hashChainBaseBound 113 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_fresh_tags80_sha256RO C hr hc hKdfBound specOfPk hht hseq hSigBound
      toMsg hmSpk lt₀ hT qH qR adv hb
    gcongr)

end Sha256ROBitcoin

/-! ## 11. Concrete Changed-Payment Experiment & Witness-to-`verifyWith` Refinement (`tags-80`) -/

section ConcreteBitcoin

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)

/-- Default dummy payload used only when concrete witness extraction returns `none`. -/
def tags80DefaultPayload : Tags80Payload where
  es := fun _ => 0
  ts := fun _ => 0
  sVals := fun _ => 0
  tVals := fun _ => 0

/-- Deterministic, zero-oracle-query witness-to-payload extractor for `tags-80`.
    Decodes the 8 witness pool numbers `tagWitNum w i`, replays `PQSB.tagPoolRunDepth` on
    `List.finRange 113`, parses each gate opening's DER scalar from `tagWitH w i`, and decodes
    each 20-byte pin tag `tagWitTag w k`. -/
def tags80ExtractPayload (w : List ByteArray) : Option Tags80Payload :=
  let numOpt : Fin 8 → Option Nat := fun i =>
    match PQSB.Script.decodeNum (PQSB.Script.tagWitNum w i) with
    | some z => if 0 ≤ z then some z.toNat else none
    | none => none
  if hnum : ∀ i : Fin 8, (numOpt i).isSome then
    let nums : Fin 8 → Nat := fun i => (numOpt i).get (hnum i)
    match PQSB.tagPoolRunDepth (List.finRange 113) nums with
    | none => none
    | some (es, ts, _) =>
      let sOpt : Fin 8 → Option (ZMod PQSB.secpQ) := fun i =>
        match PQSB.Script.parseStrictDER (PQSB.Script.tagWitH w i) with
        | some (_, sH, _) => some (sH : ZMod PQSB.secpQ)
        | none => none
      if hs : ∀ i : Fin 8, (sOpt i).isSome then
        some
          { es := es
            ts := ts
            sVals := fun i => (sOpt i).get (hs i)
            tVals := fun k => byteArrayToBitVec160 (PQSB.Script.tagWitTag w k) }
      else none
  else none

/-- Witness-level `HASH160`/`RIPEMD160` consistency predicate for `tags-80` linking the Bitcoin
    Script hash ops on the concrete witness openings to the two-link `HashChain` oracle `H`.
    Does **not** assume `Tag113OpeningBound` (`c.es i ∈ G`, `c.tags k ∈ Tg`, or
    `sH = sTable (c.es i)`): preimage/collision resistance is proved by `hashChainBaseBound 113`. -/
def Tags80WitnessHashChainOK (ops : PQSB.Script.CryptoOps)
    (H : Tags80In → BitVec 160) (_pk : Tags80Pk) (w : List ByteArray) : Prop :=
  (∀ i : Fin 8, ∃ rH sH,
    PQSB.Script.parseStrictDER (PQSB.Script.tagWitH w i) = some (rH, sH, 1) ∧
    (rH : ZMod PQSB.secpQ) = C.r ∧
    ops.hash160 (PQSB.Script.tagWitH w i) =
      bitVec160ToByteArray (H (.inr (0, H (.inl (sH : ZMod PQSB.secpQ)))))) ∧
  (∀ k : Fin 3,
    ops.ripemd160 (PQSB.Script.tagWitTag w k) =
      bitVec160ToByteArray (H (.inr (0, byteArrayToBitVec160 (PQSB.Script.tagWitTag w k)))))

/-- Concrete P2WSH witness script for `tags-80` generated from `pk` and ordinary pubkey `pubOfPk pk`. -/
def tags80LockScript (pubOfPk : Tags80Pk → ByteArray) (pk : Tags80Pk) : ByteArray :=
  PQSB.Script.tag113Script (fun e => bitVec160ToByteArray (pk e)) (pubOfPk pk) PQSB.Script.tag113D80

/-- Concrete `OP_CODESEPARATOR` suffixes of `tags80LockScript` (`d = 9`). -/
def tags80CodeAfterSep (pubOfPk : Tags80Pk → ByteArray) (pk : Tags80Pk) (k : Fin 9) : ByteArray :=
  PQSB.Script.tag113CodeAfterSep (fun e => bitVec160ToByteArray (pk e)) (pubOfPk pk) PQSB.Script.tag113D80 k

/-- **Concrete Script-to-`verifyWith` Soundness Bridge for `tags-80`:**
    Given only `evalSegwitV0 = true` on `tags80LockScript`, `CryptoSpec`, BIP-143 digest
    agreement with `R`, and `Tags80WitnessHashChainOK`, derives **without** taking `Tag113Extracted`,
    `Tag113OpeningBound`, or manual `(y0, y1, z)` as inputs:
    1. the pure extractor `tags80ExtractPayload w` succeeds with `some g`, and
    2. `g` passes **full `verifyWith`** (both `tags80Base.verify = true` and
       `checkOfNonAllSha256 ... (tags80CheckOfNonAll C) R = true`). -/
theorem tags80_evalSegwit_to_verifyWith {M : Type} {maxLen : Nat}
    (h36 : 36 ≤ maxLen)
    (specOfPk : Tags80Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (pubOfPk : Tags80Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : Tags80In → BitVec 160) (R : BoundedBytes maxLen → Bytes32)
    (pk : Tags80Pk) (m : M) (s : BitVec 256) (lt : BitVec 32) (w : List ByteArray)
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (hacc : PQSB.Script.evalSegwitV0 ops (tags80LockScript pubOfPk pk) w = true)
    (hdig : ∀ (k : Fin 9) (v : Fin 256),
      dig .witnessV0 (tags80CodeAfterSep pubOfPk pk k) v =
        secp256k1ZModReduction.reduce
          (bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
            (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
            R (toMsg m) s lt k v))
    (hhc : Tags80WitnessHashChainOK C ops H pk w) :
    ∃ g, tags80ExtractPayload w = some g ∧
      verifyWith (tags80BaseConstruction C)
        (checkOfNonAllSha256 h36 specOfPk hSigBound toMsg (tags80CheckOfNonAll C) R)
        H (sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R)
        pk m (s, lt) g = true := by
  have hcoms : ∀ j : Fin 113, (bitVec160ToByteArray (pk j)).size = 20 :=
    fun j => bitVec160ToByteArray_size (pk j)
  have hlim : ∀ i : Fin 8, PQSB.Script.tag113D80 i ≤ PQSB.Script.MAX_PUSH := fun i => by
    rw [PQSB.Script.tag113D80_eq_pptD80]
    have := tags80_D_le_59 i; unfold PQSB.Script.MAX_PUSH; omega
  obtain ⟨cert, hext⟩ := PQSB.Script.tags80_accept_extract ops C dig decodePt
    hspec (fun e => bitVec160ToByteArray (pk e)) (pubOfPk pk) PQSB.Script.tag113D80
    hcoms (hpub pk) hlim w hacc
  obtain ⟨nums, rest, hpool, hnums⟩ := hext.picks_from_witness
  have hdepth := PQSB.tagPoolRunDepth_of_tagPoolRun hpool
  obtain ⟨hhcH, hhcT⟩ := hhc
  have hsVal : ∀ i : Fin 8, ∃ rH sH,
      PQSB.Script.parseStrictDER (PQSB.Script.tagWitH w i) = some (rH, sH, 1) ∧
      (rH : ZMod PQSB.secpQ) = C.r ∧
      H (.inr (0, H (.inl (sH : ZMod PQSB.secpQ)))) = pk (cert.es i) := by
    intro i
    obtain ⟨rH, sH, hder, hrH, hhash⟩ := hhcH i
    have hcom := hext.h_commit i
    rw [hhash] at hcom
    exact ⟨rH, sH, hder, hrH, bitVec160ToByteArray_injective hcom⟩
  have htVal : ∀ k : Fin 3,
      H (.inr (0, byteArrayToBitVec160 (PQSB.Script.tagWitTag w k))) = pk (cert.tags k) := by
    intro k
    have hcom := hext.tag_commit k
    rw [hhcT k] at hcom
    exact bitVec160ToByteArray_injective hcom
  let g : Tags80Payload :=
    { es := cert.es
      ts := cert.tags
      sVals := fun i => ((hsVal i).choose_spec.choose : ZMod PQSB.secpQ)
      tVals := fun k => byteArrayToBitVec160 (PQSB.Script.tagWitTag w k) }
  have hextract : tags80ExtractPayload w = some g := by
    unfold tags80ExtractPayload
    have hnumSome : ∀ i : Fin 8,
        (match PQSB.Script.decodeNum (PQSB.Script.tagWitNum w i) with
          | some z => if 0 ≤ z then some z.toNat else none
          | none => none).isSome = true := by
      intro i
      rw [hnums i]; simp
    rw [dite_eq_left hnumSome]
    dsimp only
    have hnumsEq : (fun i : Fin 8 =>
        (match PQSB.Script.decodeNum (PQSB.Script.tagWitNum w i) with
          | some z => if 0 ≤ z then some z.toNat else none
          | none => none).get (hnumSome i)) = nums := by
      funext i
      have hni := hnums i
      simp only [hni, Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte, Option.get_some,
        Int.toNat_natCast]
    rw [hnumsEq, hdepth]
    dsimp only
    have hsSome : ∀ i : Fin 8,
        (match PQSB.Script.parseStrictDER (PQSB.Script.tagWitH w i) with
          | some (_, sH, _) => some (sH : ZMod PQSB.secpQ)
          | none => none).isSome = true := by
      intro i
      rw [(hsVal i).choose_spec.choose_spec.1]; rfl
    rw [dite_eq_left hsSome]
    dsimp only [g]
    rw [Option.some.injEq, Tags80Payload.mk.injEq]
    refine ⟨rfl, rfl, ?_, rfl⟩
    funext i
    have hspeci := (hsVal i).choose_spec.choose_spec.1
    apply Option.some.inj
    rw [Option.some_get]
    conv_lhs => rw [hspeci]
  refine ⟨g, hextract, ?_⟩
  have hbase : tags80Base.verify H pk (tags80BaseOf g).1 (tags80BaseOf g).2 = true := by
    unfold tags80Base HashChain.scheme
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · unfold tags80Adm tags80BaseOf tags80SelOf
      simp only [decide_eq_true_eq]
      refine ⟨fun i => by simp [i.isLt], fun k => by simp, ?_⟩
      have h1 : (fun i : Fin 8 =>
          (if hi : i.val < 8 then (g.es ⟨i.val, hi⟩, (0 : Fin 2))
           else (g.ts ⟨i.val - 8, by omega⟩, 1)).1) = cert.es := by
        funext i; simp [i.isLt, g]
      have h2 : (fun k : Fin 3 =>
          (if hi : 8 + k.val < 8 then (g.es ⟨8 + k.val, hi⟩, (0 : Fin 2))
           else (g.ts ⟨8 + k.val - 8, by omega⟩, 1)).1) = cert.tags := by
        funext k
        have hnk : ¬ (8 + k.val < 8) := by omega
        simp [hnk, g]
      rw [h1, h2]
      exact hext.accepts
    · intro idx
      unfold tags80BaseOf tags80SelOf HashChain.checkOpening
      by_cases hi : idx.val < 8
      · simp only [hi, ↓reduceDIte, HashChain.Val.toIn, HashChain.evalIn, HashChain.In.level,
          HashChain.hashTo, decide_eq_true_eq]
        exact (hsVal ⟨idx.val, hi⟩).choose_spec.choose_spec.2.2
      · simp only [hi, ↓reduceDIte, HashChain.Val.toIn, HashChain.evalIn, HashChain.In.level,
          HashChain.hashTo, decide_eq_true_eq]
        exact htVal ⟨idx.val - 8, by omega⟩
  have hchk : checkOfNonAllSha256 h36 specOfPk hSigBound toMsg (tags80CheckOfNonAll C) R pk (m, s, lt)
      (sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R (m, s, lt)) g = true := by
    classical
    unfold checkOfNonAllSha256 tags80CheckOfNonAll tags80Check
    simp only [decide_eq_true_eq]
    intro i
    obtain ⟨A, B, rH, sH, vH, xT, tT, vT, -, -, hpH, -, -, -, -, -, hx0, hxq, ht0, htq, hlen,
      e1, e2, e3, e4⟩ := hext.gate_ecv i
    obtain ⟨hder_i, hr_i, _⟩ := (hsVal i).choose_spec.choose_spec
    have hEq := hpH.symm.trans hder_i
    obtain ⟨hrEq, hsEq, hvEq⟩ : rH = (hsVal i).choose ∧ sH = (hsVal i).choose_spec.choose ∧ vH = 1 := by
      simpa using hEq
    subst hvEq
    have hz : ∀ k : Fin 9, dig .witnessV0 (tags80CodeAfterSep pubOfPk pk k) 1 =
        sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R (m, s, lt) k := fun k => by
      rw [hdig k 1]
      exact bip143NonAllSha256dDigest_one_eq_sha256dChal h36 (specOfPk pk) (hht pk) (hSigBound pk)
        toMsg secp256k1ZModReduction R m s lt k
    have hcode_eq : ∀ k : Fin 9,
        PQSB.Script.tag113CodeAfterSep (fun e => bitVec160ToByteArray (pk e)) (pubOfPk pk) PQSB.Script.tag113D80 k =
        tags80CodeAfterSep pubOfPk pk k := fun _ => rfl
    rw [hcode_eq] at e1 e2 e3 e4
    have hr' : (rH : ZMod PQSB.secpQ) = C.r := by rw [hrEq]; exact hr_i
    have hs' : (sH : ZMod PQSB.secpQ) = g.sVals i := by rw [hsEq]
    rw [hz, hr', hs'] at e1 e2
    rw [← PQSB.Script.tag113D80_eq_pptD80]
    refine ⟨A, B, xT, tT, vT, hx0, hxq, ht0, htq, hlen, e1, e2, ?_, ?_⟩
    · by_cases hv : vT = 1
      · rw [PQSB.dig, ite_eq_left hv, ← hz, ← hv]; exact e3
      · rw [PQSB.dig, ite_eq_right hv, ← hdig i.castSucc vT]; exact e3
    · by_cases hv : vT = 1
      · rw [PQSB.dig, ite_eq_left hv, ← hz, ← hv]; exact e4
      · rw [PQSB.dig, ite_eq_right hv, ← hdig i.succ vT]; exact e4
  unfold verifyWith tags80BaseConstruction tags80Construction
  simp only [Bool.and_eq_true]
  exact ⟨hbase, hchk⟩

/-- **Concrete End-to-End Changed-Payment Bitcoin Theorem for `tags-80` Two-Level (`2×`) at `B = 2^32`:**
    No free `realForgeProb`, `epsCore`, or `epsImpl`. Bounds the concrete changed-payment
    experiment `realChangedPaymentAdv` directly under `BitcoinCoreConsensusObligation` and
    `RustSignerKeygenObligation`. -/
theorem unforgeable_twoLevel_tags80_concrete
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk : Tags80Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 32)
    (realKeygen : (Tags80In → BitVec 160) → ProbComp Tags80Key)
    (realPk : Tags80Key → Tags80Pk)
    (realSign : (Tags80In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Tags80Key → Bytes32 → M →
      Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (Tags80In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Tags80Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : Tags80Pk → M → (BitVec 256 × BitVec 32) → Tags80Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags80LockScript pubOfPk) (tags80CodeAfterSep pubOfPk) (Tags80WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation tags80Base.keygen tags80Base.pk
      (sha256TwoLevelModelSign (tags80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary Tags80In (BitVec 160) Tags80Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((3622 : ℝ≥0∞) / 100) * tags80Gamma * hashChainBaseBound 113 qH +
      hashChainBaseBound 113 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  (realChangedPayment_le_sha256TwoLevel C (tags80BaseConstruction C) hKdfBound specOfPk hSigBound
    toMsg secp256k1ZModReduction (tags80CheckOfNonAll C) BitVec.xor sched (kdfIdxUInt64 hE)
    (tags80LockScript pubOfPk) (tags80CodeAfterSep pubOfPk) (Tags80WitnessHashChainOK C)
    realKeygen realPk realSign coreAccepts assembleWitness tags80ExtractPayload tags80DefaultPayload
    hcore himpl
    (fun H R pk m s lt w ops dig decodePt hspec hacc hdig hhc =>
      tags80_evalSegwit_to_verifyWith C (by omega) specOfPk hht hSigBound toMsg pubOfPk hpub
        H R pk m s lt w ops dig decodePt hspec hacc hdig hhc)
    adv).trans
    (unforgeable_twoLevel_tags80_sha256RO C hr hc hKdfBound specOfPk hht hseq hSigBound
      toMsg hmSpk hE sched hsched qH qR _
      (translateConcreteAdv_budget assembleWitness tags80ExtractPayload tags80DefaultPayload adv qH qR hb))

/-- **Concrete End-to-End Changed-Payment Bitcoin Theorem for `tags-80` Two-Level (`2×`) at `B = 2^28`:**
    No free `realForgeProb`, `epsCore`, or `epsImpl`. -/
theorem unforgeable_twoLevel_tags80_concrete_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk : Tags80Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (realKeygen : (Tags80In → BitVec 160) → ProbComp Tags80Key)
    (realPk : Tags80Key → Tags80Pk)
    (realSign : (Tags80In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Tags80Key → Bytes32 → M →
      Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (Tags80In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Tags80Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : Tags80Pk → M → (BitVec 256 × BitVec 32) → Tags80Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags80LockScript pubOfPk) (tags80CodeAfterSep pubOfPk) (Tags80WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation tags80Base.keygen tags80Base.pk
      (sha256TwoLevelModelSign (tags80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary Tags80In (BitVec 160) Tags80Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((25264 : ℝ≥0∞) / 10000) * tags80Gamma * hashChainBaseBound 113 qH +
      hashChainBaseBound 113 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  (realChangedPayment_le_sha256TwoLevel C (tags80BaseConstruction C) hKdfBound specOfPk hSigBound
    toMsg secp256k1ZModReduction (tags80CheckOfNonAll C) BitVec.xor sched (kdfIdxUInt64 hE)
    (tags80LockScript pubOfPk) (tags80CodeAfterSep pubOfPk) (Tags80WitnessHashChainOK C)
    realKeygen realPk realSign coreAccepts assembleWitness tags80ExtractPayload tags80DefaultPayload
    hcore himpl
    (fun H R pk m s lt w ops dig decodePt hspec hacc hdig hhc =>
      tags80_evalSegwit_to_verifyWith C (by omega) specOfPk hht hSigBound toMsg pubOfPk hpub
        H R pk m s lt w ops dig decodePt hspec hacc hdig hhc)
    adv).trans
    (unforgeable_twoLevel_tags80_sha256RO_B28 C hr hc hKdfBound specOfPk hht hseq hSigBound
      toMsg hmSpk hE sched hsched qH qR _
      (translateConcreteAdv_budget assembleWitness tags80ExtractPayload tags80DefaultPayload adv qH qR hb))

/-- **Concrete End-to-End Changed-Payment Bitcoin Theorem for `tags-80` Normal (`fresh`) Mode:**
    Rests on the identical concrete changed-payment experiment, public SHA-256 primitive model,
    and named consensus/implementation obligations as `unforgeable_twoLevel_tags80_concrete` / `_B28`,
    with zero free epsilons. -/
theorem unforgeable_fresh_tags80_concrete
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : Tags80Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (pubOfPk : Tags80Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (realKeygen : (Tags80In → BitVec 160) → ProbComp Tags80Key)
    (realPk : Tags80Key → Tags80Pk)
    (realSign : (Tags80In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Tags80Key → Bytes32 → M →
      Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (Tags80In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Tags80Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : Tags80Pk → M → (BitVec 256 × BitVec 32) → Tags80Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags80LockScript pubOfPk) (tags80CodeAfterSep pubOfPk) (Tags80WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation tags80Base.keygen tags80Base.pk
      (sha256FreshModelSign (tags80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (freshLabelAt lt₀) (kdfIdxUInt64 hT))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary Tags80In (BitVec 160) Tags80Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 9 * T + 9
    let nIn := qR + T + 9 * T + 256 * 9 + 4
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      tags80Gamma * hashChainBaseBound 113 qH +
      hashChainBaseBound 113 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  (realChangedPayment_le_sha256Fresh C (tags80BaseConstruction C) hKdfBound specOfPk hSigBound
    toMsg secp256k1ZModReduction (tags80CheckOfNonAll C) (freshLabelAt lt₀) (kdfIdxUInt64 hT)
    (tags80LockScript pubOfPk) (tags80CodeAfterSep pubOfPk) (Tags80WitnessHashChainOK C)
    realKeygen realPk realSign coreAccepts assembleWitness tags80ExtractPayload tags80DefaultPayload
    hcore himpl
    (fun H R pk m s lt w ops dig decodePt hspec hacc hdig hhc =>
      tags80_evalSegwit_to_verifyWith C (by omega) specOfPk hht hSigBound toMsg pubOfPk hpub
        H R pk m s lt w ops dig decodePt hspec hacc hdig hhc)
    adv).trans
    (unforgeable_fresh_tags80_sha256RO C hr hc hKdfBound specOfPk hht hseq hSigBound
      toMsg hmSpk lt₀ hT qH qR _
      (translateConcreteAdv_budget assembleWitness tags80ExtractPayload tags80DefaultPayload adv qH qR hb))

end ConcreteBitcoin

end Introspection.Script.TwoLevel.Tags80
