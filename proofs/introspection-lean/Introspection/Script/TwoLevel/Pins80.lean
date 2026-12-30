import Introspection.Script.TwoLevel.LockCommon
import Introspection.Script.TwoLevel.Sha256RO
import Introspection.Script.TwoLevel.ConcreteRefinement
import PQSB.PinsParams
import PQSB.Script.Segwit

/-! Concrete specialization of the generic two-level signing theorem
    (`Introspection.Script.TwoLevel.Main`) to the Standard (`pins-80`) SegWit lock:
    `N = 79` commitments, `h = 9` positions, `p = 4` single-position pins, byte limits
    `D = segwitD80 = [56, 59, …, 59]`, arrangement cutoff `μ ≤ 120`, and `t = 13` base-signature
    components (`9` depth-0 gate openings + `4` depth-1 `SHA256` pin tags under `HASH160`).

    ## What is proved unconditionally (zero `sorry`, zero extra mathematical hypotheses)
    1. **Concrete construction `pins80Construction`** matching the lock's per-try acceptance
       predicate: exact-length distance test `DistPredExact` at `segwitD80`, `PQSB.picks 79 4`,
       arrangement cutoff `arrangementCount 79 4 9 G Tg ≤ 120`, ECDSA key-retry non-degeneracy
       `A_i ≠ 0 ∧ B_i ≠ 0` (`keysNonDegen`), and distinct-commitment guard; verifier `verify`
       checking the two-link `HashChain` openings, pool admissibility, and `RelaxedAccepts` across
       all `256` sighash types (parameterized by arbitrary worst-case non-`0x01` digests `y0, y1`).
    2. **Unconditional per-key success bound (`pins80_successProb_le_pMax`):** for *every* oracle
       `H` and *every* key `k` (no exceptional keys), `successProb ≤ pins80RawP < pins80PMax`
       (`1216687 / (10^6 · 2^32) < 2^(-31.717)`).
    3. **Tight `EpochRatioBound` directly from `PQSB.TwoLevelParams` certificates:**
       - at `B = 2^32`: `C = 1729 / 1000` (`< 0.790` bits, via `PQSB.pins80_twoLevel_ratio_le`),
       - at `B = 2^28`: `C = 103851 / 100000` (`< 0.055` bits, via `PQSB.pins80_twoLevel_ratio_B28_le`).
    4. **Forger bound (`pins80_forgerBound`):** `ForgerBoundOnKeygen` with
       `α = arrNum 120 segwitD80 / secpQ^10` (`< 2^(-80.093)` via `PQSB.segwit_target_80`).
    5. **Search simulator (`pins80_simulatable`, `pins80_simBudget`):** `SimulatableOnKeygen` with
       `Γ = secpQ / (secpQ - 18)` (exact key-retry factor `1 / (1 - 18/q)`, `μ ≤ 120` cutoff
       included at factor `1`) and `SimBudget = 0` (`Qs = 0` hash queries).
    6. **Base hash-chain bound (`pins80_baseBound`):** `hashChainBaseBound 79 q` from
       `HashChain.advantage_uniform_le_of_disjoint` with bucketed keygen (`bucketSpan 79 > 2^247`).
    7. **Script soundness bridge (`pins80_script_soundness_bridge`):** any `evalSegwitV0`-accepted
       witness on `PQSB.Script.segwitPinScript` with `SegwitOpeningBound` satisfies
       `pins80Construction.check = true`.
    8. **Headline corollaries:** `unforgeable_twoLevel_pins80` (`B = 2^32`),
       `unforgeable_twoLevel_pins80_B28` (`B = 2^28`), capped-schedule versions
       `unforgeable_twoLevel_pins80_cap` / `_B28_cap`, changed-label Theorem C
       `strong_unforgeable_twoLevel_pins80`, the legacy single-RO theorems
       `unforgeable_twoLevel_pins80_singleRO` / `unforgeable_fresh_pins80_singleRO`, and the
       public SHA-256 ROM Bitcoin corollaries `unforgeable_twoLevel_pins80_sha256RO` /
       `unforgeable_twoLevel_pins80_bitcoin` (`B = 2^32` and `B = 2^28`) and
       `unforgeable_fresh_pins80_sha256RO` / `unforgeable_fresh_pins80_bitcoin` (modeling public
       SHA-256 as a single random oracle `R` with single `R` for KDF and double `R(R(·))` for
       every BIP-143 hash including `hashPrevouts` and `hashSequence`). -/

namespace Introspection.Script.TwoLevel.Pins80
open OracleComp OracleSpec Malleable Introspection.Script Introspection.Script.TwoLevel
open Introspection.Script.TwoLevel.Locks
open Introspection.Script.TwoLevel.ConcreteRefinement
open Finset
open scoped ENNReal

set_option linter.concreteInstances false

/-! ## 1. Lock Constants, Bucket Span, and Annulus Nonemptiness -/

/-- Kernel-checked bucket span positivity and bit bound (`bucketSpan 79 > 2^247`). -/
theorem pins80_bucketSpan_pos : 0 < bucketSpan 79 := by decide +kernel
theorem pins80_bucketSpan_gt_pow2 : 2 ^ 247 < bucketSpan 79 := by decide +kernel

instance instNeZeroPins80BucketSpan : NeZero (bucketSpan 79) := ⟨pins80_bucketSpan_pos.ne'⟩

theorem pins80_D_le_59 (i : Fin 9) : PQSB.segwitD80 i ≤ 59 := by
  fin_cases i <;> decide

theorem pins80_D_ge_29 (i : Fin 9) : 29 ≤ PQSB.segwitD80 i := by
  fin_cases i <;> decide

theorem pins80_2h_lt_secpQ : 2 * 9 < PQSB.secpQ := by decide +kernel

/-- Exact rational-count forgery bound for `pins-80`:
    `α = arrNum 120 segwitD80 / secpQ^10 < 2^(-80.093)`. -/
noncomputable def pins80Alpha : ℝ≥0∞ :=
  (PQSB.arrNum 120 PQSB.segwitD80 : ℝ≥0∞) / ((PQSB.secpQ ^ 10 : ℕ) : ℝ≥0∞)

/-- Kernel-checked bit-security certificate for `pins80Alpha`: `α_ℚ^1000 * 2^80093 < 1`. -/
theorem pins80Alpha_bits :
    ((PQSB.arrNum 120 PQSB.segwitD80 : ℚ) / (PQSB.secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 80093 < 1 := by
  rw [← Nat.cast_pow]
  exact PQSB.ratio_pow_lt_one (pow_pos PQSB.secpQ_pos 10) PQSB.segwit_target_80.1

private theorem pins80PMax_nonneg : (0 : ℚ) ≤ PQSB.pins80PMax := by
  unfold PQSB.pins80PMax; norm_num

private theorem pins80PMax_lt_one : PQSB.pins80PMax < 1 := by
  unfold PQSB.pins80PMax; norm_num

/-- Each position's exact-length annulus `W_{L_i} \ W_{L'_i}` is nonempty. -/
theorem pins80_annulus_nonempty (i : Fin 9) :
    (annulus PQSB.secpQ (PQSB.Lmax (PQSB.segwitD80 i - 29))
      (PQSB.Lmax (PQSB.segwitD80 i - 28))).Nonempty := by
  rw [← card_pos]
  rw [card_annulus (PQSB.two_Lmax_lt_secpQ (pins80_D_le_59 i))
    (PQSB.Lmax_mono (by have := pins80_D_ge_29 i; omega))]
  fin_cases i <;> decide +kernel

/-- Annulus subtype at position `i : Fin 9`. -/
abbrev Pins80Ann (i : Fin 9) : Type :=
  {w : ZMod PQSB.secpQ //
    w ∈ annulus PQSB.secpQ (PQSB.Lmax (PQSB.segwitD80 i - 29))
          (PQSB.Lmax (PQSB.segwitD80 i - 28))}

noncomputable instance instSampleablePins80Ann (i : Fin 9) : SampleableType (Pins80Ann i) :=
  letI : Nonempty (Pins80Ann i) :=
    ⟨⟨(pins80_annulus_nonempty i).choose, (pins80_annulus_nonempty i).choose_spec⟩⟩
  SampleableType.ofFintype (Pins80Ann i)

/-! ## 2. Pool Rule, Pin Tag Extraction, and Released Assignment Set (`μ ≤ 120`) -/

/-- Extract the 4 pin tags from a valid `picks 79 4 (List.ofFn es)` run (defaulting to `0` if invalid). -/
def pins80TagsOf (es : Fin 9 → Fin 79) : Fin 4 → Fin 79 :=
  match PQSB.picks 79 4 (List.ofFn es) with
  | some tags => fun k => tags.getD k.val 0
  | none => fun _ => 0

theorem pins80TagsOf_list_ofFn {es : Fin 9 → Fin 79} {tags : List (Fin 79)}
    (hpk : PQSB.picks 79 4 (List.ofFn es) = some tags) :
    List.ofFn (pins80TagsOf es) = tags := by
  obtain ⟨rest, hrun⟩ := PQSB.picks_eq_some_iff.mp hpk
  have hlen : tags.length = 4 := by
    have := PQSB.length_tags_of_poolRun (List.ofFn es) 0 (List.finRange 79) tags rest hrun
    simp only [List.length_ofFn, Nat.sub_zero] at this
    exact this
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  simp only [List.getElem_ofFn, pins80TagsOf, hpk, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi2, Option.getD_some]

/-- Public released assignment predicate for `pins-80`: sequences `es : Fin 9 → Fin 79` accepted
    by `PQSB.picks 79 4` whose disclosure has at most `120` arrangements. -/
def Pins80RelPred (es : Fin 9 → Fin 79) : Prop :=
  ∃ tags, PQSB.picks 79 4 (List.ofFn es) = some tags ∧
    PQSB.arrangementCount 79 4 9 (univ.image es) tags.toFinset ≤ 120

open scoped Classical in
/-- Public released assignment set for `pins-80` (irreducible so `Finset` unification never
    unfolds `univ : Finset (Fin 9 → Fin 79)`). -/
noncomputable irreducible_def pins80Rel : Finset (Fin 9 → Fin 79) :=
  univ.filter Pins80RelPred

theorem mem_pins80Rel {es : Fin 9 → Fin 79} :
    es ∈ pins80Rel ↔
      ∃ tags, PQSB.picks 79 4 (List.ofFn es) = some tags ∧
        PQSB.arrangementCount 79 4 9 (univ.image es) tags.toFinset ≤ 120 := by
  classical
  rw [pins80Rel_def]
  simp [Pins80RelPred]

/-- `pins80Rel` is nonempty, witnessed by `PQSB.segwitExample` (`arrangementCount = 120`). -/
theorem pins80Rel_nonempty : pins80Rel.Nonempty := by
  refine ⟨PQSB.segwitExample, mem_pins80Rel.mpr ⟨[1, 12, 23, 34], PQSB.picks_segwitExample, ?_⟩⟩
  rw [PQSB.arrangementCount_segwitExample]

noncomputable instance instSampleablePins80Rel : SampleableType {es // es ∈ pins80Rel} :=
  letI : Nonempty {es // es ∈ pins80Rel} :=
    ⟨⟨pins80Rel_nonempty.choose, pins80Rel_nonempty.choose_spec⟩⟩
  SampleableType.ofFintype _

/-- Candidate set of `pins-80` sequences accepted by `PQSB.picks 79 4` (irreducible so `Finset`
    unification never unfolds `univ : Finset (Fin 9 → Fin 79)`). -/
irreducible_def pins80CandSet : Finset (Fin 9 → Fin 79) :=
  univ.filter fun es => (PQSB.picks 79 4 (List.ofFn es)).isSome

theorem mem_pins80CandSet {es : Fin 9 → Fin 79} :
    es ∈ pins80CandSet ↔ (PQSB.picks 79 4 (List.ofFn es)).isSome = true := by
  rw [pins80CandSet_def]
  simp

theorem card_pins80CandSet : pins80CandSet.card = PQSB.pinWays 79 9 4 := by
  rw [pins80CandSet_def]
  exact PQSB.card_picks_isSome 79 9 4

/-! ## 3. Base Scheme (`HashChain`, `d = 1`, `N = 79`, `t = 13`) and Concrete Construction -/

abbrev Pins80In := HashChain.In (ZMod PQSB.secpQ) (BitVec 160) 1
abbrev Pins80Val := HashChain.Val (ZMod PQSB.secpQ) (BitVec 160)
abbrev Pins80Sel := HashChain.Sel 79 1
abbrev Pins80Key := (Fin 79 → ZMod PQSB.secpQ) × (Fin 79 → BitVec 160)
abbrev Pins80Pk := Fin 79 → BitVec 160
abbrev Pins80Chal := Fin 10 → ZMod PQSB.secpQ

/-- Pack 9 gate selections (depth 0) and 4 pin tag selections (depth 1) into `Fin 13 → Sel 79 1`. -/
def pins80SelOf (es : Fin 9 → Fin 79) (ts : Fin 4 → Fin 79) : Fin 13 → Pins80Sel := fun i =>
  if hi : i.val < 9 then (es ⟨i.val, hi⟩, 0)
  else (ts ⟨i.val - 9, by omega⟩, 1)

/-- Admissibility predicate on `Fin 13 → Sel 79 1`: positions `0..8` open at depth 0, positions
    `9..12` open at depth 1, and `PQSB.picks 79 4 (List.ofFn es) = some (List.ofFn ts)`. -/
def pins80Adm (n : Fin 13 → Pins80Sel) : Bool :=
  decide ((∀ i : Fin 9, (n ⟨i.val, by omega⟩).2 = 0) ∧
          (∀ k : Fin 4, (n ⟨9 + k.val, by omega⟩).2 = 1) ∧
          PQSB.picks 79 4 (List.ofFn fun i : Fin 9 => (n ⟨i.val, by omega⟩).1) =
            some (List.ofFn fun k : Fin 4 => (n ⟨9 + k.val, by omega⟩).1))

/-- Base malleable `13`-time signature scheme for `pins-80`: 79 two-link (`HASH160`) chains
    with independent bucketed key generation. -/
noncomputable def pins80Base :
    Malleable.Scheme Pins80In (BitVec 160) Pins80Key Pins80Pk Pins80Sel Pins80Val 13 :=
  HashChain.scheme (V := BitVec 160) (d := 1) (bucketedSecrets 79)
    (fun _ _ _ => true) pins80Adm (by decide)

/-- Signature payload for `pins-80`: gate indices `es`, pin tag indices `ts`, the 9 opened
    scalars `sVals`, and the 4 revealed pin tags `tVals`. -/
structure Pins80Payload where
  es : Fin 9 → Fin 79
  ts : Fin 4 → Fin 79
  sVals : Fin 9 → ZMod PQSB.secpQ
  tVals : Fin 4 → BitVec 160
deriving DecidableEq

/-- Honest payload assembled from `(H, k, es, ts)`. -/
def mkPins80Payload (H : Pins80In → BitVec 160) (k : Pins80Key)
    (es : Fin 9 → Fin 79) (ts : Fin 4 → Fin 79) : Pins80Payload where
  es := es
  ts := ts
  sVals := fun i => k.1 (es i)
  tVals := fun j => HashChain.chainOut H k.1 (ts j) 0

/-- Extract the 13-component `HashChain` base signature from a `Pins80Payload`. -/
def pins80BaseOf (g : Pins80Payload) : (Fin 13 → Pins80Sel) × (Fin 13 → Pins80Val) :=
  (pins80SelOf g.es g.ts, fun i =>
    if hi : i.val < 9 then .inl (g.sVals ⟨i.val, hi⟩)
    else .inr (g.tVals ⟨i.val - 9, by omega⟩))

theorem pins80BaseOf_mkPayload (H : Pins80In → BitVec 160) (k : Pins80Key)
    (es : Fin 9 → Fin 79) (ts : Fin 4 → Fin 79) :
    (pins80BaseOf (mkPins80Payload H k es ts)).2 =
      fun i => pins80Base.sign H k i ((pins80BaseOf (mkPins80Payload H k es ts)).1 i) := by
  funext i
  simp only [pins80BaseOf, pins80SelOf, mkPins80Payload, pins80Base, HashChain.sign_eq]
  split_ifs with hi <;> rfl

section ConcreteLock

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)
variable (y0 y1 : Fin 9 → Fin 256 → ZMod PQSB.secpQ)

/-- Per-try search for `pins-80`:
    requires injective commitments (`Function.Injective k.2`), finds an assignment `es ∈ pins80Rel`
    (`picks 79 4` valid AND `arrangementCount ≤ 120`) passing `DistPredExact` at `segwitD80` and
    ECDSA key non-degeneracy (`keysNonDegen`, modeling `A_i ≠ 0 ∧ B_i ≠ 0` retries), and outputs
    the honest payload. -/
noncomputable def pins80Search (H : Pins80In → BitVec 160) (k : Pins80Key)
    (z : Pins80Chal) : Option Pins80Payload := by
  classical
  exact if hok : Function.Injective k.2 ∧
      ∃ es ∈ pins80Rel,
        (∀ i : Fin 9, PQSB.DistPredExact (PQSB.Lmax (PQSB.segwitD80 i - 29))
          (PQSB.Lmax (PQSB.segwitD80 i - 28)) (PQSB.dAt z i) (k.1 (es i))) ∧
        keysNonDegen z k.1 es then
    let es := hok.2.choose
    some (mkPins80Payload H k es (pins80TagsOf es))
  else none

/-- Puzzle check for `pins-80`: all 9 positions satisfy `PQSB.RelaxedAccepts` at `segwitD80`
    for the opened scalars `g.sVals` and canonical digests `z` (and worst-case non-`0x01`
    digests `y0, y1`). -/
noncomputable def pins80Check (_pk : Pins80Pk) (z : Pins80Chal) (g : Pins80Payload) : Bool := by
  classical
  exact decide (∀ i : Fin 9, PQSB.RelaxedAccepts C (PQSB.segwitD80 i) (g.sVals i)
    (y0 i) (y1 i) (z i.succ) (z i.castSucc))

/-- **Concrete `Construction` for `pins-80` (Standard, `N = 79, h = 9, p = 4, μ = 120`).** -/
noncomputable def pins80Construction :
    Construction Pins80In (BitVec 160) Pins80Key Pins80Pk Pins80Sel Pins80Val 13
      Pins80Chal Pins80Payload where
  base := pins80Base
  search := pins80Search
  baseOf := pins80BaseOf
  check := pins80Check C y0 y1
  search_sign := by
    classical
    intro H k z g hg
    unfold pins80Search at hg
    split_ifs at hg with hok
    cases Option.some.inj hg
    exact pins80BaseOf_mkPayload H k _ _

/-! ## 4. Unconditional Per-Key `successProb ≤ pins80RawP < pins80PMax` and Tight `EpochRatioBound` -/

/-- Unconditional upper bound `successProb ≤ pins80RawP` for **every** `(H, k)`
    (no separation or exceptional-key exclusions required). -/
theorem pins80_successProb_le_raw (H : Pins80In → BitVec 160) (k : Pins80Key) :
    successProb (pins80Construction C y0 y1) H k ≤
      ENNReal.ofReal (PQSB.pins80RawP : ℝ) := by
  have hsub : ∀ z : Pins80Chal, ((pins80Construction C y0 y1).search H k z).isSome = true →
      ∃ es ∈ pins80CandSet, ∀ i : Fin 9,
        PQSB.DistPredExact (PQSB.Lmax (PQSB.segwitD80 i - 29))
          (PQSB.Lmax (PQSB.segwitD80 i - 28)) (PQSB.dAt z i) (k.1 (es i)) := by
    intro z hz
    simp only [pins80Construction, pins80Search] at hz
    split_ifs at hz with hok
    · obtain ⟨es, hes, hdist, -⟩ := hok.2
      obtain ⟨tags, hpk, -⟩ := mem_pins80Rel.mp hes
      exact ⟨es, mem_pins80CandSet.mpr (by rw [hpk]; rfl), hdist⟩
    · simp at hz
  have hpr := prEvent_success_le_of_candSet PQSB.segwitD80 pins80_D_le_59 pins80_D_ge_29
    pins80CandSet k.1 (fun z => ((pins80Construction C y0 y1).search H k z).isSome = true) hsub
  refine hpr.trans (le_of_eq ?_)
  rw [card_pins80CandSet]
  have htheta : PQSB.pinWays 79 9 4 * ∏ i : Fin 9, exactPosCount PQSB.segwitD80 i =
      PQSB.pinThetaNum 79 4 PQSB.segwitD80 := rfl
  rw [htheta]
  unfold PQSB.pins80RawP
  rw [← Nat.cast_pow, ofReal_rat_div _ _ (pow_pos PQSB.secpQ_pos 9)]

/-- Unconditional upper bound `successProb ≤ pins80PMax` for **every** `(H, k)`. -/
theorem pins80_successProb_le_pMax (H : Pins80In → BitVec 160) (k : Pins80Key) :
    successProb (pins80Construction C y0 y1) H k ≤
      ENNReal.ofReal (PQSB.pins80PMax : ℝ) :=
  (pins80_successProb_le_raw C y0 y1 H k).trans
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast PQSB.pins80RawP_lt_pMax.le))

/-- **Tight `EpochRatioBound` for `pins-80` at `B = 2^32`:** `C = 1729 / 1000` (`< 0.790` bits),
    transported directly from `PQSB.pins80_twoLevel_ratio_le`. -/
theorem pins80_epochRatioBound_B32 :
    EpochRatioBound (pins80Construction C y0 y1) (2 ^ 32) ((1729 : ℝ≥0∞) / 1000) :=
  epochRatioBound_of_rat_cert (pins80Construction C y0 y1) (by decide)
    pins80PMax_nonneg pins80PMax_lt_one.le
    (PQSB.pins80_twoLevel_ratio_le pins80PMax_nonneg le_rfl)
    (fun H k _ => pins80_successProb_le_pMax C y0 y1 H k)

/-- **Tight `EpochRatioBound` for `pins-80` at `B = 2^28`:** `C = 103851 / 100000` (`< 0.055` bits),
    transported directly from `PQSB.pins80_twoLevel_ratio_B28_le`. -/
theorem pins80_epochRatioBound_B28 :
    EpochRatioBound (pins80Construction C y0 y1) (2 ^ 28) ((103851 : ℝ≥0∞) / 100000) :=
  epochRatioBound_of_rat_cert (pins80Construction C y0 y1) (by decide)
    pins80PMax_nonneg pins80PMax_lt_one.le
    (PQSB.pins80_twoLevel_ratio_B28_le pins80PMax_nonneg le_rfl)
    (fun H k _ => pins80_successProb_le_pMax C y0 y1 H k)

/-! ## 5. Forger Bound (`α < 2^(-80.093)`) -/

/-- **`ForgerBoundOnKeygen` for `pins-80`:** proved unconditionally from `PQSB.pinned_secp`
    and `mall_extract_depth0` / `mall_extract_depth1`. -/
theorem pins80_forgerBound
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ) :
    ForgerBoundOnKeygen (pins80Construction C y0 y1) pins80Alpha := by
  classical
  intro H k hk g₀ ⟨w₀, hw₀⟩
  simp only [pins80Construction, pins80Search] at hw₀
  split_ifs at hw₀ with hok
  cases Option.some.inj hw₀
  obtain ⟨hinjPk, hExists⟩ := hok
  set es₀ : Fin 9 → Fin 79 := hExists.choose
  have hes₀ : es₀ ∈ pins80Rel := hExists.choose_spec.1
  obtain ⟨tags₀, hpk₀, hA₀⟩ := mem_pins80Rel.mp hes₀
  have hts₀List : List.ofFn (pins80TagsOf es₀) = tags₀ := pins80TagsOf_list_ofFn hpk₀
  set G₀ : Finset (Fin 79) := univ.image es₀
  set Tg₀ : Finset (Fin 79) := tags₀.toFinset
  have hG₀_card : G₀.card = 9 := PQSB.card_gates_of_picks hpk₀
  have hk2 : k.2 = HashChain.commit H k.1 := by
    simp only [GeneratedKey, pins80Construction, pins80Base, HashChain.keygen_eq,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hk
    obtain ⟨x, -, rfl⟩ := hk
    rfl
  have hinjCom : Function.Injective (HashChain.commit H k.1) := hk2 ▸ hinjPk
  set τ₀ := (pins80Construction C y0 y1).full (mkPins80Payload H k es₀ (pins80TagsOf es₀))
  have hτ0 : ∀ j e v, τ₀ j = some ((e, 0), v) → e ∈ G₀ ∧ v = HashChain.honestVal H k.1 e 0 := by
    intro j e v hj
    simp only [τ₀, Construction.full, pins80Construction, pins80BaseOf, pins80SelOf,
      mkPins80Payload, Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨⟨rfl, -⟩, rfl⟩ := hj
      exact ⟨mem_image_of_mem es₀ (mem_univ _), rfl⟩
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      exact absurd (congrArg Prod.snd hj.1) hne
  have hτAll : ∀ j m v, τ₀ j = some (m, v) →
      m.1 ∈ G₀ ∪ Tg₀ ∧ v = HashChain.honestVal H k.1 m.1 m.2 := by
    intro j m v hj
    simp only [τ₀, Construction.full, pins80Construction, pins80BaseOf, pins80SelOf,
      mkPins80Payload, Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_left _ (mem_image_of_mem es₀ (mem_univ _)), rfl⟩
    · obtain ⟨rfl, rfl⟩ := hj
      refine ⟨mem_union_right _ ?_, rfl⟩
      dsimp only [Tg₀]
      rw [← hts₀List]
      exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨_, rfl⟩)
  have hsub : ∀ z : Pins80Chal,
      (∃ g : Pins80Payload,
        (pins80Construction C y0 y1).check ((pins80Construction C y0 y1).base.pk k) z g = true ∧
        (pins80Construction C y0 y1).base.verify H ((pins80Construction C y0 y1).base.pk k)
          ((pins80Construction C y0 y1).baseOf g).1
          ((pins80Construction C y0 y1).baseOf g).2 = true ∧
        (pins80Construction C y0 y1).baseOf g ∈
          (pins80Construction C y0 y1).base.mall H ((pins80Construction C y0 y1).base.pk k) τ₀) →
      ∃ f : Fin 9 → Fin 79, PQSB.IsArrangement 79 4 G₀ Tg₀ f ∧
        ∀ i : Fin 9, PQSB.RelaxedAccepts C (PQSB.segwitD80 i) (k.1 (f i))
          (y0 i) (y1 i) (z i.succ) (z i.castSucc) := by
    rintro z ⟨g, hchk, hver, hmall⟩
    simp only [pins80Construction, pins80Check, decide_eq_true_eq] at hchk
    have hder : ∀ i : Fin 13, HashChain.Derivable' H τ₀ ((pins80BaseOf g).1 i).2 ((pins80BaseOf g).2 i) :=
      hmall.2
    have hvf : pins80Base.verify H (HashChain.commit H k.1) (pins80BaseOf g).1 (pins80BaseOf g).2 = true := by
      have hpk_eq : (pins80Construction C y0 y1).base.pk k = HashChain.commit H k.1 := hk2
      rw [← hpk_eq]
      exact hver
    obtain ⟨hadm, hopen⟩ := (HashChain.verify_iff (secrets := bucketedSecrets 79)
      (allowed := fun _ _ _ => true) (adm := pins80Adm) (ht := by decide)
      H (HashChain.commit H k.1) (pins80BaseOf g).1 (pins80BaseOf g).2).mp hvf
    simp only [pins80Adm, decide_eq_true_eq] at hadm
    have hpk : PQSB.picks 79 4 (List.ofFn g.es) = some (List.ofFn g.ts) := by
      have h1 := hadm.2.2
      have hes_eq : (fun i : Fin 9 => ((pins80BaseOf g).1 ⟨i.val, by omega⟩).1) = g.es := by
        funext i; simp [pins80BaseOf, pins80SelOf, i.isLt]
      have hts_eq : (fun k' : Fin 4 => ((pins80BaseOf g).1 ⟨9 + k'.val, by omega⟩).1) = g.ts := by
        funext k'
        have hnlt : ¬ 9 + k'.val < 9 := by omega
        simp [pins80BaseOf, pins80SelOf, hnlt]
      rwa [hes_eq, hts_eq] at h1
    have hgate : ∀ i : Fin 9, g.es i ∈ G₀ ∧ g.sVals i = k.1 (g.es i) := by
      intro i
      let idx : Fin 13 := ⟨i.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hsel : (pins80BaseOf g).1 idx = (g.es i, 0) := by
        simp [pins80BaseOf, pins80SelOf, idx, i.isLt]
      have hval : (pins80BaseOf g).2 idx = .inl (g.sVals i) := by
        simp [pins80BaseOf, idx, i.isLt]
      rw [hsel, hval] at ho hd
      obtain ⟨heG, hsEq⟩ := mall_extract_depth0 H k.1 hinjCom τ₀ G₀ hτ0 ho hd
      exact ⟨heG, Sum.inl.inj hsEq⟩
    have hinj_es : Function.Injective g.es := PQSB.injective_of_picks hpk
    have himg_es : univ.image g.es = G₀ := by
      apply eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨i, -, rfl⟩ := mem_image.mp ha
        exact (hgate i).1
      · rw [card_image_of_injective _ hinj_es, card_univ, Fintype.card_fin, hG₀_card]
    have hdisj_g : Disjoint G₀ (List.ofFn g.ts).toFinset := by
      rw [← himg_es]; exact PQSB.disjoint_of_picks hpk
    have htags_in : ∀ t' ∈ List.ofFn g.ts, t' ∈ Tg₀ := by
      intro t' ht'
      obtain ⟨k', rfl⟩ := List.mem_ofFn.mp ht'
      let idx : Fin 13 := ⟨9 + k'.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hnlt : ¬ 9 + k'.val < 9 := by omega
      have hsel : (pins80BaseOf g).1 idx = (g.ts k', 1) := by
        simp [pins80BaseOf, pins80SelOf, idx, hnlt]
      have hval : (pins80BaseOf g).2 idx = .inr (g.tVals k') := by
        simp [pins80BaseOf, idx, hnlt]
      rw [hsel, hval] at ho hd
      have hmemU := mall_extract_depth1 H k.1 hinjCom τ₀ G₀ Tg₀ hτAll ho hd
      rcases mem_union.mp hmemU with hG | hT
      · exact absurd (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨k', rfl⟩))
          (disjoint_left.mp hdisj_g hG)
      · exact hT
    refine ⟨g.es, ⟨hinj_es, himg_es, List.ofFn g.ts, hpk, htags_in⟩, fun i => ?_⟩
    rw [← (hgate i).2]
    exact hchk i
  refine (prEvent_mono _ _ _ hsub).trans ?_
  rw [SampleableType.prEvent_uniformSample]
  have hcard : Fintype.card Pins80Chal = PQSB.secpQ ^ 10 := by
    simp [Pins80Chal]
  rw [hcard]
  unfold pins80Alpha
  have hcnt := PQSB.pinned_secp (p := 4) C hr hc PQSB.segwitD80 pins80_D_le_59 k.1 y0 y1 G₀ Tg₀
  have hAmono : PQSB.arrNum (PQSB.arrangementCount 79 4 9 G₀ Tg₀) PQSB.segwitD80 ≤
      PQSB.arrNum 120 PQSB.segwitD80 := by
    unfold PQSB.arrNum PQSB.arrMain; gcongr
  have hle : ((univ.filter fun z : Pins80Chal =>
      ∃ f : Fin 9 → Fin 79, PQSB.IsArrangement 79 4 G₀ Tg₀ f ∧
        ∀ i : Fin 9, PQSB.RelaxedAccepts C (PQSB.segwitD80 i) (k.1 (f i))
          (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card : ℝ≥0∞) ≤
      (PQSB.arrNum 120 PQSB.segwitD80 : ℝ≥0∞) := by
    exact_mod_cast hcnt.trans hAmono
  gcongr

/-! ## 6. Search Simulator (`Γ = secpQ / (secpQ - 18)`, `Qs = 0`) -/

/-- Extract scalar from a depth-0 `Val`, defaulting to `0` on mismatched variant (never hit). -/
def valToScalar (v : Pins80Val) : ZMod PQSB.secpQ :=
  match v with
  | .inl s => s
  | .inr _ => 0

/-- Extract tag from a depth-1 `Val`, defaulting to `0` on mismatched variant (never hit). -/
def valToTag (v : Pins80Val) : BitVec 160 :=
  match v with
  | .inl _ => 0
  | .inr tg => tg

/-- **Search simulator for `pins-80`:**
    draws `es ← uniform(pins80Rel)`, `z₀ ← $ᵗ ZMod secpQ`, and per-position `(sgn_i, δ_i) ← Bool × annulus i`
    before touching the key; requests the 9 gate openings and 4 pin tags (`0` hash queries);
    reconstructs `z = diffsInv (z₀, fun i => exactAccParam s_i (sgn_i, δ_i))` and outputs `(g, z)`. -/
noncomputable def pins80Sim :
    Simulator Pins80In (BitVec 160) Pins80Pk Pins80Sel Pins80Val 13 Pins80Payload Pins80Chal :=
  fun _pk => do
    let es ← $ᵗ {es // es ∈ pins80Rel}
    let z0 ← $ᵗ (ZMod PQSB.secpQ)
    let ps ← $ᵗ (∀ i : Fin 9, Bool × Pins80Ann i)
    let ts := pins80TagsOf es.1
    return requestAll (pins80SelOf es.1 ts) fun resp =>
      let sVals : Fin 9 → ZMod PQSB.secpQ := fun i => valToScalar (resp ⟨i.val, by omega⟩)
      let tVals : Fin 4 → BitVec 160 := fun j => valToTag (resp ⟨9 + j.val, by omega⟩)
      let g : Pins80Payload := { es := es.1, ts := ts, sVals := sVals, tVals := tVals }
      let z : Pins80Chal := diffsInv (z0, fun i => exactAccParam (sVals i) (ps i))
      (g, z)

/-- `pins80Sim` makes zero base-hash queries (`Qs = 0`). -/
theorem pins80_simBudget : SimBudget pins80Sim 0 := by
  intro pk s hs
  simp only [pins80Sim, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hs
  exact requestAll_within _ _

/-- Key-retry simulation loss for `pins-80`: `Γ = secpQ / (secpQ - 18)` (`≈ 1 + 2^(-251.8)`). -/
noncomputable def pins80Gamma : ℝ≥0∞ := keyRetryGamma 9

/-- **`SimulatableOnKeygen` for `pins-80`:** proved unconditionally for `Γ = secpQ / (secpQ - 18)`
    (covering both the `μ ≤ 120` arrangement cutoff and `A_i ≠ 0 ∧ B_i ≠ 0` key retries). -/
theorem pins80_simulatable :
    SimulatableOnKeygen (pins80Construction C y0 y1) pins80Sim pins80Gamma := by
  classical
  have hrun_req : ∀ (H : Pins80In → BitVec 160) (k : Pins80Key)
      (es : Fin 9 → Fin 79) (z0 : ZMod PQSB.secpQ) (ps : ∀ i : Fin 9, Bool × Pins80Ann i),
      let ts := pins80TagsOf es
      let tree : SimTree Pins80In (BitVec 160) Pins80Sel Pins80Val 13 (Pins80Payload × Pins80Chal) :=
        requestAll (pins80SelOf es ts) fun resp =>
          let sVals : Fin 9 → ZMod PQSB.secpQ := fun i => valToScalar (resp ⟨i.val, by omega⟩)
          let tVals : Fin 4 → BitVec 160 := fun j => valToTag (resp ⟨9 + j.val, by omega⟩)
          ({ es := es, ts := ts, sVals := sVals, tVals := tVals },
           diffsInv (z0, fun i => exactAccParam (sVals i) (ps i)))
      tree.run pins80Base H k Requests.empty =
        some ((mkPins80Payload H k es ts,
               diffsInv (z0, fun i => exactAccParam (k.1 (es i)) (ps i))),
              (pins80Construction C y0 y1).full (mkPins80Payload H k es ts)) := by
    intro H k es z0 ps
    dsimp only
    rw [requestAll_run pins80Base (fun _ _ _ => rfl) H k]
    have hrespS : (fun i : Fin 9 =>
        valToScalar (pins80Base.sign H k ⟨i.val, by omega⟩
          (pins80SelOf es (pins80TagsOf es) ⟨i.val, by omega⟩))) = fun i => k.1 (es i) := by
      funext i
      simp [pins80Base, pins80SelOf, i.isLt, HashChain.sign_eq, HashChain.honestVal,
        HashChain.honestIn, HashChain.In.toVal, valToScalar]
    have hrespT : (fun j : Fin 4 =>
        valToTag (pins80Base.sign H k ⟨9 + j.val, by omega⟩
          (pins80SelOf es (pins80TagsOf es) ⟨9 + j.val, by omega⟩))) =
        fun j => HashChain.chainOut H k.1 (pins80TagsOf es j) 0 := by
      funext j
      have hnlt : ¬ 9 + j.val < 9 := by omega
      simp [pins80Base, pins80SelOf, hnlt, HashChain.sign_eq, HashChain.honestVal,
        HashChain.honestIn, HashChain.In.toVal, valToTag]
    refine congrArg some (Prod.ext (Prod.ext ?_ ?_) ?_)
    · simp only [mkPins80Payload, hrespS, hrespT]
    · exact congrArg diffsInv (Prod.ext rfl (funext fun i => by dsimp only; rw [congrFun hrespS i]))
    · funext i
      simp only [Construction.full, pins80Construction, pins80BaseOf, pins80SelOf,
        mkPins80Payload, pins80Base, HashChain.sign_eq]
      split_ifs with hi <;> rfl
  refine ⟨?_, ?_⟩
  · intro H k _ s hs
    simp only [pins80Sim, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨es, -, z0, -, ps, -, rfl⟩ := hs
    exact ⟨mkPins80Payload H k es.1 (pins80TagsOf es.1),
      diffsInv (z0, fun i => exactAccParam (k.1 (es.1 i)) (ps i)),
      hrun_req H k es.1 z0 ps⟩
  · intro H k hk E
    by_cases hinjPk : Function.Injective k.2
    · have hsep : IsSeparated 79 k.1 := by
        simp only [GeneratedKey, pins80Construction, pins80Base, HashChain.keygen_eq,
          support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hk
        obtain ⟨x, hx, rfl⟩ := hk
        exact mem_support_bucketedSecrets_isSeparated pins80_bucketSpan_pos hx
      have hL : ∀ i : Fin 9, 2 * PQSB.Lmax (PQSB.segwitD80 i - 28) < PQSB.secpQ :=
        fun i => PQSB.two_Lmax_lt_secpQ (pins80_D_le_59 i)
      have hle : ∀ i : Fin 9, PQSB.Lmax (PQSB.segwitD80 i - 29) ≤
          PQSB.Lmax (PQSB.segwitD80 i - 28) :=
        fun i => PQSB.Lmax_mono (by have := pins80_D_ge_29 i; omega)
      have hLleMax : ∀ i : Fin 9, PQSB.Lmax (PQSB.segwitD80 i - 28) ≤ segwitLMax :=
        fun i => PQSB.Lmax_mono (by have := pins80_D_le_59 i; omega)
      let gOf : (Fin 9 → Fin 79) → Pins80Payload :=
        fun es => mkPins80Payload H k es (pins80TagsOf es)
      let A : Fin 9 → Fin 79 → Finset (ZMod PQSB.secpQ) := fun i j =>
        exactAccSet PQSB.secpQ (PQSB.Lmax (PQSB.segwitD80 i - 29))
          (PQSB.Lmax (PQSB.segwitD80 i - 28)) (k.1 j)
      have hdom := simOne_keyRetry_dominates PQSB.segwitD80 pins80_D_le_59 pins80_D_ge_29
        pins80_2h_lt_secpQ pins80Rel k.1 hsep gOf E
      have hlhs_iff : ∀ z : Pins80Chal,
          (∃ g, (pins80Construction C y0 y1).search H k z = some g ∧ (g, z) ∈ E) ↔
          (∃ es ∈ pins80Rel, (∀ i, PQSB.dAt z i ∈ A i (es i)) ∧ keysNonDegen z k.1 es ∧
            (gOf es, z) ∈ E) := by
        intro z
        simp only [pins80Construction, pins80Search, hinjPk, true_and]
        constructor
        · rintro ⟨g, hg, hE⟩
          split_ifs at hg with hex
          cases Option.some.inj hg
          refine ⟨hex.choose, hex.choose_spec.1, fun i => ?_, hex.choose_spec.2.2, hE⟩
          exact (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mp (hex.choose_spec.2.1 i)
        · rintro ⟨es, hes, hda, hnd, hE⟩
          have hex : ∃ es' ∈ pins80Rel,
              (∀ i, PQSB.DistPredExact (PQSB.Lmax (PQSB.segwitD80 i - 29))
                (PQSB.Lmax (PQSB.segwitD80 i - 28)) (PQSB.dAt z i) (k.1 (es' i))) ∧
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
      have hsucc_iff : ∀ z : Pins80Chal,
          ((pins80Construction C y0 y1).search H k z).isSome = true ↔
          (∃ es ∈ pins80Rel, (∀ i, PQSB.dAt z i ∈ A i (es i)) ∧ keysNonDegen z k.1 es) := by
        intro z
        simp only [pins80Construction, pins80Search, hinjPk, true_and]
        split_ifs with hex
        · simp only [Option.isSome_some, true_iff]
          obtain ⟨es, hes, hdist, hnd⟩ := hex
          exact ⟨es, hes, fun i => (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mp (hdist i), hnd⟩
        · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
          intro es hes hda hnd
          exact hex ⟨es, hes, fun i => (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mpr (hda i), hnd⟩
      have hsim :
          Pr{let s ← pins80Sim ((pins80Construction C y0 y1).base.pk k)}[
              ∃ o ∈ (pins80Construction C y0 y1).simOut H k s, o ∈ E] =
          Pr{let es ← $ᵗ {es // es ∈ pins80Rel}
             let z0 ← $ᵗ (ZMod PQSB.secpQ)
             let ps ← $ᵗ (∀ i : Fin 9, Bool × Pins80Ann i)}[
              (gOf es.1, diffsInv (z0, fun i => exactAccParam (k.1 (es.1 i)) (ps i))) ∈ E] := by
        simp only [pins80Sim, Construction.simOut, prEvent_norm]
        refine prEvent_bind_congr' _ _ _ fun es =>
          prEvent_bind_congr' _ _ _ fun z0 => ?_
        have hps : ∀ ps : ∀ i : Fin 9, Bool × Pins80Ann i,
            (∃ o ∈ ((requestAll (pins80SelOf es.1 (pins80TagsOf es.1)) fun resp =>
              ({ es := es.1, ts := pins80TagsOf es.1,
                 sVals := fun i : Fin 9 => valToScalar (resp ⟨i.val, by omega⟩),
                 tVals := fun j : Fin 4 => valToTag (resp ⟨9 + j.val, by omega⟩) },
               diffsInv (z0, fun i => exactAccParam (valToScalar (resp ⟨i.val, by omega⟩)) (ps i)))).run
              pins80Base H k Requests.empty).map Prod.fst, o ∈ E) ↔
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
      simp only [pins80Construction, pins80Search, hinjPk, false_and, ↓reduceDIte] at hg
      cases hg

/-! ## 7. Script Soundness Bridge (`PQSB.Script.Segwit` → `pins80Construction.check`) -/

/-- Any `evalSegwitV0`-accepted witness on `PQSB.Script.segwitPinScript` at `segwitD80` whose
    extracted selection satisfies `SegwitOpeningBound` yields a `Pins80Payload` passing
    `pins80Construction.check = true` and `PQSB.IsArrangement 79 4 G Tg`. -/
theorem pins80_script_soundness_bridge
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (coms : Fin 79 → ByteArray) (pub : ByteArray)
    (G Tg : Finset (Fin 79)) (hGcard : G.card = 9)
    (sTable : Fin 79 → ZMod PQSB.secpQ) (z : Pins80Chal)
    (hz : ∀ k : Fin 10,
      dig .witnessV0 (PQSB.Script.segwitCodeAfterSep coms pub PQSB.segwitD80 4 k) 1 = z k)
    (hy1 : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (PQSB.Script.segwitCodeAfterSep coms pub PQSB.segwitD80 4 i.castSucc) v = y1 i v)
    (hy0 : ∀ (i : Fin 9) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (PQSB.Script.segwitCodeAfterSep coms pub PQSB.segwitD80 4 i.succ) v = y0 i v)
    (w : List ByteArray) (cert : PQSB.Script.SegwitCert 79 9 4)
    (hext : PQSB.Script.SegwitExtracted ops C dig decodePt coms pub PQSB.segwitD80 4 w cert)
    (hbind : PQSB.Script.SegwitOpeningBound C G Tg sTable w cert)
    (pk : Pins80Pk) (tVals : Fin 4 → BitVec 160) :
    let g : Pins80Payload :=
      { es := cert.es, ts := cert.tags, sVals := fun i => sTable (cert.es i), tVals := tVals }
    PQSB.IsArrangement 79 4 G Tg cert.es ∧
    (pins80Construction C y0 y1).check pk z g = true := by
  have ⟨harr, hrel⟩ := PQSB.Script.segwit_accept_relaxed ops C dig decodePt coms pub PQSB.segwitD80 4
    G Tg hGcard sTable y0 y1 z hz hy1 hy0 w cert hext hbind
  exact ⟨harr, by simp [pins80Construction, pins80Check, hrel]⟩

/-! ## 8. Headline Corollaries (`B = 2^32`, `B = 2^28`, Capped, Changed-Label, Bitcoin Wrapper) -/

/-- **Headline Corollary — `pins-80` at `B = 2^32` (Changed-Message One-Time Unforgeability):**
    For the Standard `pins-80` lock (`N = 79, h = 9, p = 4, D = segwitD80, μ = 120`),
    32-bit XOR-masked locktimes, 256-bit salts, and any epoch schedule of width `≤ 2^32` over
    `E_ep` epochs, every classical adversary with budgets `(Qc, Qh)` satisfies
    `adv ≤ (1729/1000) · (q / (q - 18)) · baseBound(Qh) + baseBound(Qh) + saltError(Qc, E_ep, 2^256) + (Qc + 1) · α`,
    where `1729/1000 < 2^0.790` (from `PQSB.pins80_twoLevel_ratio_le`), `α < 2^(-80.093)`
    (from `PQSB.segwit_target_80`), and `baseBound(q) = (q + 1)·158·(2/2^160 + 1/bucketSpan 79) + choose(158, 2)/2^160`. -/
theorem unforgeable_twoLevel_pins80
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 32)
    (Qc Qh : Nat)
    (adv : Adversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256 × BitVec 32)
      Pins80Chal Pins80Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (pins80Construction C y0 y1) changedMessageRule
        (twoLevelSigner (pins80Construction C y0 y1) BitVec.xor sched) adv ≤
      ((1729 : ℝ≥0∞) / 1000) * pins80Gamma * hashChainBaseBound 79 Qh +
      hashChainBaseBound 79 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * pins80Alpha := by
  have h := unforgeable_twoLevel_resources (pins80Construction C y0 y1) BitVec.xor sched (2 ^ 32)
    pins80Sim pins80Alpha pins80Gamma ((1729 : ℝ≥0∞) / 1000) (hashChainBaseBound 79) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (pins80_forgerBound C y0 y1 hr hc)
    (pins80_simulatable C y0 y1)
    (pins80_epochRatioBound_B32 C y0 y1)
    (fun q B_adv hB => hashChain_baseBound_le pins80_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh pins80_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

/-- **Capped-Try Corollary — `pins-80` at `B = 2^32` for arbitrary try cap `T`:**
    uses `E = (T + 2^32 - 1) / 2^32` epochs via `EpochSchedule.capped`. -/
theorem unforgeable_twoLevel_pins80_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (T Qc Qh : Nat)
    (adv : Adversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256 × BitVec 32)
      Pins80Chal Pins80Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (pins80Construction C y0 y1) changedMessageRule
        (twoLevelSigner (pins80Construction C y0 y1) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 32) locktimeIdx32 T)) adv ≤
      ((1729 : ℝ≥0∞) / 1000) * pins80Gamma * hashChainBaseBound 79 Qh +
      hashChainBaseBound 79 Qh +
      saltError Qc ((T + 2 ^ 32 - 1) / 2 ^ 32) (2 ^ 256) + (Qc + 1) * pins80Alpha :=
  unforgeable_twoLevel_pins80 C y0 y1 hr hc
    (EpochSchedule.capped (by decide : 0 < 2 ^ 32) locktimeIdx32 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

/-- **Second Corollary — `pins-80` at `B = 2^28` (Tight Alternative Width):**
    replaces `1729/1000` (`< 0.790` bits) with `103851/100000` (`< 0.055` bits, via
    `PQSB.pins80_twoLevel_ratio_B28_le`). -/
theorem unforgeable_twoLevel_pins80_B28
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (Qc Qh : Nat)
    (adv : Adversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256 × BitVec 32)
      Pins80Chal Pins80Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (pins80Construction C y0 y1) changedMessageRule
        (twoLevelSigner (pins80Construction C y0 y1) BitVec.xor sched) adv ≤
      ((103851 : ℝ≥0∞) / 100000) * pins80Gamma * hashChainBaseBound 79 Qh +
      hashChainBaseBound 79 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * pins80Alpha := by
  have h := unforgeable_twoLevel_resources (pins80Construction C y0 y1) BitVec.xor sched (2 ^ 28)
    pins80Sim pins80Alpha pins80Gamma ((103851 : ℝ≥0∞) / 100000) (hashChainBaseBound 79) Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (pins80_forgerBound C y0 y1 hr hc)
    (pins80_simulatable C y0 y1)
    (pins80_epochRatioBound_B28 C y0 y1)
    (fun q B_adv hB => hashChain_baseBound_le pins80_bucketSpan_pos _ _ (by decide) q B_adv hB)
    hQc hQh pins80_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

/-- **Capped-Try Corollary — `pins-80` at `B = 2^28` for arbitrary try cap `T`.** -/
theorem unforgeable_twoLevel_pins80_B28_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (T Qc Qh : Nat)
    (adv : Adversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256 × BitVec 32)
      Pins80Chal Pins80Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (pins80Construction C y0 y1) changedMessageRule
        (twoLevelSigner (pins80Construction C y0 y1) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)) adv ≤
      ((103851 : ℝ≥0∞) / 100000) * pins80Gamma * hashChainBaseBound 79 Qh +
      hashChainBaseBound 79 Qh +
      saltError Qc ((T + 2 ^ 28 - 1) / 2 ^ 28) (2 ^ 256) + (Qc + 1) * pins80Alpha :=
  unforgeable_twoLevel_pins80_B28 C y0 y1 hr hc
    (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

/-- **Strong (Changed-Label) Corollary — `pins-80` at `B = 2^32` (Theorem C):**
    excludes same-message witness changes and charges `saltError (Qc + 1) E 2^256` plus
    `(Qc + 1) * (pins80Alpha / (1 - pins80PMax))`. -/
theorem strong_unforgeable_twoLevel_pins80
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 32)
    (Qc Qh : Nat)
    (adv : Adversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256 × BitVec 32)
      Pins80Chal Pins80Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (pins80Construction C y0 y1) changedLabelRule
        (twoLevelSigner (pins80Construction C y0 y1) BitVec.xor sched) adv ≤
      ((1729 : ℝ≥0∞) / 1000) * pins80Gamma * hashChainBaseBound 79 Qh +
      hashChainBaseBound 79 Qh +
      saltError (Qc + 1) E_ep (2 ^ 256) +
      (Qc + 1) * (pins80Alpha / (1 - ENNReal.ofReal (PQSB.pins80PMax : ℝ))) := by
  have hpMaxLt : ENNReal.ofReal (PQSB.pins80PMax : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by exact_mod_cast pins80PMax_lt_one)
  have hC := strong_unforgeable_twoLevel (pins80Construction C y0 y1) BitVec.xor sched (2 ^ 32)
    pins80Sim pins80Alpha pins80Gamma ((1729 : ℝ≥0∞) / 1000)
    (ENNReal.ofReal (PQSB.pins80PMax : ℝ)) Qc adv
    bitVecXor_isMaskAction hsched
    (pins80_forgerBound C y0 y1 hr hc)
    (pins80_simulatable C y0 y1)
    (pins80_epochRatioBound_B32 C y0 y1)
    (fun H k _ => pins80_successProb_le_pMax C y0 y1 H k)
    hpMaxLt hQc
  have hB1 : Malleable.advantage (pins80Construction C y0 y1).base
      ((pins80Construction C y0 y1).simReduction pins80Sim adv) ≤ hashChainBaseBound 79 Qh := by
    have hW := (pins80Construction C y0 y1).simReduction_within pins80Sim adv Qh 0 hQh pins80_simBudget
    have hle := hashChain_baseBound_le pins80_bucketSpan_pos (fun _ _ _ => true) pins80Adm
      (by decide) (Qh + 0) _ hW
    rw [Nat.add_zero] at hle
    exact hle
  have hB2 : Malleable.advantage (pins80Construction C y0 y1).base
      ((pins80Construction C y0 y1).botReduction adv) ≤ hashChainBaseBound 79 Qh := by
    change Malleable.advantage pins80Base _ ≤ _
    exact hashChain_baseBound_le pins80_bucketSpan_pos _ _ (by decide) Qh _
      ((pins80Construction C y0 y1).botReduction_within adv Qh hQh)
  rw [card_bitVec256] at hC
  exact hC.trans (by gcongr)

end ConcreteLock

/-! ## 9. Composed Single-RO + Layer-2 Bitcoin Corollaries for `pins-80` (`2×` and Normal) -/

section SingleROBitcoin

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)

/-- Key-independent base construction for `pins-80` used with `verifyWith` and `RO`-derived
    non-`SIGHASH_ALL` checks (its `base`, `search`, and `baseOf` fields do not depend on `y0, y1`). -/
noncomputable def pins80BaseConstruction :
    Construction Pins80In (BitVec 160) Pins80Key Pins80Pk Pins80Sel Pins80Val 13
      Pins80Chal Pins80Payload :=
  pins80Construction C (fun _ _ => 0) (fun _ _ => 0)

/-- Single-RO `pins-80` verifier check: evaluates all non-`SIGHASH_ALL` BIP-143 digests
    (`v ≠ 1`) from the same public random oracle `RO` on the key-dependent vault context
    `ctxOfPk pk` and checks `PQSB.RelaxedAccepts` at `segwitD80` across all 9 gates. -/
noncomputable def pins80CheckRO {M : Type} {maxLen : Nat}
    (ctxOfPk : Pins80Pk → Bip143VaultContext 10)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (RO : BoundedBytes maxLen → Bytes32)
    (pk : Pins80Pk) (l : M × (BitVec 256 × BitVec 32))
    (z : Pins80Chal) (g : Pins80Payload) : Bool := by
  classical
  exact decide (∀ i : Fin 9,
    PQSB.RelaxedAccepts C (PQSB.segwitD80 i) (g.sVals i)
      (bip143NonAllZModDigest (ctxOfPk pk) (hSigBound pk) RO (toMsg l.1) l.2.1 l.2.2 i.succ)
      (bip143NonAllZModDigest (ctxOfPk pk) (hSigBound pk) RO (toMsg l.1) l.2.1 l.2.2 i.castSucc)
      (z i.succ) (z i.castSucc))

/-- Construction-free form of `pins80_forgerBound` stating the exact variant-forgery bound
    directly in terms of `pins80Base`, `pins80Search`, `pins80BaseOf`, and `pins80Check`. -/
private theorem pins80_forgerBound_check
    (y0 y1 : Fin 9 → Fin 256 → ZMod PQSB.secpQ)
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (H : Pins80In → BitVec 160) (k : Pins80Key) (hk : k ∈ support (pins80Base.keygen H))
    (g₀ : Pins80Payload) (hg₀ : ∃ w, pins80Search H k w = some g₀) :
    Pr{let w ← $ᵗ Pins80Chal}[
      ∃ g, pins80Check C y0 y1 (pins80Base.pk k) w g = true ∧
        pins80Base.verify H (pins80Base.pk k) (pins80BaseOf g).1 (pins80BaseOf g).2 = true ∧
        pins80BaseOf g ∈ pins80Base.mall H (pins80Base.pk k)
          (fun i => some ((pins80BaseOf g₀).1 i, (pins80BaseOf g₀).2 i))] ≤
      pins80Alpha := by
  have hk' : GeneratedKey (pins80Construction C y0 y1) H k := by
    unfold GeneratedKey pins80Construction; dsimp only; exact hk
  have hg₀' : ∃ w, (pins80Construction C y0 y1).search H k w = some g₀ := by
    unfold pins80Construction; dsimp only; exact hg₀
  have hfb := pins80_forgerBound C y0 y1 hr hc H k hk' g₀ hg₀'
  unfold pins80Construction Construction.full at hfb
  dsimp only at hfb
  exact hfb

/-- `pins80CheckRO` coincides with `pins80Check` instantiated at the `RO`-computed non-`SIGHASH_ALL`
    digest tables `(y0, y1)`. -/
private theorem pins80CheckRO_eq_pins80Check {M : Type} {maxLen : Nat}
    (ctxOfPk : Pins80Pk → Bip143VaultContext 10)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (RO : BoundedBytes maxLen → Bytes32)
    (pk : Pins80Pk) (l : M × (BitVec 256 × BitVec 32))
    (z : Pins80Chal) (g : Pins80Payload) :
    pins80CheckRO C ctxOfPk hSigBound toMsg RO pk l z g =
      pins80Check C
        (fun i => bip143NonAllZModDigest (ctxOfPk pk) (hSigBound pk) RO (toMsg l.1) l.2.1 l.2.2 i.succ)
        (fun i => bip143NonAllZModDigest (ctxOfPk pk) (hSigBound pk) RO (toMsg l.1) l.2.1 l.2.2 i.castSucc)
        pk z g := by
  classical
  unfold pins80CheckRO pins80Check
  rfl

/-- Key-dependent two-level single-RO domain for `pins-80` (`d = 10` BIP-143 suffixes). -/
def pins80TwoLevelDom {M : Type} {maxLen : Nat}
    (ctxOfPk : Pins80Pk → Bip143VaultContext 10)
    (hKdfBound : 59 ≤ maxLen)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (pk : Pins80Pk) :
    SingleRODomain M (BitVec 256) (BitVec 32) Bytes32 UInt64 (BoundedBytes maxLen) 10 :=
  (bip143TwoLevelDomain (ctxOfPk pk) hKdfBound (hSigBound pk)).comapMsg toMsg

/-- Key-dependent Normal (`fresh`) single-RO domain for `pins-80` (`d = 10` BIP-143 suffixes). -/
def pins80FreshDom {M : Type} {maxLen : Nat}
    (ctxOfPk : Pins80Pk → Bip143VaultContext 10)
    (hKdfBound : 40 ≤ maxLen)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (pk : Pins80Pk) :
    SingleROFreshDomain M (BitVec 256) (BitVec 32) Bytes32 UInt64 (BoundedBytes maxLen) 10 :=
  (bip143FreshDomain (ctxOfPk pk) hKdfBound (hSigBound pk)).comapMsg toMsg

/-- Generic single-RO two-level bound for `pins-80` at any epoch-width certificate `(B, C_K)`. -/
private theorem unforgeable_twoLevel_pins80_singleRO_of_ratio
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (ctxOfPk : Pins80Pk → Bip143VaultContext 10)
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
    (hratio : EpochRatioBound (pins80BaseConstruction C) B CK)
    (budget : Layer2Budget)
    (adv : SingleROAdversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256) (BitVec 32)
      Pins80Payload (BoundedBytes maxLen))
    (hb : SingleROBudgetOK (pins80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg) adv budget) :
    let nOut := budget.qOut + E_ep + 1
    let nSig := budget.qSig + 10 * sched.totalTries + 10
    advSingleROTwoLevel (pins80BaseConstruction C)
        (pins80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg)
        secp256k1ZModReduction
        (pins80CheckRO C ctxOfPk hSigBound toMsg)
        changedMessageRule BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      CK * pins80Gamma * hashChainBaseBound 79 budget.qH +
      hashChainBaseBound 79 budget.qH +
      saltError budget.qSig E_ep (2 ^ 256) + (budget.qSig + 1) * pins80Alpha +
      (budget.qKdf : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) := by
  let dom := pins80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg
  let checkPart : (BoundedBytes maxLen → Bytes32) → (BoundedBytes maxLen → Bytes32) →
      Pins80Pk → M × (BitVec 256 × BitVec 32) → Pins80Chal → Pins80Payload → Bool :=
    fun Haux Hout pk l z g =>
      pins80CheckRO C ctxOfPk hSigBound toMsg
        (glueRO (dom pk) (fun _ => 0) (fun _ => 0) (fun _ _ => 0) Hout (fun _ => 0) Haux) pk l z g
  have hcheck : ∀ pk, (dom pk).RoleDisjoint →
      ∀ HkdfSalt HkdfMask HmaskTail Hout Hsig Haux l z g,
        pins80CheckRO C ctxOfPk hSigBound toMsg
          (glueRO (dom pk) HkdfSalt HkdfMask HmaskTail Hout Hsig Haux) pk l z g =
        checkPart Haux Hout pk l z g := by
    intro pk _ HkdfSalt HkdfMask HmaskTail Hout Hsig Haux ⟨m, s, lt⟩ z g
    classical
    dsimp only [checkPart]
    unfold pins80CheckRO
    simp only [decide_eq_decide]
    refine forall_congr' fun i => relaxedAccepts_congr_nonAll C (PQSB.segwitD80 i) (g.sVals i) _ _ _ _ _ _ ?_ ?_
    · intro v hv
      exact bip143NonAllZModDigest_glueRO_comap_indep (ctxOfPk pk) hKdfBound (hSigBound pk)
        (hseq pk) (hht pk) toMsg m (hmSpk m) s lt i.succ v hv
        HkdfSalt (fun _ => 0) HkdfMask (fun _ => 0) HmaskTail (fun _ _ => 0) Hout Hsig (fun _ => 0) Haux
    · intro v hv
      exact bip143NonAllZModDigest_glueRO_comap_indep (ctxOfPk pk) hKdfBound (hSigBound pk)
        (hseq pk) (hht pk) toMsg m (hmSpk m) s lt i.castSucc v hv
        HkdfSalt (fun _ => 0) HkdfMask (fun _ => 0) HmaskTail (fun _ _ => 0) Hout Hsig (fun _ => 0) Haux
  have hα : ∀ Haux Hout, ForgerBoundLOnKeygen (pins80BaseConstruction C) (checkPart Haux Hout) pins80Alpha := by
    intro Haux Hout H k hk l g₀ hg₀
    let RO₀ := glueRO (dom (pins80Base.pk k)) (fun _ => 0) (fun _ => 0) (fun _ _ => 0) Hout (fun _ => 0) Haux
    let y0 : Fin 9 → Fin 256 → ZMod PQSB.secpQ := fun i =>
      bip143NonAllZModDigest (ctxOfPk (pins80Base.pk k)) (hSigBound _) RO₀ (toMsg l.1) l.2.1 l.2.2 i.succ
    let y1 : Fin 9 → Fin 256 → ZMod PQSB.secpQ := fun i =>
      bip143NonAllZModDigest (ctxOfPk (pins80Base.pk k)) (hSigBound _) RO₀ (toMsg l.1) l.2.1 l.2.2 i.castSucc
    have hchk : ∀ w g, checkPart Haux Hout (pins80Base.pk k) l w g =
        pins80Check C y0 y1 (pins80Base.pk k) w g :=
      fun w g => pins80CheckRO_eq_pins80Check C ctxOfPk hSigBound toMsg RO₀ (pins80Base.pk k) l w g
    unfold GeneratedKey at hk
    unfold pins80BaseConstruction pins80Construction at hk hg₀ ⊢
    unfold Construction.full
    dsimp only at hk hg₀ ⊢
    have hfb := pins80_forgerBound_check C y0 y1 hr hc H k hk g₀ hg₀
    refine (le_of_eq ?_).trans hfb
    exact prEvent_iff _ _ _ fun w => exists_congr fun g => by rw [hchk w g]
  have hdisj : ∀ pk, (dom pk).RoleDisjoint := fun pk =>
    SingleRODomain.comapMsg_roleDisjoint _ toMsg
      (bip143TwoLevelDomain_roleDisjoint (ctxOfPk pk) hKdfBound (hSigBound pk) (hseq pk))
  have hoverlap : prRoleOverlap (pins80BaseConstruction C) dom = 0 :=
    prRoleOverlap_eq_zero_of_forall (pins80BaseConstruction C) dom hdisj
  have hmain := unforgeable_twoLevel_singleRO (pins80BaseConstruction C) dom secp256k1ZModReduction
    (pins80CheckRO C ctxOfPk hSigBound toMsg) checkPart hcheck
    BitVec.xor sched B (kdfIdxUInt64 hE) pins80Sim pins80Alpha pins80Gamma
    CK (hashChainBaseBound 79) 0 budget adv
    bitVecXor_isMaskAction hsched hα
    (pins80_simulatable C (fun _ _ => 0) (fun _ _ => 0))
    hratio
    (fun q B_adv hB => hashChain_baseBound_le pins80_bucketSpan_pos _ _ (by decide) q B_adv hB)
    pins80_simBudget hb
  simpa only [Nat.add_zero, card_bitVec256, card_bytes32_eq, secp256k1ZModReduction_bias,
    hoverlap, add_zero] using hmain

/-- **Single-RO Theorem for `pins-80` Two-Level (`2×`) at `B = 2^32`:**
    SHA-256d is modelled as a random oracle.

    Composes the unified single-RO cross-role partition (`SingleRO.lean`), `layer2_fixed_bound_gen`
    with `secp256k1ZModReduction`, literal key-dependent BIP-143 serialization (`d = 10`),
    `RO`-derived non-`SIGHASH_ALL` digests, and the Layer-1 `pins-80` security theorem.
    Zero cross-role overlap (`prRoleOverlap = 0`) is proved from final sequence (`0xffffffff`)
    and the fixed KDF/BIP-143 byte layouts. -/
theorem unforgeable_twoLevel_pins80_singleRO
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (ctxOfPk : Pins80Pk → Bip143VaultContext 10)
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
    (adv : SingleROAdversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256) (BitVec 32)
      Pins80Payload (BoundedBytes maxLen))
    (hb : SingleROBudgetOK (pins80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg) adv budget) :
    let nOut := budget.qOut + E_ep + 1
    let nSig := budget.qSig + 10 * sched.totalTries + 10
    advSingleROTwoLevel (pins80BaseConstruction C)
        (pins80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg)
        secp256k1ZModReduction
        (pins80CheckRO C ctxOfPk hSigBound toMsg)
        changedMessageRule BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((1729 : ℝ≥0∞) / 1000) * pins80Gamma * hashChainBaseBound 79 budget.qH +
      hashChainBaseBound 79 budget.qH +
      saltError budget.qSig E_ep (2 ^ 256) + (budget.qSig + 1) * pins80Alpha +
      (budget.qKdf : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) :=
  unforgeable_twoLevel_pins80_singleRO_of_ratio C hr hc ctxOfPk hKdfBound hSigBound hseq hht
    toMsg hmSpk hE sched (2 ^ 32) ((1729 : ℝ≥0∞) / 1000) hsched
    (pins80_epochRatioBound_B32 C (fun _ _ => 0) (fun _ _ => 0)) budget adv hb

/-- **Legacy Single-RO Bitcoin Corollary for `pins-80` Two-Level (`2×`) at `B = 2^32`:**
    SHA-256d is modelled as a single random oracle lookup. -/
theorem unforgeable_twoLevel_pins80_singleRO_bitcoin
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (ctxOfPk : Pins80Pk → Bip143VaultContext 10)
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
    (adv : SingleROAdversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256) (BitVec 32)
      Pins80Payload (BoundedBytes maxLen))
    (hb : SingleROBudgetOK (pins80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg) adv budget)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSingleROTwoLevel (pins80BaseConstruction C)
        (pins80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg)
        secp256k1ZModReduction
        (pins80CheckRO C ctxOfPk hSigBound toMsg)
        changedMessageRule BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := budget.qOut + E_ep + 1
    let nSig := budget.qSig + 10 * sched.totalTries + 10
    realForgeProb ≤
      ((1729 : ℝ≥0∞) / 1000) * pins80Gamma * hashChainBaseBound 79 budget.qH +
      hashChainBaseBound 79 budget.qH +
      saltError budget.qSig E_ep (2 ^ 256) + (budget.qSig + 1) * pins80Alpha +
      (budget.qKdf : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_pins80_singleRO C hr hc ctxOfPk hKdfBound hSigBound hseq hht
      toMsg hmSpk hE sched hsched budget adv hb
    gcongr)

/-- **Legacy Single-RO Bitcoin Corollary for `pins-80` Two-Level (`2×`) at `B = 2^28`:**
    SHA-256d is modelled as a single random oracle lookup. -/
theorem unforgeable_twoLevel_pins80_singleRO_bitcoin_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (ctxOfPk : Pins80Pk → Bip143VaultContext 10)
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
    (adv : SingleROAdversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256) (BitVec 32)
      Pins80Payload (BoundedBytes maxLen))
    (hb : SingleROBudgetOK (pins80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg) adv budget)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSingleROTwoLevel (pins80BaseConstruction C)
        (pins80TwoLevelDom ctxOfPk hKdfBound hSigBound toMsg)
        secp256k1ZModReduction
        (pins80CheckRO C ctxOfPk hSigBound toMsg)
        changedMessageRule BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := budget.qOut + E_ep + 1
    let nSig := budget.qSig + 10 * sched.totalTries + 10
    realForgeProb ≤
      ((103851 : ℝ≥0∞) / 100000) * pins80Gamma * hashChainBaseBound 79 budget.qH +
      hashChainBaseBound 79 budget.qH +
      saltError budget.qSig E_ep (2 ^ 256) + (budget.qSig + 1) * pins80Alpha +
      (budget.qKdf : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_pins80_singleRO_of_ratio C hr hc ctxOfPk hKdfBound hSigBound
      hseq hht toMsg hmSpk hE sched (2 ^ 28) ((103851 : ℝ≥0∞) / 100000) hsched
      (pins80_epochRatioBound_B28 C (fun _ _ => 0) (fun _ _ => 0)) budget adv hb
    gcongr)

/-- **Single-RO Theorem for `pins-80` Normal (`fresh`) Mode:**
    SHA-256d is modelled as a random oracle.

    Rests on the exact same single public random oracle model as
    `unforgeable_twoLevel_pins80_singleRO`, with `C = 1` (no epoch-ratio factor) and
    `T` tries (fixing `nLockTime = lt₀`). -/
theorem unforgeable_fresh_pins80_singleRO
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (ctxOfPk : Pins80Pk → Bip143VaultContext 10)
    (hKdfBound : 40 ≤ maxLen)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (hseq : ∀ pk, ((ctxOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hht : ∀ pk, (ctxOfPk pk).hashType = 1)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (budget : Layer2Budget)
    (adv : SingleROAdversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256) (BitVec 32)
      Pins80Payload (BoundedBytes maxLen))
    (hb : SingleROFreshBudgetOK (pins80FreshDom ctxOfPk hKdfBound hSigBound toMsg) adv budget) :
    let nOut := budget.qOut + T + 1
    let nSig := budget.qSig + 10 * T + 10
    advSingleROFresh (pins80BaseConstruction C)
        (pins80FreshDom ctxOfPk hKdfBound hSigBound toMsg)
        secp256k1ZModReduction
        (pins80CheckRO C ctxOfPk hSigBound toMsg)
        changedMessageRule (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv ≤
      pins80Gamma * hashChainBaseBound 79 budget.qH +
      hashChainBaseBound 79 budget.qH +
      saltError budget.qSig T (2 ^ 256) + (budget.qSig + 1) * pins80Alpha +
      (budget.qKdf : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) := by
  let dom := pins80FreshDom ctxOfPk hKdfBound hSigBound toMsg
  let checkPart : (BoundedBytes maxLen → Bytes32) → (BoundedBytes maxLen → Bytes32) →
      Pins80Pk → M × (BitVec 256 × BitVec 32) → Pins80Chal → Pins80Payload → Bool :=
    fun Haux Hout pk l z g =>
      pins80CheckRO C ctxOfPk hSigBound toMsg
        (glueROFresh (dom pk) (fun _ => 0) Hout (fun _ => 0) Haux) pk l z g
  have hcheck : ∀ pk, (dom pk).RoleDisjoint →
      ∀ Hkdf Hout Hsig Haux l z g,
        pins80CheckRO C ctxOfPk hSigBound toMsg
          (glueROFresh (dom pk) Hkdf Hout Hsig Haux) pk l z g =
        checkPart Haux Hout pk l z g := by
    intro pk _ Hkdf Hout Hsig Haux ⟨m, s, lt⟩ z g
    classical
    dsimp only [checkPart]
    unfold pins80CheckRO
    simp only [decide_eq_decide]
    refine forall_congr' fun i => relaxedAccepts_congr_nonAll C (PQSB.segwitD80 i) (g.sVals i) _ _ _ _ _ _ ?_ ?_
    · intro v hv
      exact bip143NonAllZModDigest_glueROFresh_comap_indep (ctxOfPk pk) hKdfBound (hSigBound pk)
        (hseq pk) (hht pk) toMsg m (hmSpk m) s lt i.succ v hv
        Hkdf (fun _ => 0) Hout Hsig (fun _ => 0) Haux
    · intro v hv
      exact bip143NonAllZModDigest_glueROFresh_comap_indep (ctxOfPk pk) hKdfBound (hSigBound pk)
        (hseq pk) (hht pk) toMsg m (hmSpk m) s lt i.castSucc v hv
        Hkdf (fun _ => 0) Hout Hsig (fun _ => 0) Haux
  have hα : ∀ Haux Hout, ForgerBoundLOnKeygen (pins80BaseConstruction C) (checkPart Haux Hout) pins80Alpha := by
    intro Haux Hout H k hk l g₀ hg₀
    let RO₀ := glueROFresh (dom (pins80Base.pk k)) (fun _ => 0) Hout (fun _ => 0) Haux
    let y0 : Fin 9 → Fin 256 → ZMod PQSB.secpQ := fun i =>
      bip143NonAllZModDigest (ctxOfPk (pins80Base.pk k)) (hSigBound _) RO₀ (toMsg l.1) l.2.1 l.2.2 i.succ
    let y1 : Fin 9 → Fin 256 → ZMod PQSB.secpQ := fun i =>
      bip143NonAllZModDigest (ctxOfPk (pins80Base.pk k)) (hSigBound _) RO₀ (toMsg l.1) l.2.1 l.2.2 i.castSucc
    have hchk : ∀ w g, checkPart Haux Hout (pins80Base.pk k) l w g =
        pins80Check C y0 y1 (pins80Base.pk k) w g :=
      fun w g => pins80CheckRO_eq_pins80Check C ctxOfPk hSigBound toMsg RO₀ (pins80Base.pk k) l w g
    unfold GeneratedKey at hk
    unfold pins80BaseConstruction pins80Construction at hk hg₀ ⊢
    unfold Construction.full
    dsimp only at hk hg₀ ⊢
    have hfb := pins80_forgerBound_check C y0 y1 hr hc H k hk g₀ hg₀
    refine (le_of_eq ?_).trans hfb
    exact prEvent_iff _ _ _ fun w => exists_congr fun g => by rw [hchk w g]
  have hdisj : ∀ pk, (dom pk).RoleDisjoint := fun pk =>
    SingleROFreshDomain.comapMsg_roleDisjoint _ toMsg
      (bip143FreshDomain_roleDisjoint (ctxOfPk pk) hKdfBound (hSigBound pk) (hseq pk))
  have hoverlap : prFreshRoleOverlap (pins80BaseConstruction C) dom = 0 :=
    prFreshRoleOverlap_eq_zero_of_forall (pins80BaseConstruction C) dom hdisj
  have hmain := unforgeable_fresh_singleRO (pins80BaseConstruction C) dom secp256k1ZModReduction
    (pins80CheckRO C ctxOfPk hSigBound toMsg) checkPart hcheck
    (freshLabelAt lt₀) (kdfIdxUInt64 hT) pins80Sim pins80Alpha pins80Gamma
    (hashChainBaseBound 79) 0 budget adv hα
    (pins80_simulatable C (fun _ _ => 0) (fun _ _ => 0))
    (fun q B_adv hB => hashChain_baseBound_le pins80_bucketSpan_pos _ _ (by decide) q B_adv hB)
    pins80_simBudget hb
  simpa only [Nat.add_zero, card_bitVec256, card_bytes32_eq, secp256k1ZModReduction_bias,
    hoverlap, add_zero] using hmain

/-- **Legacy Single-RO Bitcoin Corollary for `pins-80` Normal (`fresh`) Mode:**
    SHA-256d is modelled as a single random oracle lookup. -/
theorem unforgeable_fresh_pins80_singleRO_bitcoin
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (ctxOfPk : Pins80Pk → Bip143VaultContext 10)
    (hKdfBound : 40 ≤ maxLen)
    (hSigBound : ∀ pk x, (bip143EncodeSig (ctxOfPk pk) x).length ≤ maxLen)
    (hseq : ∀ pk, ((ctxOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hht : ∀ pk, (ctxOfPk pk).hashType = 1)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (budget : Layer2Budget)
    (adv : SingleROAdversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256) (BitVec 32)
      Pins80Payload (BoundedBytes maxLen))
    (hb : SingleROFreshBudgetOK (pins80FreshDom ctxOfPk hKdfBound hSigBound toMsg) adv budget)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSingleROFresh (pins80BaseConstruction C)
        (pins80FreshDom ctxOfPk hKdfBound hSigBound toMsg)
        secp256k1ZModReduction
        (pins80CheckRO C ctxOfPk hSigBound toMsg)
        changedMessageRule (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv)) :
    let nOut := budget.qOut + T + 1
    let nSig := budget.qSig + 10 * T + 10
    realForgeProb ≤
      pins80Gamma * hashChainBaseBound 79 budget.qH +
      hashChainBaseBound 79 budget.qH +
      saltError budget.qSig T (2 ^ 256) + (budget.qSig + 1) * pins80Alpha +
      (budget.qKdf : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + budget.qSig * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_fresh_pins80_singleRO C hr hc ctxOfPk hKdfBound hSigBound hseq hht
      toMsg hmSpk lt₀ hT budget adv hb
    gcongr)

end SingleROBitcoin

/-! ## 10. Public SHA-256 ROM + End-to-End Bitcoin Corollaries for `pins-80` (`2×` and Normal) -/

section Sha256ROBitcoin

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)

/-- Non-`SIGHASH_ALL` verifier check for `pins-80` parameterized by a raw 256-bit digest table
    `f : Fin 10 → Fin 256 → Fin (2 ^ 256)`, reducing every entry modulo `secpQ`. -/
noncomputable def pins80CheckOfNonAll (f : Fin 10 → Fin 256 → Fin (2 ^ 256))
    (pk : Pins80Pk) (z : Pins80Chal) (g : Pins80Payload) : Bool :=
  pins80Check C
    (fun i v => secp256k1ZModReduction.reduce (f i.succ v))
    (fun i v => secp256k1ZModReduction.reduce (f i.castSucc v))
    pk z g

private theorem pins80CheckOfNonAll_nonAllOnly
    (f₁ f₂ : Fin 10 → Fin 256 → Fin (2 ^ 256)) (pk : Pins80Pk) (z : Pins80Chal) (g : Pins80Payload)
    (h : ∀ i v, v ≠ 1 → f₁ i v = f₂ i v) :
    pins80CheckOfNonAll C f₁ pk z g = pins80CheckOfNonAll C f₂ pk z g := by
  classical
  unfold pins80CheckOfNonAll pins80Check
  simp only [decide_eq_decide]
  refine forall_congr' fun i =>
    relaxedAccepts_congr_nonAll C (PQSB.segwitD80 i) (g.sVals i) _ _ _ _ _ _ ?_ ?_
  · intro v hv; exact congrArg secp256k1ZModReduction.reduce (h i.succ v hv)
  · intro v hv; exact congrArg secp256k1ZModReduction.reduce (h i.castSucc v hv)

private theorem pins80CheckOfNonAll_forgerBound {M : Type}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (f : Fin 10 → Fin 256 → Fin (2 ^ 256)) :
    ForgerBoundLOnKeygen (pins80BaseConstruction C)
      (fun pk (_ : M × (BitVec 256 × BitVec 32)) z g => pins80CheckOfNonAll C f pk z g)
      pins80Alpha := by
  intro H k hk _ g₀ hg₀
  unfold GeneratedKey at hk
  unfold pins80BaseConstruction pins80Construction at hk hg₀ ⊢
  unfold Construction.full
  dsimp only [pins80CheckOfNonAll] at hk hg₀ ⊢
  exact pins80_forgerBound_check C
    (fun i v => secp256k1ZModReduction.reduce (f i.succ v))
    (fun i v => secp256k1ZModReduction.reduce (f i.castSucc v)) hr hc H k hk g₀ hg₀

/-- Generic public SHA-256 ROM two-level bound for `pins-80` at any epoch-width certificate
    `(B, CK)`. -/
private theorem unforgeable_twoLevel_pins80_sha256RO_of_ratio
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Pins80Pk → Bip143VaultSpec 10)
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
    (hratio : EpochRatioBound (pins80BaseConstruction C) B CK)
    (qH qR : Nat)
    (adv : SingleROAdversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256) (BitVec 32)
      Pins80Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    advSha256TwoLevel (pins80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (pins80CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      CK * pins80Gamma * hashChainBaseBound 79 qH +
      hashChainBaseBound 79 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * pins80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  have hmain := unforgeable_twoLevel_sha256RO (pins80BaseConstruction C) hKdfBound specOfPk
    hht hseq hSigBound toMsg hmSpk secp256k1ZModReduction (pins80CheckOfNonAll C)
    (pins80CheckOfNonAll_nonAllOnly C) BitVec.xor sched B (kdfIdxUInt64 hE)
    pins80Sim pins80Alpha pins80Gamma CK (hashChainBaseBound 79) 0 qH qR adv
    bitVecXor_isMaskAction hsched (pins80CheckOfNonAll_forgerBound C hr hc)
    (pins80_simulatable C (fun _ _ => 0) (fun _ _ => 0)) hratio
    (fun q B_adv hB => hashChain_baseBound_le pins80_bucketSpan_pos _ _ (by decide) q B_adv hB)
    pins80_simBudget hb
  simpa only [Nat.add_zero, secp256k1ZModReduction_bias] using hmain

/-- **Public SHA-256 ROM Theorem for `pins-80` Two-Level (`2×`) at `B = 2^32`:**
    Models public SHA-256 itself as a single random oracle `R` over byte strings (`Bytes32` output):
    single `R(p)` for the two-level KDF, double `R(R(p))` for `hashPrevouts`, `hashSequence`,
    `hashOutputs`, and every ALL and non-ALL BIP-143 sighash, with explicit total query budget
    `(qH, qR)` and explicit stage-1 inner-digest collision and unrevealed-inner-digest terms. -/
theorem unforgeable_twoLevel_pins80_sha256RO
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Pins80Pk → Bip143VaultSpec 10)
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
    (adv : SingleROAdversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256) (BitVec 32)
      Pins80Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    advSha256TwoLevel (pins80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (pins80CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((1729 : ℝ≥0∞) / 1000) * pins80Gamma * hashChainBaseBound 79 qH +
      hashChainBaseBound 79 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * pins80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_pins80_sha256RO_of_ratio C hr hc hKdfBound specOfPk hht hseq hSigBound
    toMsg hmSpk hE sched (2 ^ 32) ((1729 : ℝ≥0∞) / 1000) hsched
    (pins80_epochRatioBound_B32 C (fun _ _ => 0) (fun _ _ => 0)) qH qR adv hb

/-- **Public SHA-256 ROM Theorem for `pins-80` Two-Level (`2×`) at `B = 2^28`:**
    Models public SHA-256 itself as a single random oracle `R`. -/
theorem unforgeable_twoLevel_pins80_sha256RO_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Pins80Pk → Bip143VaultSpec 10)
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
    (adv : SingleROAdversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256) (BitVec 32)
      Pins80Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    advSha256TwoLevel (pins80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (pins80CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((103851 : ℝ≥0∞) / 100000) * pins80Gamma * hashChainBaseBound 79 qH +
      hashChainBaseBound 79 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * pins80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_pins80_sha256RO_of_ratio C hr hc hKdfBound specOfPk hht hseq hSigBound
    toMsg hmSpk hE sched (2 ^ 28) ((103851 : ℝ≥0∞) / 100000) hsched
    (pins80_epochRatioBound_B28 C (fun _ _ => 0) (fun _ _ => 0)) qH qR adv hb

/-- **Headline End-to-End Bitcoin Corollary for `pins-80` Two-Level (`2×`) at `B = 2^32`:**
    Models public SHA-256 itself as a single random oracle `R` (single `R` for KDF, double
    `R(R(·))` for every BIP-143 hash including `hashPrevouts` and `hashSequence`), composed with
    `BitcoinRefinementAssumptions`. -/
theorem unforgeable_twoLevel_pins80_bitcoin
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Pins80Pk → Bip143VaultSpec 10)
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
    (adv : SingleROAdversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256) (BitVec 32)
      Pins80Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (pins80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (pins80CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    realForgeProb ≤
      ((1729 : ℝ≥0∞) / 1000) * pins80Gamma * hashChainBaseBound 79 qH +
      hashChainBaseBound 79 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * pins80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_pins80_sha256RO C hr hc hKdfBound specOfPk hht hseq hSigBound
      toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

/-- **Headline End-to-End Bitcoin Corollary for `pins-80` Two-Level (`2×`) at `B = 2^28`:**
    Models public SHA-256 itself as a single random oracle `R`. -/
theorem unforgeable_twoLevel_pins80_bitcoin_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Pins80Pk → Bip143VaultSpec 10)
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
    (adv : SingleROAdversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256) (BitVec 32)
      Pins80Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (pins80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (pins80CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    realForgeProb ≤
      ((103851 : ℝ≥0∞) / 100000) * pins80Gamma * hashChainBaseBound 79 qH +
      hashChainBaseBound 79 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * pins80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_pins80_sha256RO_B28 C hr hc hKdfBound specOfPk hht hseq hSigBound
      toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

/-- **Public SHA-256 ROM Theorem for `pins-80` Normal (`fresh`) Mode:**
    Rests on the exact same public SHA-256 primitive model as
    `unforgeable_twoLevel_pins80_sha256RO`, with `C = 1` (no epoch-ratio factor) and `T` tries
    at fixed `nLockTime = lt₀`. -/
theorem unforgeable_fresh_pins80_sha256RO
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : Pins80Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256) (BitVec 32)
      Pins80Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    advSha256Fresh (pins80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (pins80CheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv ≤
      pins80Gamma * hashChainBaseBound 79 qH +
      hashChainBaseBound 79 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * pins80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  have hmain := unforgeable_fresh_sha256RO (pins80BaseConstruction C) hKdfBound specOfPk
    hht hseq hSigBound toMsg hmSpk secp256k1ZModReduction (pins80CheckOfNonAll C)
    (pins80CheckOfNonAll_nonAllOnly C) (freshLabelAt lt₀) (kdfIdxUInt64 hT)
    pins80Sim pins80Alpha pins80Gamma (hashChainBaseBound 79) 0 qH qR adv
    (pins80CheckOfNonAll_forgerBound C hr hc)
    (pins80_simulatable C (fun _ _ => 0) (fun _ _ => 0))
    (fun q B_adv hB => hashChain_baseBound_le pins80_bucketSpan_pos _ _ (by decide) q B_adv hB)
    pins80_simBudget hb
  simpa only [Nat.add_zero, secp256k1ZModReduction_bias] using hmain

/-- **Headline End-to-End Bitcoin Corollary for `pins-80` Normal (`fresh`) Mode:**
    Rests on the identical public SHA-256 random-oracle primitive model as
    `unforgeable_twoLevel_pins80_bitcoin` and `unforgeable_twoLevel_pins80_bitcoin_B28`,
    enabling a direct line-by-line Normal vs `2×` comparison. -/
theorem unforgeable_fresh_pins80_bitcoin
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : Pins80Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary Pins80In (BitVec 160) Pins80Pk M (BitVec 256) (BitVec 32)
      Pins80Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256Fresh (pins80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (pins80CheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv)) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    realForgeProb ≤
      pins80Gamma * hashChainBaseBound 79 qH +
      hashChainBaseBound 79 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * pins80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_fresh_pins80_sha256RO C hr hc hKdfBound specOfPk hht hseq hSigBound
      toMsg hmSpk lt₀ hT qH qR adv hb
    gcongr)

end Sha256ROBitcoin

/-! ## 11. Concrete Changed-Payment Experiment & Witness-to-`verifyWith` Refinement (`pins-80`) -/

section ConcreteBitcoin

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)

/-- Default dummy payload used only when concrete witness extraction returns `none`. -/
def pins80DefaultPayload : Pins80Payload where
  es := fun _ => 0
  ts := fun _ => 0
  sVals := fun _ => 0
  tVals := fun _ => 0

/-- Deterministic, zero-oracle-query witness-to-payload extractor for `pins-80`.
    Replays `segwitPoolRunDepth 79 4 w 9` on the witness depth items, parses each gate opening's
    DER scalar from `witH 9 4 w i`, and decodes each 20-byte pin tag `witTag 9 4 w j`. -/
def pins80ExtractPayload (w : List ByteArray) : Option Pins80Payload :=
  match PQSB.Script.segwitPoolRunDepth 79 4 w 9 with
  | none => none
  | some (esL, tsL, _) =>
    if hlen : esL.length = 9 ∧ tsL.length = 4 then
      let sOpt : Fin 9 → Option (ZMod PQSB.secpQ) := fun i =>
        match PQSB.Script.parseStrictDER (PQSB.Script.witH 9 4 w i) with
        | some (_, sH, _) => some (sH : ZMod PQSB.secpQ)
        | none => none
      if hs : ∀ i : Fin 9, (sOpt i).isSome then
        some
          { es := fun i => esL[i.val]'(by omega)
            ts := fun j => tsL[j.val]'(by omega)
            sVals := fun i => (sOpt i).get (hs i)
            tVals := fun j => byteArrayToBitVec160 (PQSB.Script.witTag 9 4 w j) }
      else none
    else none

/-- Witness-level `HASH160`/`RIPEMD160` consistency predicate for `pins-80` linking the Bitcoin
    Script hash ops on the concrete witness openings to the two-link `HashChain` oracle `H`.
    Notably, this does **not** assume `SegwitOpeningBound` (`c.es i ∈ G`, `c.tags j ∈ Tg`, or
    `sH = sTable (c.es i)`): any scalar/tag opening consistent with `H` is accepted, and
    preimage/collision resistance is proved by `hashChainBaseBound 79`. -/
def Pins80WitnessHashChainOK (ops : PQSB.Script.CryptoOps)
    (H : Pins80In → BitVec 160) (_pk : Pins80Pk) (w : List ByteArray) : Prop :=
  (∀ i : Fin 9, ∃ rH sH,
    PQSB.Script.parseStrictDER (PQSB.Script.witH 9 4 w i) = some (rH, sH, 1) ∧
    (rH : ZMod PQSB.secpQ) = C.r ∧
    ops.hash160 (PQSB.Script.witH 9 4 w i) =
      bitVec160ToByteArray (H (.inr (0, H (.inl (sH : ZMod PQSB.secpQ)))))) ∧
  (∀ j : Fin 4,
    ops.ripemd160 (PQSB.Script.witTag 9 4 w j) =
      bitVec160ToByteArray (H (.inr (0, byteArrayToBitVec160 (PQSB.Script.witTag 9 4 w j)))))

/-- Concrete P2WSH witness script for `pins-80` generated from `pk` and ordinary pubkey `pubOfPk pk`. -/
def pins80LockScript (pubOfPk : Pins80Pk → ByteArray) (pk : Pins80Pk) : ByteArray :=
  PQSB.Script.segwitPinScript (fun e => bitVec160ToByteArray (pk e)) (pubOfPk pk) PQSB.segwitD80 4

/-- Concrete `OP_CODESEPARATOR` suffixes of `pins80LockScript` (`d = 10`). -/
def pins80CodeAfterSep (pubOfPk : Pins80Pk → ByteArray) (pk : Pins80Pk) (k : Fin 10) : ByteArray :=
  PQSB.Script.segwitCodeAfterSep (fun e => bitVec160ToByteArray (pk e)) (pubOfPk pk) PQSB.segwitD80 4 k

/-- **Concrete Script-to-`verifyWith` Soundness Bridge for `pins-80`:**
    Given only `evalSegwitV0 = true` on `pins80LockScript`, `CryptoSpec`, BIP-143 digest
    agreement with `R`, and `Pins80WitnessHashChainOK`, derives **without** taking `SegwitExtracted`,
    `SegwitOpeningBound`, or manual `(y0, y1, z)` as inputs:
    1. the pure extractor `pins80ExtractPayload w` succeeds with `some g`, and
    2. `g` passes **full `verifyWith`** (both `pins80Base.verify = true` and
       `checkOfNonAllSha256 ... (pins80CheckOfNonAll C) R = true`). -/
theorem pins80_evalSegwit_to_verifyWith {M : Type} {maxLen : Nat}
    (h36 : 36 ≤ maxLen)
    (specOfPk : Pins80Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (pubOfPk : Pins80Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : Pins80In → BitVec 160) (R : BoundedBytes maxLen → Bytes32)
    (pk : Pins80Pk) (m : M) (s : BitVec 256) (lt : BitVec 32) (w : List ByteArray)
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (hacc : PQSB.Script.evalSegwitV0 ops (pins80LockScript pubOfPk pk) w = true)
    (hdig : ∀ (k : Fin 10) (v : Fin 256),
      dig .witnessV0 (pins80CodeAfterSep pubOfPk pk k) v =
        secp256k1ZModReduction.reduce
          (bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
            (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
            R (toMsg m) s lt k v))
    (hhc : Pins80WitnessHashChainOK C ops H pk w) :
    ∃ g, pins80ExtractPayload w = some g ∧
      verifyWith (pins80BaseConstruction C)
        (checkOfNonAllSha256 h36 specOfPk hSigBound toMsg (pins80CheckOfNonAll C) R)
        H (sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R)
        pk m (s, lt) g = true := by
  have hcoms : ∀ j : Fin 79, (bitVec160ToByteArray (pk j)).size = 20 :=
    fun j => bitVec160ToByteArray_size (pk j)
  have hlim : ∀ i : Fin 9, PQSB.segwitD80 i ≤ PQSB.Script.MAX_PUSH := fun i => by
    have := pins80_D_le_59 i; unfold PQSB.Script.MAX_PUSH; omega
  obtain ⟨cert, pool, hext, hdepth⟩ := PQSB.Script.segwit_accept_extract_depth ops C dig decodePt
    hspec (fun e => bitVec160ToByteArray (pk e)) (pubOfPk pk) PQSB.segwitD80 4
    (by decide) (by decide) hcoms (hpub pk) hlim w hacc
  obtain ⟨hhcH, hhcT⟩ := hhc
  have hsVal : ∀ i : Fin 9, ∃ rH sH,
      PQSB.Script.parseStrictDER (PQSB.Script.witH 9 4 w i) = some (rH, sH, 1) ∧
      (rH : ZMod PQSB.secpQ) = C.r ∧
      H (.inr (0, H (.inl (sH : ZMod PQSB.secpQ)))) = pk (cert.es i) := by
    intro i
    obtain ⟨rH, sH, hder, hrH, hhash⟩ := hhcH i
    have hcom := hext.h_commit i
    rw [hhash] at hcom
    exact ⟨rH, sH, hder, hrH, bitVec160ToByteArray_injective hcom⟩
  have htVal : ∀ j : Fin 4,
      H (.inr (0, byteArrayToBitVec160 (PQSB.Script.witTag 9 4 w j))) = pk (cert.tags j) := by
    intro j
    have hcom := hext.tag_commit j
    rw [hhcT j] at hcom
    exact bitVec160ToByteArray_injective hcom
  let g : Pins80Payload :=
    { es := cert.es
      ts := cert.tags
      sVals := fun i => ((hsVal i).choose_spec.choose : ZMod PQSB.secpQ)
      tVals := fun j => byteArrayToBitVec160 (PQSB.Script.witTag 9 4 w j) }
  have hextract : pins80ExtractPayload w = some g := by
    unfold pins80ExtractPayload
    rw [hdepth]
    dsimp only
    have hlen : (List.ofFn cert.es).length = 9 ∧ (List.ofFn cert.tags).length = 4 := by simp
    rw [dite_eq_left hlen]
    have hsSome : ∀ i : Fin 9,
        (match PQSB.Script.parseStrictDER (PQSB.Script.witH 9 4 w i) with
          | some (_, sH, _) => some (sH : ZMod PQSB.secpQ)
          | none => none).isSome = true := by
      intro i
      rw [(hsVal i).choose_spec.choose_spec.1]; rfl
    rw [dite_eq_left hsSome]
    dsimp only [g]
    rw [Option.some.injEq, Pins80Payload.mk.injEq]
    refine ⟨?_, ?_, ?_, rfl⟩
    · funext i; exact List.getElem_ofFn _
    · funext j; exact List.getElem_ofFn _
    · funext i
      have hspeci := (hsVal i).choose_spec.choose_spec.1
      apply Option.some.inj
      rw [Option.some_get]
      conv_lhs => rw [hspeci]
  refine ⟨g, hextract, ?_⟩
  have hbase : pins80Base.verify H pk (pins80BaseOf g).1 (pins80BaseOf g).2 = true := by
    unfold pins80Base HashChain.scheme
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · unfold pins80Adm pins80BaseOf pins80SelOf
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
        have hnk : ¬ (9 + k.val < 9) := by omega
        simp [hnk, g]
      rw [h1, h2]
      exact hext.picks_eq
    · intro idx
      unfold pins80BaseOf pins80SelOf HashChain.checkOpening
      by_cases hi : idx.val < 9
      · simp only [hi, ↓reduceDIte, HashChain.Val.toIn, HashChain.evalIn, HashChain.In.level,
          HashChain.hashTo, decide_eq_true_eq]
        exact (hsVal ⟨idx.val, hi⟩).choose_spec.choose_spec.2.2
      · simp only [hi, ↓reduceDIte, HashChain.Val.toIn, HashChain.evalIn, HashChain.In.level,
          HashChain.hashTo, decide_eq_true_eq]
        exact htVal ⟨idx.val - 9, by omega⟩
  have hchk : checkOfNonAllSha256 h36 specOfPk hSigBound toMsg (pins80CheckOfNonAll C) R pk (m, s, lt)
      (sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R (m, s, lt)) g = true := by
    classical
    unfold checkOfNonAllSha256 pins80CheckOfNonAll pins80Check
    simp only [decide_eq_true_eq]
    intro i
    obtain ⟨A, B, rH, sH, vH, xT, tT, vT, -, -, hpH, -, -, -, -, -, hx0, hxq, ht0, htq, hlen,
      e1, e2, e3, e4⟩ := hext.gate_ecv i
    obtain ⟨hder_i, hr_i, _⟩ := (hsVal i).choose_spec.choose_spec
    have hEq := hpH.symm.trans hder_i
    obtain ⟨hrEq, hsEq, hvEq⟩ : rH = (hsVal i).choose ∧ sH = (hsVal i).choose_spec.choose ∧ vH = 1 := by
      simpa using hEq
    subst hvEq
    have hz : ∀ k : Fin 10, dig .witnessV0 (pins80CodeAfterSep pubOfPk pk k) 1 =
        sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R (m, s, lt) k := fun k => by
      rw [hdig k 1]
      exact bip143NonAllSha256dDigest_one_eq_sha256dChal h36 (specOfPk pk) (hht pk) (hSigBound pk)
        toMsg secp256k1ZModReduction R m s lt k
    have hcode_eq : ∀ k : Fin 10,
        PQSB.Script.segwitCodeAfterSep (fun e => bitVec160ToByteArray (pk e)) (pubOfPk pk) PQSB.segwitD80 4 k =
        pins80CodeAfterSep pubOfPk pk k := fun _ => rfl
    rw [hcode_eq] at e1 e2 e3 e4
    have hr' : (rH : ZMod PQSB.secpQ) = C.r := by rw [hrEq]; exact hr_i
    have hs' : (sH : ZMod PQSB.secpQ) = g.sVals i := by rw [hsEq]
    rw [hz, hr', hs'] at e1 e2
    refine ⟨A, B, xT, tT, vT, hx0, hxq, ht0, htq, hlen, e1, e2, ?_, ?_⟩
    · by_cases hv : vT = 1
      · rw [PQSB.dig, ite_eq_left hv, ← hz, ← hv]; exact e3
      · rw [PQSB.dig, ite_eq_right hv, ← hdig i.castSucc vT]; exact e3
    · by_cases hv : vT = 1
      · rw [PQSB.dig, ite_eq_left hv, ← hz, ← hv]; exact e4
      · rw [PQSB.dig, ite_eq_right hv, ← hdig i.succ vT]; exact e4
  unfold verifyWith pins80BaseConstruction pins80Construction
  simp only [Bool.and_eq_true]
  exact ⟨hbase, hchk⟩

/-- **Concrete End-to-End Changed-Payment Bitcoin Theorem for `pins-80` Two-Level (`2×`) at `B = 2^32`:**
    No free `realForgeProb`, `epsCore`, or `epsImpl`. Bounds the concrete changed-payment
    experiment `realChangedPaymentAdv` directly under the two named obligations
    `BitcoinCoreConsensusObligation` and `RustSignerKeygenObligation`, using the proved
    `pins80_evalSegwit_to_verifyWith` witness bridge and `unforgeable_twoLevel_pins80_sha256RO`. -/
theorem unforgeable_twoLevel_pins80_concrete
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Pins80Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk : Pins80Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 32)
    (realKeygen : (Pins80In → BitVec 160) → ProbComp Pins80Key)
    (realPk : Pins80Key → Pins80Pk)
    (realSign : (Pins80In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Pins80Key → Bytes32 → M →
      Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (Pins80In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Pins80Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : Pins80Pk → M → (BitVec 256 × BitVec 32) → Pins80Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (pins80LockScript pubOfPk) (pins80CodeAfterSep pubOfPk) (Pins80WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation pins80Base.keygen pins80Base.pk
      (sha256TwoLevelModelSign (pins80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary Pins80In (BitVec 160) Pins80Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((1729 : ℝ≥0∞) / 1000) * pins80Gamma * hashChainBaseBound 79 qH +
      hashChainBaseBound 79 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * pins80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  (realChangedPayment_le_sha256TwoLevel C (pins80BaseConstruction C) hKdfBound specOfPk hSigBound
    toMsg secp256k1ZModReduction (pins80CheckOfNonAll C) BitVec.xor sched (kdfIdxUInt64 hE)
    (pins80LockScript pubOfPk) (pins80CodeAfterSep pubOfPk) (Pins80WitnessHashChainOK C)
    realKeygen realPk realSign coreAccepts assembleWitness pins80ExtractPayload pins80DefaultPayload
    hcore himpl
    (fun H R pk m s lt w ops dig decodePt hspec hacc hdig hhc =>
      pins80_evalSegwit_to_verifyWith C (by omega) specOfPk hht hSigBound toMsg pubOfPk hpub
        H R pk m s lt w ops dig decodePt hspec hacc hdig hhc)
    adv).trans
    (unforgeable_twoLevel_pins80_sha256RO C hr hc hKdfBound specOfPk hht hseq hSigBound
      toMsg hmSpk hE sched hsched qH qR _
      (translateConcreteAdv_budget assembleWitness pins80ExtractPayload pins80DefaultPayload adv qH qR hb))

/-- **Concrete End-to-End Changed-Payment Bitcoin Theorem for `pins-80` Two-Level (`2×`) at `B = 2^28`:**
    No free `realForgeProb`, `epsCore`, or `epsImpl`. -/
theorem unforgeable_twoLevel_pins80_concrete_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Pins80Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk : Pins80Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (realKeygen : (Pins80In → BitVec 160) → ProbComp Pins80Key)
    (realPk : Pins80Key → Pins80Pk)
    (realSign : (Pins80In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Pins80Key → Bytes32 → M →
      Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (Pins80In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Pins80Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : Pins80Pk → M → (BitVec 256 × BitVec 32) → Pins80Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (pins80LockScript pubOfPk) (pins80CodeAfterSep pubOfPk) (Pins80WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation pins80Base.keygen pins80Base.pk
      (sha256TwoLevelModelSign (pins80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary Pins80In (BitVec 160) Pins80Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 10 * sched.totalTries + 10
    let nIn := qR + E_ep + 10 * sched.totalTries + 256 * 10 + 4
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((103851 : ℝ≥0∞) / 100000) * pins80Gamma * hashChainBaseBound 79 qH +
      hashChainBaseBound 79 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * pins80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  (realChangedPayment_le_sha256TwoLevel C (pins80BaseConstruction C) hKdfBound specOfPk hSigBound
    toMsg secp256k1ZModReduction (pins80CheckOfNonAll C) BitVec.xor sched (kdfIdxUInt64 hE)
    (pins80LockScript pubOfPk) (pins80CodeAfterSep pubOfPk) (Pins80WitnessHashChainOK C)
    realKeygen realPk realSign coreAccepts assembleWitness pins80ExtractPayload pins80DefaultPayload
    hcore himpl
    (fun H R pk m s lt w ops dig decodePt hspec hacc hdig hhc =>
      pins80_evalSegwit_to_verifyWith C (by omega) specOfPk hht hSigBound toMsg pubOfPk hpub
        H R pk m s lt w ops dig decodePt hspec hacc hdig hhc)
    adv).trans
    (unforgeable_twoLevel_pins80_sha256RO_B28 C hr hc hKdfBound specOfPk hht hseq hSigBound
      toMsg hmSpk hE sched hsched qH qR _
      (translateConcreteAdv_budget assembleWitness pins80ExtractPayload pins80DefaultPayload adv qH qR hb))

/-- **Concrete End-to-End Changed-Payment Bitcoin Theorem for `pins-80` Normal (`fresh`) Mode:**
    Rests on the identical concrete changed-payment experiment, public SHA-256 primitive model,
    and named consensus/implementation obligations as `unforgeable_twoLevel_pins80_concrete` / `_B28`,
    with zero free epsilons. -/
theorem unforgeable_fresh_pins80_concrete
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : Pins80Pk → Bip143VaultSpec 10)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (pubOfPk : Pins80Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (realKeygen : (Pins80In → BitVec 160) → ProbComp Pins80Key)
    (realPk : Pins80Key → Pins80Pk)
    (realSign : (Pins80In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Pins80Key → Bytes32 → M →
      Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (Pins80In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Pins80Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : Pins80Pk → M → (BitVec 256 × BitVec 32) → Pins80Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (pins80LockScript pubOfPk) (pins80CodeAfterSep pubOfPk) (Pins80WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation pins80Base.keygen pins80Base.pk
      (sha256FreshModelSign (pins80BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (freshLabelAt lt₀) (kdfIdxUInt64 hT))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary Pins80In (BitVec 160) Pins80Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 10 * T + 10
    let nIn := qR + T + 10 * T + 256 * 10 + 4
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      pins80Gamma * hashChainBaseBound 79 qH +
      hashChainBaseBound 79 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * pins80Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  (realChangedPayment_le_sha256Fresh C (pins80BaseConstruction C) hKdfBound specOfPk hSigBound
    toMsg secp256k1ZModReduction (pins80CheckOfNonAll C) (freshLabelAt lt₀) (kdfIdxUInt64 hT)
    (pins80LockScript pubOfPk) (pins80CodeAfterSep pubOfPk) (Pins80WitnessHashChainOK C)
    realKeygen realPk realSign coreAccepts assembleWitness pins80ExtractPayload pins80DefaultPayload
    hcore himpl
    (fun H R pk m s lt w ops dig decodePt hspec hacc hdig hhc =>
      pins80_evalSegwit_to_verifyWith C (by omega) specOfPk hht hSigBound toMsg pubOfPk hpub
        H R pk m s lt w ops dig decodePt hspec hacc hdig hhc)
    adv).trans
    (unforgeable_fresh_pins80_sha256RO C hr hc hKdfBound specOfPk hht hseq hSigBound
      toMsg hmSpk lt₀ hT qH qR _
      (translateConcreteAdv_budget assembleWitness pins80ExtractPayload pins80DefaultPayload adv qH qR hb))

end ConcreteBitcoin

end Introspection.Script.TwoLevel.Pins80
