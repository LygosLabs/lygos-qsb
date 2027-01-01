import Introspection.Script.TwoLevel.LockCommon
import Introspection.Script.TwoLevel.Sha256RO
import Introspection.Script.TwoLevel.ConcreteRefinement
import PQSB.DualBank114
import PQSB.Script.TagV2Main

/-! Concrete specialization of the generic two-level signing theorem
    (`Introspection.Script.TwoLevel.Main`), the public SHA-256 ROM reduction (`Sha256RO`), and
    the zero-free-epsilon concrete refinement framework (`ConcreteRefinement`) to Standard Lock v2
    (`tags-80-v2`, `opt-v2-57-58-d5d6`):
    - Dual-bank pool of `N = 114` active commitments per bank (`73` shared + `41` private per
      bank, `155` total commitments in the witnessScript, `OP_IF` = Bank 0 / `OP_ELSE` = Bank 1);
    - `h = 8` star-topology gates `(D_i, D_8)` (`d = 9` BIP-143 sighash suffixes);
    - `c = 4` deferred post-tags (`Opt2212f`), `t = 12` base-signature components (`8` depth-0
      gate openings + `4` depth-1 `SHA256` tag inputs under `HASH160`);
    - Window profile `D = tagV2D80 = tagsV2D80 = [59, 59, 59, 59, 59, 57, 58, 59]`, arrangement
      cutoff `μ = 1`, `hasPrivate 73`, and canonical branch filter `branchIsCanonical 73`.

    ## Security Bounds Proved Unconditionally (zero `sorry`, zero `native_decide`, zero axioms)
    1. **Dual-bank bucketed keygen (`dualBankSpan = bucketSpan 114 / 2 > 2^243`):** partitions
       each of the `114` separated buckets into even offsets (`shared` `0..72` and Bank 0 private
       `73..113`) and odd offsets (Bank 1 private `114..154`), simultaneously guaranteeing
       pairwise-disjoint scalar domains across all `155` commitments (for `HashChain` base
       advantage `hashChainBaseBound155 q`) AND full `IsSeparated 114` (hence distinct low-S
       scalars `s a ≠ ± s b`) on **both** Bank 0 and Bank 1.
    2. **Unconditional per-key success bound (`tags80v2_successProb_le_pMax`):** for *every*
       oracle `H` and *every* key `k`, `successProb ≤ tags80V2RawP < tags80V2PMax`
       (`1509408 / (10^4 · 2^32) < 2^(-24.762)`), using `PQSB.dualBank_tuple_count 73 41`.
    3. **Tight `EpochRatioBound` directly from `PQSB.TwoLevelParams` certificates:**
       - at shipping width `B = 2^24`: `C = 12772 / 10000` (`< 0.354` bits, via
         `PQSB.tags80V2_twoLevel_ratio_valid_B24_le`),
       - at comparison width `B = 2^28`: `C = 8179 / 1000` (`< 3.032` bits, via
         `PQSB.tags80V2_twoLevel_ratio_valid_B28_le`).
    4. **Forger bound (`tags80v2_forgerBound`):** `ForgerBoundOnKeygen` instantiating the
       **unconditional all-16-key** `OP_SIZE OP_PICK` star-topology bound
       `tags80v2Alpha = tagV2AllKeysNum / secpQ^9 < 2^(-79.725)` (via `tagV2AllKeys_target_80`
       and `star_allkeys_tags80v2_secp`, eliminating cross-bank replay via
       `PQSB.dualBank_no_cross_replay_hasPrivate` and forward-hashed openings via
       `PQSB.isTagV2Arrangement_iff_union`). The tighter matched-key constant
       `tags80v2MatchedAlpha = arrNum 1 tagsV2D80Sorted / secpQ^9 < 2^(-79.999)` is also
       certified (`tags80v2MatchedAlpha_bits`); all script-sound headline theorems instantiate
       the honest unconditional all-16-key bound `tags80v2Alpha`.
    5. **Dual-bank search simulator (`tags80v2_simulatable`, `tags80v2_simBudget`):**
       `SimulatableOnKeygen` with `Γ = 2 * secpQ / (secpQ - 16)` (exact factor `2` for dual-bank
       overlap times the exact `1 / (1 - 16/q)` star-topology key-retry factor) and `Qs = 0`.
    6. **Script soundness bridges (`tags80v2_script_soundness_bridge`,
       `tags80v2_evalSegwit_to_verifyWith`):** connect `evalSegwitV0` on `PQSB.Script.tagV2Script`
       (with zero `[64..=73]` DER dead-zone hits) directly to `c.branchIf = bHonest`,
       `PQSB.IsTagV2Arrangement 114`, and full `verifyWith`.
    7. **Headline corollaries:** Layer-1 `unforgeable_twoLevel_tags80v2_B24` / `_B28` (plus
       capped-try and strong changed-label versions), public SHA-256 ROM
       `unforgeable_twoLevel_tags80v2_sha256RO_B24` / `_B28`,
       `unforgeable_twoLevel_tags80v2_bitcoin_B24` / `_B28`,
       `unforgeable_fresh_tags80v2_sha256RO` / `_bitcoin`, and zero-free-epsilon concrete
       refinement `unforgeable_twoLevel_tags80v2_concrete_B24` / `_B28` and
       `unforgeable_fresh_tags80v2_concrete` (with explicit `Sha256OutTree` non-ALL hub/gate
       mod-`secpQ` collision term `(2 * nColl.choose 2) / 2^256`). -/

namespace Introspection.Script.TwoLevel.TagsV2
open OracleComp OracleSpec Malleable Introspection.Script Introspection.Script.TwoLevel
open Introspection.Script.TwoLevel.Locks
open Introspection.Script.TwoLevel.ConcreteRefinement
open Finset
open scoped ENNReal

set_option linter.concreteInstances false
set_option linter.constructorNameAsVariable false

/-! ## 1. Lock Constants, Dual-Bank Embedding (`155` Entries), and Dual-Bank Bucketed Keygen -/

theorem tags80v2_bucketSpan114_pos : 0 < bucketSpan 114 := by decide +kernel

/-- Half-bucket span `bucketSpan 114 / 2 > 2^243` used to give all `155` dual-bank commitments
    pairwise-disjoint scalar domains while preserving `IsSeparated 114` on both Bank 0 and
    Bank 1 simultaneously (even offsets for `shared` + Bank 0 private; odd offsets for Bank 1
    private). -/
def dualBankSpan : ℕ := bucketSpan 114 / 2

theorem dualBankSpan_pos : 0 < dualBankSpan := by decide +kernel
theorem dualBankSpan_gt_pow2 : 2 ^ 243 < dualBankSpan := by decide +kernel

instance instNeZeroDualBankSpan : NeZero dualBankSpan := ⟨dualBankSpan_pos.ne'⟩

theorem tagV2D80_eq_tagsV2D80 : PQSB.Script.tagV2D80 = PQSB.tagsV2D80 :=
  funext fun i => by fin_cases i <;> rfl

theorem tags80v2_D_le_59 (i : Fin 8) : PQSB.tagsV2D80 i ≤ 59 := by
  fin_cases i <;> decide

theorem tags80v2_D_ge_29 (i : Fin 8) : 29 ≤ PQSB.tagsV2D80 i := by
  fin_cases i <;> decide

theorem tags80v2_2h_lt_secpQ : 2 * 8 < PQSB.secpQ := by decide +kernel

/-- Reduced 24-bit locktime index embedding `Fin (2^24) ↪ BitVec 32` (`j ↦ BitVec.ofNat 32 j`)
    for the `B = 2^24` shipping epoch of `tags-80-v2`. -/
def locktimeIdx24 : Fin (2 ^ 24) ↪ BitVec 32 where
  toFun j := BitVec.ofNat 32 j.val
  inj' i j h := by
    have hv := congrArg BitVec.toNat h
    have hi : i.val < 2 ^ 32 := lt_trans i.isLt (by norm_num)
    have hj : j.val < 2 ^ 32 := lt_trans j.isLt (by norm_num)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
    exact Fin.ext hv

/-- Exact unconditional all-16-key forgery bound for `tags-80-v2`:
    `α = tagV2AllKeysNum / secpQ^9 < 2^(-79.725)` (covering all 16 pubkeys `{A_0..7, B_0..7}`
    at every gate and all 256 sighash types). -/
noncomputable def tags80v2Alpha : ℝ≥0∞ :=
  (PQSB.Script.tagV2AllKeysNum : ℝ≥0∞) / ((PQSB.secpQ ^ 9 : ℕ) : ℝ≥0∞)

/-- Kernel-checked bit-security certificate for `tags80v2Alpha`: `α_ℚ^1000 * 2^79725 < 1`. -/
theorem tags80v2Alpha_bits :
    ((PQSB.Script.tagV2AllKeysNum : ℚ) / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79725 < 1 := by
  rw [← Nat.cast_pow]
  exact PQSB.ratio_pow_lt_one (pow_pos PQSB.secpQ_pos 9) PQSB.Script.tagV2AllKeys_target_80

/-- Matched-key star-topology reference constant for `tags-80-v2` (when every gate hits `B_i`):
    `α_matched = arrNum 1 tagsV2D80Sorted / secpQ^9 < 2^(-79.999)`.
    Reported for comparison; all unconditional script-sound theorems below instantiate
    `tags80v2Alpha` (`< 2^(-79.725)`). -/
noncomputable def tags80v2MatchedAlpha : ℝ≥0∞ :=
  (PQSB.arrNum 1 PQSB.tagsV2D80Sorted : ℝ≥0∞) / ((PQSB.secpQ ^ 9 : ℕ) : ℝ≥0∞)

/-- Kernel-checked bit-security certificate for `tags80v2MatchedAlpha`: `α_ℚ^1000 * 2^79999 < 1`. -/
theorem tags80v2MatchedAlpha_bits :
    ((PQSB.arrNum 1 PQSB.tagsV2D80Sorted : ℚ) / (PQSB.secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 < 1 := by
  rw [← Nat.cast_pow]
  exact PQSB.ratio_pow_lt_one (pow_pos PQSB.secpQ_pos 9) PQSB.tagsV2_target_80.1

/-- Exact RO-averaged unconditional all-16-key forgery bound for `tags-80-v2` (ZERO `hdiff`):
    `α_RO = tagV2AllKeysRONum / secpQ^17 < 2^(-79.9988)`. -/
noncomputable def tags80v2AlphaRO : ℝ≥0∞ :=
  (PQSB.Script.tagV2AllKeysRONum : ℝ≥0∞) / ((PQSB.secpQ ^ 17 : ℕ) : ℝ≥0∞)

/-- Kernel-checked bit-security certificates for `tags80v2AlphaRO`:
    `< 2^(-79.998)` (`1000`-th power) and `< 2^(-79.9988)` (`10000`-th power). -/
theorem tags80v2AlphaRO_bits :
    ((PQSB.Script.tagV2AllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 17) ^ 1000 * 2 ^ 79998 < 1 ∧
    ((PQSB.Script.tagV2AllKeysRONum : ℚ) / (PQSB.secpQ : ℚ) ^ 17) ^ 10000 * 2 ^ 799988 < 1 :=
  PQSB.Script.tagV2AllKeysRO_ratio_lt

private theorem tags80V2PMax_nonneg : (0 : ℚ) ≤ PQSB.tags80V2PMax := by
  unfold PQSB.tags80V2PMax; norm_num

private theorem tags80V2PMax_lt_one : PQSB.tags80V2PMax < 1 := by
  unfold PQSB.tags80V2PMax; norm_num

private theorem tags80V2ValidPMax_nonneg : (0 : ℚ) ≤ PQSB.tags80V2ValidPMax := by
  unfold PQSB.tags80V2ValidPMax; norm_num

private theorem tags80V2ValidPMax_lt_one : PQSB.tags80V2ValidPMax < 1 := by
  unfold PQSB.tags80V2ValidPMax; norm_num

/-- Each position's exact-length annulus `W_{L_i} \ W_{L'_i}` for `tags-80-v2` is nonempty. -/
theorem tags80v2_annulus_nonempty (i : Fin 8) :
    (annulus PQSB.secpQ (PQSB.Lmax (PQSB.tagsV2D80 i - 29))
      (PQSB.Lmax (PQSB.tagsV2D80 i - 28))).Nonempty := by
  rw [← card_pos]
  rw [card_annulus (PQSB.two_Lmax_lt_secpQ (tags80v2_D_le_59 i))
    (PQSB.Lmax_mono (by have := tags80v2_D_ge_29 i; omega))]
  fin_cases i <;> decide +kernel

/-- Annulus subtype at position `i : Fin 8` for `tags-80-v2`. -/
abbrev Tags80V2Ann (i : Fin 8) : Type :=
  {w : ZMod PQSB.secpQ //
    w ∈ annulus PQSB.secpQ (PQSB.Lmax (PQSB.tagsV2D80 i - 29))
          (PQSB.Lmax (PQSB.tagsV2D80 i - 28))}

noncomputable instance instSampleableTags80V2Ann (i : Fin 8) : SampleableType (Tags80V2Ann i) :=
  letI : Nonempty (Tags80V2Ann i) :=
    ⟨⟨(tags80v2_annulus_nonempty i).choose, (tags80v2_annulus_nonempty i).choose_spec⟩⟩
  SampleableType.ofFintype (Tags80V2Ann i)

/-- Map a global `PQSB.BankEntry 73 41` to `Fin 155`:
    `0..72` = shared, `73..113` = Bank 0 (`true`) private, `114..154` = Bank 1 (`false`) private. -/
def bankEntryToFin155 : PQSB.BankEntry 73 41 → Fin 155
  | .shared i => ⟨i.val, by omega⟩
  | .priv true i => ⟨73 + i.val, by omega⟩
  | .priv false i => ⟨114 + i.val, by omega⟩

/-- Inverse map from `Fin 155` to `PQSB.BankEntry 73 41`. -/
def fin155ToBankEntry (e : Fin 155) : PQSB.BankEntry 73 41 :=
  if h1 : e.val < 73 then .shared ⟨e.val, h1⟩
  else if h2 : e.val < 114 then .priv true ⟨e.val - 73, by omega⟩
  else .priv false ⟨e.val - 114, by omega⟩

/-- Equivalence `PQSB.BankEntry 73 41 ≃ Fin 155`. -/
def bankEntryEquiv155 : PQSB.BankEntry 73 41 ≃ Fin 155 where
  toFun := bankEntryToFin155
  invFun := fin155ToBankEntry
  left_inv x := by
    cases x with
    | shared i => simp [bankEntryToFin155, fin155ToBankEntry, i.isLt]
    | priv b i =>
      cases b
      · simp [bankEntryToFin155, fin155ToBankEntry, show ¬ 114 + i.val < 73 by omega,
          show ¬ 114 + i.val < 114 by omega]
      · simp [bankEntryToFin155, fin155ToBankEntry, show ¬ 73 + i.val < 73 by omega,
          show 73 + i.val < 114 by omega]
  right_inv e := by
    apply Fin.ext
    unfold fin155ToBankEntry
    split_ifs with h1 h2
    · rfl
    · simp [bankEntryToFin155]; omega
    · simp [bankEntryToFin155]; omega

/-- Embed a bank-local index `j : Fin 114` of Bank `b` into the global `Fin 155` pool. -/
def bankEmbed155 (b : Bool) (j : Fin 114) : Fin 155 :=
  bankEntryToFin155 (PQSB.bankEmbed (nShared := 73) (kPriv := 41) b j)

theorem bankEmbed155_injective (b : Bool) : Function.Injective (bankEmbed155 b) :=
  bankEntryEquiv155.injective.comp (PQSB.bankEmbed_injective b)

/-- Even across different bank flags, `bankEmbed155 b₁ x₁ = bankEmbed155 b₂ x₂` forces `x₁ = x₂`
    (because shared entries lie in `0..72` while private entries lie in `73..113` or `114..154`). -/
theorem bankEmbed155_val_eq {b₁ b₂ : Bool} {x₁ x₂ : Fin 114}
    (h : bankEmbed155 b₁ x₁ = bankEmbed155 b₂ x₂) : x₁ = x₂ := by
  have hbe : PQSB.bankEmbed (nShared := 73) (kPriv := 41) b₁ x₁ =
      PQSB.bankEmbed (nShared := 73) (kPriv := 41) b₂ x₂ :=
    bankEntryEquiv155.injective h
  have hv := congrArg (fun e : PQSB.BankEntry 73 41 => match e with
    | .shared i => i.val
    | .priv _ i => 73 + i.val) hbe
  simp only [PQSB.bankEmbed] at hv
  split_ifs at hv <;> (dsimp only at hv; exact Fin.ext (by omega))

/-- Active `114`-commitment pool of Bank `b` inside `Fin 155`. -/
def bankSet155 (b : Bool) : Finset (Fin 155) :=
  (PQSB.bankSet 73 41 b).image bankEntryToFin155

theorem mem_bankSet155_iff (b : Bool) (e : Fin 155) :
    e ∈ bankSet155 b ↔ fin155ToBankEntry e ∈ PQSB.bankSet 73 41 b := by
  unfold bankSet155
  constructor
  · intro he
    obtain ⟨x, hx, hxe⟩ := mem_image.mp he
    rw [← hxe]
    have hinv : fin155ToBankEntry (bankEntryToFin155 x) = x := bankEntryEquiv155.left_inv x
    rw [hinv]
    exact hx
  · intro hx
    exact mem_image.mpr ⟨fin155ToBankEntry e, hx, bankEntryEquiv155.right_inv e⟩

/-- Dual-bank bucketed scalar map `Fin 155 → Fin dualBankSpan → ZMod secpQ`:
    entries `0..113` take even offsets `2a` inside `bucketScalar 114 e`;
    Bank 1 private entries `114..154` take odd offsets `2a + 1` inside `bucketScalar 114 (e - 41)`. -/
def dualBankScalar (e : Fin 155) (a : Fin dualBankSpan) : ZMod PQSB.secpQ :=
  if h : e.val < 114 then
    bucketScalar 114 ⟨e.val, h⟩ ⟨2 * a.val, by have := a.isLt; unfold dualBankSpan at this; omega⟩
  else
    bucketScalar 114 ⟨e.val - 41, by omega⟩
      ⟨2 * a.val + 1, by have := a.isLt; unfold dualBankSpan at this; omega⟩

theorem dualBankScalar_injective (e : Fin 155) : Function.Injective (dualBankScalar e) := by
  intro a b h
  unfold dualBankScalar at h
  split_ifs at h with he
  · have h' := congrArg Fin.val (bucketScalar_injective tags80v2_bucketSpan114_pos _ h)
    exact Fin.ext (by dsimp only at h'; omega)
  · have h' := congrArg Fin.val (bucketScalar_injective tags80v2_bucketSpan114_pos _ h)
    exact Fin.ext (by dsimp only at h'; omega)

theorem dualBankScalar_disjoint (e₁ e₂ : Fin 155) (a b : Fin dualBankSpan) (hne : e₁ ≠ e₂) :
    dualBankScalar e₁ a ≠ dualBankScalar e₂ b := by
  unfold dualBankScalar
  split_ifs with h1 h2 h2
  · exact bucketScalar_disjoint tags80v2_bucketSpan114_pos _ _ _ _
      (fun he => hne (Fin.ext (by simpa using congrArg Fin.val he)))
  · by_cases hbk : e₁.val = e₂.val - 41
    · intro hEq
      have hidx : (⟨e₁.val, h1⟩ : Fin 114) = ⟨e₂.val - 41, by omega⟩ := Fin.ext hbk
      rw [hidx] at hEq
      have h' := congrArg Fin.val (bucketScalar_injective tags80v2_bucketSpan114_pos _ hEq)
      dsimp only at h'
      omega
    · exact bucketScalar_disjoint tags80v2_bucketSpan114_pos _ _ _ _
        (fun he => hbk (by simpa using congrArg Fin.val he))
  · by_cases hbk : e₁.val - 41 = e₂.val
    · intro hEq
      have hidx : (⟨e₁.val - 41, by omega⟩ : Fin 114) = ⟨e₂.val, h2⟩ := Fin.ext hbk
      rw [hidx] at hEq
      have h' := congrArg Fin.val (bucketScalar_injective tags80v2_bucketSpan114_pos _ hEq)
      dsimp only at h'
      omega
    · exact bucketScalar_disjoint tags80v2_bucketSpan114_pos _ _ _ _
        (fun he => hbk (by simpa using congrArg Fin.val he))
  · exact bucketScalar_disjoint tags80v2_bucketSpan114_pos _ _ _ _
      (fun he => hne (Fin.ext (by have := congrArg Fin.val he; dsimp only at this; omega)))

/-- For **both** Bank 0 (`b = true`) and Bank 1 (`b = false`), restricting `dualBankScalar` along
    `bankEmbed155 b` lands entry `j` strictly inside bucket `j` of `bucketScalar 114`, hence
    satisfies `IsSeparated 114`. -/
theorem dualBankScalar_bank_isSeparated (a : Fin 155 → Fin dualBankSpan) (b : Bool) :
    IsSeparated 114 (fun j => dualBankScalar (bankEmbed155 b j) (a (bankEmbed155 b j))) := by
  let off : Fin 114 → Fin (bucketSpan 114) := fun j =>
    if hj : j.val < 73 then
      ⟨2 * (a ⟨j.val, by omega⟩).val,
        by have := (a ⟨j.val, by omega⟩).isLt; unfold dualBankSpan at this; omega⟩
    else if b then
      ⟨2 * (a ⟨73 + (j.val - 73), by omega⟩).val,
        by have := (a ⟨73 + (j.val - 73), by omega⟩).isLt; unfold dualBankSpan at this; omega⟩
    else
      ⟨2 * (a ⟨114 + (j.val - 73), by omega⟩).val + 1,
        by have := (a ⟨114 + (j.val - 73), by omega⟩).isLt; unfold dualBankSpan at this; omega⟩
  have heq : (fun j : Fin 114 => dualBankScalar (bankEmbed155 b j) (a (bankEmbed155 b j))) =
      fun j : Fin 114 => bucketScalar 114 j (off j) := by
    funext j
    unfold bankEmbed155 PQSB.bankEmbed dualBankScalar off
    by_cases hj : j.val < 73
    · simp only [hj, ↓reduceDIte, bankEntryToFin155, show j.val < 114 by omega]
    · cases b
      · have hge : ¬ 114 + (j.val - 73) < 114 := by omega
        have hsub : 114 + (j.val - 73) - 41 = j.val := by omega
        simp only [hj, ↓reduceDIte, bankEntryToFin155, hge, Bool.false_eq_true, ↓reduceIte]
        congr 1
        exact Fin.ext hsub
      · have hlt : 73 + (j.val - 73) < 114 := by omega
        have hadd : 73 + (j.val - 73) = j.val := by omega
        simp only [hj, ↓reduceDIte, bankEntryToFin155, hlt, ↓reduceIte]
        congr 1
        exact Fin.ext hadd
  rw [heq]
  exact bucketScalar_isSeparated tags80v2_bucketSpan114_pos off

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

/-- Independent bucketed dual-bank key generation `ProbComp (Fin 155 → ZMod secpQ)`. -/
noncomputable def dualBankSecrets : ProbComp (Fin 155 → ZMod PQSB.secpQ) :=
  CommitReveal.uniformSecrets dualBankScalar

theorem mem_support_dualBankSecrets_bank_isSeparated {s : Fin 155 → ZMod PQSB.secpQ}
    (hs : s ∈ support dualBankSecrets) (b : Bool) :
    IsSeparated 114 (fun j => s (bankEmbed155 b j)) := by
  unfold dualBankSecrets CommitReveal.uniformSecrets at hs
  simp only [support_map, Set.mem_image] at hs
  obtain ⟨a, -, rfl⟩ := hs
  exact dualBankScalar_bank_isSeparated a b

/-- Closed-form Proposition 1 base-scheme advantage bound for the `155`-entry dual-bank two-link
    (`d = 1`, `HASH160`) commit-and-reveal pool (`E = 310` links, `|V| = 2^160`, `|A| = dualBankSpan > 2^243`). -/
noncomputable def hashChainBaseBound155 (q : ℕ) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) + 1) * ((155 * 2 : ℕ) : ℝ≥0∞) *
      (2 * ((2 ^ 160 : ℕ) : ℝ≥0∞)⁻¹ + (dualBankSpan : ℝ≥0∞)⁻¹) +
    (((155 * 2).choose 2 : ℕ) : ℝ≥0∞) * ((2 ^ 160 : ℕ) : ℝ≥0∞)⁻¹

theorem dualBank_baseBound_le {t : ℕ}
    (allowed : (Fin t → Option (HashChain.Sel 155 1)) → Fin t → HashChain.Sel 155 1 → Bool)
    (adm : (Fin t → HashChain.Sel 155 1) → Bool) (ht : 0 < t) (q : ℕ)
    (B_adv : Malleable.Adversary (HashChain.In (ZMod PQSB.secpQ) (BitVec 160) 1) (BitVec 160)
      (Fin 155 → BitVec 160) (HashChain.Sel 155 1) (HashChain.Val (ZMod PQSB.secpQ) (BitVec 160)) t)
    (hQ : ∀ p, ∀ b ∈ support (B_adv p), b.Within q) :
    Malleable.advantage
        (HashChain.scheme (V := BitVec 160) (d := 1) dualBankSecrets allowed adm ht) B_adv ≤
      hashChainBaseBound155 q := by
  have h := HashChain.advantage_uniform_le_of_disjoint (V := BitVec 160) (d := 1)
    dualBankScalar dualBankScalar_injective dualBankScalar_disjoint allowed adm ht B_adv q hQ
  simpa only [dualBankSecrets, hashChainBaseBound155, Fintype.card_fin, card_bitVec160] using h

/-! ## 2. Star-Topology Difference Geometry (`(z_i, z_8)`) and Dual-Bank Pool Rule (`μ = 1`) -/

section StarDiffs8

variable [Fact PQSB.secpQ.Prime]

/-- Star-topology gate difference `2 * (z_8 - z_i)` for `i : Fin 8`. -/
def starDAt8 (z : Fin 9 → ZMod PQSB.secpQ) (i : Fin 8) : ZMod PQSB.secpQ :=
  2 * (z (Fin.last 8) - z i.castSucc)

/-- Split `z : Fin 9 → ZMod secpQ` into `(z_8, starDAt8 z)`. -/
def starDiffs8 (z : Fin 9 → ZMod PQSB.secpQ) : ZMod PQSB.secpQ × (Fin 8 → ZMod PQSB.secpQ) :=
  (z (Fin.last 8), starDAt8 z)

/-- Explicit inverse of `starDiffs8`: reconstructs `z_i = z_8 - 2⁻¹ * d_i` and `z_8 = zHub`. -/
def starDiffsInv8 (p : ZMod PQSB.secpQ × (Fin 8 → ZMod PQSB.secpQ)) : Fin 9 → ZMod PQSB.secpQ :=
  Fin.snoc (fun i : Fin 8 => p.1 - (2 : ZMod PQSB.secpQ)⁻¹ * p.2 i) p.1

theorem starDiffs8_starDiffsInv8 (p : ZMod PQSB.secpQ × (Fin 8 → ZMod PQSB.secpQ)) :
    starDiffs8 (starDiffsInv8 p) = p := by
  have h2 : (2 : ZMod PQSB.secpQ) ≠ 0 := PQSB.two_ne_zero_zmod PQSB.secpQ_ne_two
  rcases p with ⟨zHub, d⟩
  unfold starDiffs8 starDiffsInv8
  dsimp only
  refine Prod.ext ?_ (funext fun i => ?_)
  · dsimp only; exact Fin.snoc_last _ _
  · dsimp only [starDAt8]
    rw [Fin.snoc_last, Fin.snoc_castSucc]
    have hsub : zHub - (zHub - (2 : ZMod PQSB.secpQ)⁻¹ * d i) = (2 : ZMod PQSB.secpQ)⁻¹ * d i := by ring
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]

theorem starDiffsInv8_starDiffs8 (z : Fin 9 → ZMod PQSB.secpQ) :
    starDiffsInv8 (starDiffs8 z) = z := by
  have h2 : (2 : ZMod PQSB.secpQ) ≠ 0 := PQSB.two_ne_zero_zmod PQSB.secpQ_ne_two
  funext k
  refine Fin.lastCases ?_ ?_ k
  · exact Fin.snoc_last _ _
  · intro i
    unfold starDiffsInv8 starDiffs8 starDAt8
    rw [Fin.snoc_castSucc]
    rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    ring

/-- Explicit equivalence `(Fin 9 → ZMod secpQ) ≃ ZMod secpQ × (Fin 8 → ZMod secpQ)`. -/
def starDiffsEquiv8 :
    (Fin 9 → ZMod PQSB.secpQ) ≃ ZMod PQSB.secpQ × (Fin 8 → ZMod PQSB.secpQ) where
  toFun := starDiffs8
  invFun := starDiffsInv8
  left_inv := starDiffsInv8_starDiffs8
  right_inv := starDiffs8_starDiffsInv8

open scoped Classical in
theorem card_starDAt8_mem (S : Finset (Fin 8 → ZMod PQSB.secpQ)) :
    (univ.filter fun z : Fin 9 → ZMod PQSB.secpQ => starDAt8 z ∈ S).card =
      PQSB.secpQ * S.card := by
  have hbij : (univ.filter fun z : Fin 9 → ZMod PQSB.secpQ => starDAt8 z ∈ S).card =
      (univ.filter fun p : ZMod PQSB.secpQ × (Fin 8 → ZMod PQSB.secpQ) => p.2 ∈ S).card :=
    card_bijective starDiffsEquiv8 starDiffsEquiv8.bijective fun z => by
      simp [starDiffsEquiv8, starDiffs8]
  rw [hbij]
  have heq : (univ.filter fun p : ZMod PQSB.secpQ × (Fin 8 → ZMod PQSB.secpQ) => p.2 ∈ S) =
      (univ : Finset (ZMod PQSB.secpQ)) ×ˢ S := by
    ext ⟨a, b⟩; simp
  rw [heq, card_product, card_univ, ZMod.card]

/-- Star-topology ECDSA key-retry non-degeneracy (`A_i ≠ 0 ∧ B_i ≠ 0` at every gate `i : Fin 8`):
    rules out the two forbidden values of `(z_i, z_8)` where `A_i = 0` or `B_i = 0`. -/
def starKeysNonDegen8 {N : ℕ} (z : Fin 9 → ZMod PQSB.secpQ)
    (s : Fin N → ZMod PQSB.secpQ) (es : Fin 8 → Fin N) : Prop :=
  ∀ i : Fin 8,
    let e := signerSign (starDAt8 z i) (s (es i))
    z i.castSucc ≠ e * s (es i) * (2 : ZMod PQSB.secpQ)⁻¹ ∧
    z (Fin.last 8) ≠ -(e * s (es i) * (2 : ZMod PQSB.secpQ)⁻¹)

instance {N : ℕ} (z : Fin 9 → ZMod PQSB.secpQ)
    (s : Fin N → ZMod PQSB.secpQ) (es : Fin 8 → Fin N) :
    Decidable (starKeysNonDegen8 z s es) := by
  unfold starKeysNonDegen8; infer_instance

/-- For any fixed star difference vector `d : Fin 8 → ZMod secpQ` and assignment `es`, at most
    `16` choices of the hub digest `zHub` fail `starKeysNonDegen8`, so at least `secpQ - 16`
    choices succeed. -/
theorem card_starKeysNonDegen8_zHub_ge {N : ℕ} (s : Fin N → ZMod PQSB.secpQ)
    (es : Fin 8 → Fin N) (d : Fin 8 → ZMod PQSB.secpQ) :
    PQSB.secpQ - 2 * 8 ≤
      (univ.filter fun zHub : ZMod PQSB.secpQ =>
        starKeysNonDegen8 (starDiffsInv8 (zHub, d)) s es).card := by
  let badA (i : Fin 8) : ZMod PQSB.secpQ :=
    signerSign (d i) (s (es i)) * s (es i) * (2 : ZMod PQSB.secpQ)⁻¹ +
      (2 : ZMod PQSB.secpQ)⁻¹ * d i
  let badB (i : Fin 8) : ZMod PQSB.secpQ :=
    -(signerSign (d i) (s (es i)) * s (es i) * (2 : ZMod PQSB.secpQ)⁻¹)
  let badSet : Finset (ZMod PQSB.secpQ) := univ.image badA ∪ univ.image badB
  have hbadCard : badSet.card ≤ 2 * 8 := by
    calc badSet.card
        ≤ (univ.image badA).card + (univ.image badB).card := card_union_le _ _
      _ ≤ (univ : Finset (Fin 8)).card + (univ : Finset (Fin 8)).card :=
          Nat.add_le_add card_image_le card_image_le
      _ = 2 * 8 := by simp
  have hsub : univ \ badSet ⊆
      univ.filter fun zHub : ZMod PQSB.secpQ =>
        starKeysNonDegen8 (starDiffsInv8 (zHub, d)) s es := by
    intro zHub hz
    rw [mem_sdiff] at hz
    rw [mem_filter]
    refine ⟨mem_univ _, fun i => ?_⟩
    have hdAt : starDAt8 (starDiffsInv8 (zHub, d)) i = d i :=
      congrFun (congrArg Prod.snd (starDiffs8_starDiffsInv8 (zHub, d))) i
    dsimp only [starKeysNonDegen8]
    rw [hdAt]
    simp only [starDiffsInv8, Fin.snoc_castSucc, Fin.snoc_last]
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
    `candSet ⊆ Fin 8 → Fin N` (requiring zero separation assumptions on `s`). -/
theorem prEvent_star8_success_le_of_candSet {N : ℕ} (D : Fin 8 → ℕ)
    (hD : ∀ i, D i ≤ 59) (hDlo : ∀ i, 29 ≤ D i)
    (candSet : Finset (Fin 8 → Fin N))
    (s : Fin N → ZMod PQSB.secpQ)
    (P : (Fin 9 → ZMod PQSB.secpQ) → Prop) [DecidablePred P]
    (hP : ∀ z, P z → ∃ es ∈ candSet,
      ∀ i : Fin 8, PQSB.DistPredExact (PQSB.Lmax (D i - 29)) (PQSB.Lmax (D i - 28))
        (starDAt8 z i) (s (es i))) :
    Pr{let z ← $ᵗ (Fin 9 → ZMod PQSB.secpQ)}[P z] ≤
      ((candSet.card * ∏ i : Fin 8, exactPosCount D i : ℕ) : ℝ≥0∞) /
        ((PQSB.secpQ ^ 8 : ℕ) : ℝ≥0∞) := by
  have hL : ∀ i, 2 * PQSB.Lmax (D i - 28) < PQSB.secpQ := fun i => PQSB.two_Lmax_lt_secpQ (hD i)
  have hle : ∀ i, PQSB.Lmax (D i - 29) ≤ PQSB.Lmax (D i - 28) := fun i =>
    PQSB.Lmax_mono (by have := hDlo i; omega)
  let diffSet : Finset (Fin 8 → ZMod PQSB.secpQ) :=
    candSet.biUnion fun es => Fintype.piFinset fun i =>
      exactAccSet PQSB.secpQ (PQSB.Lmax (D i - 29)) (PQSB.Lmax (D i - 28)) (s (es i))
  have hdiffCard : diffSet.card ≤ candSet.card * ∏ i : Fin 8, exactPosCount D i := by
    calc diffSet.card
        ≤ ∑ es ∈ candSet, (Fintype.piFinset fun i =>
            exactAccSet PQSB.secpQ (PQSB.Lmax (D i - 29)) (PQSB.Lmax (D i - 28)) (s (es i))).card :=
          card_biUnion_le
      _ ≤ ∑ _es ∈ candSet, ∏ i : Fin 8, exactPosCount D i := by
          refine sum_le_sum fun es _ => ?_
          rw [Fintype.card_piFinset]
          exact prod_le_prod fun i _ => card_exactAccSet_le (hL i) (hle i) (s (es i))
      _ = candSet.card * ∏ i : Fin 8, exactPosCount D i := by
          rw [sum_const, smul_eq_mul]
  have hsub : univ.filter P ⊆ univ.filter (fun z : Fin 9 → ZMod PQSB.secpQ =>
      starDAt8 z ∈ diffSet) := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    obtain ⟨es, hes, hdist⟩ := hP z hz
    refine mem_biUnion.mpr ⟨es, hes, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mp (hdist i)
  have hcard : (univ.filter P).card ≤ PQSB.secpQ * (candSet.card * ∏ i, exactPosCount D i) := by
    calc (univ.filter P).card
        ≤ (univ.filter fun z : Fin 9 → ZMod PQSB.secpQ => starDAt8 z ∈ diffSet).card :=
          card_le_card hsub
      _ = PQSB.secpQ * diffSet.card := card_starDAt8_mem diffSet
      _ ≤ PQSB.secpQ * (candSet.card * ∏ i, exactPosCount D i) := Nat.mul_le_mul_left _ hdiffCard
  rw [SampleableType.prEvent_uniformSample]
  have hcardDom : Fintype.card (Fin 9 → ZMod PQSB.secpQ) = PQSB.secpQ * PQSB.secpQ ^ 8 := by
    simp [pow_succ, mul_comm]
  rw [hcardDom]
  have hq0 : (PQSB.secpQ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr PQSB.secpQ_pos.ne'
  have hqtop : (PQSB.secpQ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ((univ.filter P).card : ℝ≥0∞) / ((PQSB.secpQ * PQSB.secpQ ^ 8 : ℕ) : ℝ≥0∞)
      ≤ ((PQSB.secpQ * (candSet.card * ∏ i, exactPosCount D i) : ℕ) : ℝ≥0∞) /
          ((PQSB.secpQ * PQSB.secpQ ^ 8 : ℕ) : ℝ≥0∞) := by gcongr
    _ = ((candSet.card * ∏ i, exactPosCount D i : ℕ) : ℝ≥0∞) / ((PQSB.secpQ ^ 8 : ℕ) : ℝ≥0∞) := by
        push_cast
        rw [ENNReal.mul_div_mul_left _ _ hq0 hqtop]

end StarDiffs8

/-- Public released dual-bank assignment predicate for `tags-80-v2`: `(b, es)` admits `4` post-tags
    `ts` with `TagV2Accepts 114 es ts`, `hasPrivate 73`, `branchIsCanonical 73 _ b`, and `μ ≤ 1`. -/
def Tags80V2RelPred (p : Bool × (Fin 8 → Fin 114)) : Prop :=
  ∃ ts : Fin 4 → Fin 114,
    PQSB.TagV2Accepts 114 p.2 ts ∧
    PQSB.hasPrivate 73 (univ.image p.2) (univ.image ts) ∧
    PQSB.branchIsCanonical 73 (univ.image p.2) p.1 ∧
    PQSB.tagV2ArrangementCount 114 (univ.image p.2) (univ.image ts) ≤ 1

open scoped Classical in
/-- Deterministic tag selector matching `tags_v2.rs::eval_schedule` + `has_private` +
    `branch_is_canonical` + `arrangements_cap2 ≤ 1`. -/
noncomputable def tags80v2TagsOf (b : Bool) (es : Fin 8 → Fin 114) : Fin 4 → Fin 114 :=
  if h : Tags80V2RelPred (b, es) then h.choose else fun _ => 0

theorem tags80v2TagsOf_spec {b : Bool} {es : Fin 8 → Fin 114} (h : Tags80V2RelPred (b, es)) :
    PQSB.TagV2Accepts 114 es (tags80v2TagsOf b es) ∧
    PQSB.hasPrivate 73 (univ.image es) (univ.image (tags80v2TagsOf b es)) ∧
    PQSB.branchIsCanonical 73 (univ.image es) b ∧
    PQSB.tagV2ArrangementCount 114 (univ.image es) (univ.image (tags80v2TagsOf b es)) ≤ 1 := by
  unfold tags80v2TagsOf
  split_ifs
  exact h.choose_spec

open scoped Classical in
/-- Public released dual-bank assignment set for `tags-80-v2` (irreducible to prevent kernel
    unfolding of `Fin 8 → Fin 114`). -/
noncomputable irreducible_def tags80v2Rel : Finset (Bool × (Fin 8 → Fin 114)) :=
  univ.filter Tags80V2RelPred

theorem mem_tags80v2Rel {p : Bool × (Fin 8 → Fin 114)} :
    p ∈ tags80v2Rel ↔ Tags80V2RelPred p := by
  classical
  rw [tags80v2Rel_def]
  simp

/-- `tags80v2Rel` is nonempty, witnessed by `(true, PQSB.tagV2Vec01)` and `PQSB.tagV2Vec01Tags`. -/
theorem tags80v2Rel_nonempty : tags80v2Rel.Nonempty := by
  refine ⟨(true, PQSB.tagV2Vec01), mem_tags80v2Rel.mpr ⟨PQSB.tagV2Vec01Tags,
    PQSB.tagV2Vec01_accepts, PQSB.tagV2Vec01_priv.2.1, PQSB.tagV2Vec01_priv.2.2.1, ?_⟩⟩
  rw [PQSB.tagV2Vec01_count]

noncomputable instance instSampleableTags80V2Rel :
    SampleableType {p // p ∈ tags80v2Rel} :=
  letI : Nonempty {p // p ∈ tags80v2Rel} :=
    ⟨⟨tags80v2Rel_nonempty.choose, tags80v2Rel_nonempty.choose_spec⟩⟩
  SampleableType.ofFintype _

open scoped Classical in
/-- Candidate set of all bank-consistent injective 8-tuples in `Fin 155` (union of Bank 0 and
    Bank 1 injective 8-tuples, irreducible). -/
noncomputable irreducible_def tags80v2CandSet : Finset (Fin 8 → Fin 155) :=
  (univ.filter fun f : Fin 8 → Fin 155 => Function.Injective f ∧ ∀ i, f i ∈ bankSet155 true) ∪
  (univ.filter fun f : Fin 8 → Fin 155 => Function.Injective f ∧ ∀ i, f i ∈ bankSet155 false)

open scoped Classical in
theorem mem_tags80v2CandSet_of_bank {b : Bool} {es : Fin 8 → Fin 114}
    (hinj : Function.Injective es) :
    (fun i => bankEmbed155 b (es i)) ∈ tags80v2CandSet := by
  rw [tags80v2CandSet_def, mem_union]
  have hmem : ∀ i, bankEmbed155 b (es i) ∈ bankSet155 b := fun i =>
    mem_image.mpr ⟨PQSB.bankEmbed b (es i), mem_image_of_mem _ (mem_univ _), rfl⟩
  cases b
  · right
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨(bankEmbed155_injective false).comp hinj, hmem⟩
  · left
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨(bankEmbed155_injective true).comp hinj, hmem⟩

open scoped Classical in
theorem card_tags80v2CandSet : tags80v2CandSet.card = PQSB.dualBank114Tuples := by
  let e : (Fin 8 → PQSB.BankEntry 73 41) ≃ (Fin 8 → Fin 155) :=
    Equiv.arrowCongr (Equiv.refl (Fin 8)) bankEntryEquiv155
  let S0 := (univ.filter fun f : Fin 8 → PQSB.BankEntry 73 41 =>
    Function.Injective f ∧ ∀ i, f i ∈ PQSB.bankSet 73 41 true) ∪
    (univ.filter fun f : Fin 8 → PQSB.BankEntry 73 41 =>
      Function.Injective f ∧ ∀ i, f i ∈ PQSB.bankSet 73 41 false)
  have hcard_eq : tags80v2CandSet.card = S0.card := by
    symm
    refine card_bijective e e.bijective fun f => ?_
    rw [tags80v2CandSet_def]
    simp only [S0, mem_union, mem_filter, mem_univ, true_and, mem_bankSet155_iff]
    have hcomp : Function.Injective (e f) ↔ Function.Injective f :=
      bankEntryEquiv155.injective.of_comp_iff f
    have hinv : ∀ i : Fin 8, fin155ToBankEntry (e f i) = f i := fun i =>
      bankEntryEquiv155.left_inv (f i)
    simp only [hcomp, hinv]
  rw [hcard_eq]
  exact PQSB.dualBank_tuple_count 73 41

open scoped Classical in
/-- Valid-tuple dual-bank candidate set in `Fin 155` (excluding all-shared `valid_73`). -/
noncomputable def tags80v2ValidCandSet : Finset (Fin 8 → Fin 155) :=
  PQSB.dualBank114ValidSet.image (fun f i => bankEntryToFin155 (f i))

open scoped Classical in
theorem mem_tags80v2ValidCandSet_of_bank {b : Bool} {es : Fin 8 → Fin 114} {ts : Fin 4 → Fin 114}
    (hacc : PQSB.TagV2Accepts 114 es ts)
    (hpriv : PQSB.hasPrivate 73 (univ.image es) (univ.image ts)) :
    (fun i => bankEmbed155 b (es i)) ∈ tags80v2ValidCandSet :=
  mem_image.mpr ⟨PQSB.bankEmbed (nShared := 73) (kPriv := 41) b ∘ es,
    PQSB.mem_dualBank114ValidSet_of_bank hacc hpriv, rfl⟩

open scoped Classical in
theorem card_tags80v2ValidCandSet_le : tags80v2ValidCandSet.card ≤ PQSB.dualBank114ValidTuples :=
  card_image_le.trans PQSB.card_dualBank114ValidSet_le

/-! ## 3. Base Scheme (`HashChain`, `d = 1`, `N = 155`, `t = 12`) and Concrete Construction -/

abbrev Tags80V2In := HashChain.In (ZMod PQSB.secpQ) (BitVec 160) 1
abbrev Tags80V2Val := HashChain.Val (ZMod PQSB.secpQ) (BitVec 160)
abbrev Tags80V2Sel := HashChain.Sel 155 1
abbrev Tags80V2Key := (Fin 155 → ZMod PQSB.secpQ) × (Fin 155 → BitVec 160)
abbrev Tags80V2Pk := Fin 155 → BitVec 160
abbrev Tags80V2Chal := Fin 9 → ZMod PQSB.secpQ

/-- Pack 8 gate selections (depth 0) and 4 post-tag selections (depth 1) on Bank `b` into
    `Fin 12 → HashChain.Sel 155 1`. -/
def tags80v2SelOf (b : Bool) (es : Fin 8 → Fin 114) (ts : Fin 4 → Fin 114) :
    Fin 12 → Tags80V2Sel := fun i =>
  if hi : i.val < 8 then (bankEmbed155 b (es ⟨i.val, hi⟩), 0)
  else (bankEmbed155 b (ts ⟨i.val - 8, by omega⟩), 1)

/-- Admissibility predicate on `Fin 12 → Sel 155 1`: the selection comes from some dual-bank
    branch `b` and `(es, ts)` satisfying `PQSB.TagV2Accepts 114 es ts`. -/
def tags80v2Adm (n : Fin 12 → Tags80V2Sel) : Bool :=
  decide (∃ (b : Bool) (es : Fin 8 → Fin 114) (ts : Fin 4 → Fin 114),
    n = tags80v2SelOf b es ts ∧ PQSB.TagV2Accepts 114 es ts)

/-- Base malleable `12`-time signature scheme for `tags-80-v2`: `155` two-link (`HASH160`) chains
    with dual-bank bucketed key generation (`dualBankSecrets`). -/
noncomputable def tags80v2Base :
    Malleable.Scheme Tags80V2In (BitVec 160) Tags80V2Key Tags80V2Pk Tags80V2Sel Tags80V2Val 12 :=
  HashChain.scheme (V := BitVec 160) (d := 1) dualBankSecrets
    (fun _ _ _ => true) tags80v2Adm (by decide)

/-- Signature payload for `tags-80-v2`: selected dual-bank branch `branchIf`, bank-local gate
    indices `es`, post-tag indices `ts`, the 8 opened scalars `sVals`, and the 4 revealed tags
    `tVals`. -/
structure Tags80V2Payload where
  branchIf : Bool
  es : Fin 8 → Fin 114
  ts : Fin 4 → Fin 114
  sVals : Fin 8 → ZMod PQSB.secpQ
  tVals : Fin 4 → BitVec 160
deriving DecidableEq

/-- Honest payload assembled from `(H, k, b, es, ts)`. -/
def mkTags80V2Payload (H : Tags80V2In → BitVec 160) (k : Tags80V2Key)
    (b : Bool) (es : Fin 8 → Fin 114) (ts : Fin 4 → Fin 114) : Tags80V2Payload where
  branchIf := b
  es := es
  ts := ts
  sVals := fun i => k.1 (bankEmbed155 b (es i))
  tVals := fun j => HashChain.chainOut H k.1 (bankEmbed155 b (ts j)) 0

/-- Extract the 12-component `HashChain` base signature from a `Tags80V2Payload`. -/
def tags80v2BaseOf (g : Tags80V2Payload) : (Fin 12 → Tags80V2Sel) × (Fin 12 → Tags80V2Val) :=
  (tags80v2SelOf g.branchIf g.es g.ts, fun i =>
    if hi : i.val < 8 then .inl (g.sVals ⟨i.val, hi⟩)
    else .inr (g.tVals ⟨i.val - 8, by omega⟩))

theorem tags80v2BaseOf_mkPayload (H : Tags80V2In → BitVec 160) (k : Tags80V2Key)
    (b : Bool) (es : Fin 8 → Fin 114) (ts : Fin 4 → Fin 114) :
    ∀ i : Fin 12, (tags80v2BaseOf (mkTags80V2Payload H k b es ts)).2 i =
      tags80v2Base.sign H k i ((tags80v2BaseOf (mkTags80V2Payload H k b es ts)).1 i) := by
  intro i
  simp only [tags80v2BaseOf, mkTags80V2Payload, tags80v2SelOf, tags80v2Base, HashChain.sign_eq]
  split_ifs with hi <;> rfl

/-- Extract the 73 shared, 41 Bank 0, and 41 Bank 1 20-byte script commitments from `pk`. -/
def sharedOfPk (pk : Tags80V2Pk) (i : Fin 73) : ByteArray :=
  bitVec160ToByteArray (pk ⟨i.val, by omega⟩)

def bank0OfPk (pk : Tags80V2Pk) (i : Fin 41) : ByteArray :=
  bitVec160ToByteArray (pk ⟨73 + i.val, by omega⟩)

def bank1OfPk (pk : Tags80V2Pk) (i : Fin 41) : ByteArray :=
  bitVec160ToByteArray (pk ⟨114 + i.val, by omega⟩)

theorem tagV2BankComs_ofPk (pk : Tags80V2Pk) (b : Bool) (j : Fin 114) :
    PQSB.Script.tagV2BankComs (sharedOfPk pk) (bank0OfPk pk) (bank1OfPk pk) b j =
      bitVec160ToByteArray (pk (bankEmbed155 b j)) := by
  unfold PQSB.Script.tagV2BankComs sharedOfPk bank0OfPk bank1OfPk
  unfold bankEmbed155 PQSB.bankEmbed
  by_cases hj : j.val < 73
  · simp [hj, bankEntryToFin155]
  · cases b <;> simp [hj, bankEntryToFin155]

section ConcreteLock

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)
variable (yHub : Fin 256 → ZMod PQSB.secpQ) (yGate : Fin 8 → Fin 256 → ZMod PQSB.secpQ)

/-- Per-try dual-bank signer search predicate for `tags-80-v2`: checks that all `155` commitments
    are distinct, finds a canonical released pair `(b, es) ∈ tags80v2Rel` (satisfying
    `TagV2Accepts 114`, `hasPrivate 73`, `branchIsCanonical 73`, `μ ≤ 1`) whose 8 star differences
    `starDAt8 z i` land in the exact-length annuli at `tagsV2D80` and whose ECDSA keys satisfy
    `starKeysNonDegen8`, and emits the honest payload. -/
noncomputable def tags80v2Search (H : Tags80V2In → BitVec 160) (k : Tags80V2Key)
    (z : Tags80V2Chal) : Option Tags80V2Payload := by
  classical
  exact if h : Function.Injective k.2 ∧
      ∃ p ∈ tags80v2Rel,
        (∀ i : Fin 8,
          PQSB.DistPredExact (PQSB.Lmax (PQSB.tagsV2D80 i - 29))
            (PQSB.Lmax (PQSB.tagsV2D80 i - 28))
            (starDAt8 z i) (k.1 (bankEmbed155 p.1 (p.2 i)))) ∧
        starKeysNonDegen8 z (fun j => k.1 (bankEmbed155 p.1 j)) p.2 then
    let p := h.2.choose
    some (mkTags80V2Payload H k p.1 p.2 (tags80v2TagsOf p.1 p.2))
  else none

/-- Verifier's all-16-key star-topology ECDSA gate predicate for `tags-80-v2`: checks
    `PQSB.Script.StarAllKeysForF` at `tagV2D80` (covering every `OP_SIZE OP_PICK` pubkey slot
    `A_0..7, B_0..7` and all `256` sighash types). -/
noncomputable def tags80v2Check (_ : Tags80V2Pk) (z : Tags80V2Chal) (g : Tags80V2Payload) : Bool := by
  classical
  exact decide (PQSB.Script.StarAllKeysForF C PQSB.Script.tagV2D80 g.sVals yHub yGate id z)

/-- Concrete `TwoLevel.Construction` for Standard Lock v2 (`tags-80-v2`). -/
noncomputable def tags80v2Construction :
    Construction Tags80V2In (BitVec 160) Tags80V2Key Tags80V2Pk Tags80V2Sel Tags80V2Val 12
      Tags80V2Chal Tags80V2Payload where
  base := tags80v2Base
  search := tags80v2Search
  baseOf := tags80v2BaseOf
  check := tags80v2Check C yHub yGate
  search_sign := by
    classical
    intro H k z g hg
    unfold tags80v2Search at hg
    split_ifs at hg with hok
    cases Option.some.inj hg
    funext i
    exact tags80v2BaseOf_mkPayload H k _ _ _ i

/-! ## 4. Unconditional Per-Key `successProb ≤ tags80V2RawP < tags80V2PMax` and `EpochRatioBound` -/

/-- Unconditional upper bound `successProb ≤ tags80V2RawP` for **every** `(H, k)`
    (no separation or exceptional-key exclusions required). -/
theorem tags80v2_successProb_le_raw (H : Tags80V2In → BitVec 160) (k : Tags80V2Key) :
    successProb (tags80v2Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags80V2RawP : ℝ) := by
  have hsub : ∀ z : Tags80V2Chal,
      ((tags80v2Construction C yHub yGate).search H k z).isSome = true →
      ∃ f ∈ tags80v2CandSet, ∀ i : Fin 8,
        PQSB.DistPredExact (PQSB.Lmax (PQSB.tagsV2D80 i - 29))
          (PQSB.Lmax (PQSB.tagsV2D80 i - 28)) (starDAt8 z i) (k.1 (f i)) := by
    intro z hz
    simp only [tags80v2Construction, tags80v2Search] at hz
    split_ifs at hz with hok
    · obtain ⟨⟨b, es⟩, hp, hdist, -⟩ := hok.2
      obtain ⟨ts, hacc, -⟩ := mem_tags80v2Rel.mp hp
      exact ⟨fun i => bankEmbed155 b (es i),
        mem_tags80v2CandSet_of_bank (PQSB.injective_of_tagV2Accepts hacc), hdist⟩
    · simp at hz
  have hpr := prEvent_star8_success_le_of_candSet PQSB.tagsV2D80 tags80v2_D_le_59 tags80v2_D_ge_29
    tags80v2CandSet k.1
    (fun z => ((tags80v2Construction C yHub yGate).search H k z).isSome = true) hsub
  refine hpr.trans (le_of_eq ?_)
  rw [card_tags80v2CandSet]
  have htheta : PQSB.dualBank114Tuples * ∏ i : Fin 8, exactPosCount PQSB.tagsV2D80 i =
      PQSB.dualBank114RawThetaNum PQSB.tagsV2D80 := rfl
  rw [htheta]
  unfold PQSB.tags80V2RawP
  rw [← Nat.cast_pow, ofReal_rat_div _ _ (pow_pos PQSB.secpQ_pos 8)]

/-- Unconditional upper bound `successProb ≤ tags80V2PMax` for **every** `(H, k)`. -/
theorem tags80v2_successProb_le_pMax (H : Tags80V2In → BitVec 160) (k : Tags80V2Key) :
    successProb (tags80v2Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags80V2PMax : ℝ) :=
  (tags80v2_successProb_le_raw C yHub yGate H k).trans
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast PQSB.tags80V2RawP_lt_pMax.le))

/-- Exact combinatorial valid-tuple upper bound `successProb ≤ tags80V2ValidP` (`86.6682%` of
    raw `dualBank114Tuples`, excluding all-shared `valid_73`) for **every** `(H, k)`. -/
theorem tags80v2_successProb_le_valid (H : Tags80V2In → BitVec 160) (k : Tags80V2Key) :
    successProb (tags80v2Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags80V2ValidP : ℝ) := by
  have hsub : ∀ z : Tags80V2Chal,
      ((tags80v2Construction C yHub yGate).search H k z).isSome = true →
      ∃ f ∈ tags80v2ValidCandSet, ∀ i : Fin 8,
        PQSB.DistPredExact (PQSB.Lmax (PQSB.tagsV2D80 i - 29))
          (PQSB.Lmax (PQSB.tagsV2D80 i - 28)) (starDAt8 z i) (k.1 (f i)) := by
    intro z hz
    simp only [tags80v2Construction, tags80v2Search] at hz
    split_ifs at hz with hok
    · obtain ⟨⟨b, es⟩, hp, hdist, -⟩ := hok.2
      obtain ⟨ts, hacc, hpriv, -⟩ := mem_tags80v2Rel.mp hp
      exact ⟨fun i => bankEmbed155 b (es i), mem_tags80v2ValidCandSet_of_bank hacc hpriv, hdist⟩
    · simp at hz
  have hpr := prEvent_star8_success_le_of_candSet PQSB.tagsV2D80 tags80v2_D_le_59 tags80v2_D_ge_29
    tags80v2ValidCandSet k.1
    (fun z => ((tags80v2Construction C yHub yGate).search H k z).isSome = true) hsub
  have hcard : tags80v2ValidCandSet.card * ∏ i : Fin 8, exactPosCount PQSB.tagsV2D80 i ≤
      PQSB.dualBank114ValidThetaNum PQSB.tagsV2D80 := by
    unfold PQSB.dualBank114ValidThetaNum exactPosCount
    exact Nat.mul_le_mul_right _ card_tags80v2ValidCandSet_le
  have hdiv :
      ((tags80v2ValidCandSet.card * ∏ i : Fin 8, exactPosCount PQSB.tagsV2D80 i : ℕ) : ℝ≥0∞) /
        ((PQSB.secpQ ^ 8 : ℕ) : ℝ≥0∞) ≤
      ((PQSB.dualBank114ValidThetaNum PQSB.tagsV2D80 : ℕ) : ℝ≥0∞) /
        ((PQSB.secpQ ^ 8 : ℕ) : ℝ≥0∞) :=
    ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _
  have heq :
      ((PQSB.dualBank114ValidThetaNum PQSB.tagsV2D80 : ℕ) : ℝ≥0∞) /
        ((PQSB.secpQ ^ 8 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (PQSB.tags80V2ValidP : ℝ) := by
    unfold PQSB.tags80V2ValidP
    rw [← Nat.cast_pow, ofReal_rat_div _ _ (pow_pos PQSB.secpQ_pos 8)]
  exact hpr.trans (hdiv.trans (le_of_eq heq))

/-- Exact combinatorial upper bound `successProb ≤ tags80V2ValidPMax` for **every** `(H, k)`. -/
theorem tags80v2_successProb_le_validPMax (H : Tags80V2In → BitVec 160) (k : Tags80V2Key) :
    successProb (tags80v2Construction C yHub yGate) H k ≤
      ENNReal.ofReal (PQSB.tags80V2ValidPMax : ℝ) :=
  (tags80v2_successProb_le_valid C yHub yGate H k).trans
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast PQSB.tags80V2ValidP_lt_pMax.le))

/-- **Tight `EpochRatioBound` for `tags-80-v2` at shipping width `B = 2^24`:**
    `C = 12772 / 10000` (`< 0.353` bits `< 0.354` bits), transported from
    `PQSB.tags80V2_twoLevel_ratio_valid_B24_le`. -/
theorem tags80v2_epochRatioBound_B24 :
    EpochRatioBound (tags80v2Construction C yHub yGate) (2 ^ 24) ((12772 : ℝ≥0∞) / 10000) :=
  epochRatioBound_of_rat_cert (tags80v2Construction C yHub yGate) (by decide)
    tags80V2ValidPMax_nonneg tags80V2ValidPMax_lt_one.le
    (PQSB.tags80V2_twoLevel_ratio_valid_B24_le tags80V2ValidPMax_nonneg le_rfl)
    (fun H k _ => tags80v2_successProb_le_validPMax C yHub yGate H k)

/-- **Tight `EpochRatioBound` for `tags-80-v2` at comparison width `B = 2^28`:**
    `C = 8179 / 1000` (`< 3.032` bits), transported from
    `PQSB.tags80V2_twoLevel_ratio_valid_B28_le`. -/
theorem tags80v2_epochRatioBound_B28 :
    EpochRatioBound (tags80v2Construction C yHub yGate) (2 ^ 28) ((8179 : ℝ≥0∞) / 1000) :=
  epochRatioBound_of_rat_cert (tags80v2Construction C yHub yGate) (by decide)
    tags80V2ValidPMax_nonneg tags80V2ValidPMax_lt_one.le
    (PQSB.tags80V2_twoLevel_ratio_valid_B28_le tags80V2ValidPMax_nonneg le_rfl)
    (fun H k _ => tags80v2_successProb_le_validPMax C yHub yGate H k)

/-! ## 5. Forger Bound (`α < 2^(-79.725)`, All 16 Pubkeys, Both Dual-Bank Branches) -/

/-- Helper: substituting `sVals = fun i => sBank (f i)` turns `StarAllKeysForF ... sVals ... id z`
    into `StarAllKeysForF ... sBank ... f z`. -/
private theorem starAllKeysForF_comp {N : ℕ}
    (limits : Fin 8 → ℕ) (sBank : Fin N → ZMod PQSB.secpQ) (f : Fin 8 → Fin N)
    (sVals : Fin 8 → ZMod PQSB.secpQ) (hs : ∀ i, sVals i = sBank (f i))
    (z : Tags80V2Chal) :
    PQSB.Script.StarAllKeysForF C limits sVals yHub yGate id z ↔
    PQSB.Script.StarAllKeysForF C limits sBank yHub yGate f z := by
  have hsEq : sVals = fun i => sBank (f i) := funext hs
  subst hsEq
  unfold PQSB.Script.StarAllKeysForF PQSB.Script.StarGateAllKeysAccepts
  rfl

/-- **`ForgerBoundOnKeygen` for `tags-80-v2` (all 16 pubkeys, both branches):**
    proved unconditionally from `PQSB.dualBank_no_cross_replay_hasPrivate`,
    `PQSB.isTagV2Arrangement_iff_union`, `PQSB.Script.star_allkeys_tags80v2_secp`, and
    `mall_extract_depth0` / `mall_extract_depth1`, under `hdiff : ∀ i v ≠ 1, yHub v ≠ yGate i v`.
    Instantiates `tags80v2Alpha = tagV2AllKeysNum / secpQ^9 < 2^(-79.725)`. -/
theorem tags80v2_forgerBound
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v) :
    ForgerBoundOnKeygen (tags80v2Construction C yHub yGate) tags80v2Alpha := by
  classical
  intro H k hk g₀ ⟨w₀, hw₀⟩
  simp only [tags80v2Construction, tags80v2Search] at hw₀
  split_ifs at hw₀ with hok
  cases Option.some.inj hw₀
  obtain ⟨hinjPk, hExists⟩ := hok
  set p₀ : Bool × (Fin 8 → Fin 114) := hExists.choose
  set b₀ : Bool := p₀.1
  set es₀ : Fin 8 → Fin 114 := p₀.2
  have hp₀ : p₀ ∈ tags80v2Rel := hExists.choose_spec.1
  obtain ⟨hacc₀, hpriv₀, -, hA₀⟩ := tags80v2TagsOf_spec (mem_tags80v2Rel.mp hp₀)
  set ts₀ : Fin 4 → Fin 114 := tags80v2TagsOf b₀ es₀
  set G₀ : Finset (Fin 114) := univ.image es₀
  set Tg₀ : Finset (Fin 114) := univ.image ts₀
  set G₀_155 : Finset (Fin 155) := G₀.image (bankEmbed155 b₀)
  set Tg₀_155 : Finset (Fin 155) := Tg₀.image (bankEmbed155 b₀)
  have hG₀_card : G₀.card = 8 := PQSB.card_gates_of_tagV2Accepts hacc₀
  have hk_parts : k.1 ∈ support dualBankSecrets ∧ k.2 = HashChain.commit H k.1 := by
    simp only [GeneratedKey, tags80v2Construction, tags80v2Base, HashChain.keygen_eq,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    exact ⟨hx, rfl⟩
  have hinjCom : Function.Injective (HashChain.commit H k.1) := hk_parts.2 ▸ hinjPk
  have hsBankSep : IsSeparated 114 (fun j => k.1 (bankEmbed155 b₀ j)) :=
    mem_support_dualBankSecrets_bank_isSeparated hk_parts.1 b₀
  have hsBankDist := isSeparated_distinct hsBankSep
  set τ₀ := (tags80v2Construction C yHub yGate).full (mkTags80V2Payload H k b₀ es₀ ts₀)
  have hτ0 : ∀ j e v, τ₀ j = some ((e, 0), v) →
      e ∈ G₀_155 ∧ v = HashChain.honestVal H k.1 e 0 := by
    intro j e v hj
    simp only [τ₀, Construction.full, tags80v2Construction, tags80v2BaseOf, tags80v2SelOf,
      mkTags80V2Payload, Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨⟨rfl, -⟩, rfl⟩ := hj
      exact ⟨mem_image_of_mem _ (mem_image_of_mem es₀ (mem_univ _)), rfl⟩
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      exact absurd (congrArg Prod.snd hj.1) hne
  have hτAll : ∀ j m v, τ₀ j = some (m, v) →
      m.1 ∈ G₀_155 ∪ Tg₀_155 ∧ v = HashChain.honestVal H k.1 m.1 m.2 := by
    intro j m v hj
    simp only [τ₀, Construction.full, tags80v2Construction, tags80v2BaseOf, tags80v2SelOf,
      mkTags80V2Payload, Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_left _ (mem_image_of_mem _ (mem_image_of_mem es₀ (mem_univ _))), rfl⟩
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem ts₀ (mem_univ _))), rfl⟩
  have hsub : ∀ z : Tags80V2Chal,
      (∃ g : Tags80V2Payload,
        (tags80v2Construction C yHub yGate).check ((tags80v2Construction C yHub yGate).base.pk k) z g = true ∧
        (tags80v2Construction C yHub yGate).base.verify H ((tags80v2Construction C yHub yGate).base.pk k)
          ((tags80v2Construction C yHub yGate).baseOf g).1
          ((tags80v2Construction C yHub yGate).baseOf g).2 = true ∧
        (tags80v2Construction C yHub yGate).baseOf g ∈
          (tags80v2Construction C yHub yGate).base.mall H
            ((tags80v2Construction C yHub yGate).base.pk k) τ₀) →
      PQSB.Script.StarAllKeysEvent C PQSB.Script.tagV2D80
        (fun j => k.1 (bankEmbed155 b₀ j)) yHub yGate G₀ Tg₀ z := by
    rintro z ⟨g, hchk, hver, hmall⟩
    simp only [tags80v2Construction, tags80v2Check, decide_eq_true_eq] at hchk
    have hder : ∀ i : Fin 12,
        HashChain.Derivable' H τ₀ ((tags80v2BaseOf g).1 i).2 ((tags80v2BaseOf g).2 i) := hmall.2
    have hvf : tags80v2Base.verify H (HashChain.commit H k.1)
        (tags80v2BaseOf g).1 (tags80v2BaseOf g).2 = true := by
      have hpk_eq : (tags80v2Construction C yHub yGate).base.pk k = HashChain.commit H k.1 :=
        hk_parts.2
      rw [← hpk_eq]; exact hver
    obtain ⟨hadm, hopen⟩ := (HashChain.verify_iff (secrets := dualBankSecrets)
      (allowed := fun _ _ _ => true) (adm := tags80v2Adm) (ht := by decide)
      H (HashChain.commit H k.1) (tags80v2BaseOf g).1 (tags80v2BaseOf g).2).mp hvf
    simp only [tags80v2Adm, decide_eq_true_eq] at hadm
    obtain ⟨b', es', ts', hselEq, hacc'⟩ := hadm
    have hesEq : g.es = es' := funext fun i => by
      have hi := congrArg Prod.fst (congrFun hselEq ⟨i.val, by omega⟩)
      simp only [tags80v2BaseOf, tags80v2SelOf, i.isLt, ↓reduceDIte] at hi
      exact bankEmbed155_val_eq hi
    have htsEq : g.ts = ts' := funext fun j => by
      have hj := congrArg Prod.fst (congrFun hselEq ⟨8 + j.val, by omega⟩)
      have hnlt : ¬ 8 + j.val < 8 := by omega
      simp only [tags80v2BaseOf, tags80v2SelOf, hnlt, ↓reduceDIte, Nat.add_sub_cancel_left] at hj
      exact bankEmbed155_val_eq hj
    have hacc : PQSB.TagV2Accepts 114 g.es g.ts := by rwa [hesEq, htsEq]
    have hgate : ∀ i : Fin 8,
        bankEmbed155 g.branchIf (g.es i) ∈ G₀_155 ∧
        g.sVals i = k.1 (bankEmbed155 g.branchIf (g.es i)) := by
      intro i
      let idx : Fin 12 := ⟨i.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hsel : (tags80v2BaseOf g).1 idx = (bankEmbed155 g.branchIf (g.es i), 0) := by
        simp [tags80v2BaseOf, tags80v2SelOf, idx, i.isLt]
      have hval : (tags80v2BaseOf g).2 idx = .inl (g.sVals i) := by
        simp [tags80v2BaseOf, idx, i.isLt]
      rw [hsel, hval] at ho hd
      obtain ⟨heG, hsEq⟩ := mall_extract_depth0 H k.1 hinjCom τ₀ G₀_155 hτ0 ho hd
      exact ⟨heG, Sum.inl.inj hsEq⟩
    have htags : ∀ j : Fin 4, bankEmbed155 g.branchIf (g.ts j) ∈ G₀_155 ∪ Tg₀_155 := by
      intro j
      let idx : Fin 12 := ⟨8 + j.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hnlt : ¬ 8 + j.val < 8 := by omega
      have hsel : (tags80v2BaseOf g).1 idx = (bankEmbed155 g.branchIf (g.ts j), 1) := by
        simp [tags80v2BaseOf, tags80v2SelOf, idx, hnlt]
      have hval : (tags80v2BaseOf g).2 idx = .inr (g.tVals j) := by
        simp [tags80v2BaseOf, idx, hnlt]
      rw [hsel, hval] at ho hd
      exact mall_extract_depth1 H k.1 hinjCom τ₀ G₀_155 Tg₀_155 hτAll ho hd
    -- Dual-bank cross-replay impossibility forces `g.branchIf = b₀`!
    have hbEq : g.branchIf = b₀ := by
      by_contra hne
      have hnot : g.branchIf = !b₀ := by
        cases h1 : g.branchIf <;> cases h2 : b₀ <;> simp_all
      have hno := (PQSB.dualBank_no_cross_replay_hasPrivate (nShared := 73) (kPriv := 41)
        b₀ hacc₀ hpriv₀).2 g.es g.ts hacc
      rcases hno with ⟨i, hi⟩ | ⟨j, hj⟩
      · obtain ⟨x, hxG, hxEq⟩ := mem_image.mp (hgate i).1
        rw [hnot] at hxEq
        have heq := bankEntryEquiv155.injective hxEq
        exact hi (mem_image.mpr ⟨x, hxG, heq⟩)
      · rcases mem_union.mp (htags j) with h1 | h2
        · obtain ⟨x, hxG, hxEq⟩ := mem_image.mp h1
          rw [hnot] at hxEq
          exact hj (mem_image.mpr ⟨x, mem_union_left _ hxG, bankEntryEquiv155.injective hxEq⟩)
        · obtain ⟨x, hxT, hxEq⟩ := mem_image.mp h2
          rw [hnot] at hxEq
          exact hj (mem_image.mpr ⟨x, mem_union_right _ hxT, bankEntryEquiv155.injective hxEq⟩)
    have hgate_mem : ∀ i : Fin 8, g.es i ∈ G₀ := fun i => by
      have hm := (hgate i).1
      rw [hbEq] at hm
      obtain ⟨x, hx, hxEq⟩ := mem_image.mp hm
      exact (bankEmbed155_injective b₀ hxEq) ▸ hx
    have htag_mem : ∀ j : Fin 4, g.ts j ∈ G₀ ∪ Tg₀ := fun j => by
      have hm := htags j
      rw [hbEq] at hm
      rcases mem_union.mp hm with h1 | h2
      · obtain ⟨x, hx, hxEq⟩ := mem_image.mp h1
        exact mem_union_left _ ((bankEmbed155_injective b₀ hxEq) ▸ hx)
      · obtain ⟨x, hx, hxEq⟩ := mem_image.mp h2
        exact mem_union_right _ ((bankEmbed155_injective b₀ hxEq) ▸ hx)
    have hinj_es : Function.Injective g.es := PQSB.injective_of_tagV2Accepts hacc
    have hinj_ts : Function.Injective g.ts := PQSB.injective_tags_of_tagV2Accepts hacc
    have himg_es : univ.image g.es = G₀ := by
      apply eq_of_subset_of_card_le
      · intro a ha; obtain ⟨i, -, rfl⟩ := mem_image.mp ha; exact hgate_mem i
      · rw [card_image_of_injective _ hinj_es, card_univ, Fintype.card_fin, hG₀_card]
    have harr : PQSB.IsTagV2Arrangement 114 G₀ Tg₀ g.es g.ts :=
      (PQSB.isTagV2Arrangement_iff_union g.es g.ts).mpr
        ⟨hinj_es, himg_es, hinj_ts, htag_mem, hacc⟩
    have hsVals_eq : ∀ i, g.sVals i = k.1 (bankEmbed155 b₀ (g.es i)) := fun i => by
      rw [← hbEq]; exact (hgate i).2
    exact ⟨g.es, g.ts, harr, (starAllKeysForF_comp C yHub yGate _ _ g.es g.sVals hsVals_eq z).mp hchk⟩
  refine (prEvent_mono _ _ _ hsub).trans ?_
  rw [SampleableType.prEvent_uniformSample]
  have hden : Fintype.card Tags80V2Chal = PQSB.secpQ ^ 9 := by simp [Tags80V2Chal]
  rw [hden]
  unfold tags80v2Alpha
  have hcnt := PQSB.Script.star_allkeys_tags80v2_secp C hr hc
    (fun j => k.1 (bankEmbed155 b₀ j)) hsBankDist yHub yGate hdiff G₀ Tg₀ hA₀
  have hcnt' : (univ.filter (PQSB.Script.StarAllKeysEvent C PQSB.Script.tagV2D80
      (fun j => k.1 (bankEmbed155 b₀ j)) yHub yGate G₀ Tg₀)).card ≤
      PQSB.Script.tagV2AllKeysNum := by
    convert hcnt using 2
  have hle : ((univ.filter (PQSB.Script.StarAllKeysEvent C PQSB.Script.tagV2D80
      (fun j => k.1 (bankEmbed155 b₀ j)) yHub yGate G₀ Tg₀)).card : ℝ≥0∞) ≤
      (PQSB.Script.tagV2AllKeysNum : ℝ≥0∞) := by exact_mod_cast hcnt'
  exact ENNReal.div_le_div_right hle _

/-! ## 6. Dual-Bank Search Simulator (`Qs = 0`, `Γ = 2 * secpQ / (secpQ - 16)`) -/

/-- Extract scalar from a depth-0 `Val`. -/
def valToScalar (v : Tags80V2Val) : ZMod PQSB.secpQ :=
  match v with
  | .inl s => s
  | .inr _ => 0

/-- Extract tag from a depth-1 `Val`. -/
def valToTag (v : Tags80V2Val) : BitVec 160 :=
  match v with
  | .inl _ => 0
  | .inr t => t

/-- Exact dual-bank search simulator for `tags-80-v2`: draws `(b, es) ← tags80v2Rel`, hub digest
    `zHub ← ZMod secpQ`, and secret-independent annulus offsets `ps ← ∀ i, Bool × Tags80V2Ann i`;
    requests all `12` openings on Bank `b` via `requestAll` (`Qs = 0`) and reconstructs
    `z = starDiffsInv8 (zHub, fun i => exactAccParam s_i (ps i))`. -/
noncomputable def tags80v2Sim :
    Simulator Tags80V2In (BitVec 160) Tags80V2Pk Tags80V2Sel Tags80V2Val 12
      Tags80V2Payload Tags80V2Chal :=
  fun _pk => do
    let p ← $ᵗ {p // p ∈ tags80v2Rel}
    let zHub ← $ᵗ (ZMod PQSB.secpQ)
    let ps ← $ᵗ (∀ i : Fin 8, Bool × Tags80V2Ann i)
    let ts := tags80v2TagsOf p.1.1 p.1.2
    pure <| requestAll (tags80v2SelOf p.1.1 p.1.2 ts) fun resp =>
      let sVals : Fin 8 → ZMod PQSB.secpQ := fun i => valToScalar (resp ⟨i.val, by omega⟩)
      let tVals : Fin 4 → BitVec 160 := fun j => valToTag (resp ⟨8 + j.val, by omega⟩)
      let g : Tags80V2Payload :=
        { branchIf := p.1.1, es := p.1.2, ts := ts, sVals := sVals, tVals := tVals }
      let z : Tags80V2Chal := starDiffsInv8 (zHub, fun i => exactAccParam (sVals i) (ps i))
      (g, z)

/-- `tags80v2Sim` makes zero base-hash queries (`Qs = 0`). -/
theorem tags80v2_simBudget : SimBudget tags80v2Sim 0 := by
  intro pk s hs
  simp only [tags80v2Sim, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hs
  exact requestAll_within _ _

/-- Dual-bank simulation loss for `tags-80-v2`: `Γ = 2 * secpQ / (secpQ - 16)`
    (factor `2` for potential cross-bank overlap between Bank 0 and Bank 1 private scalars
    times the exact `1 / (1 - 16/q)` key-retry factor). -/
noncomputable def tags80v2Gamma : ℝ≥0∞ := 2 * keyRetryGamma 8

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
/-- **`SimulatableOnKeygen` for `tags-80-v2`:** proved unconditionally for
    `Γ = 2 * secpQ / (secpQ - 16)` using per-bank `IsSeparated 114` on both Bank 0 and Bank 1. -/
theorem tags80v2_simulatable :
    SimulatableOnKeygen (tags80v2Construction C yHub yGate) tags80v2Sim tags80v2Gamma := by
  have hrun_req : ∀ (H : Tags80V2In → BitVec 160) (k : Tags80V2Key)
      (p : Bool × (Fin 8 → Fin 114)) (zHub : ZMod PQSB.secpQ)
      (ps : ∀ i : Fin 8, Bool × Tags80V2Ann i),
      let ts := tags80v2TagsOf p.1 p.2
      let tree : SimTree Tags80V2In (BitVec 160) Tags80V2Sel Tags80V2Val 12
          (Tags80V2Payload × Tags80V2Chal) :=
        requestAll (tags80v2SelOf p.1 p.2 ts) fun resp =>
          let sVals : Fin 8 → ZMod PQSB.secpQ := fun i => valToScalar (resp ⟨i.val, by omega⟩)
          let tVals : Fin 4 → BitVec 160 := fun j => valToTag (resp ⟨8 + j.val, by omega⟩)
          ({ branchIf := p.1, es := p.2, ts := ts, sVals := sVals, tVals := tVals },
           starDiffsInv8 (zHub, fun i => exactAccParam (sVals i) (ps i)))
      tree.run tags80v2Base H k Requests.empty =
        some ((mkTags80V2Payload H k p.1 p.2 ts,
               starDiffsInv8 (zHub, fun i => exactAccParam (k.1 (bankEmbed155 p.1 (p.2 i))) (ps i))),
              (tags80v2Construction C yHub yGate).full (mkTags80V2Payload H k p.1 p.2 ts)) := by
    intro H k p zHub ps
    dsimp only
    rw [requestAll_run tags80v2Base (fun _ _ _ => rfl) H k]
    have hrespS : (fun i : Fin 8 =>
        valToScalar (tags80v2Base.sign H k ⟨i.val, by omega⟩
          (tags80v2SelOf p.1 p.2 (tags80v2TagsOf p.1 p.2) ⟨i.val, by omega⟩))) =
        fun i => k.1 (bankEmbed155 p.1 (p.2 i)) := by
      funext i
      simp [tags80v2Base, tags80v2SelOf, i.isLt, HashChain.sign_eq, HashChain.honestVal,
        HashChain.honestIn, HashChain.In.toVal, valToScalar]
    have hrespT : (fun j : Fin 4 =>
        valToTag (tags80v2Base.sign H k ⟨8 + j.val, by omega⟩
          (tags80v2SelOf p.1 p.2 (tags80v2TagsOf p.1 p.2) ⟨8 + j.val, by omega⟩))) =
        fun j => HashChain.chainOut H k.1 (bankEmbed155 p.1 (tags80v2TagsOf p.1 p.2 j)) 0 := by
      funext j
      have hnlt : ¬ 8 + j.val < 8 := by omega
      simp [tags80v2Base, tags80v2SelOf, hnlt, HashChain.sign_eq, HashChain.honestVal,
        HashChain.honestIn, HashChain.In.toVal, valToTag]
    refine congrArg some (Prod.ext (Prod.ext ?_ ?_) ?_)
    · simp only [mkTags80V2Payload, hrespS, hrespT]
    · exact congrArg starDiffsInv8
        (Prod.ext rfl (funext fun i => by dsimp only; rw [congrFun hrespS i]))
    · funext i
      simp only [Construction.full, tags80v2Construction, tags80v2BaseOf, tags80v2SelOf,
        mkTags80V2Payload, tags80v2Base, HashChain.sign_eq]
      split_ifs with hi <;> rfl
  refine ⟨?_, ?_⟩
  · intro H k _ s hs
    simp only [tags80v2Sim, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hs
    obtain ⟨p, -, zHub, -, ps, -, rfl⟩ := hs
    exact ⟨mkTags80V2Payload H k p.1.1 p.1.2 (tags80v2TagsOf p.1.1 p.1.2),
      starDiffsInv8 (zHub, fun i => exactAccParam (k.1 (bankEmbed155 p.1.1 (p.1.2 i))) (ps i)),
      hrun_req H k p.1 zHub ps⟩
  · intro H k hk E
    by_cases hinjPk : Function.Injective k.2
    · have hk1 : k.1 ∈ support dualBankSecrets := by
        simp only [GeneratedKey, tags80v2Construction, tags80v2Base, HashChain.keygen_eq,
          support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hk
        obtain ⟨x, hx, rfl⟩ := hk
        exact hx
      have hsep : ∀ b : Bool, IsSeparated 114 (fun j => k.1 (bankEmbed155 b j)) :=
        fun b => mem_support_dualBankSecrets_bank_isSeparated hk1 b
      have hL : ∀ i : Fin 8, 2 * PQSB.Lmax (PQSB.tagsV2D80 i - 28) < PQSB.secpQ :=
        fun i => PQSB.two_Lmax_lt_secpQ (tags80v2_D_le_59 i)
      have hle : ∀ i : Fin 8, PQSB.Lmax (PQSB.tagsV2D80 i - 29) ≤
          PQSB.Lmax (PQSB.tagsV2D80 i - 28) :=
        fun i => PQSB.Lmax_mono (by have := tags80v2_D_ge_29 i; omega)
      have hLleMax : ∀ i : Fin 8, PQSB.Lmax (PQSB.tagsV2D80 i - 28) ≤ segwitLMax :=
        fun i => PQSB.Lmax_mono (by have := tags80v2_D_le_59 i; omega)
      let sBank (b : Bool) (j : Fin 114) : ZMod PQSB.secpQ := k.1 (bankEmbed155 b j)
      let A (b : Bool) (i : Fin 8) (j : Fin 114) : Finset (ZMod PQSB.secpQ) :=
        exactAccSet PQSB.secpQ (PQSB.Lmax (PQSB.tagsV2D80 i - 29))
          (PQSB.Lmax (PQSB.tagsV2D80 i - 28)) (sBank b j)
      let gOf (p : Bool × (Fin 8 → Fin 114)) : Tags80V2Payload :=
        mkTags80V2Payload H k p.1 p.2 (tags80v2TagsOf p.1 p.2)
      let Ω_sim := {p // p ∈ tags80v2Rel} × ZMod PQSB.secpQ × (∀ i : Fin 8, Bool × Tags80V2Ann i)
      let Φ (ω : Ω_sim) : Tags80V2Chal :=
        starDiffsInv8 (ω.2.1, fun i => exactAccParam (sBank ω.1.1.1 (ω.1.1.2 i)) (ω.2.2 i))
      -- Per-bank bijection of `Φ` on `{ω : Ω_sim | ω.1.1.1 = b}` onto `S_raw b`
      let S_raw (b : Bool) : Finset Tags80V2Chal :=
        univ.filter fun z => ∃ es : Fin 8 → Fin 114,
          (b, es) ∈ tags80v2Rel ∧ ∀ i, starDAt8 z i ∈ A b i (es i)
      let S_good_b (b : Bool) : Finset Tags80V2Chal :=
        univ.filter fun z => ∃ es : Fin 8 → Fin 114,
          (b, es) ∈ tags80v2Rel ∧ (∀ i, starDAt8 z i ∈ A b i (es i)) ∧
            starKeysNonDegen8 z (sBank b) es
      let S_good : Finset Tags80V2Chal :=
        univ.filter fun z => ((tags80v2Construction C yHub yGate).search H k z).isSome = true
      let S_E : Finset Tags80V2Chal :=
        univ.filter fun z => ∃ g, (tags80v2Construction C yHub yGate).search H k z = some g ∧
          (g, z) ∈ E
      let S_simE : Finset Ω_sim := univ.filter fun ω => (gOf ω.1.1, Φ ω) ∈ E
      -- 1. `S_E.card ≤ S_simE.card` via polymorphic `card_le_of_surj_map`
      have hSE_le : S_E.card ≤ S_simE.card := by
        refine card_le_of_surj_map S_E S_simE Φ fun z hz => ?_
        simp only [S_E, mem_filter, mem_univ, true_and] at hz
        obtain ⟨g, hg, hE⟩ := hz
        simp only [tags80v2Construction, tags80v2Search, hinjPk, true_and] at hg
        split_ifs at hg with hex
        cases Option.some.inj hg
        set p := hex.choose
        have hp : p ∈ tags80v2Rel := hex.choose_spec.1
        have hdist := hex.choose_spec.2.1
        have hps : ∀ i : Fin 8, ∃ x : Bool × Tags80V2Ann i,
            exactAccParam (sBank p.1 (p.2 i)) x = starDAt8 z i := by
          intro i
          have hm : starDAt8 z i ∈ A p.1 i (p.2 i) :=
            (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mp (hdist i)
          obtain ⟨x, -, hx⟩ :=
            (exactAccParam_bijOn (sBank p.1 (p.2 i))
              ((hsep p.1).selfDisj_of_le (hLleMax i) (p.2 i))).surjOn (mem_coe.mpr hm)
          exact ⟨x, hx⟩
        let ω : Ω_sim := (⟨p, hp⟩, z (Fin.last 8), fun i => (hps i).choose)
        have hΦω : Φ ω = z := by
          simp only [Φ, ω]
          have hd : (fun i => exactAccParam (sBank p.1 (p.2 i)) (hps i).choose) = starDAt8 z :=
            funext fun i => (hps i).choose_spec
          rw [hd]
          exact starDiffsInv8_starDiffs8 z
        refine ⟨ω, ?_, hΦω⟩
        simp only [S_simE, mem_filter, mem_univ, true_and]
        rw [hΦω]
        exact hE
      -- 2. For each bank `b`, `(univ.filter (fun ω : Ω_sim => ω.1.1.1 = b)).card = (S_raw b).card`
      have hbank_card : ∀ b : Bool,
          (univ.filter fun ω : Ω_sim => ω.1.1.1 = b).card = (S_raw b).card := by
        intro b
        refine card_nbij Φ ?_ ?_ ?_
        · intro ω hω
          simp only [S_raw, mem_coe, mem_filter, mem_univ, true_and] at hω ⊢
          have hb : ω.1.1.1 = b := hω
          refine ⟨ω.1.1.2, ?_, fun i => ?_⟩
          · rw [← hb]; exact ω.1.2
          · have hd : starDAt8 (Φ ω) i = exactAccParam (sBank ω.1.1.1 (ω.1.1.2 i)) (ω.2.2 i) :=
              congrFun (congrArg Prod.snd (starDiffs8_starDiffsInv8 _)) i
            rw [hd, hb]
            exact exactAccParam_mem _ _
        · intro ω₁ hω₁ ω₂ hω₂ hΦeq
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hω₁ hω₂
          have hb₁ : ω₁.1.1.1 = b := hω₁
          have hb₂ : ω₂.1.1.1 = b := hω₂
          rcases ω₁ with ⟨⟨⟨b₁, es₁⟩, hp₁⟩, zH₁, ps₁⟩
          rcases ω₂ with ⟨⟨⟨b₂, es₂⟩, hp₂⟩, zH₂, ps₂⟩
          dsimp only at hb₁ hb₂
          cases hb₁; cases hb₂
          have hdEq := congrArg starDiffs8 hΦeq
          simp only [Φ, starDiffs8_starDiffsInv8, Prod.mk.injEq] at hdEq
          obtain ⟨rfl, hdFun⟩ := hdEq
          have hesEq : es₁ = es₂ := funext fun i => by
            by_contra hne
            have h1 : exactAccParam (sBank b (es₁ i)) (ps₁ i) ∈ A b i (es₁ i) :=
              exactAccParam_mem _ _
            have h2 : exactAccParam (sBank b (es₂ i)) (ps₂ i) ∈ A b i (es₂ i) :=
              exactAccParam_mem _ _
            rw [congrFun hdFun i] at h1
            exact disjoint_left.mp ((hsep b).exactPairDisj (hLleMax i) hne) h1 h2
          subst hesEq
          have hpsEq : ps₁ = ps₂ := funext fun i =>
            (exactAccParam_bijOn (sBank b (es₁ i))
              ((hsep b).selfDisj_of_le (hLleMax i) (es₁ i))).injOn
              (Set.mem_univ _) (Set.mem_univ _) (congrFun hdFun i)
          subst hpsEq
          rfl
        · intro z hz
          rw [mem_coe, mem_filter] at hz
          obtain ⟨es, hes, hda⟩ := hz.2
          have hps : ∀ i : Fin 8, ∃ x : Bool × Tags80V2Ann i,
              exactAccParam (sBank b (es i)) x = starDAt8 z i := by
            intro i
            obtain ⟨x, -, hx⟩ :=
              (exactAccParam_bijOn (sBank b (es i))
                ((hsep b).selfDisj_of_le (hLleMax i) (es i))).surjOn (mem_coe.mpr (hda i))
            exact ⟨x, hx⟩
          refine ⟨(⟨(b, es), hes⟩, z (Fin.last 8), fun i => (hps i).choose), ?_, ?_⟩
          · simp only [mem_coe, mem_filter, mem_univ, true_and]
          · simp only [Φ]
            have hd : (fun i => exactAccParam (sBank b (es i)) (hps i).choose) = starDAt8 z :=
              funext fun i => (hps i).choose_spec
            rw [hd]
            exact starDiffsInv8_starDiffs8 z
      -- 3. For each bank `b`, `(secpQ - 16) * (S_raw b).card ≤ secpQ * (S_good_b b).card ≤ secpQ * S_good.card`
      have hbank_lb : ∀ b : Bool,
          (PQSB.secpQ - 2 * 8) * (S_raw b).card ≤ PQSB.secpQ * S_good.card := by
        intro b
        let D_raw : Finset (Fin 8 → ZMod PQSB.secpQ) :=
          univ.filter fun d => ∃ es : Fin 8 → Fin 114,
            (b, es) ∈ tags80v2Rel ∧ ∀ i, d i ∈ A b i (es i)
        have hSraw_eq : (S_raw b).card = PQSB.secpQ * D_raw.card := by
          have : S_raw b = univ.filter fun z => starDAt8 z ∈ D_raw := by
            ext z; simp [S_raw, D_raw]
          rw [this, card_starDAt8_mem]
        have hSgood_b_eq : (S_good_b b).card =
            ∑ d ∈ D_raw, (univ.filter fun zHub : ZMod PQSB.secpQ =>
              ∃ es : Fin 8 → Fin 114, (b, es) ∈ tags80v2Rel ∧ (∀ i, d i ∈ A b i (es i)) ∧
                starKeysNonDegen8 (starDiffsInv8 (zHub, d)) (sBank b) es).card := by
          have hbij : (S_good_b b).card =
              (univ.filter fun p : ZMod PQSB.secpQ × (Fin 8 → ZMod PQSB.secpQ) =>
                p.2 ∈ D_raw ∧ ∃ es : Fin 8 → Fin 114,
                  (b, es) ∈ tags80v2Rel ∧ (∀ i, p.2 i ∈ A b i (es i)) ∧
                    starKeysNonDegen8 (starDiffsInv8 p) (sBank b) es).card := by
            refine card_bijective starDiffsEquiv8 starDiffsEquiv8.bijective fun z => ?_
            simp only [S_good_b, D_raw, starDiffsEquiv8, Equiv.coe_fn_mk, mem_filter, mem_univ,
              true_and, starDiffs8]
            have hinv : starDiffsInv8 (z (Fin.last 8), starDAt8 z) = z := starDiffsInv8_starDiffs8 z
            rw [hinv]
            constructor
            · rintro ⟨es, hes, hda, hnd⟩; exact ⟨⟨es, hes, hda⟩, es, hes, hda, hnd⟩
            · rintro ⟨-, es, hes, hda, hnd⟩; exact ⟨es, hes, hda, hnd⟩
          rw [hbij, card_filter, Fintype.sum_prod_type_right]
          have hsum_filt : ∀ d : Fin 8 → ZMod PQSB.secpQ,
              (∑ zHub : ZMod PQSB.secpQ,
                if d ∈ D_raw ∧ ∃ es : Fin 8 → Fin 114, (b, es) ∈ tags80v2Rel ∧
                    (∀ i, d i ∈ A b i (es i)) ∧
                    starKeysNonDegen8 (starDiffsInv8 (zHub, d)) (sBank b) es then 1 else 0) =
              if d ∈ D_raw then
                (univ.filter fun zHub : ZMod PQSB.secpQ =>
                  ∃ es : Fin 8 → Fin 114, (b, es) ∈ tags80v2Rel ∧ (∀ i, d i ∈ A b i (es i)) ∧
                    starKeysNonDegen8 (starDiffsInv8 (zHub, d)) (sBank b) es).card
              else 0 := by
            intro d
            split_ifs with hd
            · simp only [hd, true_and, card_filter]
            · simp only [hd, false_and, ↓reduceIte, sum_const_zero]
          simp_rw [hsum_filt, sum_ite_mem, univ_inter]
        have hD_lb : (PQSB.secpQ - 2 * 8) * D_raw.card ≤ (S_good_b b).card := by
          rw [hSgood_b_eq]
          calc (PQSB.secpQ - 2 * 8) * D_raw.card
              = ∑ _d ∈ D_raw, (PQSB.secpQ - 2 * 8) := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ d ∈ D_raw, (univ.filter fun zHub : ZMod PQSB.secpQ =>
                  ∃ es : Fin 8 → Fin 114, (b, es) ∈ tags80v2Rel ∧ (∀ i, d i ∈ A b i (es i)) ∧
                    starKeysNonDegen8 (starDiffsInv8 (zHub, d)) (sBank b) es).card := by
                refine sum_le_sum fun d hd => ?_
                rw [mem_filter] at hd
                obtain ⟨es, hes, hda⟩ := hd.2
                refine (card_starKeysNonDegen8_zHub_ge (sBank b) es d).trans
                  (card_le_card fun zHub hz => ?_)
                rw [mem_filter] at hz ⊢
                exact ⟨mem_univ _, es, hes, hda, hz.2⟩
        have hsub_good : S_good_b b ⊆ S_good := by
          intro z hz
          simp only [S_good_b, S_good, mem_filter, mem_univ, true_and] at hz ⊢
          obtain ⟨es, hes, hda, hnd⟩ := hz
          simp only [tags80v2Construction, tags80v2Search, hinjPk, true_and]
          have hex : ∃ p ∈ tags80v2Rel,
              (∀ i, PQSB.DistPredExact (PQSB.Lmax (PQSB.tagsV2D80 i - 29))
                (PQSB.Lmax (PQSB.tagsV2D80 i - 28)) (starDAt8 z i)
                (k.1 (bankEmbed155 p.1 (p.2 i)))) ∧
              starKeysNonDegen8 z (fun j => k.1 (bankEmbed155 p.1 j)) p.2 :=
            ⟨(b, es), hes,
              fun i => (distPredExact_iff_mem_exactAccSet (hL i) (hle i) _ _).mpr (hda i), hnd⟩
          simp [hex]
        rw [hSraw_eq]
        calc (PQSB.secpQ - 2 * 8) * (PQSB.secpQ * D_raw.card)
            = PQSB.secpQ * ((PQSB.secpQ - 2 * 8) * D_raw.card) := by ring
          _ ≤ PQSB.secpQ * (S_good_b b).card := Nat.mul_le_mul_left _ hD_lb
          _ ≤ PQSB.secpQ * S_good.card := Nat.mul_le_mul_left _ (card_le_card hsub_good)
      -- 4. Combine Bank 0 and Bank 1: `(secpQ - 16) * Fintype.card Ω_sim ≤ 2 * secpQ * S_good.card`
      have hΩ_split : Fintype.card Ω_sim = (S_raw true).card + (S_raw false).card := by
        rw [← hbank_card true, ← hbank_card false, ← card_univ]
        have hpart := card_filter_add_card_filter_not (s := (univ : Finset Ω_sim))
          (p := fun ω => ω.1.1.1 = true)
        have hfalse : (univ.filter fun ω : Ω_sim => ¬ ω.1.1.1 = true) =
            univ.filter fun ω : Ω_sim => ω.1.1.1 = false := by
          ext ω; simp
        rw [hfalse] at hpart
        exact hpart.symm
      have hΩ_lb : (PQSB.secpQ - 2 * 8) * Fintype.card Ω_sim ≤ 2 * PQSB.secpQ * S_good.card := by
        calc (PQSB.secpQ - 2 * 8) * Fintype.card Ω_sim
            = (PQSB.secpQ - 2 * 8) * (S_raw true).card + (PQSB.secpQ - 2 * 8) * (S_raw false).card := by
                rw [hΩ_split, mul_add]
          _ ≤ PQSB.secpQ * S_good.card + PQSB.secpQ * S_good.card :=
                Nat.add_le_add (hbank_lb true) (hbank_lb false)
          _ = 2 * PQSB.secpQ * S_good.card := by ring
      -- 5. Rewrite simulator probability and conclude in `ℝ≥0∞`
      have hsim :
          Pr{let s ← tags80v2Sim ((tags80v2Construction C yHub yGate).base.pk k)}[
              ∃ o ∈ (tags80v2Construction C yHub yGate).simOut H k s, o ∈ E] =
          (S_simE.card : ℝ≥0∞) / (Fintype.card Ω_sim : ℝ≥0∞) := by
        have hsim1 :
            Pr{let s ← tags80v2Sim ((tags80v2Construction C yHub yGate).base.pk k)}[
                ∃ o ∈ (tags80v2Construction C yHub yGate).simOut H k s, o ∈ E] =
            Pr{let p ← $ᵗ {p // p ∈ tags80v2Rel}
               let zHub ← $ᵗ (ZMod PQSB.secpQ)
               let ps ← $ᵗ (∀ i : Fin 8, Bool × Tags80V2Ann i)}[
                (gOf p.1, starDiffsInv8 (zHub, fun i => exactAccParam (sBank p.1.1 (p.1.2 i)) (ps i))) ∈ E] := by
          simp only [tags80v2Sim, Construction.simOut, prEvent_norm]
          refine prEvent_bind_congr' _ _ _ fun p =>
            prEvent_bind_congr' _ _ _ fun zHub => ?_
          have hps : ∀ ps : ∀ i : Fin 8, Bool × Tags80V2Ann i,
              (∃ o ∈ ((requestAll (tags80v2SelOf p.1.1 p.1.2 (tags80v2TagsOf p.1.1 p.1.2)) fun resp =>
                ({ branchIf := p.1.1, es := p.1.2, ts := tags80v2TagsOf p.1.1 p.1.2,
                   sVals := fun i : Fin 8 => valToScalar (resp ⟨i.val, by omega⟩),
                   tVals := fun j : Fin 4 => valToTag (resp ⟨8 + j.val, by omega⟩) },
                 starDiffsInv8 (zHub, fun i => exactAccParam (valToScalar (resp ⟨i.val, by omega⟩)) (ps i)))).run
                tags80v2Base H k Requests.empty).map Prod.fst, o ∈ E) ↔
              (gOf p.1, starDiffsInv8 (zHub, fun i => exactAccParam (sBank p.1.1 (p.1.2 i)) (ps i))) ∈ E := by
            intro ps
            have hr := hrun_req H k p.1 zHub ps
            dsimp only at hr
            rw [hr]
            simp [gOf, sBank]
          exact le_antisymm
            (prEvent_mono _ _ _ fun ps h => (hps ps).mp h)
            (prEvent_mono _ _ _ fun ps h => (hps ps).mpr h)
        have hprod :
            Pr{let ω ← $ᵗ Ω_sim}[(gOf ω.1.1, Φ ω) ∈ E] =
            Pr{let p ← $ᵗ {p // p ∈ tags80v2Rel}
               let zHub ← $ᵗ (ZMod PQSB.secpQ)
               let ps ← $ᵗ (∀ i : Fin 8, Bool × Tags80V2Ann i)}[
              (gOf p.1, starDiffsInv8 (zHub, fun i => exactAccParam (sBank p.1.1 (p.1.2 i)) (ps i))) ∈ E] := by
          simp only [Ω_sim, Φ, SampleableType.uniformSample_prod_eq_bind, bind_assoc, prEvent_norm]
        rw [hsim1, ← hprod, SampleableType.prEvent_uniformSample]
      unfold successProb
      rw [hsim, SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
      set Ndom : ℕ := Fintype.card Tags80V2Chal
      have hΩ_pos : 0 < Fintype.card Ω_sim := Fintype.card_pos
      have hΩ_ne0 : (Fintype.card Ω_sim : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hΩ_pos.ne'
      have hΩ_top : (Fintype.card Ω_sim : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hsub_pos : 0 < PQSB.secpQ - 2 * 8 := by have := tags80v2_2h_lt_secpQ; omega
      have hsub_ne0 : ((PQSB.secpQ - 2 * 8 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hsub_pos.ne'
      have hsub_top : ((PQSB.secpQ - 2 * 8 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hratio : (Fintype.card Ω_sim : ℝ≥0∞) ≤ tags80v2Gamma * (S_good.card : ℝ≥0∞) := by
        unfold tags80v2Gamma keyRetryGamma
        rw [div_eq_mul_inv, ← mul_assoc (2 : ℝ≥0∞), mul_right_comm (2 * (PQSB.secpQ : ℝ≥0∞)),
          ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hsub_ne0) (Or.inl hsub_top)]
        have hcast : (((PQSB.secpQ - 2 * 8) * Fintype.card Ω_sim : ℕ) : ℝ≥0∞) ≤
            ((2 * PQSB.secpQ * S_good.card : ℕ) : ℝ≥0∞) := by exact_mod_cast hΩ_lb
        simp only [Nat.cast_mul, Nat.cast_ofNat] at hcast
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
        _ ≤ (tags80v2Gamma * ((S_good.card : ℝ≥0∞) / (Ndom : ℝ≥0∞))) *
              ((S_simE.card : ℝ≥0∞) / (Fintype.card Ω_sim : ℝ≥0∞)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv (S_good.card : ℝ≥0∞), ← mul_assoc]
            gcongr
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun z hz => ?_) zero_le
      obtain ⟨g, hg, -⟩ := hz
      simp only [tags80v2Construction, tags80v2Search, hinjPk, false_and, ↓reduceDIte] at hg
      cases hg

/-! ## 7. Witness Extraction, Concrete Lock Script, and Script Soundness Bridge -/

/-- Default dummy payload used only when concrete witness extraction returns `none`. -/
def tags80v2DefaultPayload : Tags80V2Payload where
  branchIf := true
  es := fun _ => 0
  ts := fun _ => 0
  sVals := fun _ => 0
  tVals := fun _ => 0

/-- Deterministic, zero-oracle-query witness-to-payload extractor for `tags-80-v2`.
    Reads the branch selector `castToBool (tagV2WitBranch w)`, decodes the 8 witness pool numbers
    `tagV2WitIdx w i`, replays `PQSB.tagV2PoolRunDepth` on `List.finRange 114`, parses each gate
    opening's DER scalar from `tagV2WitSigma w i`, and decodes each 20-byte tag `tagV2WitTag w k`. -/
def tags80v2ExtractPayload (w : List ByteArray) : Option Tags80V2Payload :=
  let b := PQSB.Script.castToBool (PQSB.Script.tagV2WitBranch w)
  let numOpt : Fin 8 → Option Nat := fun i =>
    match PQSB.Script.decodeNum (PQSB.Script.tagV2WitIdx w i) with
    | some z => if 0 ≤ z then some z.toNat else none
    | none => none
  if hnum : ∀ i : Fin 8, (numOpt i).isSome then
    let nums : Fin 8 → Nat := fun i => (numOpt i).get (hnum i)
    match PQSB.tagV2PoolRunDepth (List.finRange 114) nums with
    | none => none
    | some (es, ts, _) =>
      let sOpt : Fin 8 → Option (ZMod PQSB.secpQ) := fun i =>
        match PQSB.Script.parseStrictDER (PQSB.Script.tagV2WitSigma w i) with
        | some (_, sS, _) => some (sS : ZMod PQSB.secpQ)
        | none => none
      if hs : ∀ i : Fin 8, (sOpt i).isSome then
        some
          { branchIf := b
            es := es
            ts := ts
            sVals := fun i => (sOpt i).get (hs i)
            tVals := fun k => byteArrayToBitVec160 (PQSB.Script.tagV2WitTag w k) }
      else none
  else none

/-- Witness-level `HASH160`/`RIPEMD160` consistency predicate for `tags-80-v2` linking Bitcoin
    Script hash ops on the concrete witness openings to the two-link `HashChain` oracle `H`.
    Does **not** assume `TagV2OpeningBound`: preimage/collision resistance is proved by
    `hashChainBaseBound155`. -/
def Tags80V2WitnessHashChainOK (ops : PQSB.Script.CryptoOps)
    (H : Tags80V2In → BitVec 160) (_pk : Tags80V2Pk) (w : List ByteArray) : Prop :=
  (∀ i : Fin 8, ∃ rS sS,
    PQSB.Script.parseStrictDER (PQSB.Script.tagV2WitSigma w i) = some (rS, sS, 1) ∧
    (rS : ZMod PQSB.secpQ) = C.r ∧
    ops.hash160 (PQSB.Script.tagV2WitSigma w i) =
      bitVec160ToByteArray (H (.inr (0, H (.inl (sS : ZMod PQSB.secpQ)))))) ∧
  (∀ k : Fin 4,
    ops.ripemd160 (PQSB.Script.tagV2WitTag w k) =
      bitVec160ToByteArray (H (.inr (0, byteArrayToBitVec160 (PQSB.Script.tagV2WitTag w k)))))

/-- Concrete P2WSH witness script for `tags-80-v2` generated from `pk`, `pubOfPk pk`, and `padOfPk pk`. -/
def tags80v2LockScript (pubOfPk padOfPk : Tags80V2Pk → ByteArray) (pk : Tags80V2Pk) : ByteArray :=
  PQSB.Script.tagV2Script (sharedOfPk pk) (bank0OfPk pk) (bank1OfPk pk)
    (pubOfPk pk) (padOfPk pk) PQSB.Script.tagV2D80

/-- Concrete `OP_CODESEPARATOR` suffixes of `tags80v2LockScript` (`d = 9`). -/
def tags80v2CodeAfterSep (pubOfPk padOfPk : Tags80V2Pk → ByteArray) (pk : Tags80V2Pk)
    (k : Fin 9) : ByteArray :=
  PQSB.Script.tagV2CodeAfterSep (sharedOfPk pk) (bank0OfPk pk) (bank1OfPk pk)
    (pubOfPk pk) (padOfPk pk) PQSB.Script.tagV2D80 k

/-- Core extraction lemma: any `evalSegwitV0`-accepted witness on `tags80v2LockScript` under
    `CryptoSpec` and `Tags80V2WitnessHashChainOK` produces an extracted `TagV2Cert`, a matching
    payload `g` with `tags80v2ExtractPayload w = some g`, `tags80v2Base.verify = true`, and
    `tags80v2Check = true` (without assuming `TagV2OpeningBound` or `hdiff`). -/
private theorem tags80v2_evalSegwit_extract_core
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (pubOfPk padOfPk : Tags80V2Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : Tags80V2In → BitVec 160) (pk : Tags80V2Pk) (z : Tags80V2Chal)
    (hz : ∀ k : Fin 9, dig .witnessV0 (tags80v2CodeAfterSep pubOfPk padOfPk pk k) 1 = z k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tags80v2CodeAfterSep pubOfPk padOfPk pk (Fin.last 8)) v = yHub v)
    (hyGate : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tags80v2CodeAfterSep pubOfPk padOfPk pk i.castSucc) v = yGate i v)
    (w : List ByteArray)
    (hacc : PQSB.Script.evalSegwitV0 ops (tags80v2LockScript pubOfPk padOfPk pk) w = true)
    (hhc : Tags80V2WitnessHashChainOK C ops H pk w) :
    ∃ (cert : PQSB.Script.TagV2Cert) (g : Tags80V2Payload),
      PQSB.Script.TagV2Extracted ops C dig decodePt
        (sharedOfPk pk) (bank0OfPk pk) (bank1OfPk pk) (pubOfPk pk) (padOfPk pk)
        PQSB.Script.tagV2D80 w cert ∧
      g.branchIf = cert.branchIf ∧ g.es = cert.es ∧ g.ts = cert.tags ∧
      tags80v2ExtractPayload w = some g ∧
      tags80v2Base.verify H pk (tags80v2BaseOf g).1 (tags80v2BaseOf g).2 = true ∧
      (tags80v2Construction C yHub yGate).check pk z g = true := by
  have hs : ∀ j : Fin 73, (sharedOfPk pk j).size = 20 := fun j => bitVec160ToByteArray_size _
  have hb0 : ∀ j : Fin 41, (bank0OfPk pk j).size = 20 := fun j => bitVec160ToByteArray_size _
  have hb1 : ∀ j : Fin 41, (bank1OfPk pk j).size = 20 := fun j => bitVec160ToByteArray_size _
  obtain ⟨cert, hext⟩ := PQSB.Script.tags80v2_accept_extract ops C dig decodePt hspec
    (sharedOfPk pk) (bank0OfPk pk) (bank1OfPk pk) (pubOfPk pk) (padOfPk pk) PQSB.Script.tagV2D80
    hs hb0 hb1 (hpub pk) (hpad pk) PQSB.Script.tagV2D80_limitsValid
    PQSB.Script.TagV2Certificates.tagV2D80_deadZone_zero_hits w hacc
  obtain ⟨nums, rest, hpool, hnums⟩ := hext.picks_from_witness
  have hdepth := PQSB.tagV2PoolRunDepth_of_tagV2PoolRun hpool
  obtain ⟨hhcS, hhcT⟩ := hhc
  have hsVal : ∀ i : Fin 8, ∃ rS sS,
      PQSB.Script.parseStrictDER (PQSB.Script.tagV2WitSigma w i) = some (rS, sS, 1) ∧
      (rS : ZMod PQSB.secpQ) = C.r ∧
      H (.inr (0, H (.inl (sS : ZMod PQSB.secpQ)))) = pk (bankEmbed155 cert.branchIf (cert.es i)) := by
    intro i
    obtain ⟨rS, sS, hder, hrS, hhash⟩ := hhcS i
    have hcom := hext.sigma_commit i
    rw [hhash, tagV2BankComs_ofPk] at hcom
    exact ⟨rS, sS, hder, hrS, bitVec160ToByteArray_injective hcom⟩
  have htVal : ∀ k : Fin 4,
      H (.inr (0, byteArrayToBitVec160 (PQSB.Script.tagV2WitTag w k))) =
        pk (bankEmbed155 cert.branchIf (cert.tags k)) := by
    intro k
    have hcom := hext.tag_commit k
    rw [hhcT k, tagV2BankComs_ofPk] at hcom
    exact bitVec160ToByteArray_injective hcom
  let g : Tags80V2Payload :=
    { branchIf := cert.branchIf
      es := cert.es
      ts := cert.tags
      sVals := fun i => ((hsVal i).choose_spec.choose : ZMod PQSB.secpQ)
      tVals := fun k => byteArrayToBitVec160 (PQSB.Script.tagV2WitTag w k) }
  have hextract : tags80v2ExtractPayload w = some g := by
    unfold tags80v2ExtractPayload
    have hnumSome : ∀ i : Fin 8,
        (match PQSB.Script.decodeNum (PQSB.Script.tagV2WitIdx w i) with
          | some z => if 0 ≤ z then some z.toNat else none
          | none => none).isSome = true := by
      intro i; rw [hnums i]; simp
    rw [dite_eq_left hnumSome]
    dsimp only
    have hnumsEq : (fun i : Fin 8 =>
        (match PQSB.Script.decodeNum (PQSB.Script.tagV2WitIdx w i) with
          | some z => if 0 ≤ z then some z.toNat else none
          | none => none).get (hnumSome i)) = nums := by
      funext i
      have hni := hnums i
      simp only [hni, Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte, Option.get_some,
        Int.toNat_natCast]
    rw [hnumsEq, hdepth]
    dsimp only
    have hsSome : ∀ i : Fin 8,
        (match PQSB.Script.parseStrictDER (PQSB.Script.tagV2WitSigma w i) with
          | some (_, sS, _) => some (sS : ZMod PQSB.secpQ)
          | none => none).isSome = true := by
      intro i; rw [(hsVal i).choose_spec.choose_spec.1]; rfl
    rw [dite_eq_left hsSome]
    dsimp only [g]
    rw [Option.some.injEq, Tags80V2Payload.mk.injEq]
    refine ⟨hext.branch_eq.symm, rfl, rfl, ?_, rfl⟩
    funext i
    have hspeci := (hsVal i).choose_spec.choose_spec.1
    apply Option.some.inj
    rw [Option.some_get]
    conv_lhs => rw [hspeci]
  have hbase : tags80v2Base.verify H pk (tags80v2BaseOf g).1 (tags80v2BaseOf g).2 = true := by
    unfold tags80v2Base HashChain.scheme
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · unfold tags80v2Adm
      simp only [decide_eq_true_eq]
      exact ⟨cert.branchIf, cert.es, cert.tags, rfl, hext.accepts⟩
    · intro idx
      unfold tags80v2BaseOf tags80v2SelOf HashChain.checkOpening
      by_cases hi : idx.val < 8
      · simp only [hi, ↓reduceDIte, HashChain.Val.toIn, HashChain.evalIn, HashChain.In.level,
          HashChain.hashTo, decide_eq_true_eq]
        exact (hsVal ⟨idx.val, hi⟩).choose_spec.choose_spec.2.2
      · simp only [hi, ↓reduceDIte, HashChain.Val.toIn, HashChain.evalIn, HashChain.In.level,
          HashChain.hashTo, decide_eq_true_eq]
        exact htVal ⟨idx.val - 8, by omega⟩
  have hchk : (tags80v2Construction C yHub yGate).check pk z g = true := by
    classical
    simp only [tags80v2Construction, tags80v2Check, decide_eq_true_eq]
    refine ⟨cert.pkSlot, ?_⟩
    obtain ⟨A, B, rS, sS, vS, xT, tT, vT, hAll⟩ := hext.star_ecv
    have hOpen : ∀ j : Fin 8,
        PQSB.ECV C.G C.xc (A j) (z j.castSucc) C.r (g.sVals j) ∧
        PQSB.ECV C.G C.xc (B j) (z (Fin.last 8)) C.r (g.sVals j) := by
      intro j
      obtain ⟨-, -, hpS, -, -, -, -, -, -, -, -, -, -, eSA, eSB, -, -⟩ := hAll j
      obtain ⟨hder_j, hr_j, -⟩ := (hsVal j).choose_spec.choose_spec
      have hEq := hpS.symm.trans hder_j
      obtain ⟨hrEq, hsEq, hvEq⟩ : rS j = (hsVal j).choose ∧
          sS j = (hsVal j).choose_spec.choose ∧ vS j = 1 := by simpa using hEq
      have hcode_eq : ∀ k : Fin 9,
          PQSB.Script.tagV2CodeAfterSep (sharedOfPk pk) (bank0OfPk pk) (bank1OfPk pk)
            (pubOfPk pk) (padOfPk pk) PQSB.Script.tagV2D80 k =
          tags80v2CodeAfterSep pubOfPk padOfPk pk k := fun _ => rfl
      rw [hcode_eq, hvEq, hz, hrEq, hr_j, hsEq] at eSA eSB
      exact ⟨eSA, eSB⟩
    have hdigHub : ∀ (v : Fin 256),
        dig .witnessV0 (PQSB.Script.tagV2CodeAfterSep (sharedOfPk pk) (bank0OfPk pk) (bank1OfPk pk)
          (pubOfPk pk) (padOfPk pk) PQSB.Script.tagV2D80 (Fin.last 8)) v =
        PQSB.dig yHub v (z (Fin.last 8)) := fun v => by
      by_cases hv : v = 1
      · subst hv; rw [PQSB.dig, ite_eq_left rfl]; exact hz (Fin.last 8)
      · rw [PQSB.dig, ite_eq_right hv]; exact hyHub v hv
    have hdigGate : ∀ (i : Fin 8) (v : Fin 256),
        dig .witnessV0 (PQSB.Script.tagV2CodeAfterSep (sharedOfPk pk) (bank0OfPk pk) (bank1OfPk pk)
          (pubOfPk pk) (padOfPk pk) PQSB.Script.tagV2D80 i.castSucc) v =
        PQSB.dig (yGate i) v (z i.castSucc) := fun i v => by
      by_cases hv : v = 1
      · subst hv; rw [PQSB.dig, ite_eq_left rfl]; exact hz i.castSucc
      · rw [PQSB.dig, ite_eq_right hv]; exact hyGate i v hv
    intro i
    obtain ⟨-, -, -, -, -, -, -, -, hx0, hxq, ht0, htq, hlen, -, -, eTA, eTPk⟩ := hAll i
    obtain ⟨_, _, _, -, -, -, -, -, -, h63, -, hdep, -⟩ := hext.T_sig i
    have hdep63 : PQSB.Script.tagV2SlotDepth PQSB.Script.tagV2D80 i (cert.pkSlot i) ≤ 63 := by omega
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
        rw [PQSB.Script.tagV2SlotDepth_self] at hlen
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
  exact ⟨cert, g, hext, rfl, rfl, rfl, hextract, hbase, hchk⟩

/-- **Script Soundness Bridge for `tags-80-v2`:**
    Any `evalSegwitV0`-accepted witness on `PQSB.Script.tagV2Script` at `tagV2D80` under
    `CryptoSpec` and `Tags80V2WitnessHashChainOK` whose extracted certificate satisfies
    `TagV2OpeningBound` against a `hasPrivate 73` honest disclosure `(bHonest, esH, tsH)` yields
    `cert` and `g = tags80v2ExtractPayload w` satisfying:
    1. `cert.branchIf = bHonest` (dual-bank cross-replay eliminated via `tagV2_branch_eq_honest`),
    2. `PQSB.IsTagV2Arrangement 114 (image esH) (image tsH) cert.es cert.tags`,
    3. full `verifyWith (tags80v2Construction C yHub yGate)` acceptance (`tags80v2Base.verify = true`
       and `tags80v2Check = true`). -/
theorem tags80v2_script_soundness_bridge {M : Type}
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (pubOfPk padOfPk : Tags80V2Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : Tags80V2In → BitVec 160) (pk : Tags80V2Pk)
    (chal : M × (BitVec 256 × BitVec 32) → Tags80V2Chal) (m : M) (ρ : BitVec 256 × BitVec 32)
    (hz : ∀ k : Fin 9,
      dig .witnessV0 (tags80v2CodeAfterSep pubOfPk padOfPk pk k) 1 = chal (m, ρ) k)
    (hyHub : ∀ v : Fin 256, v ≠ 1 →
      dig .witnessV0 (tags80v2CodeAfterSep pubOfPk padOfPk pk (Fin.last 8)) v = yHub v)
    (hyGate : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (tags80v2CodeAfterSep pubOfPk padOfPk pk i.castSucc) v = yGate i v)
    (bHonest : Bool) (esH : Fin 8 → Fin 114) (tsH : Fin 4 → Fin 114)
    (haccH : PQSB.TagV2Accepts 114 esH tsH)
    (hpriv : PQSB.hasPrivate 73 (univ.image esH) (univ.image tsH))
    (sGlobal : PQSB.BankEntry 73 41 → ZMod PQSB.secpQ)
    (w : List ByteArray)
    (hacc : PQSB.Script.evalSegwitV0 ops (tags80v2LockScript pubOfPk padOfPk pk) w = true)
    (hhc : Tags80V2WitnessHashChainOK C ops H pk w)
    (hbind : ∀ cert, PQSB.Script.TagV2Extracted ops C dig decodePt
        (sharedOfPk pk) (bank0OfPk pk) (bank1OfPk pk) (pubOfPk pk) (padOfPk pk)
        PQSB.Script.tagV2D80 w cert →
      PQSB.Script.TagV2OpeningBound C bHonest (univ.image esH) (univ.image tsH) sGlobal w cert) :
    ∃ (cert : PQSB.Script.TagV2Cert) (g : Tags80V2Payload),
      cert.branchIf = bHonest ∧
      PQSB.IsTagV2Arrangement 114 (univ.image esH) (univ.image tsH) cert.es cert.tags ∧
      tags80v2ExtractPayload w = some g ∧
      verifyWith (tags80v2Construction C yHub yGate)
        (fun pk' _ z g' => (tags80v2Construction C yHub yGate).check pk' z g')
        H chal pk m ρ g = true := by
  obtain ⟨cert, g, hext, -, -, -, hextr, hbase, hchk⟩ :=
    tags80v2_evalSegwit_extract_core C yHub yGate ops dig decodePt hspec pubOfPk padOfPk hpub hpad
      H pk (chal (m, ρ)) hz hyHub hyGate w hacc hhc
  have hbd := hbind cert hext
  obtain ⟨hbEq, hmemG, hmemU⟩ := PQSB.Script.tagV2_branch_eq_honest haccH hpriv hext hbd
  have hinj : Function.Injective cert.es := PQSB.injective_of_tagV2Accepts hext.accepts
  have htinj : Function.Injective cert.tags := PQSB.injective_tags_of_tagV2Accepts hext.accepts
  have hGcard : (univ.image esH).card = 8 := PQSB.card_gates_of_tagV2Accepts haccH
  have himg : univ.image cert.es = univ.image esH := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro e hm; obtain ⟨i, -, rfl⟩ := mem_image.mp hm; exact hmemG i
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hGcard]
  have harr : PQSB.IsTagV2Arrangement 114 (univ.image esH) (univ.image tsH) cert.es cert.tags :=
    (PQSB.isTagV2Arrangement_iff_union cert.es cert.tags).mpr
      ⟨hinj, himg, htinj, hmemU, hext.accepts⟩
  refine ⟨cert, g, hbEq, harr, hextr, ?_⟩
  unfold verifyWith
  simp only [Bool.and_eq_true]
  exact ⟨hbase, hchk⟩

/-! ## 8. Headline Layer-1 Corollaries (`B = 2^24` Shipping, `B = 2^28` Comparison, Capped, Strong) -/

/-- **Headline Corollary — `tags-80-v2` at shipping epoch `B = 2^24` (Changed-Message One-Time
    Unforgeability):**
    For Standard Lock v2 (dual-bank `N = 114`, `73` shared + `41` private, `155` commitments,
    `h = 8` star gates, `c = 4` deferred tags, `D = tagV2D80`, `μ = 1`), 32-bit XOR-masked
    locktimes, 256-bit salts, and any epoch schedule of width `≤ 2^24` over `E_ep` epochs, every
    classical adversary with budgets `(Qc, Qh)` satisfies:
    `adv ≤ (12772/10000) · (2q/(q - 16)) · baseBound155(Qh) + baseBound155(Qh) + saltError(Qc, E_ep, 2^256) + (Qc + 1) · α`,
    where `12772/10000 < 2^0.354` (`PQSB.tags80V2_twoLevel_C_valid_B24_bits`) and
    `α = tags80v2Alpha < 2^(-79.725)` (all 16 pubkeys, `tags80v2Alpha_bits`). -/
theorem unforgeable_twoLevel_tags80v2_B24
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (Qc Qh : Nat)
    (adv : Adversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256 × BitVec 32)
      Tags80V2Chal Tags80V2Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags80v2Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags80v2Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((12772 : ℝ≥0∞) / 10000) * tags80v2Gamma * hashChainBaseBound155 Qh +
      hashChainBaseBound155 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags80v2Alpha := by
  have h := unforgeable_twoLevel_resources (tags80v2Construction C yHub yGate) BitVec.xor sched
    (2 ^ 24) tags80v2Sim tags80v2Alpha tags80v2Gamma ((12772 : ℝ≥0∞) / 10000)
    hashChainBaseBound155 Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags80v2_forgerBound C yHub yGate hr hc hdiff)
    (tags80v2_simulatable C yHub yGate)
    (tags80v2_epochRatioBound_B24 C yHub yGate)
    (fun q B_adv hB => dualBank_baseBound_le _ _ (by decide) q B_adv hB)
    hQc hQh tags80v2_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

/-- **Capped-Try Corollary — `tags-80-v2` at `B = 2^24` for arbitrary try cap `T`.** -/
theorem unforgeable_twoLevel_tags80v2_B24_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (T Qc Qh : Nat)
    (adv : Adversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256 × BitVec 32)
      Tags80V2Chal Tags80V2Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags80v2Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags80v2Construction C yHub yGate) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 24) locktimeIdx24 T)) adv ≤
      ((12772 : ℝ≥0∞) / 10000) * tags80v2Gamma * hashChainBaseBound155 Qh +
      hashChainBaseBound155 Qh +
      saltError Qc ((T + 2 ^ 24 - 1) / 2 ^ 24) (2 ^ 256) + (Qc + 1) * tags80v2Alpha :=
  unforgeable_twoLevel_tags80v2_B24 C yHub yGate hr hc hdiff
    (EpochSchedule.capped (by decide : 0 < 2 ^ 24) locktimeIdx24 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

/-- **Comparison Corollary — `tags-80-v2` at `B = 2^28`:**
    replaces `12772/10000` (`< 0.354` bits) with `8179/1000` (`< 3.032` bits, via
    `PQSB.tags80V2_twoLevel_ratio_valid_B28_le`). -/
theorem unforgeable_twoLevel_tags80v2_B28
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (Qc Qh : Nat)
    (adv : Adversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256 × BitVec 32)
      Tags80V2Chal Tags80V2Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags80v2Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags80v2Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((8179 : ℝ≥0∞) / 1000) * tags80v2Gamma * hashChainBaseBound155 Qh +
      hashChainBaseBound155 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags80v2Alpha := by
  have h := unforgeable_twoLevel_resources (tags80v2Construction C yHub yGate) BitVec.xor sched
    (2 ^ 28) tags80v2Sim tags80v2Alpha tags80v2Gamma ((8179 : ℝ≥0∞) / 1000)
    hashChainBaseBound155 Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags80v2_forgerBound C yHub yGate hr hc hdiff)
    (tags80v2_simulatable C yHub yGate)
    (tags80v2_epochRatioBound_B28 C yHub yGate)
    (fun q B_adv hB => dualBank_baseBound_le _ _ (by decide) q B_adv hB)
    hQc hQh tags80v2_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

/-- **Capped-Try Corollary — `tags-80-v2` at `B = 2^28` for arbitrary try cap `T`.** -/
theorem unforgeable_twoLevel_tags80v2_B28_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    (T Qc Qh : Nat)
    (adv : Adversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256 × BitVec 32)
      Tags80V2Chal Tags80V2Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags80v2Construction C yHub yGate) changedMessageRule
        (twoLevelSigner (tags80v2Construction C yHub yGate) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)) adv ≤
      ((8179 : ℝ≥0∞) / 1000) * tags80v2Gamma * hashChainBaseBound155 Qh +
      hashChainBaseBound155 Qh +
      saltError Qc ((T + 2 ^ 28 - 1) / 2 ^ 28) (2 ^ 256) + (Qc + 1) * tags80v2Alpha :=
  unforgeable_twoLevel_tags80v2_B28 C yHub yGate hr hc hdiff
    (EpochSchedule.capped (by decide : 0 < 2 ^ 28) locktimeIdx28 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

/-- **Strong (Changed-Label) Corollary — `tags-80-v2` at `B = 2^24` (Theorem C).** -/
theorem strong_unforgeable_twoLevel_tags80v2_B24
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (Qc Qh : Nat)
    (adv : Adversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256 × BitVec 32)
      Tags80V2Chal Tags80V2Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags80v2Construction C yHub yGate) changedLabelRule
        (twoLevelSigner (tags80v2Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((12772 : ℝ≥0∞) / 10000) * tags80v2Gamma * hashChainBaseBound155 Qh +
      hashChainBaseBound155 Qh +
      saltError (Qc + 1) E_ep (2 ^ 256) +
      (Qc + 1) * (tags80v2Alpha / (1 - ENNReal.ofReal (PQSB.tags80V2ValidPMax : ℝ))) := by
  have hpMaxLt : ENNReal.ofReal (PQSB.tags80V2ValidPMax : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by exact_mod_cast tags80V2ValidPMax_lt_one)
  have hC := strong_unforgeable_twoLevel (tags80v2Construction C yHub yGate) BitVec.xor sched
    (2 ^ 24) tags80v2Sim tags80v2Alpha tags80v2Gamma ((12772 : ℝ≥0∞) / 10000)
    (ENNReal.ofReal (PQSB.tags80V2ValidPMax : ℝ)) Qc adv
    bitVecXor_isMaskAction hsched
    (tags80v2_forgerBound C yHub yGate hr hc hdiff)
    (tags80v2_simulatable C yHub yGate)
    (tags80v2_epochRatioBound_B24 C yHub yGate)
    (fun H k _ => tags80v2_successProb_le_validPMax C yHub yGate H k)
    hpMaxLt hQc
  have hB1 : Malleable.advantage (tags80v2Construction C yHub yGate).base
      ((tags80v2Construction C yHub yGate).simReduction tags80v2Sim adv) ≤
      hashChainBaseBound155 Qh := by
    have hW := (tags80v2Construction C yHub yGate).simReduction_within tags80v2Sim adv Qh 0
      hQh tags80v2_simBudget
    have hle := dualBank_baseBound_le (fun _ _ _ => true) tags80v2Adm (by decide) (Qh + 0) _ hW
    rw [Nat.add_zero] at hle
    exact hle
  have hB2 : Malleable.advantage (tags80v2Construction C yHub yGate).base
      ((tags80v2Construction C yHub yGate).botReduction adv) ≤ hashChainBaseBound155 Qh := by
    change Malleable.advantage tags80v2Base _ ≤ _
    exact dualBank_baseBound_le _ _ (by decide) Qh _
      ((tags80v2Construction C yHub yGate).botReduction_within adv Qh hQh)
  rw [card_bitVec256] at hC
  exact hC.trans (by gcongr)

/-- **Strong (Changed-Label) Corollary — `tags-80-v2` at `B = 2^28` (Theorem C).** -/
theorem strong_unforgeable_twoLevel_tags80v2_B28
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hdiff : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 → yHub v ≠ yGate i v)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (Qc Qh : Nat)
    (adv : Adversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256 × BitVec 32)
      Tags80V2Chal Tags80V2Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags80v2Construction C yHub yGate) changedLabelRule
        (twoLevelSigner (tags80v2Construction C yHub yGate) BitVec.xor sched) adv ≤
      ((8179 : ℝ≥0∞) / 1000) * tags80v2Gamma * hashChainBaseBound155 Qh +
      hashChainBaseBound155 Qh +
      saltError (Qc + 1) E_ep (2 ^ 256) +
      (Qc + 1) * (tags80v2Alpha / (1 - ENNReal.ofReal (PQSB.tags80V2ValidPMax : ℝ))) := by
  have hpMaxLt : ENNReal.ofReal (PQSB.tags80V2ValidPMax : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by exact_mod_cast tags80V2ValidPMax_lt_one)
  have hC := strong_unforgeable_twoLevel (tags80v2Construction C yHub yGate) BitVec.xor sched
    (2 ^ 28) tags80v2Sim tags80v2Alpha tags80v2Gamma ((8179 : ℝ≥0∞) / 1000)
    (ENNReal.ofReal (PQSB.tags80V2ValidPMax : ℝ)) Qc adv
    bitVecXor_isMaskAction hsched
    (tags80v2_forgerBound C yHub yGate hr hc hdiff)
    (tags80v2_simulatable C yHub yGate)
    (tags80v2_epochRatioBound_B28 C yHub yGate)
    (fun H k _ => tags80v2_successProb_le_validPMax C yHub yGate H k)
    hpMaxLt hQc
  have hB1 : Malleable.advantage (tags80v2Construction C yHub yGate).base
      ((tags80v2Construction C yHub yGate).simReduction tags80v2Sim adv) ≤
      hashChainBaseBound155 Qh := by
    have hW := (tags80v2Construction C yHub yGate).simReduction_within tags80v2Sim adv Qh 0
      hQh tags80v2_simBudget
    have hle := dualBank_baseBound_le (fun _ _ _ => true) tags80v2Adm (by decide) (Qh + 0) _ hW
    rw [Nat.add_zero] at hle
    exact hle
  have hB2 : Malleable.advantage (tags80v2Construction C yHub yGate).base
      ((tags80v2Construction C yHub yGate).botReduction adv) ≤ hashChainBaseBound155 Qh := by
    change Malleable.advantage tags80v2Base _ ≤ _
    exact dualBank_baseBound_le _ _ (by decide) Qh _
      ((tags80v2Construction C yHub yGate).botReduction_within adv Qh hQh)
  rw [card_bitVec256] at hC
  exact hC.trans (by gcongr)

end ConcreteLock

/-! ## 9. Public SHA-256 ROM + End-to-End Bitcoin Corollaries for `tags-80-v2` (`2×` and Normal) -/

/-- Non-`SIGHASH_ALL` hub/gate distinctness predicate modulo `secpQ`: checks that for every gate
    `i : Fin 8` and non-`0x01` sighash byte `v ≠ 1`, the reduced hub digest differs from the
    reduced gate digest. Depends only on `v ≠ 1`. -/
noncomputable def nonAllHubGateDistinct8 (f : Fin 9 → Fin 256 → Fin (2 ^ 256)) : Bool :=
  @decide (∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
    secp256k1ZModReduction.reduce (f (Fin.last 8) v) ≠
    secp256k1ZModReduction.reduce (f i.castSucc v)) (Classical.propDecidable _)

private theorem nonAllHubGateDistinct8_eq_true_iff (f : Fin 9 → Fin 256 → Fin (2 ^ 256)) :
    nonAllHubGateDistinct8 f = true ↔
    ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
      secp256k1ZModReduction.reduce (f (Fin.last 8) v) ≠
      secp256k1ZModReduction.reduce (f i.castSucc v) := by
  unfold nonAllHubGateDistinct8
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

section Sha256ROBitcoin

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)

/-- Key-independent base construction for `tags-80-v2` used with `verifyWith` and `RO`-derived
    non-`SIGHASH_ALL` checks. -/
noncomputable def tags80v2BaseConstruction :
    Construction Tags80V2In (BitVec 160) Tags80V2Key Tags80V2Pk Tags80V2Sel Tags80V2Val 12
      Tags80V2Chal Tags80V2Payload :=
  tags80v2Construction C (fun _ => 0) (fun _ _ => 0)

/-- Non-`SIGHASH_ALL` verifier check for `tags-80-v2` parameterized by a raw 256-bit digest table
    `f : Fin 9 → Fin 256 → Fin (2 ^ 256)`, guarding with `nonAllHubGateDistinct8 f` so the
    all-16-key `ForgerBoundLOnKeygen` holds unconditionally for every `f`. In the concrete
    changed-payment theorems (Section 10), failure of `nonAllHubGateDistinct8` is bounded
    explicitly as a mod-`secpQ` SHA-256d collision (`(2 * nColl.choose 2) / 2^256`). -/
noncomputable def tags80v2CheckOfNonAll (f : Fin 9 → Fin 256 → Fin (2 ^ 256))
    (pk : Tags80V2Pk) (z : Tags80V2Chal) (g : Tags80V2Payload) : Bool :=
  nonAllHubGateDistinct8 f &&
    tags80v2Check C
      (fun v => secp256k1ZModReduction.reduce (f (Fin.last 8) v))
      (fun i v => secp256k1ZModReduction.reduce (f i.castSucc v))
      pk z g

private theorem starAllKeysForF_congr_nonAll
    (yHub yHub' : Fin 256 → ZMod PQSB.secpQ)
    (yGate yGate' : Fin 8 → Fin 256 → ZMod PQSB.secpQ)
    (hHub : ∀ v ≠ 1, yHub v = yHub' v)
    (hGate : ∀ i, ∀ v ≠ 1, yGate i v = yGate' i v)
    (sVals : Fin 8 → ZMod PQSB.secpQ) (z : Tags80V2Chal) :
    PQSB.Script.StarAllKeysForF C PQSB.Script.tagV2D80 sVals yHub yGate id z ↔
    PQSB.Script.StarAllKeysForF C PQSB.Script.tagV2D80 sVals yHub' yGate' id z := by
  have hdigH : ∀ v, PQSB.dig yHub v (z (Fin.last 8)) = PQSB.dig yHub' v (z (Fin.last 8)) := by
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
  unfold PQSB.Script.StarAllKeysForF PQSB.Script.StarGateAllKeysAccepts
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

private theorem tags80v2CheckOfNonAll_nonAllOnly
    (f₁ f₂ : Fin 9 → Fin 256 → Fin (2 ^ 256)) (pk : Tags80V2Pk)
    (z : Tags80V2Chal) (g : Tags80V2Payload)
    (h : ∀ i v, v ≠ 1 → f₁ i v = f₂ i v) :
    tags80v2CheckOfNonAll C f₁ pk z g = tags80v2CheckOfNonAll C f₂ pk z g := by
  have h1 : nonAllHubGateDistinct8 f₁ = nonAllHubGateDistinct8 f₂ := by
    rw [Bool.eq_iff_iff, nonAllHubGateDistinct8_eq_true_iff, nonAllHubGateDistinct8_eq_true_iff]
    refine forall_congr' fun i => forall_congr' fun v => imp_congr_right fun hv => ?_
    rw [h (Fin.last 8) v hv, h i.castSucc v hv]
  have h2 :
      tags80v2Check C (fun v => secp256k1ZModReduction.reduce (f₁ (Fin.last 8) v))
        (fun i v => secp256k1ZModReduction.reduce (f₁ i.castSucc v)) pk z g =
      tags80v2Check C (fun v => secp256k1ZModReduction.reduce (f₂ (Fin.last 8) v))
        (fun i v => secp256k1ZModReduction.reduce (f₂ i.castSucc v)) pk z g := by
    rw [Bool.eq_iff_iff]
    simp only [tags80v2Check, decide_eq_true_eq]
    exact starAllKeysForF_congr_nonAll C _ _ _ _
      (fun v hv => congrArg secp256k1ZModReduction.reduce (h (Fin.last 8) v hv))
      (fun i v hv => congrArg secp256k1ZModReduction.reduce (h i.castSucc v hv)) g.sVals z
  unfold tags80v2CheckOfNonAll
  rw [h1, h2]

private theorem tags80v2CheckOfNonAll_forgerBound {M : Type}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (f : Fin 9 → Fin 256 → Fin (2 ^ 256)) :
    ForgerBoundLOnKeygen (tags80v2BaseConstruction C)
      (fun pk (_ : M × (BitVec 256 × BitVec 32)) z g => tags80v2CheckOfNonAll C f pk z g)
      tags80v2Alpha := by
  intro H k hk _ g₀ hg₀
  by_cases hd : nonAllHubGateDistinct8 f = true
  · have hdiff : ∀ (i : Fin 8) (v : Fin 256), v ≠ 1 →
        secp256k1ZModReduction.reduce (f (Fin.last 8) v) ≠
        secp256k1ZModReduction.reduce (f i.castSucc v) :=
      (nonAllHubGateDistinct8_eq_true_iff f).mp hd
    let yHub : Fin 256 → ZMod PQSB.secpQ := fun v =>
      secp256k1ZModReduction.reduce (f (Fin.last 8) v)
    let yGate : Fin 8 → Fin 256 → ZMod PQSB.secpQ := fun i v =>
      secp256k1ZModReduction.reduce (f i.castSucc v)
    have hk' : GeneratedKey (tags80v2Construction C yHub yGate) H k := hk
    have hg₀' : ∃ w, (tags80v2Construction C yHub yGate).search H k w = some g₀ := hg₀
    have hfb := tags80v2_forgerBound C yHub yGate hr hc hdiff H k hk' g₀ hg₀'
    refine (le_of_eq ?_).trans hfb
    exact prEvent_iff _ _ _ fun z => exists_congr fun g => by
      have hfull : (tags80v2BaseConstruction C).full g₀ =
          (tags80v2Construction C yHub yGate).full g₀ := rfl
      rw [hfull]
      simp only [tags80v2CheckOfNonAll, hd, Bool.true_and, tags80v2BaseConstruction,
        tags80v2Construction, yHub, yGate]
  · have hfalse : nonAllHubGateDistinct8 f = false := Bool.eq_false_iff.mpr hd
    have hzero :
        Pr{let z ← $ᵗ Tags80V2Chal}[
          ∃ g, tags80v2CheckOfNonAll C f ((tags80v2BaseConstruction C).base.pk k) z g = true ∧
            (tags80v2BaseConstruction C).base.verify H ((tags80v2BaseConstruction C).base.pk k)
              ((tags80v2BaseConstruction C).baseOf g).1 ((tags80v2BaseConstruction C).baseOf g).2 = true ∧
            (tags80v2BaseConstruction C).baseOf g ∈
              (tags80v2BaseConstruction C).base.mall H ((tags80v2BaseConstruction C).base.pk k)
                ((tags80v2BaseConstruction C).full g₀)] = 0 :=
      prEvent_eq_zero_of_forall_not _ _ fun z ⟨g, hchk, _⟩ => by
        simp [tags80v2CheckOfNonAll, hfalse] at hchk
    dsimp only
    rw [hzero]
    exact zero_le

/-- Generic public SHA-256 ROM two-level bound for `tags-80-v2` at any epoch-width certificate
    `(B, CK)`. -/
private theorem unforgeable_twoLevel_tags80v2_sha256RO_of_ratio
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80V2Pk → Bip143VaultSpec 9)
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
    (hratio : EpochRatioBound (tags80v2BaseConstruction C) B CK)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256) (BitVec 32)
      Tags80V2Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    advSha256TwoLevel (tags80v2BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80v2CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      CK * tags80v2Gamma * hashChainBaseBound155 qH +
      hashChainBaseBound155 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80v2Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  have hmain := unforgeable_twoLevel_sha256RO (tags80v2BaseConstruction C) hKdfBound specOfPk
    hht hseq hSigBound toMsg hmSpk secp256k1ZModReduction (tags80v2CheckOfNonAll C)
    (tags80v2CheckOfNonAll_nonAllOnly C) BitVec.xor sched B (kdfIdxUInt64 hE)
    tags80v2Sim tags80v2Alpha tags80v2Gamma CK hashChainBaseBound155 0 qH qR adv
    bitVecXor_isMaskAction hsched (tags80v2CheckOfNonAll_forgerBound C hr hc)
    (tags80v2_simulatable C (fun _ => 0) (fun _ _ => 0)) hratio
    (fun q B_adv hB => dualBank_baseBound_le _ _ (by decide) q B_adv hB)
    tags80v2_simBudget hb
  simpa only [Nat.add_zero, secp256k1ZModReduction_bias] using hmain

/-- **Public SHA-256 ROM Theorem for `tags-80-v2` Two-Level (`2×`) at shipping width `B = 2^24`:**
    Models public SHA-256 as a single random oracle `R` (`single R` for KDF, `double R(R(·))`
    for `hashPrevouts`, `hashSequence`, `hashOutputs`, and all ALL/non-ALL BIP-143 sighashes). -/
theorem unforgeable_twoLevel_tags80v2_sha256RO_B24
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80V2Pk → Bip143VaultSpec 9)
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
    (adv : SingleROAdversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256) (BitVec 32)
      Tags80V2Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    advSha256TwoLevel (tags80v2BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80v2CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((12772 : ℝ≥0∞) / 10000) * tags80v2Gamma * hashChainBaseBound155 qH +
      hashChainBaseBound155 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80v2Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags80v2_sha256RO_of_ratio C hr hc hKdfBound specOfPk hht hseq hSigBound
    toMsg hmSpk hE sched (2 ^ 24) ((12772 : ℝ≥0∞) / 10000) hsched
    (tags80v2_epochRatioBound_B24 C (fun _ => 0) (fun _ _ => 0)) qH qR adv hb

/-- **Public SHA-256 ROM Theorem for `tags-80-v2` Two-Level (`2×`) at comparison width `B = 2^28`.** -/
theorem unforgeable_twoLevel_tags80v2_sha256RO_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80V2Pk → Bip143VaultSpec 9)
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
    (adv : SingleROAdversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256) (BitVec 32)
      Tags80V2Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    advSha256TwoLevel (tags80v2BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80v2CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv ≤
      ((8179 : ℝ≥0∞) / 1000) * tags80v2Gamma * hashChainBaseBound155 qH +
      hashChainBaseBound155 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80v2Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags80v2_sha256RO_of_ratio C hr hc hKdfBound specOfPk hht hseq hSigBound
    toMsg hmSpk hE sched (2 ^ 28) ((8179 : ℝ≥0∞) / 1000) hsched
    (tags80v2_epochRatioBound_B28 C (fun _ => 0) (fun _ _ => 0)) qH qR adv hb

/-- **Headline End-to-End Bitcoin Corollary for `tags-80-v2` Two-Level (`2×`) at `B = 2^24`:**
    Public SHA-256 ROM + Layer-2 BIP-143 composed with `BitcoinRefinementAssumptions`. -/
theorem unforgeable_twoLevel_tags80v2_bitcoin_B24
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80V2Pk → Bip143VaultSpec 9)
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
    (adv : SingleROAdversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256) (BitVec 32)
      Tags80V2Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (tags80v2BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80v2CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    realForgeProb ≤
      ((12772 : ℝ≥0∞) / 10000) * tags80v2Gamma * hashChainBaseBound155 qH +
      hashChainBaseBound155 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80v2Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags80v2_sha256RO_B24 C hr hc hKdfBound specOfPk hht hseq
      hSigBound toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

/-- **End-to-End Bitcoin Corollary for `tags-80-v2` Two-Level (`2×`) at comparison width `B = 2^28`.** -/
theorem unforgeable_twoLevel_tags80v2_bitcoin_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80V2Pk → Bip143VaultSpec 9)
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
    (adv : SingleROAdversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256) (BitVec 32)
      Tags80V2Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256TwoLevel (tags80v2BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80v2CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) adv)) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    realForgeProb ≤
      ((8179 : ℝ≥0∞) / 1000) * tags80v2Gamma * hashChainBaseBound155 qH +
      hashChainBaseBound155 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80v2Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_twoLevel_tags80v2_sha256RO_B28 C hr hc hKdfBound specOfPk hht hseq
      hSigBound toMsg hmSpk hE sched hsched qH qR adv hb
    gcongr)

/-- **Public SHA-256 ROM Theorem for `tags-80-v2` Normal (`fresh`) Mode:**
    `C = 1` (no epoch-ratio factor), `T` tries at fixed `nLockTime = lt₀`. -/
theorem unforgeable_fresh_tags80v2_sha256RO
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : Tags80V2Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256) (BitVec 32)
      Tags80V2Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 9 * T + 9
    let nIn := qR + T + 9 * T + 256 * 9 + 4
    advSha256Fresh (tags80v2BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80v2CheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv ≤
      tags80v2Gamma * hashChainBaseBound155 qH +
      hashChainBaseBound155 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags80v2Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  have hmain := unforgeable_fresh_sha256RO (tags80v2BaseConstruction C) hKdfBound specOfPk
    hht hseq hSigBound toMsg hmSpk secp256k1ZModReduction (tags80v2CheckOfNonAll C)
    (tags80v2CheckOfNonAll_nonAllOnly C) (freshLabelAt lt₀) (kdfIdxUInt64 hT)
    tags80v2Sim tags80v2Alpha tags80v2Gamma hashChainBaseBound155 0 qH qR adv
    (tags80v2CheckOfNonAll_forgerBound C hr hc)
    (tags80v2_simulatable C (fun _ => 0) (fun _ _ => 0))
    (fun q B_adv hB => dualBank_baseBound_le _ _ (by decide) q B_adv hB)
    tags80v2_simBudget hb
  simpa only [Nat.add_zero, secp256k1ZModReduction_bias] using hmain

/-- **Headline End-to-End Bitcoin Corollary for `tags-80-v2` Normal (`fresh`) Mode.** -/
theorem unforgeable_fresh_tags80v2_bitcoin
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : Tags80V2Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (qH qR : Nat)
    (adv : SingleROAdversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256) (BitVec 32)
      Tags80V2Payload (BoundedBytes maxLen))
    (hb : SingleROTotalBudgetOK adv qH qR)
    (realForgeProb : ℝ≥0∞)
    (href : BitcoinRefinementAssumptions realForgeProb
      (advSha256Fresh (tags80v2BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80v2CheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) adv)) :
    let nOut := qR + T + 1
    let nSig := qR + 9 * T + 9
    let nIn := qR + T + 9 * T + 256 * 9 + 4
    realForgeProb ≤
      tags80v2Gamma * hashChainBaseBound155 qH +
      hashChainBaseBound155 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags80v2Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      href.epsCore + href.epsImpl :=
  href.refines.trans (by
    have h := unforgeable_fresh_tags80v2_sha256RO C hr hc hKdfBound specOfPk hht hseq hSigBound
      toMsg hmSpk lt₀ hT qH qR adv hb
    gcongr)

end Sha256ROBitcoin

/-! ## 10. Concrete Changed-Payment Refinement & Explicit Non-ALL Collision Bound (`tags-80-v2`) -/

section ConcreteBitcoin

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)

/-- **Concrete Script-to-`verifyWith` Soundness Bridge for `tags-80-v2`:**
    Given `evalSegwitV0 = true` on `tags80v2LockScript`, `CryptoSpec`, BIP-143 digest agreement
    with `R`, `Tags80V2WitnessHashChainOK`, and `nonAllHubGateDistinct8 = true` on `(m, s, lt)`,
    derives `tags80v2ExtractPayload w = some g` and full `verifyWith ... (checkOfNonAllSha256 ...)`
    without taking `TagV2Extracted` or `TagV2OpeningBound` as inputs. -/
theorem tags80v2_evalSegwit_to_verifyWith {M : Type} {maxLen : Nat}
    (h36 : 36 ≤ maxLen)
    (specOfPk : Tags80V2Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (pubOfPk padOfPk : Tags80V2Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (H : Tags80V2In → BitVec 160) (R : BoundedBytes maxLen → Bytes32)
    (pk : Tags80V2Pk) (m : M) (s : BitVec 256) (lt : BitVec 32) (w : List ByteArray)
    (ops : PQSB.Script.CryptoOps)
    (dig : PQSB.Script.SigVersion → ByteArray → Fin 256 → ZMod PQSB.secpQ)
    (decodePt : ByteArray → Option E)
    (hspec : PQSB.Script.CryptoSpec ops C dig decodePt)
    (hacc : PQSB.Script.evalSegwitV0 ops (tags80v2LockScript pubOfPk padOfPk pk) w = true)
    (hdig : ∀ (k : Fin 9) (v : Fin 256),
      dig .witnessV0 (tags80v2CodeAfterSep pubOfPk padOfPk pk k) v =
        secp256k1ZModReduction.reduce
          (bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
            (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
            R (toMsg m) s lt k v))
    (hhc : Tags80V2WitnessHashChainOK C ops H pk w)
    (hdist : nonAllHubGateDistinct8
      (fun k v => bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
        (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _)
        R (toMsg m) s lt k v) = true) :
    ∃ g, tags80v2ExtractPayload w = some g ∧
      verifyWith (tags80v2BaseConstruction C)
        (checkOfNonAllSha256 h36 specOfPk hSigBound toMsg (tags80v2CheckOfNonAll C) R)
        H (sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R)
        pk m (s, lt) g = true := by
  let fR : Fin 9 → Fin 256 → Fin (2 ^ 256) := fun k v =>
    bip143NonAllSha256dDigest (by omega) ((specOfPk pk).toContextWithR h36 R)
      (bip143EncodeSig_toContext_le (specOfPk pk) (hSigBound pk) _ _) R (toMsg m) s lt k v
  let yHub : Fin 256 → ZMod PQSB.secpQ := fun v => secp256k1ZModReduction.reduce (fR (Fin.last 8) v)
  let yGate : Fin 8 → Fin 256 → ZMod PQSB.secpQ := fun i v =>
    secp256k1ZModReduction.reduce (fR i.castSucc v)
  have hz : ∀ k : Fin 9, dig .witnessV0 (tags80v2CodeAfterSep pubOfPk padOfPk pk k) 1 =
      sha256dChal h36 (specOfPk pk) (hSigBound pk) toMsg secp256k1ZModReduction R (m, s, lt) k :=
    fun k => by
      rw [hdig k 1]
      exact bip143NonAllSha256dDigest_one_eq_sha256dChal h36 (specOfPk pk) (hht pk) (hSigBound pk)
        toMsg secp256k1ZModReduction R m s lt k
  obtain ⟨_, g, -, -, -, -, hextr, hbase, hchk⟩ :=
    tags80v2_evalSegwit_extract_core C yHub yGate ops dig decodePt hspec pubOfPk padOfPk hpub hpad
      H pk _ hz (fun v _ => hdig (Fin.last 8) v) (fun i v _ => hdig i.castSucc v) w hacc hhc
  refine ⟨g, hextr, ?_⟩
  unfold verifyWith checkOfNonAllSha256 tags80v2CheckOfNonAll tags80v2BaseConstruction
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

/-- `Sha256OutTree` boundedness variant where each step's bad set has length `≤ 2 * prev`. -/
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

/-- `bip143GeneralPreimage` is injective in the suffix index `i : Fin d`. -/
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

/-- Query a single preimage `p` against the adaptive collision-tracking tree (0 nodes if cached,
    1 `.query` node otherwise). -/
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

/-- Query `p` and then `embed32 (R p)` (2 SHA-256 stages = `sha256d`). -/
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

/-- Query a list of preimages via `collQueryOne` (≤ `ps.length` queries). -/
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

/-- Query a list of preimages via `collQueryDouble` (≤ `2 * ps.length` queries). -/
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

/-- Walk a `SingleROStrategy` over `(H, R)`, caching all `R`-queries in the collision tree. -/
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

/-- Single-output preimage list (`1` element) for `SIGHASH_SINGLE` digest evaluation. -/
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

/-- Terminal collision-tree suffix querying all SHA-256d inputs needed to evaluate
    `nonAllHubGateDistinct8` on the adversary's output `(m, s, lt)` (at most `512 * 9 + 8` queries). -/
private def collCheckNonAll8 {M : Type} (h36 : 36 ≤ maxLen)
    (spec : Bip143VaultSpec 9)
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
      (List.finRange 9).map fun k =>
        toBoundedBytes (bip143GeneralPreimage ctx k oh (uint32EquivBitVec32.symm lt) v) (by
          rw [bip143GeneralPreimage_length]
          exact bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)
  collQueryDoubleList (by omega) preList c4 fun _ => .done

private theorem collCheckNonAll8_fresh {M : Type} (h36 : 36 ≤ maxLen)
    (spec : Bip143VaultSpec 9)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M) (s : BitVec 256) (lt : BitVec 32) (c : CollCache maxLen) :
    (collCheckNonAll8 h36 spec hSigBound toMsg m s lt c).Fresh (c.map Prod.fst) :=
  collQueryDouble_fresh _ _ _ _ fun _ _ _ =>
  collQueryDouble_fresh _ _ _ _ fun _ _ _ =>
  collQueryDouble_fresh _ _ _ _ fun _ _ _ =>
  collQueryDoubleList_fresh _ _ _ _ fun _ _ =>
  collQueryDoubleList_fresh _ _ _ _ fun _ _ => trivial

private theorem collCheckNonAll8_bounded {M : Type} (h36 : 36 ≤ maxLen)
    (spec : Bip143VaultSpec 9)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (m : M) (s : BitVec 256) (lt : BitVec 32) (c : CollCache maxLen)
    (prev rem : Nat) (hcp : c.length ≤ prev) (hrem : 512 * 9 + 8 ≤ rem) :
    BoundedDouble prev rem (collCheckNonAll8 h36 spec hSigBound toMsg m s lt c) := by
  unfold collCheckNonAll8
  refine collQueryDouble_bounded _ _ c prev rem hcp (by omega) _ fun k1 hk1 hPrev c1 hc1 =>
    collQueryDouble_bounded _ _ c1 _ _ hc1 (by omega) _ fun k2 hk2 hSeq c2 hc2 =>
    collQueryDouble_bounded _ _ c2 _ _ hc2 (by omega) _ fun k3 hk3 _ c3 hc3 => ?_
  refine collQueryDoubleList_bounded _ _ c3 _ _ hc3 (by rw [singleOutPreList_length]; omega) _
    fun k4 hk4 c4 hc4 => ?_
  rw [singleOutPreList_length] at hk4
  have hpreLen : ((List.finRange 256).flatMap fun v =>
      let oh := bip143GeneralOutputsSha256d (by omega) (cacheGet c4) (toMsg m)
        (bytes32EquivBitVec256.symm s) v
      (List.finRange 9).map fun k =>
        toBoundedBytes (bip143GeneralPreimage (spec.toContext hPrev hSeq) k oh
          (uint32EquivBitVec32.symm lt) v) (by
            rw [bip143GeneralPreimage_length]
            exact bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)).length = 256 * 9 := by
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
      smul_eq_mul]
  exact collQueryDoubleList_bounded _ _ c4 _ _ hc4 (by rw [hpreLen]; omega) _
    fun _ _ _ _ => trivial

private theorem collCheckNonAll8_distinct_of_not_hits {M : Type} (h36 : 36 ≤ maxLen)
    (spec : Bip143VaultSpec 9)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    {R : BoundedBytes maxLen → Bytes32}
    (m : M) (s : BitVec 256) (lt : BitVec 32) (c : CollCache maxLen)
    (hcons : CacheConsistent R c) (hnoc : CacheNoModColl c)
    (hnot : ¬ (collCheckNonAll8 h36 spec hSigBound toMsg m s lt c).hits R) :
    nonAllHubGateDistinct8
      (fun k v => bip143NonAllSha256dDigest (by omega) (spec.toContextWithR h36 R)
        (bip143EncodeSig_toContext_le spec hSigBound _ _) R (toMsg m) s lt k v) = true := by
  have h32 : 32 ≤ maxLen := by omega
  unfold collCheckNonAll8 at hnot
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
  rw [nonAllHubGateDistinct8_eq_true_iff]
  intro i v hv
  set ctx := spec.toContextWithR h36 R
  set oh := bip143GeneralOutputsSha256d h32 R (toMsg m) (bytes32EquivBitVec256.symm s) v
  let pOf (k : Fin 9) : BoundedBytes maxLen :=
    toBoundedBytes (bip143GeneralPreimage ctx k oh (uint32EquivBitVec32.symm lt) v) (by
      rw [bip143GeneralPreimage_length]
      exact bip143EncodeSig_toContext_le spec hSigBound _ _ _)
  have hmemP : ∀ k : Fin 9, (pOf k, R (pOf k)) ∈ c5 ∧
      (embed32 h32 (R (pOf k)), sha256d h32 R (pOf k)) ∈ c5 := by
    intro k
    have hm : pOf k ∈ ((List.finRange 256).flatMap fun v' =>
        let oh' := bip143GeneralOutputsSha256d h32 (cacheGet c4) (toMsg m)
          (bytes32EquivBitVec256.symm s) v'
        (List.finRange 9).map fun k' =>
          toBoundedBytes (bip143GeneralPreimage (spec.toContext
              (sha256d h32 R (prevoutsPre spec h36))
              (sha256d h32 R (sequencePre spec (by omega)))) k' oh'
            (uint32EquivBitVec32.symm lt) v') (by
              rw [bip143GeneralPreimage_length]
              exact bip143EncodeSig_toContext_le spec hSigBound _ _ _)) := by
      rw [List.mem_flatMap]
      refine ⟨v, List.mem_finRange v, List.mem_map.mpr ⟨k, List.mem_finRange k, ?_⟩⟩
      have hohv := hoh_eq v
      apply toBoundedBytes_injective_rev
      exact congrArg (fun oh' => bip143GeneralPreimage ctx k oh' (uint32EquivBitVec32.symm lt) v) hohv
    exact hpre (pOf k) hm
  have hpNe : pOf (Fin.last 8) ≠ pOf i.castSucc := by
    intro hEq
    have hidx := bip143GeneralPreimage_inj_idx ctx oh (uint32EquivBitVec32.symm lt) v
      (toBoundedBytes_injective _ _ hEq)
    exact Fin.castSucc_ne_last i hidx.symm
  have hInnerNe : R (pOf (Fin.last 8)) ≠ R (pOf i.castSucc) := by
    intro hEq
    have hred : secp256k1ZModReduction.reduce (bytes32EquivFin256 (R (pOf (Fin.last 8)))) =
        secp256k1ZModReduction.reduce (bytes32EquivFin256 (R (pOf i.castSucc))) :=
      congrArg (fun d => secp256k1ZModReduction.reduce (bytes32EquivFin256 d)) hEq
    exact hnoc5 _ (hmemP (Fin.last 8)).1 _ (hmemP i.castSucc).1 hpNe hred
  have hEmbNe : embed32 h32 (R (pOf (Fin.last 8))) ≠
      embed32 h32 (R (pOf i.castSucc)) :=
    fun hEq => hInnerNe (embed32_injective h32 hEq)
  have hne := hnoc5 _ (hmemP (Fin.last 8)).2 _ (hmemP i.castSucc).2 hEmbNe
  have hdigEq : ∀ k : Fin 9,
      bip143NonAllSha256dDigest (by omega) ctx
        (bip143EncodeSig_toContext_le spec hSigBound _ _) R (toMsg m) s lt k v =
      bytes32EquivFin256 (sha256d h32 R (pOf k)) := fun k => by
    unfold bip143NonAllSha256dDigest
    exact congrArg (fun p => bytes32EquivFin256 (sha256d h32 R p))
      (toBoundedBytes_proof_irrel _ _ _)
  rw [hdigEq (Fin.last 8), hdigEq i.castSucc]
  exact hne
where
  toBoundedBytes_injective_rev {xs ys : List UInt8} (hx : xs.length ≤ maxLen)
      (hy : ys.length ≤ maxLen) (h : xs = ys) :
      toBoundedBytes xs hx = toBoundedBytes ys hy := by
    subst h; exact toBoundedBytes_proof_irrel xs hx hy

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
    (spec : Bip143VaultSpec 9)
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
      (List.finRange 9).map fun i =>
        toBoundedBytes (bip143EncodeSig ctx (i, hOut, uint32EquivBitVec32.symm lt))
          (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)

private theorem twoLevelSigPreList_length {M : Type} {E_ep : Nat} (h32 : 32 ≤ maxLen)
    (spec : Bip143VaultSpec 9)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (sched : EpochSchedule (BitVec 32) E_ep)
    (hPrev hSeq : Bytes32) (m : M) (ss : Fin E_ep → BitVec 256) (μs : Fin E_ep → BitVec 32)
    (c5 : CollCache maxLen) :
    (twoLevelSigPreList h32 spec hSigBound toMsg sched hPrev hSeq m ss μs c5).length =
      9 * sched.totalTries := by
  unfold twoLevelSigPreList
  rw [List.length_flatMap]
  have hmap : ((List.finRange E_ep).map fun e =>
      ((List.finRange (sched.size e)).flatMap fun j =>
        let hOut := sha256d h32 (cacheGet c5)
          (toBoundedBytes (bip143EncodeOut ((toMsg m).1, bytes32EquivBitVec256.symm (ss e))) (by
            have h := (toMsg m).2
            simp only [bip143EncodeOut, List.length_append, serializeNonceOut_length]; exact h))
        let lt := BitVec.xor (sched.index e j) (μs e)
        (List.finRange 9).map fun i =>
          toBoundedBytes (bip143EncodeSig (spec.toContext hPrev hSeq)
              (i, hOut, uint32EquivBitVec32.symm lt))
            (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)).length) =
      (List.finRange E_ep).map fun e => 9 * sched.size e := by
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
    (spec : Bip143VaultSpec 9)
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
    (List.finRange 9).map fun i =>
      toBoundedBytes (bip143EncodeSig ctx (i, hOut, uint32EquivBitVec32.symm lt₀))
        (bip143EncodeSig_toContext_le spec hSigBound hPrev hSeq _)

private theorem freshSigPreList_length {M : Type} {T : Nat} (h32 : 32 ≤ maxLen)
    (spec : Bip143VaultSpec 9)
    (hSigBound : ∀ x, (bip143EncodeSig (spec.toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen) (lt₀ : BitVec 32)
    (hPrev hSeq : Bytes32) (m : M) (ss : Fin T → BitVec 256)
    (c5 : CollCache maxLen) :
    (freshSigPreList h32 spec hSigBound toMsg lt₀ hPrev hSeq m ss c5).length = 9 * T := by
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

private theorem toBoundedBytes_eq_of_eq {maxLen : Nat} {xs ys : List UInt8}
    (hx : xs.length ≤ maxLen) (hy : ys.length ≤ maxLen) (h : xs = ys) :
    toBoundedBytes xs hx = toBoundedBytes ys hy := by
  subst h; exact toBoundedBytes_proof_irrel xs hx hy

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

private theorem prEvent_map_bind {α β : Type} (mx : ProbComp α) (f : α → β)
    (g : β → ProbComp Prop) :
    prEvent ((f <$> mx) >>= g) = prEvent (mx >>= fun a => g (f a)) := by
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]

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

/-- **Concrete End-to-End Changed-Payment Bitcoin Theorem for `tags-80-v2` Two-Level (`2×`) at
    any epoch-width certificate `(B, CK)`:**
    No free `realForgeProb`, `epsCore`, or `epsImpl`. Bounds `realChangedPaymentAdv` directly under
    `BitcoinCoreConsensusObligation` and `RustSignerKeygenObligation`, instantiating the honest
    unconditional all-16-key bound `tags80v2Alpha < 2^(-79.725)` plus the explicit negligible
    non-ALL hub/gate mod-`secpQ` collision term `(2 * nColl.choose 2) / 2^256`. -/
theorem unforgeable_twoLevel_tags80v2_concrete_of_ratio
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80V2Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : Tags80V2Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (B : Nat) (CK : ℝ≥0∞)
    (hsched : ∀ e, sched.size e ≤ B)
    (hratio : EpochRatioBound (tags80v2BaseConstruction C) B CK)
    (realKeygen : (Tags80V2In → BitVec 160) → ProbComp Tags80V2Key)
    (realPk : Tags80V2Key → Tags80V2Pk)
    (realSign : (Tags80V2In → BitVec 160) → (BoundedBytes maxLen → Bytes32) →
      Tags80V2Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (Tags80V2In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Tags80V2Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : Tags80V2Pk → M → (BitVec 256 × BitVec 32) → Tags80V2Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags80v2LockScript pubOfPk padOfPk) (tags80v2CodeAfterSep pubOfPk padOfPk)
      (Tags80V2WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation tags80v2Base.keygen tags80v2Base.pk
      (sha256TwoLevelModelSign (tags80v2BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary Tags80V2In (BitVec 160) Tags80V2Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    let nColl := qR + 4 * E_ep + 2 * 9 * sched.totalTries + 512 * 9 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      CK * tags80v2Gamma * hashChainBaseBound155 qH +
      hashChainBaseBound155 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80v2Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  dsimp only
  have h36 : 36 ≤ maxLen := by omega
  have h32 : 32 ≤ maxLen := by omega
  set nColl := qR + 4 * E_ep + 2 * 9 * sched.totalTries + 512 * 9 + 12
  let tAdv := translateConcreteAdv assembleWitness tags80v2ExtractPayload tags80v2DefaultPayload adv
  have hmodel := unforgeable_twoLevel_tags80v2_sha256RO_of_ratio C hr hc hKdfBound specOfPk hht
    hseq hSigBound toMsg hmSpk hE sched B CK hsched hratio qH qR tAdv
    (translateConcreteAdv_budget assembleWitness tags80v2ExtractPayload tags80v2DefaultPayload adv qH qR hb)
  have hsplit : realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      advSha256TwoLevel (tags80v2BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80v2CheckOfNonAll C) changedMessageRule
        BitVec.xor sched (kdfIdxUInt64 hE) tAdv +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
    let eColl : ℝ≥0∞ := ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)
    have hreordL := realChangedPaymentAdv_reorder tags80v2Base.keygen tags80v2Base.pk
      realKeygen realPk himpl.keygen_eq himpl.pk_eq realSign coreAccepts adv
    have hreordR := advSha256TwoLevel_reorder (tags80v2BaseConstruction C) hKdfBound specOfPk
      hSigBound toMsg secp256k1ZModReduction (tags80v2CheckOfNonAll C) BitVec.xor sched
      (kdfIdxUInt64 hE) assembleWitness tags80v2ExtractPayload tags80v2DefaultPayload adv
    rw [hreordL, hreordR]
    refine (le_of_eq (prEvent_uniformSample_bind_inst_irrel _ _ _)).trans <|
      prEvent_bind_le_add _ _ _ eColl fun H _ =>
      prEvent_bind_le_add _ _ _ eColl fun k hk =>
      prEvent_bind_le_add _ _ _ eColl fun a ha =>
      (le_of_eq (prEvent_uniformSample_bind_inst_irrel _ _ _)).trans <|
      prEvent_bind_le_add _ _ _ eColl fun seed _ => ?_
    let pk := tags80v2Base.pk k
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
        | .output m ρ _ => collCheckNonAll8 h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1
        | .request m next =>
          collQueryDouble h32 (prevoutsPre spec h36) c1 fun hPrev c2 =>
          collQueryDouble h32 (sequencePre spec (by omega)) c2 fun hSeq c3 =>
          collQueryList (twoLevelKdfPreList hKdfBound hE seed) c3 fun c4 =>
          collQueryDoubleList h32 (twoLevelOutPreList toMsg m (ssOf (cacheGet c4))) c4 fun c5 =>
          collQueryDoubleList h32 (twoLevelSigPreList h32 spec (hSigBound pk) toMsg sched hPrev hSeq m
            (ssOf (cacheGet c4)) (μsOf (cacheGet c4)) c5) c5 fun c6 =>
          let chalC := sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6)
          let repC := (signTwoLevel (tags80v2BaseConstruction C) BitVec.xor sched H chalC k m
            (ssOf (cacheGet c4)) (μsOf (cacheGet c4))).map
            fun x => (x.1, assembleWitness pk m x.1 x.2)
          collWalkStrat H (next repC) c6 fun out c7 =>
            collCheckNonAll8 h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7
    have htreeFresh : tree.Fresh [] := by
      refine collWalkStrat_fresh H a [] _ fun mv c1 _ => ?_
      cases mv with
      | output m ρ w => exact collCheckNonAll8_fresh h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1
      | request m next =>
        refine collQueryDouble_fresh h32 _ _ _ fun _ _ _ =>
          collQueryDouble_fresh h32 _ _ _ fun _ _ _ =>
          collQueryList_fresh _ _ _ fun _ _ =>
          collQueryDoubleList_fresh h32 _ _ _ fun _ _ =>
          collQueryDoubleList_fresh h32 _ _ _ fun _ _ =>
          collWalkStrat_fresh H _ _ _ fun _ _ _ =>
          collCheckNonAll8_fresh h36 spec (hSigBound pk) toMsg _ _ _ _
    have htreeBounded : BoundedDouble 0 nColl tree := by
      have hnColl_eq : nColl = qR + (4 * E_ep + 2 * 9 * sched.totalTries + 512 * 9 + 12) := by
        dsimp only [nColl]; omega
      rw [hnColl_eq]
      refine collWalkStrat_bounded H a hRbud [] 0 _ (by simp) _ fun mv q' k0 _ hmv c1 hc1 => ?_
      cases mv with
      | output m ρ w =>
        exact collCheckNonAll8_bounded h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1 _ _ hc1 (by omega)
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
        refine boundedDouble_mono (by omega : q' + (512 * 9 + 8) ≤ _) ?_
        exact collWalkStrat_bounded H _ (hmv _) c6 _ (512 * 9 + 8) hc6 _
          fun out _ _ _ _ c7 hc7 =>
            collCheckNonAll8_bounded h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7 _ _ hc7 (by omega)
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
          have hdist := collCheckNonAll8_distinct_of_not_hits h36 spec (hSigBound pk)
            toMsg m ρ.1 ρ.2 c1 hc1 hnoc1 hnot1
          obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ :=
            hcore.accepts_refines H R pk m ρ.1 ρ.2 w hwin
          obtain ⟨g, hg, hver⟩ := tags80v2_evalSegwit_to_verifyWith C h36 specOfPk hht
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
              signTwoLevel (tags80v2BaseConstruction C) BitVec.xor sched H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6))
                k m (ssOf (cacheGet c4)) (μsOf (cacheGet c4)) =
              signTwoLevel (tags80v2BaseConstruction C) BitVec.xor sched H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R)
                k m (ssOf R) (μsOf R) := by
            rw [hss_eq, hμs_eq]
            exact (twoLevelSpec (tags80v2BaseConstruction C) BitVec.xor sched).congr_labels
              H _ _ k m (ssOf R) (μsOf R) hchal_agree
          have hrealEq := himpl.sign_eq H k hk R seed m
          dsimp only [sha256TwoLevelModelSign] at hrealEq
          have hrepC_eq :
              (signTwoLevel (tags80v2BaseConstruction C) BitVec.xor sched H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6))
                k m (ssOf (cacheGet c4)) (μsOf (cacheGet c4))).map
                (fun x => (x.1, assembleWitness pk m x.1 x.2)) =
              realSign H R k seed m := by
            rw [hsignEq]
            exact hrealEq.symm
          have hnot6' : ¬ (collWalkStrat H (next (realSign H R k seed m)) c6 fun out c7 =>
              collCheckNonAll8 h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7).hits R := by
            rwa [← hrepC_eq]
          obtain ⟨c7, hc7, hnoc7, -, hnot7⟩ := collWalkStrat_not_hits H (next (realSign H R k seed m))
            c6 _ hc6 hnoc6 hnot6'
          set out := (next (realSign H R k seed m)).run H R
          have hdist := collCheckNonAll8_distinct_of_not_hits h36 spec (hSigBound pk)
            toMsg out.1 out.2.1.1 out.2.1.2 c7 hc7 hnoc7 hnot7
          dsimp only [translateConcreteMove, changedMessageRule]
          rw [mapSingleROStrategy_run]
          have hpkBase : (tags80v2BaseConstruction C).base.pk k = pk := rfl
          rw [hpkBase]
          have hrepEq : (signTwoLevel (tags80v2BaseConstruction C) BitVec.xor sched H
              (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R)
              k m (ssOf R) (μsOf R)).map (fun x => (x.1, assembleWitness pk m x.1 x.2)) =
              realSign H R k seed m := hrealEq.symm
          dsimp only [ssOf, μsOf, spec] at hrepEq
          rw [hrepEq]
          refine ⟨hwin.1, ?_⟩
          obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ :=
            hcore.accepts_refines H R pk out.1 out.2.1.1 out.2.1.2 out.2.2 hwin.2
          obtain ⟨g, hg, hver⟩ := tags80v2_evalSegwit_to_verifyWith C h36 specOfPk hht
            hSigBound toMsg pubOfPk padOfPk hpub hpad H R pk out.1 out.2.1.1 out.2.1.2 out.2.2
            ops dig decodePt hspec hacc hdig hhc hdist
          rw [hg, Option.getD_some]
          exact hver
  exact hsplit.trans (add_le_add hmodel le_rfl)

/-- **Concrete End-to-End Changed-Payment Bitcoin Theorem for `tags-80-v2` Two-Level (`2×`) at
    shipping width `B = 2^24`:** zero free epsilons, all 16 pubkeys (`α < 2^(-79.725)`),
    epoch loss `12772 / 10000 < 2^0.354`. -/
theorem unforgeable_twoLevel_tags80v2_concrete_B24
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80V2Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : Tags80V2Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (realKeygen : (Tags80V2In → BitVec 160) → ProbComp Tags80V2Key)
    (realPk : Tags80V2Key → Tags80V2Pk)
    (realSign : (Tags80V2In → BitVec 160) → (BoundedBytes maxLen → Bytes32) →
      Tags80V2Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (Tags80V2In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Tags80V2Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : Tags80V2Pk → M → (BitVec 256 × BitVec 32) → Tags80V2Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags80v2LockScript pubOfPk padOfPk) (tags80v2CodeAfterSep pubOfPk padOfPk)
      (Tags80V2WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation tags80v2Base.keygen tags80v2Base.pk
      (sha256TwoLevelModelSign (tags80v2BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary Tags80V2In (BitVec 160) Tags80V2Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    let nColl := qR + 4 * E_ep + 2 * 9 * sched.totalTries + 512 * 9 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((12772 : ℝ≥0∞) / 10000) * tags80v2Gamma * hashChainBaseBound155 qH +
      hashChainBaseBound155 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80v2Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags80v2_concrete_of_ratio C hr hc hKdfBound specOfPk hht hseq hSigBound
    toMsg hmSpk pubOfPk padOfPk hpub hpad hE sched (2 ^ 24) ((12772 : ℝ≥0∞) / 10000) hsched
    (tags80v2_epochRatioBound_B24 C (fun _ => 0) (fun _ _ => 0))
    realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

/-- **Concrete End-to-End Changed-Payment Bitcoin Theorem for `tags-80-v2` Two-Level (`2×`) at
    comparison width `B = 2^28`:** zero free epsilons, all 16 pubkeys (`α < 2^(-79.725)`),
    epoch loss `8179 / 1000 < 2^3.032`. -/
theorem unforgeable_twoLevel_tags80v2_concrete_B28
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 59 ≤ maxLen)
    (specOfPk : Tags80V2Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147)
    (pubOfPk padOfPk : Tags80V2Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    {E_ep : Nat} (hE : E_ep ≤ 2 ^ 64)
    (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 28)
    (realKeygen : (Tags80V2In → BitVec 160) → ProbComp Tags80V2Key)
    (realPk : Tags80V2Key → Tags80V2Pk)
    (realSign : (Tags80V2In → BitVec 160) → (BoundedBytes maxLen → Bytes32) →
      Tags80V2Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (Tags80V2In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Tags80V2Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : Tags80V2Pk → M → (BitVec 256 × BitVec 32) → Tags80V2Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags80v2LockScript pubOfPk padOfPk) (tags80v2CodeAfterSep pubOfPk padOfPk)
      (Tags80V2WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation tags80v2Base.keygen tags80v2Base.pk
      (sha256TwoLevelModelSign (tags80v2BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction BitVec.xor sched (kdfIdxUInt64 hE))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary Tags80V2In (BitVec 160) Tags80V2Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + E_ep + 1
    let nSig := qR + 9 * sched.totalTries + 9
    let nIn := qR + E_ep + 9 * sched.totalTries + 256 * 9 + 4
    let nColl := qR + 4 * E_ep + 2 * 9 * sched.totalTries + 512 * 9 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      ((8179 : ℝ≥0∞) / 1000) * tags80v2Gamma * hashChainBaseBound155 qH +
      hashChainBaseBound155 qH +
      saltError qR E_ep (2 ^ 256) + (qR + 1) * tags80v2Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
  unforgeable_twoLevel_tags80v2_concrete_of_ratio C hr hc hKdfBound specOfPk hht hseq hSigBound
    toMsg hmSpk pubOfPk padOfPk hpub hpad hE sched (2 ^ 28) ((8179 : ℝ≥0∞) / 1000) hsched
    (tags80v2_epochRatioBound_B28 C (fun _ => 0) (fun _ _ => 0))
    realKeygen realPk realSign coreAccepts assembleWitness hcore himpl qH qR adv hb

/-- **Concrete End-to-End Changed-Payment Bitcoin Theorem for `tags-80-v2` Normal (`fresh`) Mode:**
    Zero free epsilons, all 16 pubkeys (`α < 2^(-79.725)`), `C = 1`, explicit non-ALL hub/gate
    mod-`secpQ` collision term `(2 * nColl.choose 2) / 2^256`. -/
theorem unforgeable_fresh_tags80v2_concrete
    {M : Type} [Fintype M] [DecidableEq M] {maxLen : Nat}
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (hKdfBound : 40 ≤ maxLen)
    (specOfPk : Tags80V2Pk → Bip143VaultSpec 9)
    (hht : ∀ pk, (specOfPk pk).hashType = 1)
    (hseq : ∀ pk, ((specOfPk pk).sequence.toNat / 256) % 256 ≠ 0)
    (hSigBound : ∀ pk x,
      (bip143EncodeSig ((specOfPk pk).toContext zeroBytes32 zeroBytes32) x).length ≤ maxLen)
    (toMsg : M ↪ Bip143BoundedMsg maxLen)
    (hmSpk : ∀ m : M, ∀ o ∈ (toMsg m).1, o.scriptPubKey.length ≤ 147 ∧ o.scriptPubKey.length ≠ 31)
    (pubOfPk padOfPk : Tags80V2Pk → ByteArray)
    (hpub : ∀ pk, (pubOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (hpad : ∀ pk, (padOfPk pk).size ≤ PQSB.Script.MAX_PUSH)
    (lt₀ : BitVec 32) {T : Nat} (hT : T ≤ 2 ^ 64)
    (realKeygen : (Tags80V2In → BitVec 160) → ProbComp Tags80V2Key)
    (realPk : Tags80V2Key → Tags80V2Pk)
    (realSign : (Tags80V2In → BitVec 160) → (BoundedBytes maxLen → Bytes32) →
      Tags80V2Key → Bytes32 → M → Option ((BitVec 256 × BitVec 32) × List ByteArray))
    (coreAccepts : (Tags80V2In → BitVec 160) → (BoundedBytes maxLen → Bytes32) → Tags80V2Pk →
      M → BitVec 256 → BitVec 32 → List ByteArray → Bool)
    (assembleWitness : Tags80V2Pk → M → (BitVec 256 × BitVec 32) → Tags80V2Payload → List ByteArray)
    (hcore : BitcoinCoreConsensusObligation C (by omega) specOfPk hSigBound toMsg secp256k1ZModReduction
      (tags80v2LockScript pubOfPk padOfPk) (tags80v2CodeAfterSep pubOfPk padOfPk)
      (Tags80V2WitnessHashChainOK C) coreAccepts)
    (himpl : RustSignerKeygenObligation tags80v2Base.keygen tags80v2Base.pk
      (sha256FreshModelSign (tags80v2BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (freshLabelAt lt₀) (kdfIdxUInt64 hT))
      realKeygen realPk realSign assembleWitness)
    (qH qR : Nat)
    (adv : ConcreteSpendAdversary Tags80V2In (BitVec 160) Tags80V2Pk M (BoundedBytes maxLen))
    (hb : ConcreteSpendBudgetOK adv qH qR) :
    let nOut := qR + T + 1
    let nSig := qR + 9 * T + 9
    let nIn := qR + T + 9 * T + 256 * 9 + 4
    let nColl := qR + 3 * T + 2 * 9 * T + 512 * 9 + 12
    realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      tags80v2Gamma * hashChainBaseBound155 qH +
      hashChainBaseBound155 qH +
      saltError qR T (2 ^ 256) + (qR + 1) * tags80v2Alpha +
      (qR : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((nOut.choose 2 + qR * nOut : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      (nSig : ℝ≥0∞) * (((2 ^ 256 - PQSB.secpQ : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)) +
      ((nIn.choose 2 + (2 * qR + 2) * nIn : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  dsimp only
  have h36 : 36 ≤ maxLen := by omega
  have h32 : 32 ≤ maxLen := by omega
  set nColl := qR + 3 * T + 2 * 9 * T + 512 * 9 + 12
  let tAdv := translateConcreteAdv assembleWitness tags80v2ExtractPayload tags80v2DefaultPayload adv
  have hmodel := unforgeable_fresh_tags80v2_sha256RO C hr hc hKdfBound specOfPk hht hseq hSigBound
    toMsg hmSpk lt₀ hT qH qR tAdv
    (translateConcreteAdv_budget assembleWitness tags80v2ExtractPayload tags80v2DefaultPayload adv qH qR hb)
  have hsplit : realChangedPaymentAdv realKeygen realPk realSign coreAccepts adv ≤
      advSha256Fresh (tags80v2BaseConstruction C) hKdfBound specOfPk hSigBound toMsg
        secp256k1ZModReduction (tags80v2CheckOfNonAll C) changedMessageRule
        (freshLabelAt lt₀) (kdfIdxUInt64 hT) tAdv +
      ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
    let eColl : ℝ≥0∞ := ((2 * nColl.choose 2 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ)
    have hreordL := realChangedPaymentAdv_reorder tags80v2Base.keygen tags80v2Base.pk
      realKeygen realPk himpl.keygen_eq himpl.pk_eq realSign coreAccepts adv
    have hreordR := advSha256Fresh_reorder (tags80v2BaseConstruction C) hKdfBound specOfPk
      hSigBound toMsg secp256k1ZModReduction (tags80v2CheckOfNonAll C) (freshLabelAt lt₀)
      (kdfIdxUInt64 hT) assembleWitness tags80v2ExtractPayload tags80v2DefaultPayload adv
    rw [hreordL, hreordR]
    refine (le_of_eq (prEvent_uniformSample_bind_inst_irrel _ _ _)).trans <|
      prEvent_bind_le_add _ _ _ eColl fun H _ =>
      prEvent_bind_le_add _ _ _ eColl fun k hk =>
      prEvent_bind_le_add _ _ _ eColl fun a ha =>
      (le_of_eq (prEvent_uniformSample_bind_inst_irrel _ _ _)).trans <|
      prEvent_bind_le_add _ _ _ eColl fun seed _ => ?_
    let pk := tags80v2Base.pk k
    let spec := specOfPk pk
    obtain ⟨-, hRbud⟩ := hb pk a ha
    let ssOf (f : BoundedBytes maxLen → Bytes32) : Fin T → BitVec 256 := fun j =>
      bytes32EquivBitVec256 (f (toBoundedBytes (kdfFreshPreimage (seed, kdfIdxUInt64 hT j))
        (by rw [kdfFreshPreimage_length]; exact hKdfBound)))
    let tree : Sha256OutTree (BoundedBytes maxLen) Bytes32 :=
      collWalkStrat H a [] fun mv c1 =>
        match mv with
        | .output m ρ _ => collCheckNonAll8 h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1
        | .request m next =>
          collQueryDouble h32 (prevoutsPre spec h36) c1 fun hPrev c2 =>
          collQueryDouble h32 (sequencePre spec (by omega)) c2 fun hSeq c3 =>
          collQueryList (freshKdfPreList hKdfBound hT seed) c3 fun c4 =>
          collQueryDoubleList h32 (twoLevelOutPreList toMsg m (ssOf (cacheGet c4))) c4 fun c5 =>
          collQueryDoubleList h32 (freshSigPreList h32 spec (hSigBound pk) toMsg lt₀ hPrev hSeq m
            (ssOf (cacheGet c4)) c5) c5 fun c6 =>
          let chalC := sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6)
          let repC := ((tags80v2BaseConstruction C).sign H chalC k m
            (fun j => freshLabelAt lt₀ (ssOf (cacheGet c4) j))).map
            fun x => (x.1, assembleWitness pk m x.1 x.2)
          collWalkStrat H (next repC) c6 fun out c7 =>
            collCheckNonAll8 h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7
    have htreeFresh : tree.Fresh [] := by
      refine collWalkStrat_fresh H a [] _ fun mv c1 _ => ?_
      cases mv with
      | output m ρ w => exact collCheckNonAll8_fresh h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1
      | request m next =>
        refine collQueryDouble_fresh h32 _ _ _ fun _ _ _ =>
          collQueryDouble_fresh h32 _ _ _ fun _ _ _ =>
          collQueryList_fresh _ _ _ fun _ _ =>
          collQueryDoubleList_fresh h32 _ _ _ fun _ _ =>
          collQueryDoubleList_fresh h32 _ _ _ fun _ _ =>
          collWalkStrat_fresh H _ _ _ fun _ _ _ =>
          collCheckNonAll8_fresh h36 spec (hSigBound pk) toMsg _ _ _ _
    have htreeBounded : BoundedDouble 0 nColl tree := by
      have hnColl_eq : nColl = qR + (3 * T + 2 * 9 * T + 512 * 9 + 12) := by
        dsimp only [nColl]; omega
      rw [hnColl_eq]
      refine collWalkStrat_bounded H a hRbud [] 0 _ (by simp) _ fun mv q' k0 _ hmv c1 hc1 => ?_
      cases mv with
      | output m ρ w =>
        exact collCheckNonAll8_bounded h36 spec (hSigBound pk) toMsg m ρ.1 ρ.2 c1 _ _ hc1 (by omega)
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
        refine boundedDouble_mono (by omega : q' + (512 * 9 + 8) ≤ _) ?_
        exact collWalkStrat_bounded H _ (hmv _) c6 _ (512 * 9 + 8) hc6 _
          fun out _ _ _ _ c7 hc7 =>
            collCheckNonAll8_bounded h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7 _ _ hc7 (by omega)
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
          have hdist := collCheckNonAll8_distinct_of_not_hits h36 spec (hSigBound pk)
            toMsg m ρ.1 ρ.2 c1 hc1 hnoc1 hnot1
          obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ :=
            hcore.accepts_refines H R pk m ρ.1 ρ.2 w hwin
          obtain ⟨g, hg, hver⟩ := tags80v2_evalSegwit_to_verifyWith C h36 specOfPk hht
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
              (tags80v2BaseConstruction C).sign H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6))
                k m (fun j => freshLabelAt lt₀ (ssOf (cacheGet c4) j)) =
              (tags80v2BaseConstruction C).sign H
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
            exact congrArg (fun l => ((tags80v2BaseConstruction C).rounds H k l).map
              (fun r => (r.1, r.2.1))) hlist
          have hrealEq := himpl.sign_eq H k hk R seed m
          dsimp only [sha256FreshModelSign] at hrealEq
          have hrepC_eq :
              ((tags80v2BaseConstruction C).sign H
                (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction (cacheGet c6))
                k m (fun j => freshLabelAt lt₀ (ssOf (cacheGet c4) j))).map
                (fun x => (x.1, assembleWitness pk m x.1 x.2)) =
              realSign H R k seed m := by
            rw [hsignEq]
            exact hrealEq.symm
          have hnot6' : ¬ (collWalkStrat H (next (realSign H R k seed m)) c6 fun out c7 =>
              collCheckNonAll8 h36 spec (hSigBound pk) toMsg out.1 out.2.1.1 out.2.1.2 c7).hits R := by
            rwa [← hrepC_eq]
          obtain ⟨c7, hc7, hnoc7, -, hnot7⟩ := collWalkStrat_not_hits H (next (realSign H R k seed m))
            c6 _ hc6 hnoc6 hnot6'
          set out := (next (realSign H R k seed m)).run H R
          have hdist := collCheckNonAll8_distinct_of_not_hits h36 spec (hSigBound pk)
            toMsg out.1 out.2.1.1 out.2.1.2 c7 hc7 hnoc7 hnot7
          dsimp only [translateConcreteMove, changedMessageRule]
          rw [mapSingleROStrategy_run]
          have hpkBase : (tags80v2BaseConstruction C).base.pk k = pk := rfl
          rw [hpkBase]
          have hrepEq : ((tags80v2BaseConstruction C).sign H
              (sha256dChal h36 spec (hSigBound pk) toMsg secp256k1ZModReduction R)
              k m (fun j => freshLabelAt lt₀ (ssOf R j))).map
              (fun x => (x.1, assembleWitness pk m x.1 x.2)) =
              realSign H R k seed m := hrealEq.symm
          dsimp only [ssOf, spec] at hrepEq
          rw [hrepEq]
          refine ⟨hwin.1, ?_⟩
          obtain ⟨ops, dig, decodePt, hspec, hacc, hdig, hhc⟩ :=
            hcore.accepts_refines H R pk out.1 out.2.1.1 out.2.1.2 out.2.2 hwin.2
          obtain ⟨g, hg, hver⟩ := tags80v2_evalSegwit_to_verifyWith C h36 specOfPk hht
            hSigBound toMsg pubOfPk padOfPk hpub hpad H R pk out.1 out.2.1.1 out.2.1.2 out.2.2
            ops dig decodePt hspec hacc hdig hhc hdist
          rw [hg, Option.getD_some]
          exact hver
  exact hsplit.trans (add_le_add hmodel le_rfl)

end ConcreteBitcoin

/-! ## 12. RO-Averaged Unconditional All-16-Key Bounds (`< 2^(-79.9988)`, Zero `hdiff`) -/

abbrev Tags80V2YGate := Fin 8 → Fin 256 → ZMod PQSB.secpQ
abbrev Tags80V2ROChal := Tags80V2Chal × Tags80V2YGate

section ROAveraged

variable [Fact PQSB.secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod PQSB.secpQ) E]
variable (C : PQSB.CurveData PQSB.secpQ E)
variable (yHub : Fin 256 → ZMod PQSB.secpQ)

/-- RO-averaged `TwoLevel.Construction` for `tags-80-v2` with challenge space `(z, yGate)`. -/
noncomputable def tags80v2ROConstruction :
    Construction Tags80V2In (BitVec 160) Tags80V2Key Tags80V2Pk Tags80V2Sel Tags80V2Val 12
      Tags80V2ROChal Tags80V2Payload :=
  roLiftConstruction (tags80v2Construction C yHub (fun _ _ => 0))
    (fun yGate => tags80v2Check C yHub yGate)

noncomputable def tags80v2ROSim :
    Simulator Tags80V2In (BitVec 160) Tags80V2Pk Tags80V2Sel Tags80V2Val 12
      Tags80V2Payload Tags80V2ROChal :=
  roLiftSim Tags80V2YGate tags80v2Sim

theorem tags80v2_ro_simBudget : SimBudget tags80v2ROSim 0 :=
  roLift_simBudget Tags80V2YGate tags80v2_simBudget

theorem tags80v2_ro_simulatable :
    SimulatableOnKeygen (tags80v2ROConstruction C yHub) tags80v2ROSim tags80v2Gamma :=
  roLift_simulatable _ _ (tags80v2_simulatable C yHub (fun _ _ => 0))

theorem tags80v2_ro_epochRatioBound_B24 :
    EpochRatioBound (tags80v2ROConstruction C yHub) (2 ^ 24) ((12772 : ℝ≥0∞) / 10000) :=
  roLift_epochRatioBound _ _ (tags80v2_epochRatioBound_B24 C yHub (fun _ _ => 0))

theorem tags80v2_ro_epochRatioBound_B28 :
    EpochRatioBound (tags80v2ROConstruction C yHub) (2 ^ 28) ((8179 : ℝ≥0∞) / 1000) :=
  roLift_epochRatioBound _ _ (tags80v2_epochRatioBound_B28 C yHub (fun _ _ => 0))

/-- **RO-averaged `ForgerBoundOnKeygen` for `tags-80-v2`** (ALL 16 pubkeys, BOTH dual-bank
    branches, ZERO `hdiff` hypothesis): `tags80v2AlphaRO < 2^(-79.9988)` (up from `2^(-79.725)`). -/
theorem tags80v2_ro_forgerBound
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ) :
    ForgerBoundOnKeygen (tags80v2ROConstruction C yHub) tags80v2AlphaRO := by
  classical
  intro H k hk g₀ ⟨w₀, hw₀⟩
  simp only [tags80v2ROConstruction, roLiftConstruction, tags80v2Construction, tags80v2Search] at hw₀
  split_ifs at hw₀ with hok
  cases Option.some.inj hw₀
  obtain ⟨hinjPk, hExists⟩ := hok
  set p₀ : Bool × (Fin 8 → Fin 114) := hExists.choose
  set b₀ : Bool := p₀.1
  set es₀ : Fin 8 → Fin 114 := p₀.2
  have hp₀ : p₀ ∈ tags80v2Rel := hExists.choose_spec.1
  obtain ⟨hacc₀, hpriv₀, -, hA₀⟩ := tags80v2TagsOf_spec (mem_tags80v2Rel.mp hp₀)
  set ts₀ : Fin 4 → Fin 114 := tags80v2TagsOf b₀ es₀
  set G₀ : Finset (Fin 114) := univ.image es₀
  set Tg₀ : Finset (Fin 114) := univ.image ts₀
  set G₀_155 : Finset (Fin 155) := G₀.image (bankEmbed155 b₀)
  set Tg₀_155 : Finset (Fin 155) := Tg₀.image (bankEmbed155 b₀)
  have hG₀_card : G₀.card = 8 := PQSB.card_gates_of_tagV2Accepts hacc₀
  have hk_parts : k.1 ∈ support dualBankSecrets ∧ k.2 = HashChain.commit H k.1 := by
    simp only [GeneratedKey, tags80v2ROConstruction, roLiftConstruction, tags80v2Construction,
      tags80v2Base, HashChain.keygen_eq, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    exact ⟨hx, rfl⟩
  have hinjCom : Function.Injective (HashChain.commit H k.1) := hk_parts.2 ▸ hinjPk
  have hsBankSep : IsSeparated 114 (fun j => k.1 (bankEmbed155 b₀ j)) :=
    mem_support_dualBankSecrets_bank_isSeparated hk_parts.1 b₀
  have hsBankDist := isSeparated_distinct hsBankSep
  set τ₀ := (tags80v2ROConstruction C yHub).full (mkTags80V2Payload H k b₀ es₀ ts₀)
  have hτ0 : ∀ j e v, τ₀ j = some ((e, 0), v) →
      e ∈ G₀_155 ∧ v = HashChain.honestVal H k.1 e 0 := by
    intro j e v hj
    simp only [τ₀, Construction.full, tags80v2ROConstruction, roLiftConstruction,
      tags80v2Construction, tags80v2BaseOf, tags80v2SelOf, mkTags80V2Payload,
      Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨⟨rfl, -⟩, rfl⟩ := hj
      exact ⟨mem_image_of_mem _ (mem_image_of_mem es₀ (mem_univ _)), rfl⟩
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      exact absurd (congrArg Prod.snd hj.1) hne
  have hτAll : ∀ j m v, τ₀ j = some (m, v) →
      m.1 ∈ G₀_155 ∪ Tg₀_155 ∧ v = HashChain.honestVal H k.1 m.1 m.2 := by
    intro j m v hj
    simp only [τ₀, Construction.full, tags80v2ROConstruction, roLiftConstruction,
      tags80v2Construction, tags80v2BaseOf, tags80v2SelOf, mkTags80V2Payload,
      Option.some.injEq, Prod.mk.injEq] at hj
    split_ifs at hj with hlt
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_left _ (mem_image_of_mem _ (mem_image_of_mem es₀ (mem_univ _))), rfl⟩
    · obtain ⟨rfl, rfl⟩ := hj
      exact ⟨mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem ts₀ (mem_univ _))), rfl⟩
  have hsub : ∀ p : Tags80V2ROChal,
      (∃ g : Tags80V2Payload,
        (tags80v2ROConstruction C yHub).check ((tags80v2ROConstruction C yHub).base.pk k) p g = true ∧
        (tags80v2ROConstruction C yHub).base.verify H ((tags80v2ROConstruction C yHub).base.pk k)
          ((tags80v2ROConstruction C yHub).baseOf g).1
          ((tags80v2ROConstruction C yHub).baseOf g).2 = true ∧
        (tags80v2ROConstruction C yHub).baseOf g ∈
          (tags80v2ROConstruction C yHub).base.mall H
            ((tags80v2ROConstruction C yHub).base.pk k) τ₀) →
      PQSB.Script.StarAllKeysROEvent C PQSB.Script.tagV2D80
        (fun j => k.1 (bankEmbed155 b₀ j)) yHub G₀ Tg₀ p := by
    rintro ⟨z, yGate⟩ ⟨g, hchk, hver, hmall⟩
    simp only [tags80v2ROConstruction, roLiftConstruction, tags80v2Check, decide_eq_true_eq] at hchk
    have hder : ∀ i : Fin 12,
        HashChain.Derivable' H τ₀ ((tags80v2BaseOf g).1 i).2 ((tags80v2BaseOf g).2 i) := hmall.2
    have hvf : tags80v2Base.verify H (HashChain.commit H k.1)
        (tags80v2BaseOf g).1 (tags80v2BaseOf g).2 = true := by
      have hpk_eq : (tags80v2ROConstruction C yHub).base.pk k = HashChain.commit H k.1 := hk_parts.2
      rw [← hpk_eq]; exact hver
    obtain ⟨hadm, hopen⟩ := (HashChain.verify_iff (secrets := dualBankSecrets)
      (allowed := fun _ _ _ => true) (adm := tags80v2Adm) (ht := by decide)
      H (HashChain.commit H k.1) (tags80v2BaseOf g).1 (tags80v2BaseOf g).2).mp hvf
    simp only [tags80v2Adm, decide_eq_true_eq] at hadm
    obtain ⟨b', es', ts', hselEq, hacc'⟩ := hadm
    have hesEq : g.es = es' := funext fun i => by
      have hi := congrArg Prod.fst (congrFun hselEq ⟨i.val, by omega⟩)
      simp only [tags80v2BaseOf, tags80v2SelOf, i.isLt, ↓reduceDIte] at hi
      exact bankEmbed155_val_eq hi
    have htsEq : g.ts = ts' := funext fun j => by
      have hj := congrArg Prod.fst (congrFun hselEq ⟨8 + j.val, by omega⟩)
      have hnlt : ¬ 8 + j.val < 8 := by omega
      simp only [tags80v2BaseOf, tags80v2SelOf, hnlt, ↓reduceDIte, Nat.add_sub_cancel_left] at hj
      exact bankEmbed155_val_eq hj
    have hacc : PQSB.TagV2Accepts 114 g.es g.ts := by rwa [hesEq, htsEq]
    have hgate : ∀ i : Fin 8,
        bankEmbed155 g.branchIf (g.es i) ∈ G₀_155 ∧
        g.sVals i = k.1 (bankEmbed155 g.branchIf (g.es i)) := by
      intro i
      let idx : Fin 12 := ⟨i.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hsel : (tags80v2BaseOf g).1 idx = (bankEmbed155 g.branchIf (g.es i), 0) := by
        simp [tags80v2BaseOf, tags80v2SelOf, idx, i.isLt]
      have hval : (tags80v2BaseOf g).2 idx = .inl (g.sVals i) := by
        simp [tags80v2BaseOf, idx, i.isLt]
      rw [hsel, hval] at ho hd
      obtain ⟨heG, hsEq⟩ := mall_extract_depth0 H k.1 hinjCom τ₀ G₀_155 hτ0 ho hd
      exact ⟨heG, Sum.inl.inj hsEq⟩
    have htags : ∀ j : Fin 4, bankEmbed155 g.branchIf (g.ts j) ∈ G₀_155 ∪ Tg₀_155 := by
      intro j
      let idx : Fin 12 := ⟨8 + j.val, by omega⟩
      have ho := hopen idx
      have hd := hder idx
      have hnlt : ¬ 8 + j.val < 8 := by omega
      have hsel : (tags80v2BaseOf g).1 idx = (bankEmbed155 g.branchIf (g.ts j), 1) := by
        simp [tags80v2BaseOf, tags80v2SelOf, idx, hnlt]
      have hval : (tags80v2BaseOf g).2 idx = .inr (g.tVals j) := by
        simp [tags80v2BaseOf, idx, hnlt]
      rw [hsel, hval] at ho hd
      exact mall_extract_depth1 H k.1 hinjCom τ₀ G₀_155 Tg₀_155 hτAll ho hd
    have hbEq : g.branchIf = b₀ := by
      by_contra hne
      have hnot : g.branchIf = !b₀ := by
        cases h1 : g.branchIf <;> cases h2 : b₀ <;> simp_all
      have hno := (PQSB.dualBank_no_cross_replay_hasPrivate (nShared := 73) (kPriv := 41)
        b₀ hacc₀ hpriv₀).2 g.es g.ts hacc
      rcases hno with ⟨i, hi⟩ | ⟨j, hj⟩
      · obtain ⟨x, hxG, hxEq⟩ := mem_image.mp (hgate i).1
        rw [hnot] at hxEq
        exact hi (mem_image.mpr ⟨x, hxG, bankEntryEquiv155.injective hxEq⟩)
      · rcases mem_union.mp (htags j) with h1 | h2
        · obtain ⟨x, hxG, hxEq⟩ := mem_image.mp h1
          rw [hnot] at hxEq
          exact hj (mem_image.mpr ⟨x, mem_union_left _ hxG, bankEntryEquiv155.injective hxEq⟩)
        · obtain ⟨x, hxT, hxEq⟩ := mem_image.mp h2
          rw [hnot] at hxEq
          exact hj (mem_image.mpr ⟨x, mem_union_right _ hxT, bankEntryEquiv155.injective hxEq⟩)
    have hgate_mem : ∀ i : Fin 8, g.es i ∈ G₀ := fun i => by
      have hm := (hgate i).1
      rw [hbEq] at hm
      obtain ⟨x, hx, hxEq⟩ := mem_image.mp hm
      exact (bankEmbed155_injective b₀ hxEq) ▸ hx
    have htag_mem : ∀ j : Fin 4, g.ts j ∈ G₀ ∪ Tg₀ := fun j => by
      have hm := htags j
      rw [hbEq] at hm
      rcases mem_union.mp hm with h1 | h2
      · obtain ⟨x, hx, hxEq⟩ := mem_image.mp h1
        exact mem_union_left _ ((bankEmbed155_injective b₀ hxEq) ▸ hx)
      · obtain ⟨x, hx, hxEq⟩ := mem_image.mp h2
        exact mem_union_right _ ((bankEmbed155_injective b₀ hxEq) ▸ hx)
    have hinj_es : Function.Injective g.es := PQSB.injective_of_tagV2Accepts hacc
    have hinj_ts : Function.Injective g.ts := PQSB.injective_tags_of_tagV2Accepts hacc
    have himg_es : univ.image g.es = G₀ := by
      apply eq_of_subset_of_card_le
      · intro a ha; obtain ⟨i, -, rfl⟩ := mem_image.mp ha; exact hgate_mem i
      · rw [card_image_of_injective _ hinj_es, card_univ, Fintype.card_fin, hG₀_card]
    have harr : PQSB.IsTagV2Arrangement 114 G₀ Tg₀ g.es g.ts :=
      (PQSB.isTagV2Arrangement_iff_union g.es g.ts).mpr
        ⟨hinj_es, himg_es, hinj_ts, htag_mem, hacc⟩
    have hsVals_eq : ∀ i, g.sVals i = k.1 (bankEmbed155 b₀ (g.es i)) := fun i => by
      rw [← hbEq]; exact (hgate i).2
    exact ⟨g.es, g.ts, harr, (starAllKeysForF_comp C yHub yGate _ _ g.es g.sVals hsVals_eq z).mp hchk⟩
  refine (prEvent_mono _ _ _ hsub).trans ?_
  rw [SampleableType.prEvent_uniformSample]
  have hden : Fintype.card Tags80V2ROChal = PQSB.secpQ ^ 17 * (PQSB.secpQ ^ 255) ^ 8 := by
    simp only [Tags80V2ROChal, Tags80V2Chal, Tags80V2YGate, Fintype.card_prod,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  rw [hden]
  have hcnt := PQSB.Script.star_allkeys_tags80v2_ro_secp C hr hc
    (fun j => k.1 (bankEmbed155 b₀ j)) hsBankDist yHub G₀ Tg₀ hA₀
  have hcnt' : (univ.filter (PQSB.Script.StarAllKeysROEvent C PQSB.Script.tagV2D80
      (fun j => k.1 (bankEmbed155 b₀ j)) yHub G₀ Tg₀)).card ≤
      PQSB.Script.tagV2AllKeysRONum * (PQSB.secpQ ^ 255) ^ 8 := by
    convert hcnt using 2
  have hfac_ne0 : (((PQSB.secpQ ^ 255) ^ 8 : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_pos (pow_pos PQSB.secpQ_pos 255) 8).ne'
  have hfac_top : (((PQSB.secpQ ^ 255) ^ 8 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ((univ.filter (PQSB.Script.StarAllKeysROEvent C PQSB.Script.tagV2D80
          (fun j => k.1 (bankEmbed155 b₀ j)) yHub G₀ Tg₀)).card : ℝ≥0∞) /
        ((PQSB.secpQ ^ 17 * (PQSB.secpQ ^ 255) ^ 8 : ℕ) : ℝ≥0∞)
      ≤ ((PQSB.Script.tagV2AllKeysRONum * (PQSB.secpQ ^ 255) ^ 8 : ℕ) : ℝ≥0∞) /
          ((PQSB.secpQ ^ 17 * (PQSB.secpQ ^ 255) ^ 8 : ℕ) : ℝ≥0∞) :=
        ENNReal.div_le_div_right (by exact_mod_cast hcnt') _
    _ = tags80v2AlphaRO := by
        unfold tags80v2AlphaRO
        rw [Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_right _ _ hfac_ne0 hfac_top]

/-- **RO-Averaged Headline Layer-1 Corollary — `tags-80-v2` at shipping width `B = 2^24`**
    (ZERO `hdiff`, `< 2^(-79.9988)` all-16-key bound, `C = 12772 / 10000 < 2^0.354`). -/
theorem unforgeable_twoLevel_tags80v2_ro_B24
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    {E_ep : Nat} (sched : EpochSchedule (BitVec 32) E_ep)
    (hsched : ∀ e, sched.size e ≤ 2 ^ 24)
    (Qc Qh : Nat)
    (adv : Adversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256 × BitVec 32)
      Tags80V2ROChal Tags80V2Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags80v2ROConstruction C yHub) changedMessageRule
        (twoLevelSigner (tags80v2ROConstruction C yHub) BitVec.xor sched) adv ≤
      ((12772 : ℝ≥0∞) / 10000) * tags80v2Gamma * hashChainBaseBound155 Qh +
      hashChainBaseBound155 Qh +
      saltError Qc E_ep (2 ^ 256) + (Qc + 1) * tags80v2AlphaRO := by
  have h := unforgeable_twoLevel_resources (tags80v2ROConstruction C yHub) BitVec.xor sched
    (2 ^ 24) tags80v2ROSim tags80v2AlphaRO tags80v2Gamma ((12772 : ℝ≥0∞) / 10000)
    hashChainBaseBound155 Qc Qh 0 adv
    bitVecXor_isMaskAction hsched
    (tags80v2_ro_forgerBound C yHub hr hc)
    (tags80v2_ro_simulatable C yHub)
    (tags80v2_ro_epochRatioBound_B24 C yHub)
    (fun q B_adv hB => dualBank_baseBound_le _ _ (by decide) q B_adv hB)
    hQc hQh tags80v2_ro_simBudget
  simpa only [Nat.add_zero, card_bitVec256] using h

theorem unforgeable_twoLevel_tags80v2_ro_B24_cap
    {M : Type} [Fintype M] [DecidableEq M]
    (hr : C.r.val = PQSB.secpR) (hc : C.c = PQSB.secpP - PQSB.secpQ)
    (T Qc Qh : Nat)
    (adv : Adversary Tags80V2In (BitVec 160) Tags80V2Pk M (BitVec 256 × BitVec 32)
      Tags80V2ROChal Tags80V2Payload)
    (hQc : ChalBudget adv Qc) (hQh : HashBudget adv Qh) :
    advWith (tags80v2ROConstruction C yHub) changedMessageRule
        (twoLevelSigner (tags80v2ROConstruction C yHub) BitVec.xor
          (EpochSchedule.capped (by decide : 0 < 2 ^ 24) locktimeIdx24 T)) adv ≤
      ((12772 : ℝ≥0∞) / 10000) * tags80v2Gamma * hashChainBaseBound155 Qh +
      hashChainBaseBound155 Qh +
      saltError Qc ((T + 2 ^ 24 - 1) / 2 ^ 24) (2 ^ 256) + (Qc + 1) * tags80v2AlphaRO :=
  unforgeable_twoLevel_tags80v2_ro_B24 C yHub hr hc
    (EpochSchedule.capped (by decide : 0 < 2 ^ 24) locktimeIdx24 T)
    (fun _ => Nat.min_le_left _ _) Qc Qh adv hQc hQh

end ROAveraged

end Introspection.Script.TwoLevel.TagsV2
