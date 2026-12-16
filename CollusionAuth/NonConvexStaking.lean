module

public import CollusionAuth.Statement
public import CollusionAuth.EtaCollusionCone
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Auditable Collusion-Resistant Delegated Authorization
## Module 4: Non-Convex Staking & 3-Regime Phase Transition (`CollusionAuth/NonConvexStaking.lean`)

Proves **Main Theorem 2** (`MainTheorem2_Prop`) verbatim from
`CollusionAuth/Statement.lean` using only Module 3 (`CollusionAuth.EtaCollusionCone`):
1. **(2a)** All-winning equivalence on homogeneous `(n - k)`-of-`n` rules, affine-endpoint
   universal lower bound `yStar n k η < ∑ y_i` (normalized & unnormalized), division/sqrt-free
   AM-GM lower bound, and constructive `δ`-tight `r`-core hostage realizability.
2. **(2b)** Seamless 3-regime phase transition across `η = 2 / (k m + 2)` and
   `η = (m - 1) / (n - 1)`, seam continuity, general proper monotone blocking-set bounds
   (all-winning vs. minimal-only), and strict separation on `veto1_1of3` & `veto1_2of3`.
3. **(2c)** Universal Non-Convexity & Symmetrization-Destroys-Deterrence Theorem across
   the entire half-open interval `η ∈ [0, (n - k - 1) / (n - 1))`.
-/

namespace CollusionAuth

@[expose] public section

open Finset

/-! ### 1. Structural Properties of `fCore` and `yStar` -/

/-- `minCoreAux n k η m` is bounded above by `fCore n k r η` for every `1 ≤ r ≤ m`. -/
theorem minCoreAux_le (n k : ℕ) (η : ℝ) :
    ∀ m r : ℕ, 1 ≤ r → r ≤ m → minCoreAux n k η m ≤ fCore n k r η := by
  intro m
  induction m with
  | zero => intro r hr hrm; omega
  | succ m' ih =>
    cases m' with
    | zero =>
      intro r hr hrm
      have hr1 : r = 1 := by omega
      subst hr1; exact le_rfl
    | succ q =>
      intro r hr hrm
      dsimp only [minCoreAux]
      by_cases htop : r = q + 2
      · subst htop; exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (ih r hr (by omega))

/-- `minCoreAux n k η m` is attained at some integer core size `r ∈ {1, ..., m}`. -/
theorem minCoreAux_exists_eq (n k : ℕ) (η : ℝ) :
    ∀ m : ℕ, 1 ≤ m → ∃ r : ℕ, 1 ≤ r ∧ r ≤ m ∧ minCoreAux n k η m = fCore n k r η := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m' ih =>
    cases m' with
    | zero => intro _; exact ⟨1, le_rfl, le_rfl, rfl⟩
    | succ q =>
      intro _
      dsimp only [minCoreAux]
      rcases le_total (minCoreAux n k η (q + 1)) (fCore n k (q + 2) η) with hle | hge
      · rw [min_eq_left hle]
        rcases ih (by omega) with ⟨r, hr1, hrq, hreq⟩
        exact ⟨r, hr1, by omega, hreq⟩
      · rw [min_eq_right hge]
        exact ⟨q + 2, by omega, le_rfl, rfl⟩

/-- `yStar n k η ≤ fCore n k r η` for every `1 ≤ r ≤ n - k`. -/
theorem yStar_le_fCore (n k r : ℕ) (η : ℝ) (hr1 : 1 ≤ r) (hrm : r ≤ n - k) :
    yStar n k η ≤ fCore n k r η :=
  minCoreAux_le n k η (n - k) r hr1 hrm

/-- `yStar n k η` is attained by some core size `r ∈ {1, ..., n - k}`. -/
theorem yStar_exists_r (n k : ℕ) (η : ℝ) (hk : k ≤ n - 1) (hn : 2 ≤ n) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ n - k ∧ yStar n k η = fCore n k r η :=
  minCoreAux_exists_eq n k η (n - k) (by omega)

/-- At `r = n - k`, the core objective equals `n` identically for all `η`. -/
theorem fCore_top (n k : ℕ) (η : ℝ) (hn : 2 ≤ n) (hk : k ≤ n - 1) :
    fCore n k (n - k) η = (n : ℝ) := by
  dsimp only [fCore]
  have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    have : 0 < n - k := by omega
    exact_mod_cast this
  have hcast : ((n - k : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by
    have : n - k + k = n := by omega
    exact_mod_cast this
  have hcancel : (η * (k : ℝ) * ((n - k : ℕ) : ℝ)) / ((n - k : ℕ) : ℝ) = η * (k : ℝ) := by
    field_simp [ne_of_gt hm_pos]
  linarith

/-- Exact discrete forward difference `fCore n k (r + 1) η - fCore n k r η` for `r ≥ 1`. -/
theorem fCore_step_diff (n k r : ℕ) (η : ℝ) (hr : 1 ≤ r) :
    fCore n k (r + 1) η - fCore n k r η =
      ((1 - η) * (r : ℝ) * ((r + 1 : ℕ) : ℝ) - η * (k : ℝ) * ((n - k : ℕ) : ℝ)) /
        ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
  dsimp only [fCore]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
  rw [hcast] at hr1_pos ⊢
  field_simp [ne_of_gt hr_pos, ne_of_gt hr1_pos]
  ring

/-! ### 2. Main Theorem 2(a): All-Winning Equivalence, Universal Lower Bound & AM-GM -/

/-- Minimal winning coalitions of `thresholdRule n k` are precisely subsets of cardinality `n - k`. -/
theorem isMinimalWinning_thresholdRule_iff {n k : ℕ} (_hk : k ≤ n) (W : Finset (Fin n)) :
    IsMinimalWinning (thresholdRule n k) W ↔ W.card = n - k := by
  constructor
  · rintro ⟨hW, hmin⟩
    dsimp only [thresholdRule] at hW
    by_contra hne
    have hgt : n - k < W.card := lt_of_le_of_ne hW (Ne.symm hne)
    have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
    rcases hWne with ⟨x, hx⟩
    have hsub : W.erase x ⊂ W := Finset.erase_ssubset hx
    have hcard : n - k ≤ (W.erase x).card := by
      rw [Finset.card_erase_of_mem hx]; omega
    exact hmin (W.erase x) hsub hcard
  · intro hcard
    refine ⟨by dsimp only [thresholdRule]; omega, fun W' hss hW' => ?_⟩
    dsimp only [thresholdRule] at hW'
    have hlt := Finset.card_lt_card hss
    omega

/-- Strict deterrence of all minimal winning `(n - k)`-subsets bounds the count of
sub-unit stakes `< 1` strictly below `n - k`. -/
theorem low_stake_card_lt_threshold {n k : ℕ} {η : ℝ} {y : Fin n → ℝ}
    (hk : k ≤ n - 1) (hη0 : 0 ≤ η) (_hη1 : η ≤ 1)
    (hDet : StrictlyDetersMinimalWinning (thresholdRule n k) y η) :
    (Finset.univ.filter (fun i : Fin n => y i < 1)).card < n - k := by
  classical
  by_contra hge
  push Not at hge
  rcases Finset.exists_subset_card_eq hge with ⟨W0, hW0_sub, hW0_card⟩
  have hmin : IsMinimalWinning (thresholdRule n k) W0 :=
    (isMinimalWinning_thresholdRule_iff (by omega) W0).mpr hW0_card
  have hlt : phiEta W0 (fun i => 1 - y i) η < 0 := hDet W0 hmin
  have hnn : 0 ≤ phiEta W0 (fun i => 1 - y i) η := by
    dsimp only [phiEta]
    refine Finset.sum_nonneg fun i hi => ?_
    have hy : y i < 1 := (Finset.mem_filter.mp (hW0_sub hi)).2
    have hpos : 0 < 1 - y i := by linarith
    exact le_min (mul_nonneg hη0 (le_of_lt hpos)) (le_of_lt hpos)
  linarith

/-- **Main Theorem 2(a-i):** On homogeneous `(n - k)`-of-`n` rules, strict deterrence of minimal
winning coalitions is equivalent to strict deterrence of every winning coalition. -/
theorem strictlyDetersMinimal_iff_all_threshold
    (n k : ℕ) (η : ℝ) (y : Fin n → ℝ)
    (_hn : 2 ≤ n) (hk : k ≤ n - 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (_hy : ∀ i, 0 ≤ y i) :
    StrictlyDetersMinimalWinning (thresholdRule n k) y η ↔
      StrictlyDetersAllWinning (thresholdRule n k) y η := by
  classical
  constructor
  · intro hMin W hW
    dsimp only [thresholdRule] at hW
    let U := W.filter (fun i => y i < 1)
    have hU_sub_all : U ⊆ Finset.univ.filter (fun i : Fin n => y i < 1) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
    have hU_lt : U.card < n - k :=
      lt_of_le_of_lt (Finset.card_le_card hU_sub_all)
        (low_stake_card_lt_threshold hk hη0 hη1 hMin)
    have hU_sub_W : U ⊆ W := Finset.filter_subset _ W
    have hrem : (n - k) - U.card ≤ (W \ U).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub_W]; omega
    rcases Finset.exists_subset_card_eq hrem with ⟨V, hV_sub, hV_card⟩
    let W0 := U ∪ V
    have hdisj : Disjoint U V :=
      Disjoint.mono_right hV_sub Finset.disjoint_sdiff
    have hW0_card : W0.card = n - k := by
      rw [Finset.card_union_of_disjoint hdisj, hV_card]; omega
    have hW0_sub : W0 ⊆ W :=
      Finset.union_subset hU_sub_W (Subset.trans hV_sub Finset.sdiff_subset)
    have hW0_det : phiEta W0 (fun i => 1 - y i) η < 0 :=
      hMin W0 ((isMinimalWinning_thresholdRule_iff (by omega) W0).mpr hW0_card)
    have hsplit : phiEta W (fun i => 1 - y i) η =
        phiEta W0 (fun i => 1 - y i) η + phiEta (W \ W0) (fun i => 1 - y i) η := by
      dsimp only [phiEta]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hW0_sub]
    have hrest_le : phiEta (W \ W0) (fun i => 1 - y i) η ≤ 0 := by
      dsimp only [phiEta]
      refine Finset.sum_nonpos fun i hi => ?_
      have hiW : i ∈ W := (Finset.mem_sdiff.mp hi).1
      have hi_not_W0 : i ∉ W0 := (Finset.mem_sdiff.mp hi).2
      have hi_not_U : i ∉ U := fun h => hi_not_W0 (Finset.mem_union_left V h)
      have hy_ge : 1 ≤ y i := by
        by_contra hlt
        push Not at hlt
        exact hi_not_U (Finset.mem_filter.mpr ⟨hiW, hlt⟩)
      exact le_trans (min_le_right _ _) (by linarith)
    dsimp only [StrictlyDetersCoalition]
    linarith
  · intro hAll W hMin
    exact hAll W hMin.1

/-- Combinatorial order-statistics selection without sorting: any subset `S` of size `≥ k`
contains a `k`-subset `T` dominating every remaining element of `S \ T`. -/
theorem exists_top_k_subset {n : ℕ} (S : Finset (Fin n)) (k : ℕ) (y : Fin n → ℝ)
    (hk : k ≤ S.card) :
    ∃ T : Finset (Fin n), T ⊆ S ∧ T.card = k ∧ ∀ j ∈ T, ∀ i ∈ S \ T, y i ≤ y j := by
  classical
  rcases Finset.exists_subset_card_eq hk with ⟨T0, hT0_sub, hT0_card⟩
  have hne : (S.powersetCard k).Nonempty :=
    ⟨T0, Finset.mem_powersetCard.mpr ⟨hT0_sub, hT0_card⟩⟩
  rcases Finset.exists_max_image (S.powersetCard k) (fun T => ∑ x ∈ T, y x) hne with
    ⟨T, hT_mem, hT_max⟩
  rcases Finset.mem_powersetCard.mp hT_mem with ⟨hT_sub, hT_card⟩
  refine ⟨T, hT_sub, hT_card, fun j hj i hi => ?_⟩
  have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
  have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
  have hi_not_er : i ∉ T.erase j := fun h => hiT (Finset.mem_of_mem_erase h)
  let T' := insert i (T.erase j)
  have hT'_sub : T' ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hiS
    · exact hT_sub (Finset.mem_of_mem_erase hx')
  have hT'_card : T'.card = k := by
    rw [Finset.card_insert_of_notMem hi_not_er, Finset.card_erase_of_mem hj]
    have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨j, hj⟩
    omega
  have hle : ∑ x ∈ T', y x ≤ ∑ x ∈ T, y x :=
    hT_max T' (Finset.mem_powersetCard.mpr ⟨hT'_sub, hT'_card⟩)
  have hsumT' : ∑ x ∈ T', y x = y i + ∑ x ∈ T.erase j, y x :=
    Finset.sum_insert hi_not_er
  have hsumT : y j + ∑ x ∈ T.erase j, y x = ∑ x ∈ T, y x :=
    Finset.add_sum_erase T y hj
  linarith

/-- **Main Theorem 2(a-ii) (Normalized):** Every all-winning strictly deterring profile `y ≥ 0`
has strictly greater total normalized stake than `yStar n k η` (affine-endpoint proof). -/
theorem yStar_lt_sum_threshold
    (n k : ℕ) (η : ℝ) (y : Fin n → ℝ)
    (hn : 2 ≤ n) (hk : k ≤ n - 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hy : ∀ i, 0 ≤ y i)
    (hDet : StrictlyDetersAllWinning (thresholdRule n k) y η) :
    yStar n k η < ∑ i : Fin n, y i := by
  classical
  let Shigh := Finset.univ.filter (fun i : Fin n => 1 ≤ y i)
  let Slow := Finset.univ.filter (fun i : Fin n => y i < 1)
  have hMin : StrictlyDetersMinimalWinning (thresholdRule n k) y η := fun W hW => hDet W hW.1
  have hSlow_lt : Slow.card < n - k := low_stake_card_lt_threshold hk hη0 hη1 hMin
  have hpart_univ : Shigh ∪ Slow = Finset.univ := by
    ext i; simp only [Shigh, Slow, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (le_or_gt 1 (y i))
  have hdisj_hl : Disjoint Shigh Slow := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 : 1 ≤ y i := (Finset.mem_filter.mp hi1).2
    have h2 : y i < 1 := (Finset.mem_filter.mp hi2).2
    linarith
  have hcard_hl : Shigh.card + Slow.card = n := by
    have h := Finset.card_union_of_disjoint hdisj_hl
    rw [hpart_univ, Finset.card_univ, Fintype.card_fin] at h
    omega
  have hk_le_high : k ≤ Shigh.card := by omega
  let r : ℕ := Shigh.card - k
  have hr1 : 1 ≤ r := by omega
  have hrm : r ≤ n - k := by omega
  rcases exists_top_k_subset Shigh k y hk_le_high with ⟨Ttop, hTtop_sub, hTtop_card, hTtop_dom⟩
  let Tmid := Shigh \ Ttop
  have hTmid_card : Tmid.card = r := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTtop_sub, hTtop_card]
  have hSlow_card : Slow.card = n - k - r := by omega
  let W := Tmid ∪ Slow
  have hdisj_ml : Disjoint Tmid Slow := Disjoint.mono_left Finset.sdiff_subset hdisj_hl
  have hW_card : W.card = n - k := by
    rw [Finset.card_union_of_disjoint hdisj_ml, hTmid_card, hSlow_card]; omega
  have hW_det : phiEta W (fun i => 1 - y i) η < 0 := hDet W (by dsimp only [thresholdRule]; omega)
  let Etop : ℝ := ∑ i ∈ Ttop, (y i - 1)
  let Emid : ℝ := ∑ i ∈ Tmid, (y i - 1)
  let D : ℝ := ∑ i ∈ Slow, (1 - y i)
  have hphi_W : phiEta W (fun i => 1 - y i) η = η * D - Emid := by
    dsimp only [phiEta]
    rw [Finset.sum_union hdisj_ml]
    have hmid : ∑ i ∈ Tmid, min (η * (1 - y i)) (1 - y i) = -Emid := by
      dsimp only [Emid]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hy1 : 1 ≤ y i := (Finset.mem_filter.mp (Finset.sdiff_subset hi)).2
      rw [min_eq_right (by nlinarith)]; ring
    have hlow : ∑ i ∈ Slow, min (η * (1 - y i)) (1 - y i) = η * D := by
      dsimp only [D]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hy1 : y i < 1 := (Finset.mem_filter.mp hi).2
      exact min_eq_left (by nlinarith)
    linarith
  have hEmid_gt : η * D < Emid := by linarith
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun i hi => by
    have := (Finset.mem_filter.mp hi).2; linarith
  have hD_le : D ≤ ((n - k - r : ℕ) : ℝ) := by
    calc
      D = ∑ i ∈ Slow, (1 - y i) := rfl
      _ ≤ ∑ _i ∈ Slow, (1 : ℝ) := Finset.sum_le_sum fun i _ => by linarith [hy i]
      _ = (Slow.card : ℝ) := by simp
      _ = ((n - k - r : ℕ) : ℝ) := by rw [hSlow_card]
  have hEtop_ge : (k : ℝ) * Emid ≤ (r : ℝ) * Etop := by
    have h1 : (k : ℝ) * Emid = ∑ j ∈ Ttop, ∑ i ∈ Tmid, (y i - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, hTtop_card]
    have h2 : (r : ℝ) * Etop = ∑ j ∈ Ttop, ∑ i ∈ Tmid, (y j - 1) := by
      rw [Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, hTmid_card]
    rw [h1, h2]
    refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => ?_
    linarith [hTtop_dom j hj i hi]
  have hsum_y : ∑ i : Fin n, y i = (n : ℝ) + Etop + Emid - D := by
    have hsplit1 : ∑ i : Fin n, y i = (∑ i ∈ Shigh, y i) + ∑ i ∈ Slow, y i := by
      rw [← Finset.sum_union hdisj_hl, hpart_univ]
    have hsplit2 : ∑ i ∈ Shigh, y i = (∑ i ∈ Ttop, y i) + ∑ i ∈ Tmid, y i := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTtop_sub]
    have htop : ∑ i ∈ Ttop, y i = (k : ℝ) + Etop := by
      dsimp only [Etop]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hTtop_card]; ring
    have hmid : ∑ i ∈ Tmid, y i = (r : ℝ) + Emid := by
      dsimp only [Emid]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hTmid_card]; ring
    have hlow : ∑ i ∈ Slow, y i = ((n - k - r : ℕ) : ℝ) - D := by
      dsimp only [D]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hSlow_card]; ring
    have hncast : (k : ℝ) + (r : ℝ) + ((n - k - r : ℕ) : ℝ) = (n : ℝ) := by
      have : k + r + (n - k - r) = n := by omega
      exact_mod_cast this
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hkr_pos : (0 : ℝ) < (k : ℝ) + (r : ℝ) := by positivity
  have hstep1 : (r : ℝ) * (n : ℝ) + (η * ((k : ℝ) + (r : ℝ)) - (r : ℝ)) * D <
      (r : ℝ) * ∑ i : Fin n, y i := by
    have hmul : (r : ℝ) * ∑ i : Fin n, y i =
        (r : ℝ) * (n : ℝ) + (r : ℝ) * Etop + (r : ℝ) * Emid - (r : ℝ) * D := by
      rw [hsum_y]; ring
    nlinarith
  have hbound : (r : ℝ) * yStar n k η ≤
      (r : ℝ) * (n : ℝ) + (η * ((k : ℝ) + (r : ℝ)) - (r : ℝ)) * D := by
    by_cases hsign : 0 ≤ η * ((k : ℝ) + (r : ℝ)) - (r : ℝ)
    · have h1 : (r : ℝ) * (n : ℝ) ≤
          (r : ℝ) * (n : ℝ) + (η * ((k : ℝ) + (r : ℝ)) - (r : ℝ)) * D := by
        nlinarith
      have h2 : yStar n k η ≤ (n : ℝ) := by
        rw [← fCore_top n k η hn hk]
        exact yStar_le_fCore n k (n - k) η (by omega) le_rfl
      nlinarith
    · push Not at hsign
      have h1 : (r : ℝ) * (n : ℝ) + (η * ((k : ℝ) + (r : ℝ)) - (r : ℝ)) * ((n - k - r : ℕ) : ℝ) ≤
          (r : ℝ) * (n : ℝ) + (η * ((k : ℝ) + (r : ℝ)) - (r : ℝ)) * D := by
        nlinarith
      have hrf : (r : ℝ) * fCore n k r η =
          (r : ℝ) * (n : ℝ) + (η * ((k : ℝ) + (r : ℝ)) - (r : ℝ)) * ((n - k - r : ℕ) : ℝ) := by
        dsimp only [fCore]
        have hmcast : ((n - k : ℕ) : ℝ) = (r : ℝ) + ((n - k - r : ℕ) : ℝ) := by
          have : n - k = r + (n - k - r) := by omega
          exact_mod_cast this
        have hncast : (n : ℝ) = (k : ℝ) + (r : ℝ) + ((n - k - r : ℕ) : ℝ) := by
          have : n = k + r + (n - k - r) := by omega
          exact_mod_cast this
        rw [hmcast, hncast]
        field_simp [ne_of_gt hr_pos]
        ring
      have hle_y : yStar n k η ≤ fCore n k r η := yStar_le_fCore n k r η hr1 hrm
      nlinarith
  nlinarith

/-- **Main Theorem 2(a-ii) (Unnormalized):** Scaling by `v > 0, p > 0` yields
`v * yStar n k η < p * ∑ s_i`. -/
theorem unnorm_yStar_lt_sum_threshold
    (n k : ℕ) (η v p : ℝ) (s : Fin n → ℝ)
    (hn : 2 ≤ n) (hk : k ≤ n - 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hv : 0 < v) (hp : 0 < p) (hs : ∀ i, 0 ≤ s i)
    (hDet : ∀ W : Finset (Fin n), thresholdRule n k W → UnnormStrictlyDeters W v p s η) :
    v * yStar n k η < p * ∑ i : Fin n, s i := by
  let y : Fin n → ℝ := fun i => (p * s i) / v
  have hy0 : ∀ i, 0 ≤ y i := fun i => div_nonneg (mul_nonneg (le_of_lt hp) (hs i)) (le_of_lt hv)
  have hDet_y : StrictlyDetersAllWinning (thresholdRule n k) y η := by
    intro W hW
    dsimp only [StrictlyDetersCoalition]
    have hscale : phiEta W (fun i => v - p * s i) η = v * phiEta W (fun i => 1 - y i) η := by
      dsimp only [phiEta]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : v - p * s i = v * (1 - y i) := by
        dsimp only [y]; field_simp [ne_of_gt hv]
      rw [h1]
      have h2 : η * (v * (1 - y i)) = v * (η * (1 - y i)) := by ring
      rw [h2, mul_min_of_nonneg _ _ (le_of_lt hv)]
    have hlt := hDet W hW
    dsimp only [UnnormStrictlyDeters] at hlt
    rw [hscale] at hlt
    nlinarith
  have hlt := yStar_lt_sum_threshold n k η y hn hk hη0 hη1 hy0 hDet_y
  have hsum : v * ∑ i : Fin n, y i = p * ∑ i : Fin n, s i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [y]; field_simp [ne_of_gt hv]
  nlinarith

/-- **Main Theorem 2(a-ii) (AM-GM):** Division/sqrt-free continuous lower bound on `yStar n k η`. -/
theorem yStar_amgm_bound (n k : ℕ) (η : ℝ)
    (hn : 2 ≤ n) (hk : k ≤ n - 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    0 ≤ yStar n k η - ((k : ℝ) + η * (((n - k : ℕ) : ℝ) - (k : ℝ))) ∧
    4 * η * (1 - η) * (k : ℝ) * ((n - k : ℕ) : ℝ) ≤
      (yStar n k η - ((k : ℝ) + η * (((n - k : ℕ) : ℝ) - (k : ℝ)))) ^ 2 := by
  rcases yStar_exists_r n k η hk hn with ⟨r, hr1, _, hreq⟩
  rw [hreq]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hdiff : fCore n k r η - ((k : ℝ) + η * (((n - k : ℕ) : ℝ) - (k : ℝ))) =
      (1 - η) * (r : ℝ) + (η * (k : ℝ) * ((n - k : ℕ) : ℝ)) / (r : ℝ) := by
    dsimp only [fCore]; ring
  rw [hdiff]
  refine ⟨by positivity, ?_⟩
  have hid : ((1 - η) * (r : ℝ) + (η * (k : ℝ) * ((n - k : ℕ) : ℝ)) / (r : ℝ)) ^ 2 -
      4 * η * (1 - η) * (k : ℝ) * ((n - k : ℕ) : ℝ) =
      ((1 - η) * (r : ℝ) - (η * (k : ℝ) * ((n - k : ℕ) : ℝ)) / (r : ℝ)) ^ 2 := by
    field_simp [ne_of_gt hr_pos]; ring
  nlinarith [sq_nonneg ((1 - η) * (r : ℝ) - (η * (k : ℝ) * ((n - k : ℕ) : ℝ)) / (r : ℝ))]

/-! ### 3. Main Theorem 2(a-iii): Constructive `δ`-Tight `r`-Core Realizability -/

/-- Exact cardinality of `{i : Fin n | i.val < t}` for `t ≤ n`. -/
private theorem card_filter_lt_fin (n t : ℕ) (ht : t ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < t)).card = t := by
  have hbij : (Finset.univ.filter (fun i : Fin n => i.val < t)).card =
      (Finset.univ : Finset (Fin t)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin t → ℕ) h)
    · intro j _
      exact ⟨⟨j.val, lt_of_lt_of_le j.isLt ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  simpa using hbij

/-- **Main Theorem 2(a-iii):** Constructive `δ`-tight `r`-core hostage profile strictly deters
every winning coalition at exact normalized total stake `fCore n k r η + ((k + r)/r) * δ`. -/
theorem rCoreProfile_realizes
    (n k r : ℕ) (η δ : ℝ)
    (_hn : 2 ≤ n) (_hk : k ≤ n - 1) (hr1 : 1 ≤ r) (hrm : r ≤ n - k)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hδ : 0 < δ) :
    (∀ i, 0 ≤ rCoreProfile n k r η δ i) ∧
    StrictlyDetersAllWinning (thresholdRule n k) (rCoreProfile n k r η δ) η ∧
    (r : ℝ) * (∑ i : Fin n, rCoreProfile n k r η δ i) =
      (r : ℝ) * fCore n k r η + ((k + r : ℕ) : ℝ) * δ := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hkr_le : k + r ≤ n := by omega
  have hcard_core : (Finset.univ.filter (fun i : Fin n => i.val < k + r)).card = k + r :=
    card_filter_lt_fin n (k + r) hkr_le
  have hcard_out : (Finset.univ.filter (fun i : Fin n => ¬ i.val < k + r)).card = n - k - r := by
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n => i.val < k + r) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin,
      hcard_core] at hadd
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp only [rCoreProfile]
    split_ifs
    · positivity
    · exact le_rfl
  · intro W hW
    dsimp only [thresholdRule] at hW
    dsimp only [StrictlyDetersCoalition, phiEta]
    rw [← Finset.sum_filter_add_sum_filter_not W (fun i : Fin n => i.val < k + r)]
    let A := W.filter (fun i : Fin n => i.val < k + r)
    let B := W.filter (fun i : Fin n => ¬ i.val < k + r)
    have hB_le : B.card ≤ n - k - r := by
      have hsub : B ⊆ Finset.univ.filter (fun i : Fin n => ¬ i.val < k + r) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_out)
    have hAB : A.card + B.card = W.card := by
      have hadd := Finset.sum_filter_add_sum_filter_not W
        (fun i : Fin n => i.val < k + r) (fun _ => (1 : ℕ))
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hadd
    have hA_ge : r ≤ A.card := by omega
    have hsumA : ∑ i ∈ A, min (η * (1 - rCoreProfile n k r η δ i)) (1 - rCoreProfile n k r η δ i) =
        -(A.card : ℝ) * ((η * ((n - k - r : ℕ) : ℝ) + δ) / (r : ℝ)) := by
      have hterm : ∀ i ∈ A, min (η * (1 - rCoreProfile n k r η δ i)) (1 - rCoreProfile n k r η δ i) =
          -((η * ((n - k - r : ℕ) : ℝ) + δ) / (r : ℝ)) := by
        intro i hi
        have hilt : i.val < k + r := (Finset.mem_filter.mp hi).2
        have hy : 1 - rCoreProfile n k r η δ i = -((η * ((n - k - r : ℕ) : ℝ) + δ) / (r : ℝ)) := by
          dsimp only [rCoreProfile]; simp only [hilt, ↓reduceIte]; ring
        rw [hy]
        have hpos : 0 < (η * ((n - k - r : ℕ) : ℝ) + δ) / (r : ℝ) := by positivity
        exact min_eq_right (by nlinarith)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hsumB : ∑ i ∈ B, min (η * (1 - rCoreProfile n k r η δ i)) (1 - rCoreProfile n k r η δ i) =
        (B.card : ℝ) * η := by
      have hterm : ∀ i ∈ B, min (η * (1 - rCoreProfile n k r η δ i)) (1 - rCoreProfile n k r η δ i) = η := by
        intro i hi
        have hige : ¬ i.val < k + r := (Finset.mem_filter.mp hi).2
        dsimp only [rCoreProfile]; simp only [hige, ↓reduceIte, sub_zero, mul_one]
        exact min_eq_left hη1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    change (∑ i ∈ A, _) + (∑ i ∈ B, _) < 0
    rw [hsumA, hsumB]
    have hA_real : (r : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_ge
    have hB_real : (B.card : ℝ) ≤ ((n - k - r : ℕ) : ℝ) := by exact_mod_cast hB_le
    have hq_pos : 0 < (η * ((n - k - r : ℕ) : ℝ) + δ) / (r : ℝ) := by positivity
    have hcancel : (r : ℝ) * ((η * ((n - k - r : ℕ) : ℝ) + δ) / (r : ℝ)) =
        η * ((n - k - r : ℕ) : ℝ) + δ := by
      field_simp [ne_of_gt hr_pos]
    nlinarith
  · have hsum : ∑ i : Fin n, rCoreProfile n k r η δ i =
        ((k + r : ℕ) : ℝ) * (1 + (η * ((n - k - r : ℕ) : ℝ) + δ) / (r : ℝ)) := by
      dsimp only [rCoreProfile]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k + r)]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k + r),
          (if i.val < k + r then 1 + (η * ((n - k - r : ℕ) : ℝ) + δ) / (r : ℝ) else 0) =
          ((k + r : ℕ) : ℝ) * (1 + (η * ((n - k - r : ℕ) : ℝ) + δ) / (r : ℝ)) := by
        have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k + r),
            (if i.val < k + r then 1 + (η * ((n - k - r : ℕ) : ℝ) + δ) / (r : ℝ) else 0) =
            1 + (η * ((n - k - r : ℕ) : ℝ) + δ) / (r : ℝ) := by
          intro i hi; simp [(Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard_core]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k + r),
          (if i.val < k + r then 1 + (η * ((n - k - r : ℕ) : ℝ) + δ) / (r : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp [(Finset.mem_filter.mp hi).2]
      linarith
    rw [hsum]
    dsimp only [fCore]
    have hmcast : ((n - k : ℕ) : ℝ) = (r : ℝ) + ((n - k - r : ℕ) : ℝ) := by
      have : n - k = r + (n - k - r) := by omega
      exact_mod_cast this
    have hkrcast : ((k + r : ℕ) : ℝ) = (k : ℝ) + (r : ℝ) := by push_cast; rfl
    rw [hmcast, hkrcast]
    field_simp [ne_of_gt hr_pos]
    ring

/-! ### 4. Main Theorem 2(b-i): Seamless 3-Regime Phase Transition & Seam Continuity -/

/-- Discrete monotonicity induction: nondecreasing adjacent steps imply `f a ≤ f b`. -/
private theorem mono_of_step_le (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (hstep : ∀ t, a ≤ t → t < b → f t ≤ f (t + 1)) : f a ≤ f b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ b' ih =>
    by_cases hEq : a = b' + 1
    · subst hEq; exact le_rfl
    · have hab' : a ≤ b' := by omega
      exact le_trans (ih hab' (fun t h1 h2 => hstep t h1 (by omega)))
        (hstep b' hab' (by omega))

/-- Discrete antitonicity induction: nonincreasing adjacent steps imply `f b ≤ f a`. -/
private theorem anti_of_step_ge (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (hstep : ∀ t, a ≤ t → t < b → f (t + 1) ≤ f t) : f b ≤ f a := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ b' ih =>
    by_cases hEq : a = b' + 1
    · subst hEq; exact le_rfl
    · have hab' : a ≤ b' := by omega
      exact le_trans (hstep b' hab' (by omega))
        (ih hab' (fun t h1 h2 => hstep t h1 (by omega)))

/-- **Main Theorem 2(b-i):** Exact 3-regime seamless phase transition for `yStar n k η`. -/
theorem three_regime_phase_transition (n k : ℕ) (η : ℝ)
    (hn : 2 ≤ n) (hk : k ≤ n - 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (yStar n k η = (n : ℝ) ↔ ((n - k - 1 : ℕ) : ℝ) ≤ η * ((n - 1 : ℕ) : ℝ)) ∧
    (yStar n k η = fCore n k 1 η ↔
      k = 0 ∨ n - k = 1 ∨ η * ((k * (n - k) + 2 : ℕ) : ℝ) ≤ 2) ∧
    (1 ≤ k → 3 ≤ n - k →
      2 < η * ((k * (n - k) + 2 : ℕ) : ℝ) →
      η * ((n - 1 : ℕ) : ℝ) < ((n - k - 1 : ℕ) : ℝ) →
      yStar n k η < min (fCore n k 1 η) (fCore n k (n - k) η) ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ n - k → fCore n k r η = yStar n k η → 2 ≤ r ∧ r ≤ n - k - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Regime 1: uniform staking optimal iff (n - k - 1) ≤ η * (n - 1)
    constructor
    · intro hEq
      by_cases hm1 : n - k = 1
      · have h0 : n - k - 1 = 0 := by omega
        rw [h0]; simp only [Nat.cast_zero]; positivity
      · have hm2 : 2 ≤ n - k := by omega
        have hle : yStar n k η ≤ fCore n k (n - k - 1) η :=
          yStar_le_fCore n k (n - k - 1) η (by omega) (by omega)
        have htop : fCore n k (n - k) η = (n : ℝ) := fCore_top n k η hn hk
        have hstep := fCore_step_diff n k (n - k - 1) η (by omega)
        have hsucc : n - k - 1 + 1 = n - k := by omega
        rw [hsucc] at hstep
        have hdiff_le : fCore n k (n - k) η - fCore n k (n - k - 1) η ≤ 0 := by linarith
        rw [hstep] at hdiff_le
        have hden : (0 : ℝ) < ((n - k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by
          have h1 : 0 < n - k - 1 := by omega
          have h2 : 0 < n - k := by omega
          positivity
        have hnum_le : (1 - η) * ((n - k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) -
            η * (k : ℝ) * ((n - k : ℕ) : ℝ) ≤ 0 := by
          have := (div_nonpos_iff.mp hdiff_le)
          rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · linarith
          · exact h1
        have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
          have : 0 < n - k := by omega
          exact_mod_cast this
        have hcast_n1 : ((n - 1 : ℕ) : ℝ) = ((n - k - 1 : ℕ) : ℝ) + (k : ℝ) := by
          have : n - 1 = (n - k - 1) + k := by omega
          exact_mod_cast this
        have hfac : (1 - η) * ((n - k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) -
            η * (k : ℝ) * ((n - k : ℕ) : ℝ) =
            (((n - k - 1 : ℕ) : ℝ) - η * ((n - 1 : ℕ) : ℝ)) * ((n - k : ℕ) : ℝ) := by
          rw [hcast_n1]; ring
        rw [hfac] at hnum_le
        nlinarith
    · intro hη
      have hle_top : yStar n k η ≤ (n : ℝ) := by
        rw [← fCore_top n k η hn hk]
        exact yStar_le_fCore n k (n - k) η (by omega) le_rfl
      rcases yStar_exists_r n k η hk hn with ⟨r, hr1, hrm, hreq⟩
      have hge_top : (n : ℝ) ≤ fCore n k r η := by
        rw [← fCore_top n k η hn hk]
        by_cases hm1 : n - k = 1
        · have hrEq : r = n - k := by omega
          rw [hrEq]
        · refine anti_of_step_ge (fun t => fCore n k t η) r (n - k) hrm fun t hrt htm => ?_
          have ht1 : 1 ≤ t := by omega
          have hstep := fCore_step_diff n k t η ht1
          have hden : (0 : ℝ) < (t : ℝ) * ((t + 1 : ℕ) : ℝ) := by
            have : 0 < t := by omega
            positivity
          have ht_le : (t : ℝ) ≤ ((n - k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : t ≤ n - k - 1)
          have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
            exact_mod_cast (by omega : t + 1 ≤ n - k)
          have hcast_n1 : ((n - 1 : ℕ) : ℝ) = ((n - k - 1 : ℕ) : ℝ) + (k : ℝ) := by
            have : n - 1 = (n - k - 1) + k := by omega
            exact_mod_cast this
          have hprod_le : (t : ℝ) * ((t + 1 : ℕ) : ℝ) ≤
              ((n - k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) :=
            mul_le_mul ht_le ht1_le (by positivity) (by positivity)
          have hnum_le : (1 - η) * (t : ℝ) * ((t + 1 : ℕ) : ℝ) -
              η * (k : ℝ) * ((n - k : ℕ) : ℝ) ≤ 0 := by
            have h1 : (1 - η) * ((n - k - 1 : ℕ) : ℝ) ≤ η * (k : ℝ) := by nlinarith
            have h2 : (1 - η) * ((n - k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) ≤
                η * (k : ℝ) * ((n - k : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
            have h3 : (1 - η) * (t : ℝ) * ((t + 1 : ℕ) : ℝ) ≤
                (1 - η) * ((n - k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by
              have := mul_le_mul_of_nonneg_left hprod_le (show 0 ≤ 1 - η by linarith)
              linarith
            linarith
          have hdiv_le : ((1 - η) * (t : ℝ) * ((t + 1 : ℕ) : ℝ) -
              η * (k : ℝ) * ((n - k : ℕ) : ℝ)) / ((t : ℝ) * ((t + 1 : ℕ) : ℝ)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hnum_le (le_of_lt hden)
          linarith
      linarith
  · -- Regime 3: r = 1 hostage optimal iff k = 0 ∨ n - k = 1 ∨ η * (k * (n - k) + 2) ≤ 2
    constructor
    · intro hEq
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · by_cases hm1 : n - k = 1
        · exact Or.inr (Or.inl hm1)
        · right; right
          have hm2 : 2 ≤ n - k := by omega
          have hle : yStar n k η ≤ fCore n k 2 η := yStar_le_fCore n k 2 η (by omega) hm2
          have hstep := fCore_step_diff n k 1 η le_rfl
          have hdiff_nn : 0 ≤ fCore n k 2 η - fCore n k 1 η := by linarith
          rw [show (1 : ℕ) + 1 = 2 by rfl] at hstep
          rw [hstep] at hdiff_nn
          have hcast : ((k * (n - k) + 2 : ℕ) : ℝ) = (k : ℝ) * ((n - k : ℕ) : ℝ) + 2 := by
            push_cast; ring
          rw [hcast]
          norm_num at hdiff_nn
          linarith
    · intro hCond
      have hle_1 : yStar n k η ≤ fCore n k 1 η := yStar_le_fCore n k 1 η le_rfl (by omega)
      rcases yStar_exists_r n k η hk hn with ⟨r, hr1, hrm, hreq⟩
      have hge_1 : fCore n k 1 η ≤ fCore n k r η := by
        rcases hCond with hk0 | hm1 | hη
        · subst hk0
          refine mono_of_step_le (fun t => fCore n 0 t η) 1 r hr1 fun t ht1 _ => ?_
          have hstep := fCore_step_diff n 0 t η ht1
          simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero] at hstep
          have hnn : 0 ≤ ((1 - η) * (t : ℝ) * ((t + 1 : ℕ) : ℝ)) / ((t : ℝ) * ((t + 1 : ℕ) : ℝ)) := by
            positivity
          linarith
        · have hrEq : r = 1 := by omega
          rw [hrEq]
        · refine mono_of_step_le (fun t => fCore n k t η) 1 r hr1 fun t ht1 _ => ?_
          have hstep := fCore_step_diff n k t η ht1
          have hden : (0 : ℝ) < (t : ℝ) * ((t + 1 : ℕ) : ℝ) := by
            have : 0 < t := by omega
            positivity
          have hcast : ((k * (n - k) + 2 : ℕ) : ℝ) = (k : ℝ) * ((n - k : ℕ) : ℝ) + 2 := by
            push_cast; ring
          rw [hcast] at hη
          have hprod_ge : (2 : ℝ) ≤ (t : ℝ) * ((t + 1 : ℕ) : ℝ) := by
            have ht_ge : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
            have ht1_ge : (2 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ t + 1)
            nlinarith
          have hnum_nn : 0 ≤ (1 - η) * (t : ℝ) * ((t + 1 : ℕ) : ℝ) -
              η * (k : ℝ) * ((n - k : ℕ) : ℝ) := by
            nlinarith
          have hdiv_nn : 0 ≤ ((1 - η) * (t : ℝ) * ((t + 1 : ℕ) : ℝ) -
              η * (k : ℝ) * ((n - k : ℕ) : ℝ)) / ((t : ℝ) * ((t + 1 : ℕ) : ℝ)) :=
            div_nonneg hnum_nn (le_of_lt hden)
          linarith
      linarith
  · -- Regime 2: strict interior partial-core optimal
    intro _hk1 hm3 hlo hhi
    have hlt1 : yStar n k η < fCore n k 1 η := by
      have hle2 : yStar n k η ≤ fCore n k 2 η := yStar_le_fCore n k 2 η (by omega) (by omega)
      have hstep := fCore_step_diff n k 1 η le_rfl
      rw [show (1 : ℕ) + 1 = 2 by rfl] at hstep
      have hcast : ((k * (n - k) + 2 : ℕ) : ℝ) = (k : ℝ) * ((n - k : ℕ) : ℝ) + 2 := by
        push_cast; ring
      rw [hcast] at hlo
      norm_num at hstep
      linarith
    have hltm : yStar n k η < fCore n k (n - k) η := by
      have hle_m1 : yStar n k η ≤ fCore n k (n - k - 1) η :=
        yStar_le_fCore n k (n - k - 1) η (by omega) (by omega)
      have hstep := fCore_step_diff n k (n - k - 1) η (by omega)
      have hsucc : n - k - 1 + 1 = n - k := by omega
      rw [hsucc] at hstep
      have hden : (0 : ℝ) < ((n - k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by
        have h1 : 0 < n - k - 1 := by omega
        have h2 : 0 < n - k := by omega
        positivity
      have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
        have : 0 < n - k := by omega
        exact_mod_cast this
      have hcast_n1 : ((n - 1 : ℕ) : ℝ) = ((n - k - 1 : ℕ) : ℝ) + (k : ℝ) := by
        have : n - 1 = (n - k - 1) + k := by omega
        exact_mod_cast this
      have hnum_pos : 0 < (1 - η) * ((n - k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) -
          η * (k : ℝ) * ((n - k : ℕ) : ℝ) := by
        have hfac : (1 - η) * ((n - k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) -
            η * (k : ℝ) * ((n - k : ℕ) : ℝ) =
            (((n - k - 1 : ℕ) : ℝ) - η * ((n - 1 : ℕ) : ℝ)) * ((n - k : ℕ) : ℝ) := by
          rw [hcast_n1]; ring
        rw [hfac]
        nlinarith
      have hdiv_pos : 0 < ((1 - η) * ((n - k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) -
          η * (k : ℝ) * ((n - k : ℕ) : ℝ)) / (((n - k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) :=
        div_pos hnum_pos hden
      linarith
    refine ⟨lt_min hlt1 hltm, fun r hr1 hrm hreq => ?_⟩
    have hr_ne1 : r ≠ 1 := by intro h; subst h; linarith
    have hr_nem : r ≠ n - k := by intro h; subst h; linarith
    omega

/-- **Main Theorem 2(b-i) (Seam Continuity):** Adjacent regimes meet continuously at
`η_1 = 2 / (k m + 2)` and `η_2 = (m - 1) / (n - 1)`. -/
theorem regime_seam_continuity (n k : ℕ) (η1 η2 : ℝ)
    (hn : 2 ≤ n) (hk : k ≤ n - 2)
    (hη1 : η1 * ((k * (n - k) + 2 : ℕ) : ℝ) = 2)
    (hη2 : η2 * ((n - 1 : ℕ) : ℝ) = ((n - k - 1 : ℕ) : ℝ)) :
    fCore n k 1 η1 = fCore n k 2 η1 ∧
    fCore n k (n - k - 1) η2 = fCore n k (n - k) η2 ∧
    fCore n k (n - k) η2 = (n : ℝ) := by
  refine ⟨?_, ?_, fCore_top n k η2 hn (by omega)⟩
  · have hstep := fCore_step_diff n k 1 η1 le_rfl
    rw [show (1 : ℕ) + 1 = 2 by rfl] at hstep
    have hcast : ((k * (n - k) + 2 : ℕ) : ℝ) = (k : ℝ) * ((n - k : ℕ) : ℝ) + 2 := by
      push_cast; ring
    rw [hcast] at hη1
    norm_num at hstep
    linarith
  · have hstep := fCore_step_diff n k (n - k - 1) η2 (by omega)
    have hsucc : n - k - 1 + 1 = n - k := by omega
    rw [hsucc] at hstep
    have hcast_n1 : ((n - 1 : ℕ) : ℝ) = ((n - k - 1 : ℕ) : ℝ) + (k : ℝ) := by
      have : n - 1 = (n - k - 1) + k := by omega
      exact_mod_cast this
    have hnum0 : (1 - η2) * ((n - k - 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) -
        η2 * (k : ℝ) * ((n - k : ℕ) : ℝ) = 0 := by
      rw [hcast_n1] at hη2
      nlinarith
    rw [hnum0, zero_div] at hstep
    linarith

/-! ### 5. Main Theorem 2(b-ii): General Proper Monotone Bounds & Minimal-vs-All Gap -/

/-- **Main Theorem 2(b-ii) (All-Winning Blocking Bound):** Staking any blocking set `B` at
`1 + η (n - |B|) + δ` strictly deters every winning coalition of any proper monotone rule. -/
theorem blockingAllProfile_deters
    (n : ℕ) (Wrule : Finset (Fin n) → Prop) (B : Finset (Fin n)) (η δ : ℝ)
    (_hProp : IsProperMonotoneRule Wrule) (hBlock : IsBlockingSet Wrule B)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hδ : 0 < δ) :
    StrictlyDetersAllWinning Wrule (blockingAllProfile B η δ) η ∧
    ∑ i : Fin n, blockingAllProfile B η δ i =
      (B.card : ℝ) * (1 + η * ((n - B.card : ℕ) : ℝ) + δ) := by
  classical
  refine ⟨?_, ?_⟩
  · intro W hW
    dsimp only [StrictlyDetersCoalition, phiEta]
    rw [← Finset.sum_filter_add_sum_filter_not W (fun i : Fin n => i ∈ B)]
    let A := W.filter (fun i : Fin n => i ∈ B)
    let C := W.filter (fun i : Fin n => i ∉ B)
    have hA_ne : A.Nonempty := by
      rcases hBlock W hW with ⟨i0, hi0⟩
      rcases Finset.mem_inter.mp hi0 with ⟨hiB, hiW⟩
      exact ⟨i0, Finset.mem_filter.mpr ⟨hiW, hiB⟩⟩
    have hA_ge : (1 : ℝ) ≤ (A.card : ℝ) := by
      have : 1 ≤ A.card := Finset.card_pos.mpr hA_ne
      exact_mod_cast this
    have hC_le : (C.card : ℝ) ≤ ((n - B.card : ℕ) : ℝ) := by
      have hsub : C ⊆ Finset.univ \ B := by
        intro i hi
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
      have hcard_sdiff : (Finset.univ \ B).card = n - B.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B),
          Finset.card_univ, Fintype.card_fin]
      have hle : C.card ≤ n - B.card := by
        calc C.card ≤ (Finset.univ \ B).card := Finset.card_le_card hsub
          _ = n - B.card := hcard_sdiff
      exact_mod_cast hle
    have hsumA : ∑ i ∈ A, min (η * (1 - blockingAllProfile B η δ i))
        (1 - blockingAllProfile B η δ i) =
        -(A.card : ℝ) * (η * ((n - B.card : ℕ) : ℝ) + δ) := by
      have hterm : ∀ i ∈ A, min (η * (1 - blockingAllProfile B η δ i))
          (1 - blockingAllProfile B η δ i) = -(η * ((n - B.card : ℕ) : ℝ) + δ) := by
        intro i hi
        have hiB : i ∈ B := (Finset.mem_filter.mp hi).2
        have hval : 1 - blockingAllProfile B η δ i = -(η * ((n - B.card : ℕ) : ℝ) + δ) := by
          dsimp only [blockingAllProfile]; simp only [hiB, ↓reduceIte]; ring
        rw [hval]
        have hpos : 0 < η * ((n - B.card : ℕ) : ℝ) + δ := by positivity
        exact min_eq_right (by nlinarith)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hsumC : ∑ i ∈ C, min (η * (1 - blockingAllProfile B η δ i))
        (1 - blockingAllProfile B η δ i) = (C.card : ℝ) * η := by
      have hterm : ∀ i ∈ C, min (η * (1 - blockingAllProfile B η δ i))
          (1 - blockingAllProfile B η δ i) = η := by
        intro i hi
        have hiB : i ∉ B := (Finset.mem_filter.mp hi).2
        dsimp only [blockingAllProfile]; simp only [hiB, ↓reduceIte, sub_zero, mul_one]
        exact min_eq_left hη1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    change (∑ i ∈ A, _) + (∑ i ∈ C, _) < 0
    rw [hsumA, hsumC]
    have hpos : 0 < η * ((n - B.card : ℕ) : ℝ) + δ := by positivity
    nlinarith
  · dsimp only [blockingAllProfile]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ∈ B)]
    have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ B) = B := by
      ext i; simp
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ B),
        (if i ∈ B then 1 + η * ((n - B.card : ℕ) : ℝ) + δ else 0) =
        (B.card : ℝ) * (1 + η * ((n - B.card : ℕ) : ℝ) + δ) := by
      rw [hfilt]
      have hcongr : ∀ i ∈ B, (if i ∈ B then 1 + η * ((n - B.card : ℕ) : ℝ) + δ else 0) =
          1 + η * ((n - B.card : ℕ) : ℝ) + δ := fun i hi => by simp [hi]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ B),
        (if i ∈ B then 1 + η * ((n - B.card : ℕ) : ℝ) + δ else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    linarith

/-- **Main Theorem 2(b-ii) (Minimal-Only Blocking Bound):** When execution is restricted to minimal
winning coalitions of size `≤ M`, staking `B` at `1 + η (M - 1) + δ` suffices. -/
theorem blockingMinProfile_deters
    (n M : ℕ) (Wrule : Finset (Fin n) → Prop) (B : Finset (Fin n)) (η δ : ℝ)
    (_hProp : IsProperMonotoneRule Wrule) (hBlock : IsBlockingSet Wrule B)
    (hM1 : 1 ≤ M) (hM : ∀ W, IsMinimalWinning Wrule W → W.card ≤ M)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hδ : 0 < δ) :
    StrictlyDetersMinimalWinning Wrule (blockingMinProfile B M η δ) η ∧
    ∑ i : Fin n, blockingMinProfile B M η δ i =
      (B.card : ℝ) * (1 + η * ((M - 1 : ℕ) : ℝ) + δ) := by
  classical
  refine ⟨?_, ?_⟩
  · intro W hMin
    dsimp only [StrictlyDetersCoalition, phiEta]
    rw [← Finset.sum_filter_add_sum_filter_not W (fun i : Fin n => i ∈ B)]
    let A := W.filter (fun i : Fin n => i ∈ B)
    let C := W.filter (fun i : Fin n => i ∉ B)
    have hA_ne : A.Nonempty := by
      rcases hBlock W hMin.1 with ⟨i0, hi0⟩
      rcases Finset.mem_inter.mp hi0 with ⟨hiB, hiW⟩
      exact ⟨i0, Finset.mem_filter.mpr ⟨hiW, hiB⟩⟩
    have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr hA_ne
    have hAC : A.card + C.card = W.card := by
      have hadd := Finset.sum_filter_add_sum_filter_not W (fun i : Fin n => i ∈ B) (fun _ => (1 : ℕ))
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hadd
    have hW_le : W.card ≤ M := hM W hMin
    have hC_le : (C.card : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : C.card ≤ M - 1)
    have hA_ge : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_pos
    have hsumA : ∑ i ∈ A, min (η * (1 - blockingMinProfile B M η δ i))
        (1 - blockingMinProfile B M η δ i) =
        -(A.card : ℝ) * (η * ((M - 1 : ℕ) : ℝ) + δ) := by
      have hterm : ∀ i ∈ A, min (η * (1 - blockingMinProfile B M η δ i))
          (1 - blockingMinProfile B M η δ i) = -(η * ((M - 1 : ℕ) : ℝ) + δ) := by
        intro i hi
        have hiB : i ∈ B := (Finset.mem_filter.mp hi).2
        have hval : 1 - blockingMinProfile B M η δ i = -(η * ((M - 1 : ℕ) : ℝ) + δ) := by
          dsimp only [blockingMinProfile]; simp only [hiB, ↓reduceIte]; ring
        rw [hval]
        have hpos : 0 < η * ((M - 1 : ℕ) : ℝ) + δ := by positivity
        exact min_eq_right (by nlinarith)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hsumC : ∑ i ∈ C, min (η * (1 - blockingMinProfile B M η δ i))
        (1 - blockingMinProfile B M η δ i) = (C.card : ℝ) * η := by
      have hterm : ∀ i ∈ C, min (η * (1 - blockingMinProfile B M η δ i))
          (1 - blockingMinProfile B M η δ i) = η := by
        intro i hi
        have hiB : i ∉ B := (Finset.mem_filter.mp hi).2
        dsimp only [blockingMinProfile]; simp only [hiB, ↓reduceIte, sub_zero, mul_one]
        exact min_eq_left hη1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    change (∑ i ∈ A, _) + (∑ i ∈ C, _) < 0
    rw [hsumA, hsumC]
    have hpos : 0 < η * ((M - 1 : ℕ) : ℝ) + δ := by positivity
    nlinarith
  · dsimp only [blockingMinProfile]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ∈ B)]
    have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ B) = B := by
      ext i; simp
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ B),
        (if i ∈ B then 1 + η * ((M - 1 : ℕ) : ℝ) + δ else 0) =
        (B.card : ℝ) * (1 + η * ((M - 1 : ℕ) : ℝ) + δ) := by
      rw [hfilt]
      have hcongr : ∀ i ∈ B, (if i ∈ B then 1 + η * ((M - 1 : ℕ) : ℝ) + δ else 0) =
          1 + η * ((M - 1 : ℕ) : ℝ) + δ := fun i hi => by simp [hi]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ B),
        (if i ∈ B then 1 + η * ((M - 1 : ℕ) : ℝ) + δ else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    linarith

/-- **Main Theorem 2(b-ii) (Strict Minimal-vs-All Gap):** On both `veto1Of3Rule` (`M = 2`) and
`veto2Of3Rule` (`M = 3`), minimal-only blocking stakes fail strictly on the grand coalition `N`
for every `0 < δ < η ≤ 1`. -/
theorem veto_minimal_vs_all_gap (η δ : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hδ0 : 0 < δ) (hδη : δ < η) :
    let B0 : Finset (Fin 4) := {⟨0, Nat.zero_lt_succ 3⟩}
    StrictlyDetersMinimalWinning veto1Of3Rule (blockingMinProfile B0 2 η δ) η ∧
    0 < phiEta Finset.univ (fun i => 1 - blockingMinProfile B0 2 η δ i) η ∧
    StrictlyDetersAllWinning veto1Of3Rule (blockingAllProfile B0 η δ) η ∧
    StrictlyDetersMinimalWinning veto2Of3Rule (blockingMinProfile B0 3 η δ) η ∧
    0 < phiEta Finset.univ (fun i => 1 - blockingMinProfile B0 3 η δ i) η ∧
    StrictlyDetersAllWinning veto2Of3Rule (blockingAllProfile B0 η δ) η := by
  let i0 : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
  let B0 : Finset (Fin 4) := {i0}
  have hwt_not0 : ∀ W : Finset (Fin 4), i0 ∉ W →
      ∑ i ∈ W, (if i.val = 0 then (3 : ℕ) else 1) ≤ 3 := by
    intro W hni
    have h1 : ∀ i ∈ W, (if i.val = 0 then (3 : ℕ) else 1) = 1 := by
      intro i hi
      have hne : i.val ≠ 0 := by
        intro h0; exact hni (by convert hi; exact Fin.ext h0.symm)
      simp [hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hsub : W ⊆ Finset.univ.erase i0 := fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => hni (h ▸ hi), Finset.mem_univ i⟩
    have hle := Finset.card_le_card hsub
    have her : (Finset.univ.erase i0).card = 3 := by decide
    omega
  have hProp1 : IsProperMonotoneRule veto1Of3Rule := by
    refine ⟨fun S T hST hS => le_trans hS (Finset.sum_le_sum_of_subset hST),
      by dsimp only [veto1Of3Rule]; decide,
      by dsimp only [veto1Of3Rule]; decide⟩
  have hBlock1 : IsBlockingSet veto1Of3Rule B0 := by
    intro W hW
    have hi0W : i0 ∈ W := by
      by_contra hni
      have hle := hwt_not0 W hni
      dsimp only [veto1Of3Rule] at hW; omega
    exact ⟨i0, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self i0, hi0W⟩⟩
  have hMin1 : ∀ W, IsMinimalWinning veto1Of3Rule W → W.card ≤ 2 := by
    intro W ⟨hW, hmin⟩
    have hi0W : i0 ∈ W := by
      by_contra hni; have := hwt_not0 W hni; dsimp only [veto1Of3Rule] at hW; omega
    by_contra hgt
    push Not at hgt
    have hrem : 2 ≤ (W.erase i0).card := by rw [Finset.card_erase_of_mem hi0W]; omega
    rcases Finset.card_pos.mp (by omega : 0 < (W.erase i0).card) with ⟨j, hj⟩
    have hne_ji0 : j ≠ i0 := (Finset.mem_erase.mp hj).1
    have hjW : j ∈ W := (Finset.mem_erase.mp hj).2
    let W' : Finset (Fin 4) := {i0, j}
    have hsub : W' ⊆ W := by
      intro x hx; simp only [W', Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcardW' : W'.card = 2 := Finset.card_pair (Ne.symm hne_ji0)
    have hss : W' ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => by rw [h] at hcardW'; omega⟩
    have hW'_win : veto1Of3Rule W' := by
      dsimp only [veto1Of3Rule, W']
      rw [Finset.sum_pair (Ne.symm hne_ji0)]
      have hjv : j.val ≠ 0 := fun h0 => hne_ji0 (Fin.ext h0)
      simp [i0, hjv]
    exact hmin W' hss hW'_win
  have hProp2 : IsProperMonotoneRule veto2Of3Rule := by
    refine ⟨fun S T hST hS => le_trans hS (Finset.sum_le_sum_of_subset hST),
      by dsimp only [veto2Of3Rule]; decide,
      by dsimp only [veto2Of3Rule]; decide⟩
  have hBlock2 : IsBlockingSet veto2Of3Rule B0 := by
    intro W hW
    have hi0W : i0 ∈ W := by
      by_contra hni; have := hwt_not0 W hni; dsimp only [veto2Of3Rule] at hW; omega
    exact ⟨i0, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self i0, hi0W⟩⟩
  have hMin2 : ∀ W, IsMinimalWinning veto2Of3Rule W → W.card ≤ 3 := by
    intro W ⟨hW, hmin⟩
    by_contra hgt
    push Not at hgt
    have hW_univ : W = Finset.univ := Finset.eq_univ_of_card W (by
      rw [Fintype.card_fin]
      have hle : W.card ≤ 4 := by
        calc W.card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ W
          _ = 4 := by decide
      omega)
    let W' : Finset (Fin 4) := Finset.univ.erase ⟨3, Nat.lt_succ_self 3⟩
    have hss : W' ⊂ W := by rw [hW_univ]; exact Finset.erase_ssubset (Finset.mem_univ _)
    have hW'_win : veto2Of3Rule W' := by dsimp only [veto2Of3Rule, W']; decide
    exact hmin W' hss hW'_win
  refine ⟨(blockingMinProfile_deters 4 2 veto1Of3Rule B0 η δ hProp1 hBlock1 (by omega) hMin1
      (le_of_lt hη0) hη1 hδ0).1, ?_,
    (blockingAllProfile_deters 4 veto1Of3Rule B0 η δ hProp1 hBlock1 (le_of_lt hη0) hη1 hδ0).1,
    (blockingMinProfile_deters 4 3 veto2Of3Rule B0 η δ hProp2 hBlock2 (by omega) hMin2
      (le_of_lt hη0) hη1 hδ0).1, ?_,
    (blockingAllProfile_deters 4 veto2Of3Rule B0 η δ hProp2 hBlock2 (le_of_lt hη0) hη1 hδ0).1⟩
  · dsimp only [phiEta, blockingMinProfile]
    rw [Fin.sum_univ_four]
    have hm0 : min (η * (1 - (1 + η * ((2 - 1 : ℕ) : ℝ) + δ)))
        (1 - (1 + η * ((2 - 1 : ℕ) : ℝ) + δ)) = -(η + δ) := by
      have h1 : (1 : ℝ) - (1 + η * ((2 - 1 : ℕ) : ℝ) + δ) = -(η + δ) := by norm_num; ring
      rw [h1]; exact min_eq_right (by nlinarith)
    have hm1 : min (η * (1 - (0 : ℝ))) (1 - (0 : ℝ)) = η := by
      rw [sub_zero, mul_one]; exact min_eq_left hη1
    have h0in : (0 : Fin 4) ∈ ({⟨0, Nat.zero_lt_succ 3⟩} : Finset (Fin 4)) := by decide
    have h1out : (1 : Fin 4) ∉ ({⟨0, Nat.zero_lt_succ 3⟩} : Finset (Fin 4)) := by decide
    have h2out : (2 : Fin 4) ∉ ({⟨0, Nat.zero_lt_succ 3⟩} : Finset (Fin 4)) := by decide
    have h3out : (3 : Fin 4) ∉ ({⟨0, Nat.zero_lt_succ 3⟩} : Finset (Fin 4)) := by decide
    simp only [h0in, h1out, h2out, h3out, ↓reduceIte]
    rw [hm0, hm1]; linarith
  · dsimp only [phiEta, blockingMinProfile]
    rw [Fin.sum_univ_four]
    have hm0 : min (η * (1 - (1 + η * ((3 - 1 : ℕ) : ℝ) + δ)))
        (1 - (1 + η * ((3 - 1 : ℕ) : ℝ) + δ)) = -(2 * η + δ) := by
      have h1 : (1 : ℝ) - (1 + η * ((3 - 1 : ℕ) : ℝ) + δ) = -(2 * η + δ) := by norm_num; ring
      rw [h1]; exact min_eq_right (by nlinarith)
    have hm1 : min (η * (1 - (0 : ℝ))) (1 - (0 : ℝ)) = η := by
      rw [sub_zero, mul_one]; exact min_eq_left hη1
    have h0in : (0 : Fin 4) ∈ ({⟨0, Nat.zero_lt_succ 3⟩} : Finset (Fin 4)) := by decide
    have h1out : (1 : Fin 4) ∉ ({⟨0, Nat.zero_lt_succ 3⟩} : Finset (Fin 4)) := by decide
    have h2out : (2 : Fin 4) ∉ ({⟨0, Nat.zero_lt_succ 3⟩} : Finset (Fin 4)) := by decide
    have h3out : (3 : Fin 4) ∉ ({⟨0, Nat.zero_lt_succ 3⟩} : Finset (Fin 4)) := by decide
    simp only [h0in, h1out, h2out, h3out, ↓reduceIte]
    rw [hm0, hm1]; linarith

/-! ### 6. Main Theorem 2(c): Non-Convexity & Symmetrization-Destroys-Deterrence -/

/-- The `S_n`-orbit sum `∑_{π ∈ S_n} y (π i)` is independent of coordinate `i`. -/
private theorem perm_orbit_sum_eq {n : ℕ} (y : Fin n → ℝ) (i j : Fin n) :
    ∑ π : Equiv.Perm (Fin n), y (π i) = ∑ π : Equiv.Perm (Fin n), y (π j) := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun π : Equiv.Perm (Fin n) => y (π j))]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right]

/-- The uniform constant profile `ybar_i = (∑ y_j) / n` satisfies `IsPermSymAvg y ybar`. -/
theorem perm_sym_avg_const {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) :
    IsPermSymAvg y (fun _ => (∑ j : Fin n, y j) / (n : ℝ)) := by
  intro i0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdouble : (n : ℝ) * ∑ π : Equiv.Perm (Fin n), y (π i0) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ j : Fin n, y j := by
    calc
      (n : ℝ) * ∑ π : Equiv.Perm (Fin n), y (π i0)
        = ∑ _i : Fin n, ∑ π : Equiv.Perm (Fin n), y (π i0) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ = ∑ i : Fin n, ∑ π : Equiv.Perm (Fin n), y (π i) :=
          Finset.sum_congr rfl fun i _ => perm_orbit_sum_eq y i0 i
      _ = ∑ π : Equiv.Perm (Fin n), ∑ i : Fin n, y (π i) := Finset.sum_comm
      _ = ∑ _π : Equiv.Perm (Fin n), ∑ j : Fin n, y j :=
          Finset.sum_congr rfl fun π _ => Equiv.sum_comp π y
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ j : Fin n, y j := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hmul : (n : ℝ) * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
      ((∑ j : Fin n, y j) / (n : ℝ))) =
      (n : ℝ) * ∑ π : Equiv.Perm (Fin n), y (π i0) := by
    rw [hdouble]; field_simp [ne_of_gt hn_pos]
  exact mul_left_cancel₀ (ne_of_gt hn_pos) hmul

/-- Coordinate permutations preserve all-winning strict deterrence of symmetric threshold rules. -/
theorem strictlyDetersAll_perm {n k : ℕ} {y : Fin n → ℝ} {η : ℝ}
    (hDet : StrictlyDetersAllWinning (thresholdRule n k) y η) (π : Equiv.Perm (Fin n)) :
    StrictlyDetersAllWinning (thresholdRule n k) (fun i => y (π i)) η := by
  intro W hW
  let W' : Finset (Fin n) := W.map π.toEmbedding
  have hW'_win : thresholdRule n k W' := by
    dsimp only [thresholdRule, W'] at hW ⊢
    rwa [Finset.card_map]
  have hphi : phiEta W (fun i => 1 - y (π i)) η = phiEta W' (fun j => 1 - y j) η := by
    dsimp only [phiEta, W']
    rw [Finset.sum_map]
    rfl
  dsimp only [StrictlyDetersCoalition]
  rw [hphi]
  exact hDet W' hW'_win

/-- **Main Theorem 2(c):** Across the entire half-open interval `η ∈ [0, (n - k - 1)/(n - 1))`,
every `S_n`-permutation of an optimal `δ`-tight `r`-core profile strictly deters every winning
coalition, yet their `S_n`-symmetrized convex average fails strict deterrence on every winning
coalition (and admits a feasible `η`-transfer). -/
theorem nonconvex_symmetrization_destroys_deterrence
    (n k : ℕ) (η : ℝ) (hn : 2 ≤ n) (hk : k ≤ n - 2) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη_lt : η * ((n - 1 : ℕ) : ℝ) < ((n - k - 1 : ℕ) : ℝ)) :
    ∃ y ybar : Fin n → ℝ,
      (∀ i, 0 ≤ y i) ∧
      (∀ π : Equiv.Perm (Fin n),
        StrictlyDetersAllWinning (thresholdRule n k) (fun i => y (π i)) η) ∧
      IsPermSymAvg y ybar ∧
      (∀ i, ybar i < 1) ∧
      ∀ W : Finset (Fin n), thresholdRule n k W →
        0 ≤ phiEta W (fun i => 1 - ybar i) η ∧
        HasEtaTransfer W (fun i => 1 - ybar i) η ∧
        (0 < η → 0 < phiEta W (fun i => 1 - ybar i) η) := by
  have hreg1 := (three_regime_phase_transition n k η hn (by omega) hη0 hη1).1
  have hyStar_le : yStar n k η ≤ (n : ℝ) := by
    rw [← fCore_top n k η hn (by omega)]
    exact yStar_le_fCore n k (n - k) η (by omega) le_rfl
  have hyStar_ne : yStar n k η ≠ (n : ℝ) := by
    intro hEq
    have := hreg1.mp hEq
    linarith
  have hyStar_lt : yStar n k η < (n : ℝ) := lt_of_le_of_ne hyStar_le hyStar_ne
  rcases yStar_exists_r n k η (by omega) hn with ⟨r, hr1, hrm, hreq⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hkr_pos : (0 : ℝ) < ((k + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + r)
  let δ : ℝ := ((n : ℝ) - yStar n k η) * (r : ℝ) / (2 * ((k + r : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; positivity
  rcases rCoreProfile_realizes n k r η δ hn (by omega) hr1 hrm hη0 hη1 hδ_pos with
    ⟨hy0, hDet, hsum_eq⟩
  let y : Fin n → ℝ := rCoreProfile n k r η δ
  let ybar : Fin n → ℝ := fun _ => (∑ j : Fin n, y j) / (n : ℝ)
  have hsum_lt : ∑ j : Fin n, y j < (n : ℝ) := by
    have hmul : (r : ℝ) * (∑ j : Fin n, y j) =
        (r : ℝ) * (yStar n k η + ((n : ℝ) - yStar n k η) / 2) := by
      have h1 : ((k + r : ℕ) : ℝ) * δ = (r : ℝ) * (((n : ℝ) - yStar n k η) / 2) := by
        dsimp only [δ]; field_simp [ne_of_gt hkr_pos]
      rw [← hreq] at hsum_eq
      change (r : ℝ) * (∑ j : Fin n, y j) = (r : ℝ) * yStar n k η + ((k + r : ℕ) : ℝ) * δ at hsum_eq
      linarith
    have havg : ∑ j : Fin n, y j = yStar n k η + ((n : ℝ) - yStar n k η) / 2 :=
      mul_left_cancel₀ (ne_of_gt hr_pos) hmul
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hybar_lt : ∀ i : Fin n, ybar i < 1 := by
    intro _; dsimp only [ybar]; rw [div_lt_one hn_pos]; exact hsum_lt
  refine ⟨y, ybar, hy0, fun π => strictlyDetersAll_perm hDet π,
    perm_sym_avg_const (by omega) y, hybar_lt, fun W hW => ?_⟩
  have hphi_eq : phiEta W (fun i => 1 - ybar i) η =
      (W.card : ℝ) * (η * (1 - (∑ j : Fin n, y j) / (n : ℝ))) := by
    dsimp only [phiEta, ybar]
    have hterm : ∀ i ∈ W, min (η * (1 - (∑ j : Fin n, y j) / (n : ℝ)))
        (1 - (∑ j : Fin n, y j) / (n : ℝ)) = η * (1 - (∑ j : Fin n, y j) / (n : ℝ)) := by
      intro i _
      have hpos : 0 < 1 - (∑ j : Fin n, y j) / (n : ℝ) := by
        have := hybar_lt i; dsimp only [ybar] at this; linarith
      exact min_eq_left (by nlinarith)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have h1_sub_pos : 0 < 1 - (∑ j : Fin n, y j) / (n : ℝ) := by
    have := hybar_lt ⟨0, by omega⟩; dsimp only [ybar] at this; linarith
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := by
    dsimp only [thresholdRule] at hW
    exact_mod_cast (by omega : 0 < W.card)
  have hphi_nn : 0 ≤ phiEta W (fun i => 1 - ybar i) η := by
    rw [hphi_eq]; positivity
  refine ⟨hphi_nn, (hasEtaTransfer_iff_phiEta W (fun i => 1 - ybar i) η hη0 hη1).mpr hphi_nn, ?_⟩
  intro hη_pos
  rw [hphi_eq]
  positivity

/-! ### 7. Assembly of `MainTheorem2_Prop` -/

/-- Full discharge of `MainTheorem2_Prop` from `CollusionAuth/Statement.lean`. -/
theorem mainTheorem2_proved : MainTheorem2_Prop :=
  ⟨strictlyDetersMinimal_iff_all_threshold,
   yStar_lt_sum_threshold,
   unnorm_yStar_lt_sum_threshold,
   yStar_amgm_bound,
   rCoreProfile_realizes,
   three_regime_phase_transition,
   regime_seam_continuity,
   blockingAllProfile_deters,
   blockingMinProfile_deters,
   veto_minimal_vs_all_gap,
   nonconvex_symmetrization_destroys_deterrence⟩

end

end CollusionAuth
