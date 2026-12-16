module

public import CollusionAuth.Statement
public import CollusionAuth.FoundationSpec
public import CollusionAuth.EtaCollusionCone
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Auditable Collusion-Resistant Delegated Authorization
## Module 6: Non-Terminal Dynamic Separation & Discounted MDP `η`-Lifting (`CollusionAuth/DynamicMDP.lean`)

Proves **Main Theorem 4a–4b** (`MainTheorem4_Prop`) verbatim from
`CollusionAuth/Statement.lean` using Modules 2–3 (`CollusionAuth.FoundationSpec`,
`CollusionAuth.EtaCollusionCone`):
1. **(4a)** Non-terminal re-entry Bellman fixed-point uniqueness (`V = 0 ↔ G ≤ K`),
   exact threshold equivalences across all five accountability regimes, strict 4-step
   separation chain `fAct < fPass < fPV < fEnd` & `fPass < fNoRev`, and exact algebraic
   `δ^w` convergence gap solving `A2 Sec. 7`.
2. **(4b)** Statewise all-winning discounted MDP `η`-collusion lifting (finite & infinite
   horizon), reward-space `η`-coverage modulo `A1 Def. B.1` potential shaping, and the
   concrete 1-state 4-action MDP breakdown of `A1 Cor. 7` unanimity safety for `M > 2`.
-/

namespace CollusionAuth

@[expose] public section

open Finset Filter Topology

/-! ### 1. Main Theorem 4(a): Non-Terminal Bellman Uniqueness & 4-Step Dynamic Separation Chain -/

/-- **Main Theorem 4(a-i):** For `ρ ∈ [0, 1)`, the non-terminal Bellman equation
`V = max(0, G - K + ρ V)` always admits a nonnegative fixed point, and `V = 0` is its unique
nonnegative fixed point iff `G ≤ K`. -/
theorem bellman_fixed_point_unique (G K ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ((∀ V : ℝ, 0 ≤ V → IsBellmanFixedPoint G K ρ V → V = 0) ↔ G ≤ K) ∧
    (∃ V : ℝ, 0 ≤ V ∧ IsBellmanFixedPoint G K ρ V) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  refine ⟨?_, ?_⟩
  · constructor
    · intro huniq
      by_contra hgt
      push Not at hgt
      let V0 : ℝ := (G - K) / (1 - ρ)
      have hV0_pos : 0 < V0 := div_pos (by linarith) h1ρ
      have hfp : IsBellmanFixedPoint G K ρ V0 := by
        dsimp only [IsBellmanFixedPoint]
        have heq : G - K + ρ * V0 = V0 := by
          dsimp only [V0]; field_simp [ne_of_gt h1ρ]; ring
        rw [heq, max_eq_right (le_of_lt hV0_pos)]
      have hz := huniq V0 (le_of_lt hV0_pos) hfp
      linarith
    · intro hle V hV0 hfp
      dsimp only [IsBellmanFixedPoint] at hfp
      have hle_max : max 0 (G - K + ρ * V) ≤ ρ * V := max_le (mul_nonneg hρ0 hV0) (by linarith)
      nlinarith
  · by_cases hle : G ≤ K
    · refine ⟨0, le_rfl, ?_⟩
      dsimp only [IsBellmanFixedPoint]
      rw [mul_zero, add_zero, max_eq_left (by linarith)]
    · push Not at hle
      let V0 : ℝ := (G - K) / (1 - ρ)
      have hV0_pos : 0 < V0 := div_pos (by linarith) h1ρ
      refine ⟨V0, le_of_lt hV0_pos, ?_⟩
      dsimp only [IsBellmanFixedPoint]
      have heq : G - K + ρ * V0 = V0 := by
        dsimp only [V0]; field_simp [ne_of_gt h1ρ]; ring
      rw [heq, max_eq_right (le_of_lt hV0_pos)]

/-- Positivity of `geomSumA w δ` for `1 ≤ w, 0 ≤ δ`. -/
theorem geomSumA_pos {w : ℕ} {δ : ℝ} (hw : 1 ≤ w) (hδ0 : 0 ≤ δ) : 0 < geomSumA w δ := by
  dsimp only [geomSumA]
  have h0 : 0 ∈ Finset.range w := Finset.mem_range.mpr (by omega)
  have hle : δ ^ 0 ≤ ∑ j ∈ Finset.range w, δ ^ j :=
    Finset.single_le_sum (fun j _ => pow_nonneg hδ0 j) h0
  rw [pow_zero] at hle
  linarith

/-- Closed-form finite geometric sum identity `(1 - r) * ∑_{j<w} r^j = 1 - r^w`. -/
private theorem one_sub_mul_geom_sum (w : ℕ) (r : ℝ) :
    (1 - r) * (∑ j ∈ Finset.range w, r ^ j) = 1 - r ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- **Main Theorem 4(a-ii) (Threshold Equivalences):** Exact deterrence threshold equivalences
for all five accountability regimes (`fAct`, `fPass`, `fPV`, `fEnd`, `fNoRev`). -/
theorem dynamic_thresholds_iff (w : ℕ) (v p δ F : ℝ)
    (hw : 1 ≤ w) (hv : 0 < v) (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (v * geomSumB w p δ ≤ p * F * geomSumB w p δ ↔ fAct v p ≤ F) ∧
    (v * geomSumA w δ ≤ p * F * geomSumB w p δ ↔ fPass w v p δ ≤ F) ∧
    (v * geomSumA w δ ≤ p * F ↔ fPV w v p δ ≤ F) ∧
    (v * geomSumA w δ ≤ δ ^ (w - 1) * p * F ↔ fEnd w v p δ ≤ F) ∧
    (v * (1 - δ * (1 - p)) ≤ p * F * (1 - δ) ↔ fNoRev v p δ ≤ F) := by
  have hB : 0 < geomSumB w p δ := geomSumB_pos hw hp1 (le_of_lt hδ0)
  have hδpow : 0 < δ ^ (w - 1) := pow_pos hδ0 (w - 1)
  have h1δ : 0 < 1 - δ := by linarith
  refine ⟨?_, foundation_a2_corB1 w v p δ F hw hv hp0 hp1 hδ0 hδ1, ?_, ?_, ?_⟩
  · dsimp only [fAct]
    rw [div_le_iff₀ hp0]
    constructor <;> intro h <;> nlinarith
  · dsimp only [fPV]
    have hrew : (v / p) * geomSumA w δ = (v * geomSumA w δ) / p := by ring
    rw [hrew, div_le_iff₀ hp0]
    constructor <;> intro h <;> linarith
  · dsimp only [fEnd]
    have hden : 0 < δ ^ (w - 1) * p := mul_pos hδpow hp0
    have hrew : (v / p) * (geomSumA w δ / δ ^ (w - 1)) = (v * geomSumA w δ) / (δ ^ (w - 1) * p) := by
      ring
    rw [hrew, div_le_iff₀ hden]
    constructor <;> intro h <;> linarith
  · dsimp only [fNoRev]
    have hden : 0 < p * (1 - δ) := mul_pos hp0 h1δ
    have hrew : (v / p) * ((1 - δ * (1 - p)) / (1 - δ)) =
        (v * (1 - δ * (1 - p))) / (p * (1 - δ)) := by
      field_simp [ne_of_gt hp0, ne_of_gt h1δ]
    rw [hrew, div_le_iff₀ hden]
    constructor <;> intro h <;> linarith

/-- **Main Theorem 4(a-ii) (4-Step Separation Chain & `δ^w` Convergence Gap):** For all
`w ≥ 2, v > 0, p ∈ (0, 1), δ ∈ (0, 1)`, `fAct < fPass < fPV < fEnd`, `fPass < fNoRev`,
and the exact algebraic gap identity yields `fNoRev - fPass ≤ δ^w * fNoRev`. -/
theorem dynamic_four_step_chain (w : ℕ) (v p δ : ℝ)
    (hw : 2 ≤ w) (hv : 0 < v) (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    fAct v p < fPass w v p δ ∧
    fPass w v p δ < fPV w v p δ ∧
    fPV w v p δ < fEnd w v p δ ∧
    fPass w v p δ < fNoRev v p δ ∧
    (1 - (δ * (1 - p)) ^ w) * (fNoRev v p δ - fPass w v p δ) =
      (δ ^ w - (δ * (1 - p)) ^ w) * fNoRev v p δ ∧
    fNoRev v p δ - fPass w v p δ ≤ δ ^ w * fNoRev v p δ := by
  have hA_pos : 0 < geomSumA w δ := geomSumA_pos (by omega) (le_of_lt hδ0)
  have hB_pos : 0 < geomSumB w p δ := geomSumB_pos (by omega) (le_of_lt hp1) (le_of_lt hδ0)
  have hvp_pos : 0 < v / p := div_pos hv hp0
  have hB_gt1 : 1 < geomSumB w p δ := by
    dsimp only [geomSumB]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range w := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hle : ∑ j ∈ ({0, 1} : Finset ℕ), (δ * (1 - p)) ^ j ≤
        ∑ j ∈ Finset.range w, (δ * (1 - p)) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => pow_nonneg (by nlinarith) j
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one] at hle
    nlinarith
  have hB_lt_A : geomSumB w p δ < geomSumA w δ := by
    dsimp only [geomSumB, geomSumA]
    refine Finset.sum_lt_sum ?_ ?_
    · intro j _
      exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) j
    · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [pow_one, pow_one]; nlinarith
  have hδpow_lt1 : δ ^ (w - 1) < 1 := pow_lt_one₀ (le_of_lt hδ0) hδ1 (by omega)
  have hδpow_pos : 0 < δ ^ (w - 1) := pow_pos hδ0 (w - 1)
  have h1 : fAct v p < fPass w v p δ := by
    dsimp only [fAct, fPass]
    have hrat : 1 < geomSumA w δ / geomSumB w p δ := (one_lt_div hB_pos).mpr hB_lt_A
    nlinarith
  have h2 : fPass w v p δ < fPV w v p δ := by
    dsimp only [fPass, fPV]
    have hrat : geomSumA w δ / geomSumB w p δ < geomSumA w δ :=
      (div_lt_iff₀ hB_pos).mpr (by nlinarith)
    nlinarith
  have h3 : fPV w v p δ < fEnd w v p δ := by
    dsimp only [fPV, fEnd]
    have hrat : geomSumA w δ < geomSumA w δ / δ ^ (w - 1) :=
      (lt_div_iff₀ hδpow_pos).mpr (by nlinarith)
    nlinarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δp_pos : 0 < 1 - δ * (1 - p) := by nlinarith
  have h1rpow_pos : 0 < 1 - (δ * (1 - p)) ^ w := by
    have hr_lt1 : δ * (1 - p) < 1 := by nlinarith
    have hrpow_lt1 : (δ * (1 - p)) ^ w < 1 :=
      pow_lt_one₀ (show 0 ≤ δ * (1 - p) by nlinarith) hr_lt1 (by omega)
    linarith
  have hA_eq : geomSumA w δ = (1 - δ ^ w) / (1 - δ) := by
    rw [eq_div_iff (ne_of_gt h1δ_pos)]
    have := one_sub_mul_geom_sum w δ
    dsimp only [geomSumA]; linarith
  have hB_eq : geomSumB w p δ = (1 - (δ * (1 - p)) ^ w) / (1 - δ * (1 - p)) := by
    rw [eq_div_iff (ne_of_gt h1δp_pos)]
    have := one_sub_mul_geom_sum w (δ * (1 - p))
    dsimp only [geomSumB]; linarith
  have hFnoRev_pos : 0 < fNoRev v p δ := by
    dsimp only [fNoRev]; exact mul_pos hvp_pos (div_pos h1δp_pos h1δ_pos)
  have hgap_id : (1 - (δ * (1 - p)) ^ w) * (fNoRev v p δ - fPass w v p δ) =
      (δ ^ w - (δ * (1 - p)) ^ w) * fNoRev v p δ := by
    dsimp only [fNoRev, fPass]
    rw [hA_eq, hB_eq]
    field_simp [ne_of_gt hp0, ne_of_gt h1δ_pos, ne_of_gt h1δp_pos, ne_of_gt h1rpow_pos]
    ring
  have hrpow_lt_δpow : (δ * (1 - p)) ^ w < δ ^ w := by
    rw [mul_pow]
    have h1p_lt1 : (1 - p) ^ w < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    have hδw_pos : 0 < δ ^ w := pow_pos hδ0 w
    nlinarith
  have h4 : fPass w v p δ < fNoRev v p δ := by
    have hpos_rhs : 0 < (δ ^ w - (δ * (1 - p)) ^ w) * fNoRev v p δ := by nlinarith
    nlinarith
  have h5 : fNoRev v p δ - fPass w v p δ ≤ δ ^ w * fNoRev v p δ := by
    have hδw_le1 : δ ^ w ≤ 1 := pow_le_one₀ (le_of_lt hδ0) (le_of_lt hδ1)
    have hrpow_nn : 0 ≤ (δ * (1 - p)) ^ w := pow_nonneg (by nlinarith) w
    have hnum_le : δ ^ w - (δ * (1 - p)) ^ w ≤ δ ^ w * (1 - (δ * (1 - p)) ^ w) := by nlinarith
    have hmul_le : (1 - (δ * (1 - p)) ^ w) * (fNoRev v p δ - fPass w v p δ) ≤
        (1 - (δ * (1 - p)) ^ w) * (δ ^ w * fNoRev v p δ) := by
      rw [hgap_id]
      have := mul_le_mul_of_nonneg_right hnum_le (le_of_lt hFnoRev_pos)
      linarith
    nlinarith
  exact ⟨h1, h2, h3, h4, hgap_id, h5⟩

/-! ### 2. Finite Discounted MDP Occupancy, Summability & Telescoping Foundations -/

/-- Trajectory realization probabilities are nonnegative under valid MDPs and valid policies. -/
theorem trajProb_nonneg {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S)
    (hMDP : mdp.Valid) (hπ : π.Valid) :
    ∀ (t : ℕ) (h : Fin t → S × A) (s : S), 0 ≤ trajProb mdp π s0 t h s := by
  intro t
  induction t with
  | zero => intro _ s; dsimp only [trajProb]; split_ifs <;> linarith
  | succ t ih =>
    intro h s'
    dsimp only [trajProb]
    exact mul_nonneg
      (mul_nonneg (ih (Fin.init h) (h (Fin.last t)).1)
        ((hπ t (Fin.init h) (h (Fin.last t)).1).1 (h (Fin.last t)).2))
      ((hMDP.2.2 (h (Fin.last t)).1 (h (Fin.last t)).2).1 s')

/-- Marginal state occupancy is nonnegative. -/
theorem stepStateOcc_nonneg {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S)
    (hMDP : mdp.Valid) (hπ : π.Valid) (t : ℕ) (s : S) :
    0 ≤ stepStateOcc mdp π s0 t s :=
  Finset.sum_nonneg fun h _ => trajProb_nonneg mdp π s0 hMDP hπ t h s

/-- Marginal state-action occupancy is nonnegative. -/
theorem stepOcc_nonneg {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S)
    (hMDP : mdp.Valid) (hπ : π.Valid) (t : ℕ) (s : S) (a : A) :
    0 ≤ stepOcc mdp π s0 t s a :=
  Finset.sum_nonneg fun h _ =>
    mul_nonneg (trajProb_nonneg mdp π s0 hMDP hπ t h s) ((hπ t h s).1 a)

/-- Summing state-action occupancy over actions recovers marginal state occupancy. -/
theorem stepOcc_sum_act {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S) (hπ : π.Valid) (t : ℕ) (s : S) :
    ∑ a : A, stepOcc mdp π s0 t s a = stepStateOcc mdp π s0 t s := by
  dsimp only [stepOcc, stepStateOcc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.mul_sum, (hπ t h s).2, mul_one]

/-- Step `0` state occupancy is the point mass at `s0`. -/
theorem stepStateOcc_zero {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 s : S) :
    stepStateOcc mdp π s0 0 s = if s = s0 then 1 else 0 := by
  dsimp only [stepStateOcc, trajProb]
  have hcard : Fintype.card (Fin 0 → S × A) = 1 := by simp
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  simp

/-- One-step Chapman–Kolmogorov transition identity for marginal state occupancy. -/
theorem stepStateOcc_succ {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S) (t : ℕ) (s' : S) :
    stepStateOcc mdp π s0 (t + 1) s' =
      ∑ s : S, ∑ a : A, stepOcc mdp π s0 t s a * mdp.P s a s' := by
  let eSnoc : (Fin t → S × A) × (S × A) ≃ (Fin (t + 1) → S × A) :=
    { toFun := fun p => Fin.snoc (α := fun _ => S × A) p.1 p.2
      invFun := fun h => (Fin.init h, h (Fin.last t))
      left_inv := fun p => Prod.ext (by simp) (by simp)
      right_inv := fun h => Fin.snoc_init_self h }
  dsimp only [stepStateOcc]
  rw [← Equiv.sum_comp eSnoc (fun h => trajProb mdp π s0 (t + 1) h s')]
  have hterm : ∀ p : (Fin t → S × A) × (S × A),
      trajProb mdp π s0 (t + 1) (eSnoc p) s' =
      trajProb mdp π s0 t p.1 p.2.1 * π t p.1 p.2.1 p.2.2 * mdp.P p.2.1 p.2.2 s' := by
    intro p
    simp [trajProb, eSnoc]
  rw [Finset.sum_congr rfl fun p _ => hterm p, Fintype.sum_prod_type]
  have hinner : ∀ h : Fin t → S × A,
      (∑ sa : S × A, trajProb mdp π s0 t h sa.1 * π t h sa.1 sa.2 * mdp.P sa.1 sa.2 s') =
      ∑ s : S, ∑ a : A, trajProb mdp π s0 t h s * π t h s a * mdp.P s a s' :=
    fun h => Fintype.sum_prod_type _
  rw [Finset.sum_congr rfl fun h _ => hinner h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [stepOcc]
  rw [Finset.sum_mul]

/-- Marginal state occupancy sums to `1` at every time step `t`. -/
theorem stepStateOcc_sum_one {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S)
    (hMDP : mdp.Valid) (hπ : π.Valid) :
    ∀ t : ℕ, ∑ s : S, stepStateOcc mdp π s0 t s = 1 := by
  intro t
  induction t with
  | zero =>
    simp [stepStateOcc_zero]
  | succ t ih =>
    simp_rw [stepStateOcc_succ]
    rw [Finset.sum_comm]
    have h1 : ∀ s : S, ∑ s' : S, ∑ a : A, stepOcc mdp π s0 t s a * mdp.P s a s' =
        stepStateOcc mdp π s0 t s := by
      intro s
      rw [Finset.sum_comm]
      have h2 : ∀ a : A, ∑ s' : S, stepOcc mdp π s0 t s a * mdp.P s a s' = stepOcc mdp π s0 t s a := by
        intro a; rw [← Finset.mul_sum, (hMDP.2.2 s a).2, mul_one]
      rw [Finset.sum_congr rfl fun a _ => h2 a]
      exact stepOcc_sum_act mdp π s0 hπ t s
    rw [Finset.sum_congr rfl fun s _ => h1 s]
    exact ih

/-- Uniform bound on expected weighted state function under marginal state occupancy. -/
theorem abs_sum_stepStateOcc_le {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S)
    (hMDP : mdp.Valid) (hπ : π.Valid) (f : S → ℝ) (t : ℕ) :
    |∑ s : S, stepStateOcc mdp π s0 t s * f s| ≤ ∑ s : S, |f s| := by
  have h1 : |∑ s : S, stepStateOcc mdp π s0 t s * f s| ≤
      ∑ s : S, |stepStateOcc mdp π s0 t s * f s| := Finset.abs_sum_le_sum_abs _ _
  refine le_trans h1 (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul, abs_of_nonneg (stepStateOcc_nonneg mdp π s0 hMDP hπ t s)]
  have hle1 : stepStateOcc mdp π s0 t s ≤ 1 := by
    have hsingle := Finset.single_le_sum
      (fun s' _ => stepStateOcc_nonneg mdp π s0 hMDP hπ t s') (Finset.mem_univ s)
    linarith [stepStateOcc_sum_one mdp π s0 hMDP hπ t]
  exact mul_le_of_le_one_left (abs_nonneg _) hle1

/-- Uniform bound on expected one-step reward `|stepReward t| ≤ ∑ s, ∑ a, |r s a|`. -/
theorem abs_stepReward_le {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S)
    (hMDP : mdp.Valid) (hπ : π.Valid) (r : S → A → ℝ) (t : ℕ) :
    |stepReward mdp π s0 r t| ≤ ∑ s : S, ∑ a : A, |r s a| := by
  dsimp only [stepReward]
  have h1 : |∑ s : S, ∑ a : A, stepOcc mdp π s0 t s a * r s a| ≤
      ∑ s : S, |∑ a : A, stepOcc mdp π s0 t s a * r s a| := Finset.abs_sum_le_sum_abs _ _
  refine le_trans h1 (Finset.sum_le_sum fun s _ => ?_)
  have h2 : |∑ a : A, stepOcc mdp π s0 t s a * r s a| ≤
      ∑ a : A, |stepOcc mdp π s0 t s a * r s a| := Finset.abs_sum_le_sum_abs _ _
  refine le_trans h2 (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (stepOcc_nonneg mdp π s0 hMDP hπ t s a)]
  have hle1 : stepOcc mdp π s0 t s a ≤ 1 := by
    have hsa := Finset.single_le_sum
      (fun a' _ => stepOcc_nonneg mdp π s0 hMDP hπ t s a') (Finset.mem_univ a)
    rw [stepOcc_sum_act mdp π s0 hπ t s] at hsa
    have hs := Finset.single_le_sum
      (fun s' _ => stepStateOcc_nonneg mdp π s0 hMDP hπ t s') (Finset.mem_univ s)
    linarith [stepStateOcc_sum_one mdp π s0 hMDP hπ t]
  exact mul_le_of_le_one_left (abs_nonneg _) hle1

/-- Summability of the discounted one-step reward series for any valid finite MDP and policy. -/
theorem summable_discounted_stepReward {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S)
    (hMDP : mdp.Valid) (hπ : π.Valid) (r : S → A → ℝ) :
    Summable (fun t : ℕ => mdp.δ ^ t * stepReward mdp π s0 r t) := by
  let M : ℝ := ∑ s : S, ∑ a : A, |r s a|
  have hgeom : Summable (fun t : ℕ => M * mdp.δ ^ t) :=
    (summable_geometric_of_lt_one hMDP.1 hMDP.2.1).mul_left M
  have hbound : ∀ t : ℕ, |mdp.δ ^ t * stepReward mdp π s0 r t| ≤ M * mdp.δ ^ t := by
    intro t
    rw [abs_mul, abs_of_nonneg (pow_nonneg hMDP.1 t)]
    have hle := abs_stepReward_le mdp π s0 hMDP hπ r t
    have hpow : 0 ≤ mdp.δ ^ t := pow_nonneg hMDP.1 t
    nlinarith
  have hshift : Summable (fun t : ℕ => mdp.δ ^ t * stepReward mdp π s0 r t + M * mdp.δ ^ t) :=
    Summable.of_nonneg_of_le
      (fun t => by linarith [(abs_le.mp (hbound t)).1])
      (fun t => by linarith [(abs_le.mp (hbound t)).2])
      (hgeom.add hgeom)
  have heq : (fun t : ℕ => mdp.δ ^ t * stepReward mdp π s0 r t) =
      fun t : ℕ => (mdp.δ ^ t * stepReward mdp π s0 r t + M * mdp.δ ^ t) - M * mdp.δ ^ t := by
    funext t; ring
  rw [heq]
  exact hshift.sub hgeom

/-- Summability of any bounded discounted state-occupancy expectation series. -/
theorem summable_discounted_stateFun {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S)
    (hMDP : mdp.Valid) (hπ : π.Valid) (f : S → ℝ) :
    Summable (fun t : ℕ => mdp.δ ^ t * ∑ s : S, stepStateOcc mdp π s0 t s * f s) := by
  let M : ℝ := ∑ s : S, |f s|
  have hgeom : Summable (fun t : ℕ => M * mdp.δ ^ t) :=
    (summable_geometric_of_lt_one hMDP.1 hMDP.2.1).mul_left M
  have hbound : ∀ t : ℕ,
      |mdp.δ ^ t * ∑ s : S, stepStateOcc mdp π s0 t s * f s| ≤ M * mdp.δ ^ t := by
    intro t
    rw [abs_mul, abs_of_nonneg (pow_nonneg hMDP.1 t)]
    have hle := abs_sum_stepStateOcc_le mdp π s0 hMDP hπ f t
    have hpow : 0 ≤ mdp.δ ^ t := pow_nonneg hMDP.1 t
    nlinarith
  have hshift : Summable (fun t : ℕ =>
      (mdp.δ ^ t * ∑ s : S, stepStateOcc mdp π s0 t s * f s) + M * mdp.δ ^ t) :=
    Summable.of_nonneg_of_le
      (fun t => by linarith [(abs_le.mp (hbound t)).1])
      (fun t => by linarith [(abs_le.mp (hbound t)).2])
      (hgeom.add hgeom)
  have heq : (fun t : ℕ => mdp.δ ^ t * ∑ s : S, stepStateOcc mdp π s0 t s * f s) =
      fun t : ℕ => ((mdp.δ ^ t * ∑ s : S, stepStateOcc mdp π s0 t s * f s) + M * mdp.δ ^ t) -
        M * mdp.δ ^ t := by
    funext t; ring
  rw [heq]
  exact hshift.sub hgeom

/-- Discounted tail `δ^T * ∑_s stepStateOcc(T, s) * f(s)` vanishes as `T → ∞`. -/
theorem tendsto_discounted_state_tail_zero {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S)
    (hMDP : mdp.Valid) (hπ : π.Valid) (f : S → ℝ) :
    Tendsto (fun T : ℕ => mdp.δ ^ T * ∑ s : S, stepStateOcc mdp π s0 T s * f s)
      atTop (nhds 0) := by
  let M : ℝ := ∑ s : S, |f s|
  have hM0 : Tendsto (fun T : ℕ => M * mdp.δ ^ T) atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hMDP.1 hMDP.2.1).const_mul M
    simpa using h
  have hnegM0 : Tendsto (fun T : ℕ => -(M * mdp.δ ^ T)) atTop (nhds 0) := by
    simpa using hM0.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hnegM0 hM0 ?_ ?_
  · intro T
    have hle := abs_sum_stepStateOcc_le mdp π s0 hMDP hπ f T
    have hpow : 0 ≤ mdp.δ ^ T := pow_nonneg hMDP.1 T
    have habs : |mdp.δ ^ T * ∑ s : S, stepStateOcc mdp π s0 T s * f s| ≤ M * mdp.δ ^ T := by
      rw [abs_mul, abs_of_nonneg hpow]; nlinarith
    exact (abs_le.mp habs).1
  · intro T
    have hle := abs_sum_stepStateOcc_le mdp π s0 hMDP hπ f T
    have hpow : 0 ≤ mdp.δ ^ T := pow_nonneg hMDP.1 T
    have habs : |mdp.δ ^ T * ∑ s : S, stepStateOcc mdp π s0 T s * f s| ≤ M * mdp.δ ^ T := by
      rw [abs_mul, abs_of_nonneg hpow]; nlinarith
    exact (abs_le.mp habs).2

/-! ### 3. Main Theorem 4(b-i): Statewise All-Winning Discounted MDP `η`-Collusion Lifting -/

/-- Exact one-step performance-difference telescoping identity for arbitrary history-adaptive policies. -/
theorem mdp_step_telescoping {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S) (hπ : π.Valid)
    (rP : S → A → ℝ) (V0P : S → ℝ) (t : ℕ) :
    stepReward mdp π s0 rP t +
      mdp.δ * (∑ s' : S, stepStateOcc mdp π s0 (t + 1) s' * V0P s') -
      (∑ s : S, stepStateOcc mdp π s0 t s * V0P s) =
    ∑ h : Fin t → S × A, ∑ s : S, trajProb mdp π s0 t h s * distAdv mdp rP V0P s (π t h s) := by
  have hnext : mdp.δ * (∑ s' : S, stepStateOcc mdp π s0 (t + 1) s' * V0P s') =
      ∑ s : S, ∑ a : A, stepOcc mdp π s0 t s a * (mdp.δ * ∑ s' : S, mdp.P s a s' * V0P s') := by
    simp_rw [stepStateOcc_succ]
    rw [Finset.mul_sum]
    have h1 : ∀ s' : S, mdp.δ * ((∑ s : S, ∑ a : A, stepOcc mdp π s0 t s a * mdp.P s a s') * V0P s') =
        ∑ s : S, ∑ a : A, stepOcc mdp π s0 t s a * (mdp.δ * (mdp.P s a s' * V0P s')) := by
      intro s'
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_congr rfl fun s' _ => h1 s', Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hcurr : ∑ s : S, stepStateOcc mdp π s0 t s * V0P s =
      ∑ s : S, ∑ a : A, stepOcc mdp π s0 t s a * V0P s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← stepOcc_sum_act mdp π s0 hπ t s, Finset.sum_mul]
  have hlhs : stepReward mdp π s0 rP t +
      mdp.δ * (∑ s' : S, stepStateOcc mdp π s0 (t + 1) s' * V0P s') -
      (∑ s : S, stepStateOcc mdp π s0 t s * V0P s) =
      ∑ s : S, ∑ a : A, stepOcc mdp π s0 t s a * (qVal mdp rP V0P s a - V0P s) := by
    rw [hnext, hcurr]
    dsimp only [stepReward, qVal]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hlhs]
  dsimp only [stepOcc, distAdv]
  have h2 : ∑ s : S, ∑ a : A,
      (∑ h : Fin t → S × A, trajProb mdp π s0 t h s * π t h s a) * (qVal mdp rP V0P s a - V0P s) =
      ∑ s : S, ∑ h : Fin t → S × A,
        trajProb mdp π s0 t h s * ∑ a : A, π t h s a * (qVal mdp rP V0P s a - V0P s) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have h3 : ∀ a : A,
        (∑ h : Fin t → S × A, trajProb mdp π s0 t h s * π t h s a) * (qVal mdp rP V0P s a - V0P s) =
        ∑ h : Fin t → S × A, trajProb mdp π s0 t h s * (π t h s a * (qVal mdp rP V0P s a - V0P s)) := by
      intro a; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => by ring
    rw [Finset.sum_congr rfl fun a _ => h3 a, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => by rw [← Finset.mul_sum]
  rw [h2, Finset.sum_comm]

/-- Finite-horizon `T`-step performance-difference telescoping identity. -/
theorem mdp_finite_telescoping {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S) (hπ : π.Valid)
    (rP : S → A → ℝ) (V0P : S → ℝ) (T : ℕ) :
    finiteReturn mdp π s0 rP T +
      mdp.δ ^ T * (∑ st : S, stepStateOcc mdp π s0 T st * V0P st) - V0P s0 =
    ∑ t ∈ Finset.range T, mdp.δ ^ t *
      ∑ h : Fin t → S × A, ∑ st : S, trajProb mdp π s0 t h st * distAdv mdp rP V0P st (π t h st) := by
  induction T with
  | zero =>
    dsimp only [finiteReturn]
    simp [stepStateOcc_zero]
  | succ T ih =>
    dsimp only [finiteReturn] at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep := mdp_step_telescoping mdp π s0 hπ rP V0P T
    have hpow : mdp.δ ^ (T + 1) = mdp.δ ^ T * mdp.δ := pow_succ mdp.δ T
    rw [hpow, ← ih, ← hstep]
    ring

/-- **Main Theorem 4(b-i):** Statewise all-winning discounted MDP `η`-collusion lifting across
both finite-horizon `T`-step returns and infinite-horizon discounted returns. -/
theorem mdp_eta_collusion_lifting
    (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] (n : ℕ)
    (mdp : FiniteMDP S A) (π0 : MarkovPolicy S A)
    (rP : S → A → ℝ) (r : Fin n → S → A → ℝ)
    (V0P : S → ℝ) (V0 : Fin n → S → ℝ)
    (Wrule : S → Finset (Fin n) → Prop)
    (ε : S → ℝ) (stake : S → Fin n → ℝ) (η p : ℝ)
    (hMDP : mdp.Valid) (_hπ0 : π0.Valid)
    (_hBellP : IsBellmanValue mdp π0 rP V0P) (_hBell : ∀ i, IsBellmanValue mdp π0 (r i) (V0 i))
    (hη0 : 0 ≤ η) (_hη1 : η ≤ 1) (_hp : 0 ≤ p)
    (hε : ∀ st, 0 ≤ ε st) (_hstake : ∀ st i, 0 ≤ stake st i)
    (hCov : ∀ (st : S) (W : Finset (Fin n)), Wrule st W →
      ∃ (Λ : ℝ) (lam : Fin n → ℝ), 0 ≤ Λ ∧ (∀ i ∈ W, η * Λ ≤ lam i ∧ lam i ≤ Λ) ∧
        ∀ a : A, -(ε st + p * ∑ i ∈ W, lam i * stake st i) ≤
          (qVal mdp rP V0P st a - V0P st) -
            ∑ i ∈ W, lam i * (qVal mdp (r i) (V0 i) st a - V0 i st))
    (s0 : S) (π : HistPolicy S A) (hπ : π.Valid)
    (hExec : ∀ (t : ℕ) (h : Fin t → S × A) (st : S),
      0 ≤ distAdv mdp rP V0P st (π t h st) ∨
      ∃ W : Finset (Fin n), Wrule st W ∧
        HasEtaTransfer W (fun i => distAdv mdp (r i) (V0 i) st (π t h st) - p * stake st i) η) :
    (∀ T : ℕ,
      -(∑ t ∈ Finset.range T, mdp.δ ^ t * ∑ st : S, stepStateOcc mdp π s0 t st * ε st) ≤
        finiteReturn mdp π s0 rP T +
          mdp.δ ^ T * (∑ st : S, stepStateOcc mdp π s0 T st * V0P st) - V0P s0) ∧
    (-(∑' t : ℕ, mdp.δ ^ t * ∑ st : S, stepStateOcc mdp π s0 t st * ε st) ≤
      discountedReturn mdp π s0 rP - V0P s0) := by
  have hpoint : ∀ (t : ℕ) (h : Fin t → S × A) (st : S),
      -(ε st) ≤ distAdv mdp rP V0P st (π t h st) := by
    intro t h st
    rcases hExec t h st with hnn | ⟨W, hW, hTr⟩
    · linarith [hε st]
    · rcases hCov st W hW with ⟨Λ, lam, hΛ, hlam, hpol⟩
      have hPMF := hπ t h st
      have havg : -(ε st + p * ∑ i ∈ W, lam i * stake st i) ≤
          distAdv mdp rP V0P st (π t h st) -
            ∑ i ∈ W, lam i * distAdv mdp (r i) (V0 i) st (π t h st) := by
        have h1 : -(ε st + p * ∑ i ∈ W, lam i * stake st i) =
            ∑ a : A, π t h st a * (-(ε st + p * ∑ i ∈ W, lam i * stake st i)) := by
          rw [← Finset.sum_mul, hPMF.2, one_mul]
        have h2 : ∑ a : A, π t h st a * (-(ε st + p * ∑ i ∈ W, lam i * stake st i)) ≤
            ∑ a : A, π t h st a * ((qVal mdp rP V0P st a - V0P st) -
              ∑ i ∈ W, lam i * (qVal mdp (r i) (V0 i) st a - V0 i st)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpol a) (hPMF.1 a)
        have h3 : ∑ a : A, π t h st a * ((qVal mdp rP V0P st a - V0P st) -
              ∑ i ∈ W, lam i * (qVal mdp (r i) (V0 i) st a - V0 i st)) =
            distAdv mdp rP V0P st (π t h st) -
              ∑ i ∈ W, lam i * distAdv mdp (r i) (V0 i) st (π t h st) := by
          dsimp only [distAdv]
          calc
            ∑ a : A, π t h st a * ((qVal mdp rP V0P st a - V0P st) -
                ∑ i ∈ W, lam i * (qVal mdp (r i) (V0 i) st a - V0 i st))
              = (∑ a : A, π t h st a * (qVal mdp rP V0P st a - V0P st)) -
                ∑ a : A, ∑ i ∈ W, lam i * (π t h st a * (qVal mdp (r i) (V0 i) st a - V0 i st)) := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [mul_sub, Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun i _ => by ring
            _ = (∑ a : A, π t h st a * (qVal mdp rP V0P st a - V0P st)) -
                ∑ i ∈ W, lam i * ∑ a : A, π t h st a * (qVal mdp (r i) (V0 i) st a - V0 i st) := by
                  congr 1
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
        linarith
      have hTr_nn := hasEtaTransfer_weighted_sum_nonneg W
        (fun i => distAdv mdp (r i) (V0 i) st (π t h st) - p * stake st i) η Λ lam hη0 hΛ hlam hTr
      have hsplit : ∑ i ∈ W, lam i * (distAdv mdp (r i) (V0 i) st (π t h st) - p * stake st i) =
          (∑ i ∈ W, lam i * distAdv mdp (r i) (V0 i) st (π t h st)) -
          p * ∑ i ∈ W, lam i * stake st i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
  have hFin : ∀ T : ℕ,
      -(∑ t ∈ Finset.range T, mdp.δ ^ t * ∑ st : S, stepStateOcc mdp π s0 t st * ε st) ≤
        finiteReturn mdp π s0 rP T +
          mdp.δ ^ T * (∑ st : S, stepStateOcc mdp π s0 T st * V0P st) - V0P s0 := by
    intro T
    rw [mdp_finite_telescoping mdp π s0 hπ rP V0P T, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hstep_le : -(mdp.δ ^ t * ∑ st : S, stepStateOcc mdp π s0 t st * ε st) =
        mdp.δ ^ t * ∑ h : Fin t → S × A, ∑ st : S, trajProb mdp π s0 t h st * (-(ε st)) := by
      dsimp only [stepStateOcc]
      rw [Finset.sum_comm]
      have h1 : ∀ st : S, (∑ h : Fin t → S × A, trajProb mdp π s0 t h st * (-(ε st))) =
          -(∑ h : Fin t → S × A, trajProb mdp π s0 t h st) * ε st := by
        intro st; rw [← Finset.sum_mul]; ring
      rw [Finset.sum_congr rfl fun st _ => h1 st]
      have h2 : ∑ st : S, -(∑ h : Fin t → S × A, trajProb mdp π s0 t h st) * ε st =
          -(∑ st : S, (∑ h : Fin t → S × A, trajProb mdp π s0 t h st) * ε st) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun st _ => by ring
      rw [h2]; ring
    rw [hstep_le]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hMDP.1 t)
    refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun st _ => ?_
    exact mul_le_mul_of_nonneg_left (hpoint t h st) (trajProb_nonneg mdp π s0 hMDP hπ t h st)
  refine ⟨hFin, ?_⟩
  have hLHS : Tendsto
      (fun T : ℕ => -(∑ t ∈ Finset.range T, mdp.δ ^ t * ∑ st : S, stepStateOcc mdp π s0 t st * ε st))
      atTop (nhds (-(∑' t : ℕ, mdp.δ ^ t * ∑ st : S, stepStateOcc mdp π s0 t st * ε st))) :=
    ((summable_discounted_stateFun mdp π s0 hMDP hπ ε).hasSum.tendsto_sum_nat).neg
  have hRHS : Tendsto
      (fun T : ℕ => finiteReturn mdp π s0 rP T +
        mdp.δ ^ T * (∑ st : S, stepStateOcc mdp π s0 T st * V0P st) - V0P s0)
      atTop (nhds (discountedReturn mdp π s0 rP - V0P s0)) := by
    have h1 : Tendsto (fun T : ℕ => finiteReturn mdp π s0 rP T) atTop
        (nhds (discountedReturn mdp π s0 rP)) :=
      (summable_discounted_stepReward mdp π s0 hMDP hπ rP).hasSum.tendsto_sum_nat
    have h2 := tendsto_discounted_state_tail_zero mdp π s0 hMDP hπ V0P
    have h3 := (h1.add h2).sub (tendsto_const_nhds (x := V0P s0))
    simpa only [add_zero] using h3
  exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall hFin)

/-! ### 4. Main Theorem 4(b-ii): Reward-Space `η`-Coverage Modulo Potential Shaping -/

/-- Exact `A1 Def. B.1` potential-shaping invariance: for every valid policy `π`, the discounted
return of `(T h)(s, a) = h(s) - δ E[h(s') | s, a]` equals `h(s_0)` identically. -/
theorem discountedReturn_potentialShaping {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S)
    (hMDP : mdp.Valid) (hπ : π.Valid) (h : S → ℝ) :
    discountedReturn mdp π s0 (potentialShaping mdp h) = h s0 := by
  have hstep : ∀ t : ℕ, stepReward mdp π s0 (potentialShaping mdp h) t =
      (∑ s : S, stepStateOcc mdp π s0 t s * h s) -
      mdp.δ * (∑ s' : S, stepStateOcc mdp π s0 (t + 1) s' * h s') := by
    intro t
    dsimp only [stepReward, potentialShaping]
    have h1 : ∑ s : S, ∑ a : A, stepOcc mdp π s0 t s a * h s =
        ∑ s : S, stepStateOcc mdp π s0 t s * h s := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_mul, stepOcc_sum_act mdp π s0 hπ t s]
    have h2 : ∑ s : S, ∑ a : A, stepOcc mdp π s0 t s a * (mdp.δ * ∑ s' : S, mdp.P s a s' * h s') =
        mdp.δ * (∑ s' : S, stepStateOcc mdp π s0 (t + 1) s' * h s') := by
      symm
      simp_rw [stepStateOcc_succ]
      rw [Finset.mul_sum]
      have ha : ∀ s' : S, mdp.δ * ((∑ s : S, ∑ a : A, stepOcc mdp π s0 t s a * mdp.P s a s') * h s') =
          ∑ s : S, ∑ a : A, stepOcc mdp π s0 t s a * (mdp.δ * (mdp.P s a s' * h s')) := by
        intro s'
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [Finset.sum_congr rfl fun s' _ => ha s', Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hsplit : ∑ s : S, ∑ a : A,
        stepOcc mdp π s0 t s a * (h s - mdp.δ * ∑ s' : S, mdp.P s a s' * h s') =
        (∑ s : S, ∑ a : A, stepOcc mdp π s0 t s a * h s) -
        (∑ s : S, ∑ a : A, stepOcc mdp π s0 t s a * (mdp.δ * ∑ s' : S, mdp.P s a s' * h s')) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsplit, h1, h2]
  have hfin : ∀ T : ℕ, finiteReturn mdp π s0 (potentialShaping mdp h) T =
      h s0 - mdp.δ ^ T * (∑ s' : S, stepStateOcc mdp π s0 T s' * h s') := by
    intro T
    induction T with
    | zero => dsimp only [finiteReturn]; simp [stepStateOcc_zero]
    | succ T ih =>
      dsimp only [finiteReturn] at ih ⊢
      rw [Finset.sum_range_succ, ih, hstep T, pow_succ]
      ring
  have hLim1 : Tendsto (fun T : ℕ => finiteReturn mdp π s0 (potentialShaping mdp h) T)
      atTop (nhds (discountedReturn mdp π s0 (potentialShaping mdp h))) :=
    (summable_discounted_stepReward mdp π s0 hMDP hπ (potentialShaping mdp h)).hasSum.tendsto_sum_nat
  have hLim2 : Tendsto (fun T : ℕ => finiteReturn mdp π s0 (potentialShaping mdp h) T)
      atTop (nhds (h s0)) := by
    simp_rw [hfin]
    have hsub := (tendsto_const_nhds (x := h s0)).sub
      (tendsto_discounted_state_tail_zero mdp π s0 hMDP hπ h)
    simpa only [sub_zero] using hsub
  exact tendsto_nhds_unique hLim1 hLim2

/-- **Main Theorem 4(b-ii):** If `r_P = ∑ lam_i r_i + T h` with `η Λ ≤ lam_i ≤ Λ`, then
baseline-relative discounted return shifts satisfy `Δ_P = ∑ lam_i Δ_i`, ensuring baseline safety
whenever `HasEtaTransfer Finset.univ Δ η` holds. -/
theorem mdp_potential_shaping_invariance
    (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] (n : ℕ)
    (mdp : FiniteMDP S A) (π0 : MarkovPolicy S A)
    (rP : S → A → ℝ) (r : Fin n → S → A → ℝ)
    (η Λ : ℝ) (lam : Fin n → ℝ) (h : S → ℝ)
    (hMDP : mdp.Valid) (hπ0 : π0.Valid) (hη0 : 0 ≤ η) (_hη1 : η ≤ 1) (hΛ : 0 ≤ Λ)
    (hlam : ∀ i : Fin n, η * Λ ≤ lam i ∧ lam i ≤ Λ)
    (hDecomp : ∀ st a, rP st a = (∑ i : Fin n, lam i * r i st a) + potentialShaping mdp h st a)
    (s0 : S) (π : HistPolicy S A) (hπ : π.Valid) :
    let ΔP := discountedReturn mdp π s0 rP - discountedReturn mdp (markovToHist π0) s0 rP
    let Δ := fun i : Fin n =>
      discountedReturn mdp π s0 (r i) - discountedReturn mdp (markovToHist π0) s0 (r i)
    ΔP = ∑ i : Fin n, lam i * Δ i ∧
    (HasEtaTransfer Finset.univ Δ η → 0 ≤ ΔP) := by
  have hEval : ∀ (π' : HistPolicy S A), π'.Valid →
      discountedReturn mdp π' s0 rP =
        (∑ i : Fin n, lam i * discountedReturn mdp π' s0 (r i)) + h s0 := by
    intro π' hπ'
    have hstep_eq : ∀ t : ℕ, mdp.δ ^ t * stepReward mdp π' s0 rP t =
        (∑ i : Fin n, lam i * (mdp.δ ^ t * stepReward mdp π' s0 (r i) t)) +
        mdp.δ ^ t * stepReward mdp π' s0 (potentialShaping mdp h) t := by
      intro t
      dsimp only [stepReward]
      have hr : ∑ st : S, ∑ a : A, stepOcc mdp π' s0 t st a * rP st a =
          (∑ i : Fin n, lam i * ∑ st : S, ∑ a : A, stepOcc mdp π' s0 t st a * r i st a) +
          ∑ st : S, ∑ a : A, stepOcc mdp π' s0 t st a * potentialShaping mdp h st a := by
        have h1 : ∀ st : S, ∀ a : A, stepOcc mdp π' s0 t st a * rP st a =
            (∑ i : Fin n, lam i * (stepOcc mdp π' s0 t st a * r i st a)) +
            stepOcc mdp π' s0 t st a * potentialShaping mdp h st a := by
          intro st a; rw [hDecomp st a, mul_add, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ st : S, ∑ a : A, stepOcc mdp π' s0 t st a * rP st a =
            (∑ st : S, ∑ a : A, ∑ i : Fin n, lam i * (stepOcc mdp π' s0 t st a * r i st a)) +
            ∑ st : S, ∑ a : A, stepOcc mdp π' s0 t st a * potentialShaping mdp h st a := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun st _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => h1 st a
        rw [h2]; congr 1
        have hswap1 : ∑ st : S, ∑ a : A, ∑ i : Fin n, lam i * (stepOcc mdp π' s0 t st a * r i st a) =
            ∑ st : S, ∑ i : Fin n, ∑ a : A, lam i * (stepOcc mdp π' s0 t st a * r i st a) :=
          Finset.sum_congr rfl fun st _ => Finset.sum_comm
        rw [hswap1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun st _ => by rw [Finset.mul_sum]
      rw [hr, mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only [discountedReturn]
    have hfun : (fun t : ℕ => mdp.δ ^ t * stepReward mdp π' s0 rP t) =
        fun t : ℕ => (∑ i : Fin n, lam i * (mdp.δ ^ t * stepReward mdp π' s0 (r i) t)) +
          mdp.δ ^ t * stepReward mdp π' s0 (potentialShaping mdp h) t := funext hstep_eq
    rw [hfun]
    have hSum_each : ∀ i : Fin n,
        Summable (fun t : ℕ => lam i * (mdp.δ ^ t * stepReward mdp π' s0 (r i) t)) :=
      fun i => (summable_discounted_stepReward mdp π' s0 hMDP hπ' (r i)).mul_left (lam i)
    have hSum_fin : Summable (fun t : ℕ => ∑ i : Fin n, lam i * (mdp.δ ^ t * stepReward mdp π' s0 (r i) t)) :=
      summable_sum fun i _ => hSum_each i
    have hSum_pot := summable_discounted_stepReward mdp π' s0 hMDP hπ' (potentialShaping mdp h)
    rw [hSum_fin.tsum_add hSum_pot,
      Summable.tsum_finsetSum (fun i _ => hSum_each i)]
    have hmul : ∑ i : Fin n, ∑' t : ℕ, lam i * (mdp.δ ^ t * stepReward mdp π' s0 (r i) t) =
        ∑ i : Fin n, lam i * ∑' t : ℕ, mdp.δ ^ t * stepReward mdp π' s0 (r i) t :=
      Finset.sum_congr rfl fun i _ => tsum_mul_left
    rw [hmul]
    have hpot_eq := discountedReturn_potentialShaping mdp π' s0 hMDP hπ' h
    dsimp only [discountedReturn] at hpot_eq
    rw [hpot_eq]
  have hπ0_hist : (markovToHist π0).Valid := fun _ _ s => hπ0 s
  have hΔeq : discountedReturn mdp π s0 rP - discountedReturn mdp (markovToHist π0) s0 rP =
      ∑ i : Fin n, lam i *
        (discountedReturn mdp π s0 (r i) - discountedReturn mdp (markovToHist π0) s0 (r i)) := by
    rw [hEval π hπ, hEval (markovToHist π0) hπ0_hist]
    have hsub : (∑ i : Fin n, lam i * discountedReturn mdp π s0 (r i)) -
        (∑ i : Fin n, lam i * discountedReturn mdp (markovToHist π0) s0 (r i)) =
        ∑ i : Fin n, lam i *
          (discountedReturn mdp π s0 (r i) - discountedReturn mdp (markovToHist π0) s0 (r i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  refine ⟨hΔeq, fun hTr => ?_⟩
  rw [hΔeq]
  exact hasEtaTransfer_weighted_sum_nonneg Finset.univ _ η Λ lam hη0 hΛ (fun i _ => hlam i) hTr

/-! ### 5. Main Theorem 4(b-iii): Concrete 1-State 4-Action MDP `A1 Cor. 7` Breakdown -/

/-- Stationary deviating policy placing `1/2` on `e_1` (`a = 2`) and `1/2` on `e_2` (`a = 3`). -/
noncomputable def piDevParadox1 : HistPolicy (Fin 1) (Fin 4) :=
  fun _ _ _ a => if a.val = 2 ∨ a.val = 3 then 1 / 2 else 0

/-- Validity of `mdpParadox1 δ` for `δ ∈ [0, 1)`. -/
theorem mdpParadox1_valid {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) : (mdpParadox1 δ).Valid := by
  refine ⟨hδ0, hδ1, fun _ _ => ⟨fun _ => by dsimp only [mdpParadox1]; norm_num, ?_⟩⟩
  dsimp only [mdpParadox1]; simp

/-- Validity of baseline policy `pi0Paradox1` and deviating policy `piDevParadox1`. -/
theorem piDevParadox1_valid : pi0Paradox1.Valid ∧ piDevParadox1.Valid := by
  refine ⟨fun _ => ⟨fun a => by dsimp only [pi0Paradox1]; split_ifs <;> norm_num, ?_⟩,
    fun _ _ _ => ⟨fun a => by dsimp only [piDevParadox1]; split_ifs <;> norm_num, ?_⟩⟩
  · dsimp only [pi0Paradox1]; rw [Fin.sum_univ_four]; norm_num
  · dsimp only [piDevParadox1]; rw [Fin.sum_univ_four]; norm_num

/-- Exact discounted return of any stationary policy on the 1-state MDP `mdpParadox1 δ`. -/
theorem discountedReturn_mdpParadox1_stationary {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (π : HistPolicy (Fin 1) (Fin 4)) (q : Fin 4 → ℝ)
    (hπ : π.Valid) (hstat : ∀ t h s a, π t h s a = q a) (r : Fin 1 → Fin 4 → ℝ) :
    discountedReturn (mdpParadox1 δ) π ⟨0, Nat.zero_lt_one⟩ r =
      (∑ a : Fin 4, q a * r ⟨0, Nat.zero_lt_one⟩ a) / (1 - δ) := by
  have hMDP := mdpParadox1_valid hδ0 hδ1
  let s0 : Fin 1 := 0
  have hs0_eq : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = s0 := rfl
  rw [hs0_eq]
  have hrew : ∀ t : ℕ, stepReward (mdpParadox1 δ) π s0 r t = ∑ a : Fin 4, q a * r s0 a := by
    intro t
    have hocc1 : stepStateOcc (mdpParadox1 δ) π s0 t s0 = 1 := by
      have hsum := stepStateOcc_sum_one (mdpParadox1 δ) π s0 hMDP hπ t
      rw [Fin.sum_univ_one] at hsum
      exact hsum
    dsimp only [stepReward]
    rw [Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : stepOcc (mdpParadox1 δ) π s0 t s0 a = q a := by
      dsimp only [stepOcc]
      have hcongr : ∀ h : Fin t → Fin 1 × Fin 4,
          trajProb (mdpParadox1 δ) π s0 t h s0 * π t h s0 a =
          trajProb (mdpParadox1 δ) π s0 t h s0 * q a := fun h => by rw [hstat t h s0 a]
      rw [Finset.sum_congr rfl fun h _ => hcongr h, ← Finset.sum_mul]
      change stepStateOcc (mdpParadox1 δ) π s0 t s0 * q a = q a
      rw [hocc1, one_mul]
    rw [ha]
  dsimp only [discountedReturn]
  have hfun : (fun t : ℕ => (mdpParadox1 δ).δ ^ t * stepReward (mdpParadox1 δ) π s0 r t) =
      fun t : ℕ => δ ^ t * (∑ a : Fin 4, q a * r s0 a) := funext fun t => by
    rw [hrew t]; rfl
  rw [hfun, tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1, inv_mul_eq_div]

/-- Exact discounted return shifts of `piDevParadox1` vs. `pi0Paradox1` on `mdpParadox1 δ`. -/
theorem mdpParadox1_delta_eval {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    let s0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    discountedReturn (mdpParadox1 δ) piDevParadox1 s0 rPParadox1 -
      discountedReturn (mdpParadox1 δ) (markovToHist pi0Paradox1) s0 rPParadox1 = -(1 / 3) / (1 - δ) ∧
    discountedReturn (mdpParadox1 δ) piDevParadox1 s0 (rRevParadox1 M ⟨0, Nat.zero_lt_succ 2⟩) -
      discountedReturn (mdpParadox1 δ) (markovToHist pi0Paradox1) s0
        (rRevParadox1 M ⟨0, Nat.zero_lt_succ 2⟩) = -(1 / 3) / (1 - δ) ∧
    discountedReturn (mdpParadox1 δ) piDevParadox1 s0 (rRevParadox1 M ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) -
      discountedReturn (mdpParadox1 δ) (markovToHist pi0Paradox1) s0
        (rRevParadox1 M ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) = -(1 / 3) / (1 - δ) ∧
    discountedReturn (mdpParadox1 δ) piDevParadox1 s0 (rRevParadox1 M ⟨2, Nat.lt_succ_self 2⟩) -
      discountedReturn (mdpParadox1 δ) (markovToHist pi0Paradox1) s0
        (rRevParadox1 M ⟨2, Nat.lt_succ_self 2⟩) = (M / 3) / (1 - δ) := by
  have hV := piDevParadox1_valid
  have h0V : (markovToHist pi0Paradox1).Valid := fun _ _ s => hV.1 s
  have hdev := fun r => discountedReturn_mdpParadox1_stationary hδ0 hδ1 piDevParadox1
    (fun a => if a.val = 2 ∨ a.val = 3 then 1 / 2 else 0) hV.2 (fun _ _ _ _ => rfl) r
  have hbase := fun r => discountedReturn_mdpParadox1_stationary hδ0 hδ1 (markovToHist pi0Paradox1)
    (fun a => if a.val = 0 then 1 else 0) h0V (fun _ _ _ _ => rfl) r
  have h1δ : 1 - δ ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdev rPParadox1, hbase rPParadox1, ← sub_div]; congr 1
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp only [rPParadox1, evalActionParadox, dot, uPParadox, baselineLottery3]
    rw [Fin.sum_univ_three]; norm_num
  · rw [hdev _, hbase _, ← sub_div]; congr 1
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp only [rRevParadox1, evalActionParadox, dot, uPanel3, baselineLottery3]
    rw [Fin.sum_univ_three]
    simp [u1Paradox]
  · rw [hdev _, hbase _, ← sub_div]; congr 1
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp only [rRevParadox1, evalActionParadox, dot, uPanel3, baselineLottery3]
    rw [Fin.sum_univ_three]
    simp [u2Paradox]
  · rw [hdev _, hbase _, ← sub_div]; congr 1
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp only [rRevParadox1, evalActionParadox, dot, uPanel3, baselineLottery3]
    rw [Fin.sum_univ_three]
    simp [u3Paradox]; norm_num; ring

/-- **Main Theorem 4(b-iii):** Concrete 1-state 4-action MDP breakdown of `A1 Cor. 7` unanimity
safety at `η * M = 2` (nonnegative post-transfer gains) and strictly positive post-transfer gains
across `2 < η * M` whenever `M > 2`. -/
theorem mdp_unanimity_breakdown (δ M η : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hM : 2 ≤ M) (_hη0 : 0 ≤ η) (_hη1 : η ≤ 1) :
    (η * M = 2 →
      ∃ (π : HistPolicy (Fin 1) (Fin 4)) (T : Fin 3 → Fin 3 → ℝ),
        π.Valid ∧ (∀ i j, 0 ≤ T i j) ∧ (∀ i, T i i = 0) ∧
        let s0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
        discountedReturn (mdpParadox1 δ) π s0 rPParadox1 <
          discountedReturn (mdpParadox1 δ) (markovToHist pi0Paradox1) s0 rPParadox1 ∧
        ∀ i : Fin 3,
          0 ≤ (discountedReturn (mdpParadox1 δ) π s0 (rRevParadox1 M i) -
                discountedReturn (mdpParadox1 δ) (markovToHist pi0Paradox1) s0 (rRevParadox1 M i)) -
              (∑ j : Fin 3, T i j) + η * (∑ j : Fin 3, T j i)) ∧
    (2 < M → 2 < η * M →
      ∃ (π : HistPolicy (Fin 1) (Fin 4)) (T : Fin 3 → Fin 3 → ℝ),
        π.Valid ∧ (∀ i j, 0 ≤ T i j) ∧ (∀ i, T i i = 0) ∧
        let s0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
        discountedReturn (mdpParadox1 δ) π s0 rPParadox1 <
          discountedReturn (mdpParadox1 δ) (markovToHist pi0Paradox1) s0 rPParadox1 ∧
        ∀ i : Fin 3,
          0 < (discountedReturn (mdpParadox1 δ) π s0 (rRevParadox1 M i) -
                discountedReturn (mdpParadox1 δ) (markovToHist pi0Paradox1) s0 (rRevParadox1 M i)) -
              (∑ j : Fin 3, T i j) + η * (∑ j : Fin 3, T j i)) := by
  have h1δ_pos : 0 < 1 - δ := by linarith
  rcases mdpParadox1_delta_eval (M := M) hδ0 hδ1 with ⟨hΔP, hΔ0, hΔ1, hΔ2⟩
  have hP_lt : discountedReturn (mdpParadox1 δ) piDevParadox1 ⟨0, Nat.zero_lt_one⟩ rPParadox1 <
      discountedReturn (mdpParadox1 δ) (markovToHist pi0Paradox1) ⟨0, Nat.zero_lt_one⟩ rPParadox1 := by
    have hneg : -(1 / 3 : ℝ) / (1 - δ) < 0 := div_neg_of_neg_of_pos (by norm_num) h1δ_pos
    linarith
  refine ⟨?_, ?_⟩
  · intro hEq
    have hη_pos : 0 < η := by nlinarith
    let c : ℝ := (1 / 3) / (η * (1 - δ))
    let T : Fin 3 → Fin 3 → ℝ := fun i j => if i.val = 2 ∧ (j.val = 0 ∨ j.val = 1) then c else 0
    refine ⟨piDevParadox1, T, piDevParadox1_valid.2, ?_, ?_, hP_lt, ?_⟩
    · intro i j; dsimp only [T, c]; split_ifs
      · positivity
      · exact le_rfl
    · intro i; fin_cases i <;> simp [T]
    · intro i
      fin_cases i
      · rw [hΔ0]; rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp only [T]
        norm_num; dsimp only [c]; field_simp [ne_of_gt hη_pos, ne_of_gt h1δ_pos]; linarith
      · rw [hΔ1]; rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp only [T]
        norm_num; dsimp only [c]; field_simp [ne_of_gt hη_pos, ne_of_gt h1δ_pos]; linarith
      · rw [hΔ2]; rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp only [T]
        norm_num; dsimp only [c]
        have hrew : (M / 3) / (1 - δ) - ((1 / 3) / (η * (1 - δ)) + (1 / 3) / (η * (1 - δ))) =
            (η * M - 2) / (3 * η * (1 - δ)) := by
          field_simp [ne_of_gt hη_pos, ne_of_gt h1δ_pos]; ring
        rw [hEq, sub_self, zero_div] at hrew
        linarith
  · intro _hM2 hGt
    have hη_pos : 0 < η := by nlinarith
    let eps : ℝ := (η * M - 2) / 12
    have heps_pos : 0 < eps := by dsimp only [eps]; linarith
    let c : ℝ := (1 / 3 + eps) / (η * (1 - δ))
    let T : Fin 3 → Fin 3 → ℝ := fun i j => if i.val = 2 ∧ (j.val = 0 ∨ j.val = 1) then c else 0
    refine ⟨piDevParadox1, T, piDevParadox1_valid.2, ?_, ?_, hP_lt, ?_⟩
    · intro i j; dsimp only [T, c]; split_ifs
      · positivity
      · exact le_rfl
    · intro i; fin_cases i <;> simp [T]
    · intro i
      fin_cases i
      · rw [hΔ0]; rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp only [T]
        norm_num; dsimp only [c]
        have hrew : -(1 / 3) / (1 - δ) + η * ((1 / 3 + eps) / (η * (1 - δ))) = eps / (1 - δ) := by
          field_simp [ne_of_gt hη_pos, ne_of_gt h1δ_pos]; ring
        have hpos : 0 < eps / (1 - δ) := div_pos heps_pos h1δ_pos
        linarith
      · rw [hΔ1]; rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp only [T]
        norm_num; dsimp only [c]
        have hrew : -(1 / 3) / (1 - δ) + η * ((1 / 3 + eps) / (η * (1 - δ))) = eps / (1 - δ) := by
          field_simp [ne_of_gt hη_pos, ne_of_gt h1δ_pos]; ring
        have hpos : 0 < eps / (1 - δ) := div_pos heps_pos h1δ_pos
        linarith
      · rw [hΔ2]; rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp only [T]
        norm_num; dsimp only [c]
        have hrew : (M / 3) / (1 - δ) -
            ((1 / 3 + eps) / (η * (1 - δ)) + (1 / 3 + eps) / (η * (1 - δ))) =
            (η * M - 2 - 6 * eps) / (3 * η * (1 - δ)) := by
          field_simp [ne_of_gt hη_pos, ne_of_gt h1δ_pos]; ring
        have hnum_pos : 0 < η * M - 2 - 6 * eps := by dsimp only [eps]; linarith
        have hden_pos : 0 < 3 * η * (1 - δ) := by positivity
        have hpos : 0 < (η * M - 2 - 6 * eps) / (3 * η * (1 - δ)) := div_pos hnum_pos hden_pos
        linarith

/-! ### 6. Assembly of `MainTheorem4_Prop` -/

/-- Full discharge of `MainTheorem4_Prop` from `CollusionAuth/Statement.lean`. -/
theorem mainTheorem4_proved : MainTheorem4_Prop :=
  ⟨bellman_fixed_point_unique,
   dynamic_thresholds_iff,
   dynamic_four_step_chain,
   mdp_eta_collusion_lifting,
   mdp_potential_shaping_invariance,
   mdp_unanimity_breakdown⟩

end

end CollusionAuth
