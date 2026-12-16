module

public import CollusionAuth.Statement
public import CollusionAuth.EtaCollusionCone
public import CollusionAuth.NonConvexStaking
public import CollusionAuth.MediatedEquilibria
public import CollusionAuth.DynamicMDP
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Auditable Collusion-Resistant Delegated Authorization
## Module 7: Constructive Extremal Realizability & Non-Vacuity Witnesses (`CollusionAuth/Witnesses.lean`)

Discharges **Main Theorem 4(c)** (`NVSuite_Prop`) verbatim from
`CollusionAuth/Statement.lean` across all four headline theorems using exact rational
witnesses (zero floating-point approximations, zero `sorry`, zero `native_decide`):
1. **`NV1`:** 3-outcome Non-Monotonicity Paradox at `M = 4` (sound at `η = 1/3`, unsound at
   `η = 1/2`) and exact `1 / η = 3` reluctant-reviewer slashing amplification at `η = 1/3`.
2. **`NV2`:** Strict interior optimal core at `n = 4, k = 1, η = 1/2` (`yStar = 15/4 < 4`),
   `veto1_1of3` / `veto1_2of3` minimal-vs-all-winning gap at `δ = 1/100`, and concrete
   symmetrization failure at `η = 0` and `η = 1/2`.
3. **`NV3`:** `n = 3, k = 1` extortion cartel floor (`q_IRCP = 3/4`), sharp `τ = 2` pure-NE
   boundary, `τ = 5/2` `CCE`-unique (`A3 Thm. 4.1`) vs. `IRCP` w.p. `1` rotating-scapegoat
   separation, and `τ = 31/10` affine enforcement (`A3 Thm. 3.1`).
4. **`NV4`:** Exact rational 4-step dynamic separation chain at `v = 1, p = 1/2, δ = 4/5, w = 2`
   (`2 < 18/7 < 18/5 < 9/2`, `F_no_rev = 6`).
5. **`NV5`:** Concrete 2-state MDP validity, Bellman value on `rPWitness2`, potential-shaping
   invariance (`7/3`), and 1-state 4-action MDP `A1 Cor. 7` breakdown at `M = 4, δ = 3/4, η = 3/4`
   (`Δ_P = -4/3 < 0` with strictly positive post-transfer reviewer gains `+1/6, +1/6, +4/3`).
-/

namespace CollusionAuth

@[expose] public section

open Finset

/-! ### 1. `NV1`: 3-Outcome Non-Monotonicity Paradox & `1 / η` Slashing Amplification -/

/-- **Witness `NV1`:** At `M = 4`, the 3-reviewer unanimous panel is sound at `η = 1/3` and
unsound at `η = 1/2`; at `η = 1/3, g1 = 5, g2 = 1/2`, slashing the reluctant reviewer requires
`τ2 = 7/6` while slashing the winner requires `τ1 = 7/2 = 3 τ2`. -/
theorem nv1_witness :
    EtaCollusionSound pureDev3 uPParadox (uPanel3 4) Finset.univ 0 (1 / 3) 0 (fun _ => 0) ∧
    ¬ EtaCollusionSound pureDev3 uPParadox (uPanel3 4) Finset.univ 0 (1 / 2) 0 (fun _ => 0) ∧
    phiEta (Finset.univ : Finset (Fin 2))
      (fun i => if i.val = 0 then (5 : ℝ) else -(1 / 2) - 7 / 6) (1 / 3) = 0 ∧
    phiEta (Finset.univ : Finset (Fin 2))
      (fun i => if i.val = 0 then (5 : ℝ) - 7 / 2 else -(1 / 2)) (1 / 3) = 0 := by
  have hsound := (non_monotonicity_paradox 4 (1 / 3) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2
  have hunsound := (non_monotonicity_paradox 4 (1 / 2) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2
  refine ⟨hsound.mpr (by norm_num), ?_, ?_, ?_⟩
  · intro h
    have hlt := hunsound.mp h
    norm_num at hlt
  · dsimp only [phiEta]
    rw [Fin.sum_univ_two]
    norm_num
  · dsimp only [phiEta]
    rw [Fin.sum_univ_two]
    norm_num

/-! ### 2. `NV2`: Strict Interior Core, Minimal-vs-All Veto Gap & Symmetrization Failure -/

/-- Exact rational evaluations of `fCore 4 1 r (1 / 2)` for `r ∈ {1, 2, 3}`. -/
theorem nv2_fCore_evals :
    fCore 4 1 1 (1 / 2) = 4 ∧
    fCore 4 1 2 (1 / 2) = 15 / 4 ∧
    fCore 4 1 3 (1 / 2) = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [fCore]; norm_num)

/-- **Witness `NV2`:** At `n = 4, k = 1, η = 1/2`, the strict interior core `r = 2` achieves
`yStar = 15/4 < 4 = fCore(1) = fCore(3)`, and at `δ = 1/100` both `veto1_1of3` and `veto1_2of3`
exhibit a strict minimal-only vs. all-winning deterrence gap. -/
theorem nv2_witness :
    yStar 4 1 (1 / 2) = 15 / 4 ∧ fCore 4 1 1 (1 / 2) = 4 ∧ fCore 4 1 3 (1 / 2) = 4 ∧
    StrictlyDetersMinimalWinning veto1Of3Rule
      (blockingMinProfile {⟨0, Nat.zero_lt_succ 3⟩} 2 (1 / 2) (1 / 100)) (1 / 2) ∧
    0 < phiEta Finset.univ
      (fun i => 1 - blockingMinProfile {⟨0, Nat.zero_lt_succ 3⟩} 2 (1 / 2) (1 / 100) i) (1 / 2) ∧
    StrictlyDetersMinimalWinning veto2Of3Rule
      (blockingMinProfile {⟨0, Nat.zero_lt_succ 3⟩} 3 (1 / 2) (1 / 100)) (1 / 2) ∧
    0 < phiEta Finset.univ
      (fun i => 1 - blockingMinProfile {⟨0, Nat.zero_lt_succ 3⟩} 3 (1 / 2) (1 / 100) i) (1 / 2) := by
  rcases nv2_fCore_evals with ⟨hf1, hf2, hf3⟩
  have hyStar : yStar 4 1 (1 / 2) = 15 / 4 := by
    dsimp only [yStar]
    change minCoreAux 4 1 (1 / 2) 3 = 15 / 4
    dsimp only [minCoreAux]
    rw [hf1, hf2, hf3]
    norm_num
  rcases veto_minimal_vs_all_gap (1 / 2) (1 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) with
    ⟨hmin1, hfail1, _, hmin2, hfail2, _⟩
  exact ⟨hyStar, hf1, hf3, hmin1, hfail1, hmin2, hfail2⟩

/-- Supplementary `NV2` non-convexity witnesses at `n = 4, k = 1` for both `η = 0` and `η = 1/2`. -/
theorem nv2_symmetrization_witnesses :
    (∃ y ybar : Fin 4 → ℝ,
      (∀ i, 0 ≤ y i) ∧
      (∀ π : Equiv.Perm (Fin 4),
        StrictlyDetersAllWinning (thresholdRule 4 1) (fun i => y (π i)) 0) ∧
      IsPermSymAvg y ybar ∧ (∀ i, ybar i < 1) ∧
      ∀ W : Finset (Fin 4), thresholdRule 4 1 W →
        0 ≤ phiEta W (fun i => 1 - ybar i) 0 ∧ HasEtaTransfer W (fun i => 1 - ybar i) 0) ∧
    (∃ y ybar : Fin 4 → ℝ,
      (∀ i, 0 ≤ y i) ∧
      (∀ π : Equiv.Perm (Fin 4),
        StrictlyDetersAllWinning (thresholdRule 4 1) (fun i => y (π i)) (1 / 2)) ∧
      IsPermSymAvg y ybar ∧ (∀ i, ybar i < 1) ∧
      ∀ W : Finset (Fin 4), thresholdRule 4 1 W →
        0 < phiEta W (fun i => 1 - ybar i) (1 / 2) ∧
        HasEtaTransfer W (fun i => 1 - ybar i) (1 / 2)) := by
  constructor
  · rcases nonconvex_symmetrization_destroys_deterrence 4 1 0
        (by omega) (by omega) le_rfl (by norm_num) (by norm_num) with
      ⟨y, ybar, hy0, hperm, havg, hlt, hfail⟩
    exact ⟨y, ybar, hy0, hperm, havg, hlt, fun W hW => ⟨(hfail W hW).1, (hfail W hW).2.1⟩⟩
  · rcases nonconvex_symmetrization_destroys_deterrence 4 1 (1 / 2)
        (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) with
      ⟨y, ybar, hy0, hperm, havg, hlt, hfail⟩
    exact ⟨y, ybar, hy0, hperm, havg, hlt, fun W hW =>
      ⟨(hfail W hW).2.2 (by norm_num), (hfail W hW).2.1⟩⟩

/-! ### 3. `NV3`: Extortion Floor, Sharp `τ = x` Pure-NE & Rotating-Scapegoat Separation -/

/-- **Witness `NV3`:** On the `2`-of-`3` rule (`n = 3, k = 1`):
- extortion cartel (`x = -2, τ = 1`) attains `execProb = 3/4`;
- rotating scapegoat (`x = 2`) has pure NE at sharp `τ = 2`, `CCE`-uniqueness (`A3 Thm. 4.1`)
  together with `execProb = 1` `IRCP` at `τ = 5/2`, and affine enforcement (`A3 Thm. 3.1`)
  at `τ = 31/10 > 3`. -/
theorem nv3_witness :
    (∃ μ, IsIRCP (payoffVarII (thresholdRule 3 1) (fun _ => -2) (fun _ => 1)) μ ∧
      execProb (thresholdRule 3 1) μ = 3 / 4) ∧
    IsPureNE (payoffVarII (thresholdRule 3 1) (fun _ => 2) (fun _ => 2))
      (coalitionProfile ({⟨0, Nat.zero_lt_succ 2⟩,
        ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩} : Finset (Fin 3))) ∧
    HasStrategicEnforcement (payoffVarII (thresholdRule 3 1) (fun _ => 2) (fun _ => 5 / 2))
      (zeroProfile 3) ∧
    (∃ μ, IsIRCP (payoffVarII (thresholdRule 3 1) (fun _ => 2) (fun _ => 5 / 2)) μ ∧
      execProb (thresholdRule 3 1) μ = 1) ∧
    HasAffineEnforcement (payoffVarII (thresholdRule 3 1) (fun _ => 2) (fun _ => 31 / 10))
      (zeroProfile 3) := by
  have hext := (extortion_cartel_floor 3 1 2 1 (by omega) (by omega) (by norm_num) (by norm_num)).2.2.2
  have hrot2 := rotating_scapegoat_multiplier 3 1 2 2 (by omega) (by omega) (by norm_num) (by norm_num)
  have hrot52 := rotating_scapegoat_multiplier 3 1 2 (5 / 2)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have hrot31 := rotating_scapegoat_multiplier 3 1 2 (31 / 10)
    (by omega) (by omega) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases hext with ⟨μ, hIR, _, hEq⟩
    refine ⟨μ, hIR, ?_⟩
    norm_num at hEq
    linarith
  · exact hrot2.1 le_rfl _ (by decide)
  · exact hrot52.2.1.mpr (by norm_num)
  · exact hrot52.2.2.2.1 (by norm_num)
  · exact hrot31.2.2.2.2.1.mpr (by norm_num)

/-! ### 4. `NV4`: Exact Rational 4-Step Dynamic Separation Chain -/

/-- **Witness `NV4`:** At `v = 1, p = 1/2, δ = 4/5, w = 2`, the five dynamic accountability
thresholds evaluate to exact rationals `2 < 18/7 < 18/5 < 9/2` and `F_no_rev = 6`. -/
theorem nv4_witness :
    fAct 1 (1 / 2) = 2 ∧
    fPass 2 1 (1 / 2) (4 / 5) = 18 / 7 ∧
    fPV 2 1 (1 / 2) (4 / 5) = 18 / 5 ∧
    fEnd 2 1 (1 / 2) (4 / 5) = 9 / 2 ∧
    fNoRev 1 (1 / 2) (4 / 5) = 6 := by
  have hA : geomSumA 2 (4 / 5) = 9 / 5 := by
    dsimp only [geomSumA]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hB : geomSumB 2 (1 / 2) (4 / 5) = 7 / 5 := by
    dsimp only [geomSumB]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [fAct]; norm_num
  · dsimp only [fPass]; rw [hA, hB]; norm_num
  · dsimp only [fPV]; rw [hA]; norm_num
  · dsimp only [fEnd]; rw [hA]; norm_num
  · dsimp only [fNoRev]; norm_num

/-! ### 5. `NV5`: Concrete 2-State MDP Shaping & 1-State MDP `A1 Cor. 7` Breakdown -/

/-- Validity of the concrete 2-state 2-action MDP `mdpWitness2` (`δ = 4/5`). -/
theorem mdpWitness2_valid : mdpWitness2.Valid := by
  refine ⟨by dsimp only [mdpWitness2]; norm_num, by dsimp only [mdpWitness2]; norm_num, fun s a => ?_⟩
  fin_cases s <;> fin_cases a <;>
    refine ⟨fun s' => by fin_cases s' <;> dsimp only [mdpWitness2] <;> norm_num,
      by rw [Fin.sum_univ_two]; dsimp only [mdpWitness2]; norm_num⟩

/-- Exact rational Bellman value `V0 = (115/14, 45/7)` of the baseline action-`0` policy on
`mdpWitness2` with principal reward `rPWitness2`. -/
theorem mdpWitness2_bellman_rP :
    IsBellmanValue mdpWitness2
      (fun _ a => if a.val = 0 then 1 else 0)
      rPWitness2
      (fun s => if s.val = 0 then 115 / 14 else 45 / 7) := by
  intro s
  rw [Fin.sum_univ_two]
  fin_cases s <;>
    (dsimp only [qVal, mdpWitness2, rPWitness2]; rw [Fin.sum_univ_two]; norm_num)

/-- **Witness `NV5`:** `mdpWitness2` is valid with exact shaping return `7/3` for every valid
history-adaptive policy, and `mdpParadox1 (3/4)` at `M = 4, η = 3/4` admits a valid deviating
policy and explicit nonnegative zero-diagonal transfer matrix `T` achieving `Δ_P = -4/3` with
strictly positive post-transfer reviewer gains `+1/6, +1/6, +4/3`. -/
theorem nv5_witness :
    mdpWitness2.Valid ∧
    (∀ π : HistPolicy (Fin 2) (Fin 2), π.Valid →
      discountedReturn mdpWitness2 π ⟨0, Nat.zero_lt_two⟩
        (potentialShaping mdpWitness2 hWitness2) = 7 / 3) ∧
    (∃ (π : HistPolicy (Fin 1) (Fin 4)) (T : Fin 3 → Fin 3 → ℝ),
      π.Valid ∧ (∀ i j, 0 ≤ T i j) ∧ (∀ i, T i i = 0) ∧
      let s0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
      discountedReturn (mdpParadox1 (3 / 4)) π s0 rPParadox1 -
        discountedReturn (mdpParadox1 (3 / 4)) (markovToHist pi0Paradox1) s0 rPParadox1 = -(4 / 3) ∧
      ∀ i : Fin 3,
        0 < (discountedReturn (mdpParadox1 (3 / 4)) π s0 (rRevParadox1 4 i) -
              discountedReturn (mdpParadox1 (3 / 4)) (markovToHist pi0Paradox1) s0
                (rRevParadox1 4 i)) -
            (∑ j : Fin 3, T i j) + (3 / 4) * (∑ j : Fin 3, T j i)) := by
  refine ⟨mdpWitness2_valid, fun π hπ => ?_, ?_⟩
  · rw [discountedReturn_potentialShaping mdpWitness2 π ⟨0, Nat.zero_lt_two⟩
      mdpWitness2_valid hπ hWitness2]
    dsimp only [hWitness2]
    norm_num
  · rcases mdpParadox1_delta_eval (δ := 3 / 4) (M := 4) (by norm_num) (by norm_num) with
      ⟨hΔP, hΔ0, hΔ1, hΔ2⟩
    let T : Fin 3 → Fin 3 → ℝ :=
      fun i j => if i.val = 2 ∧ (j.val = 0 ∨ j.val = 1) then 2 else 0
    refine ⟨piDevParadox1, T, piDevParadox1_valid.2, ?_, ?_, ?_, ?_⟩
    · intro i j
      dsimp only [T]
      split_ifs <;> norm_num
    · intro i
      fin_cases i <;> simp [T]
    · rw [hΔP]
      norm_num
    · intro i
      fin_cases i
      · rw [hΔ0, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [T]
        norm_num
      · rw [hΔ1, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [T]
        norm_num
      · rw [hΔ2, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [T]
        norm_num

/-! ### 6. Assembly of `NVSuite_Prop` -/

/-- Full discharge of `NVSuite_Prop` from `CollusionAuth/Statement.lean`. -/
theorem nvSuite_proved : NVSuite_Prop :=
  ⟨nv1_witness, nv2_witness, nv3_witness, nv4_witness, nv5_witness⟩

end

end CollusionAuth
