module

public import CollusionAuth

/-!
# Standalone Specification Sanity & Edge-Case Checks (`scripts/specification_checks.lean`)

Machine-checked companion to `REVIEW_GUIDE.md` ("Specification Sanity Checks & Implicit Conventions"),
verifying with zero `IO.` calls:
1. Negative trap counterexamples & structural obstructions:
   - Non-monotonicity paradox at `M = 4, η = 1/2` (adding a misaligned reviewer destroys unanimity soundness);
   - Non-convex `S_n`-symmetrization failure at `n = 4, k = 1, η = 1/2`;
   - Weighted veto minimal-only vs. all-winning deterrence gap on `veto1Of3Rule` and `veto2Of3Rule`;
   - `IRCP` extortion floor (`execProb = 3/4 > 0` while `CCE` has `execProb = 0`);
   - 1-state 4-action MDP unanimity breakdown (`M = 4, δ = 3/4, η = 3/4`, `Δ_P = -4/3 < 0`).
2. Positive & worked-example structural checks matching `NV1`–`NV5` and the manuscript's worked examples.
3. Direct compile-time specification-lock reproductions for all six top-level `: Prop` specifications
   and `collusionAuthMaster` in `CollusionAuth/Master.lean`.
-/

namespace CollusionAuth.SpecChecks

@[expose] public section

/-! ### 1. Negative Trap Counterexamples & Structural Obstructions -/

theorem invalid_paradox_m4_eta_half_unsound :
    EtaCollusionSound pureDev3 uPParadox (uPanel3 4)
      ({⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩} : Finset (Fin 3))
      0 (1 / 2) 0 (fun _ => 0) ∧
    ¬ EtaCollusionSound pureDev3 uPParadox (uPanel3 4) Finset.univ 0 (1 / 2) 0 (fun _ => 0) :=
  ⟨(mainTheorem1.2.2.2.2 4 (1 / 2) (by norm_num) (by norm_num) (by norm_num)).2.2.2.1,
   nvSuite.1.2.1⟩

theorem invalid_symmetrization_destroys_deterrence_n4_k1 :
    ∃ y ybar : Fin 4 → ℝ,
      (∀ i, 0 ≤ y i) ∧
      (∀ π : Equiv.Perm (Fin 4),
        StrictlyDetersAllWinning (thresholdRule 4 1) (fun i => y (π i)) (1 / 2)) ∧
      IsPermSymAvg y ybar ∧
      (∀ i, ybar i < 1) ∧
      ∀ W : Finset (Fin 4), thresholdRule 4 1 W →
        0 < phiEta W (fun i => 1 - ybar i) (1 / 2) := by
  rcases mainTheorem2.2.2.2.2.2.2.2.2.2.2 4 1 (1 / 2)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) with
    ⟨y, ybar, hy0, hperm, havg, hlt, hfail⟩
  exact ⟨y, ybar, hy0, hperm, havg, hlt, fun W hW => (hfail W hW).2.2 (by norm_num)⟩

theorem invalid_veto_minimal_only_fails_grand_coalition :
    StrictlyDetersMinimalWinning veto1Of3Rule
      (blockingMinProfile {⟨0, Nat.zero_lt_succ 3⟩} 2 (1 / 2) (1 / 100)) (1 / 2) ∧
    0 < phiEta Finset.univ
      (fun i => 1 - blockingMinProfile {⟨0, Nat.zero_lt_succ 3⟩} 2 (1 / 2) (1 / 100) i) (1 / 2) ∧
    StrictlyDetersMinimalWinning veto2Of3Rule
      (blockingMinProfile {⟨0, Nat.zero_lt_succ 3⟩} 3 (1 / 2) (1 / 100)) (1 / 2) ∧
    0 < phiEta Finset.univ
      (fun i => 1 - blockingMinProfile {⟨0, Nat.zero_lt_succ 3⟩} 3 (1 / 2) (1 / 100) i) (1 / 2) :=
  ⟨nvSuite.2.1.2.2.2.1, nvSuite.2.1.2.2.2.2.1, nvSuite.2.1.2.2.2.2.2.1, nvSuite.2.1.2.2.2.2.2.2⟩

theorem invalid_extortion_floor_never_zero :
    (∀ μ, IsCCE (payoffVarII (thresholdRule 3 1) (fun _ => -2) (fun _ => 1)) μ →
      execProb (thresholdRule 3 1) μ = 0) ∧
    (∃ μ, IsIRCP (payoffVarII (thresholdRule 3 1) (fun _ => -2) (fun _ => 1)) μ ∧
      execProb (thresholdRule 3 1) μ = 3 / 4) :=
  ⟨(mainTheorem3.2.2.2.2.1 3 1 2 1 (by decide) (by decide) (by norm_num) (by norm_num)).2.1,
   nvSuite.2.2.1.1⟩

theorem invalid_a1_cor7_unanimity_breakdown_m4 :
    ∃ (π : HistPolicy (Fin 1) (Fin 4)) (T : Fin 3 → Fin 3 → ℝ),
      π.Valid ∧ (∀ i j, 0 ≤ T i j) ∧ (∀ i, T i i = 0) ∧
      let s0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
      discountedReturn (mdpParadox1 (3 / 4)) π s0 rPParadox1 -
        discountedReturn (mdpParadox1 (3 / 4)) (markovToHist pi0Paradox1) s0 rPParadox1 = -(4 / 3) ∧
      ∀ i : Fin 3,
        0 < (discountedReturn (mdpParadox1 (3 / 4)) π s0 (rRevParadox1 4 i) -
              discountedReturn (mdpParadox1 (3 / 4)) (markovToHist pi0Paradox1) s0 (rRevParadox1 4 i)) -
            (∑ j : Fin 3, T i j) + (3 / 4) * (∑ j : Fin 3, T j i) :=
  nvSuite.2.2.2.2.2.2

/-! ### 2. Positive & Worked-Example Structural Checks -/

theorem positive_nv1_paradox_sound_and_amplification :
    EtaCollusionSound pureDev3 uPParadox (uPanel3 4) Finset.univ 0 (1 / 3) 0 (fun _ => 0) ∧
    phiEta (Finset.univ : Finset (Fin 2)) (fun i => if i.val = 0 then (5 : ℝ) else -(1 / 2) - 7 / 6) (1 / 3) = 0 ∧
    phiEta (Finset.univ : Finset (Fin 2)) (fun i => if i.val = 0 then (5 : ℝ) - 7 / 2 else -(1 / 2)) (1 / 3) = 0 :=
  ⟨nvSuite.1.1, nvSuite.1.2.2.1, nvSuite.1.2.2.2⟩

theorem positive_nv2_strict_interior_core :
    yStar 4 1 (1 / 2) = 15 / 4 ∧
    fCore 4 1 1 (1 / 2) = 4 ∧
    fCore 4 1 3 (1 / 2) = 4 :=
  ⟨nvSuite.2.1.1, nvSuite.2.1.2.1, nvSuite.2.1.2.2.1⟩

theorem positive_nv3_scapegoat_regime_transitions :
    IsPureNE (payoffVarII (thresholdRule 3 1) (fun _ => 2) (fun _ => 2))
      (coalitionProfile ({⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩} : Finset (Fin 3))) ∧
    HasStrategicEnforcement (payoffVarII (thresholdRule 3 1) (fun _ => 2) (fun _ => 5 / 2)) (zeroProfile 3) ∧
    (∃ μ, IsIRCP (payoffVarII (thresholdRule 3 1) (fun _ => 2) (fun _ => 5 / 2)) μ ∧
      execProb (thresholdRule 3 1) μ = 1) ∧
    HasAffineEnforcement (payoffVarII (thresholdRule 3 1) (fun _ => 2) (fun _ => 31 / 10)) (zeroProfile 3) :=
  nvSuite.2.2.1.2

theorem positive_nv4_four_step_dynamic_chain :
    fAct 1 (1 / 2) = 2 ∧
    fPass 2 1 (1 / 2) (4 / 5) = 18 / 7 ∧
    fPV 2 1 (1 / 2) (4 / 5) = 18 / 5 ∧
    fEnd 2 1 (1 / 2) (4 / 5) = 9 / 2 ∧
    fNoRev 1 (1 / 2) (4 / 5) = 6 :=
  nvSuite.2.2.2.1

theorem positive_nv5_mdp2_potential_shaping :
    mdpWitness2.Valid ∧
    (∀ π : HistPolicy (Fin 2) (Fin 2), π.Valid →
      discountedReturn mdpWitness2 π ⟨0, Nat.zero_lt_two⟩ (potentialShaping mdpWitness2 hWitness2) = 7 / 3) :=
  ⟨nvSuite.2.2.2.2.1, nvSuite.2.2.2.2.2.1⟩

/-! ### 3. Direct Specification-Lock Reproductions -/

example : FoundationSpec_Prop := foundationSpec
example : MainTheorem1_Prop := mainTheorem1
example : MainTheorem2_Prop := mainTheorem2
example : MainTheorem3_Prop := mainTheorem3
example : MainTheorem4_Prop := mainTheorem4
example : NVSuite_Prop := nvSuite
example :
    FoundationSpec_Prop ∧ MainTheorem1_Prop ∧ MainTheorem2_Prop ∧
    MainTheorem3_Prop ∧ MainTheorem4_Prop ∧ NVSuite_Prop :=
  collusionAuthMaster

end

end CollusionAuth.SpecChecks

#eval "SPECIFICATION_CHECKS_PASS"
