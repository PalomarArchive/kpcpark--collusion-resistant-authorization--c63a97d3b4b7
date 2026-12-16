module

public import CollusionAuth.Statement
public import CollusionAuth.AlgebraicFarkas
public import CollusionAuth.FoundationSpec
public import CollusionAuth.EtaCollusionCone
public import CollusionAuth.NonConvexStaking
public import CollusionAuth.MediatedEquilibria
public import CollusionAuth.DynamicMDP
public import CollusionAuth.Witnesses

/-!
# Auditable Collusion-Resistant Delegated Authorization:
# Imperfect-Transfer Cones, Non-Convex Staking Phase Transitions,
# and Mediated-Equilibrium Separation
## Module 8: Thin Master Assembly (`CollusionAuth/Master.lean`)

Thin master assembly importing all 8 preceding modules (`CollusionAuth.Statement`,
`CollusionAuth.AlgebraicFarkas`, `CollusionAuth.FoundationSpec`, `CollusionAuth.EtaCollusionCone`,
`CollusionAuth.NonConvexStaking`, `CollusionAuth.MediatedEquilibria`, `CollusionAuth.DynamicMDP`, and
`CollusionAuth.Witnesses`) and discharging all six top-level `: Prop` specifications exported by
`CollusionAuth/Statement.lean` (Module 0, Mathlib-only, proof-free) verbatim with
zero `sorry`, zero custom `axiom`, zero `native_decide`, zero private dependencies, and zero
`maxHeartbeats` overrides:

1. `foundationSpec : FoundationSpec_Prop` — Pure algebraic Fourier–Motzkin Strong Farkas
   duality (unconstrained and nonnegative) and exact recovery of Canonical Anchors A1
   (`Thm. 1`, `Thm. 5`), A2 (`Thm. 4.1`, `Thm. 4.5`, `Cor. 4.8`, `Cor. 4.9`, `Cor. B.1`),
   and A3 (`NE ⊆ MixedNE ⊆ CE ⊆ CCE ⊆ IRCP`, `Lem. 3.1`, `Lem. 4.1`).
2. `mainTheorem1 : MainTheorem1_Prop` — Exact bilateral transfer-matrix equivalence
   `HasEtaTransfer W x η ↔ 0 ≤ phiEta W x η ↔ ∀ θ ∈ {η, 1}^W, 0 ≤ ∑ θ_i x_i`, exact
   `(ε, η, p, s)`-collusion-soundness condition-number conical cover `IFF`, one-way
   `A2 Cor. 4.9` recovery at `ε = 0, η = 1`, reluctant-reviewer `1 / η` slashing
   amplification, and the universal 3-outcome Non-Monotonicity Paradox (`η⋆(N) = 2 / M`).
3. `mainTheorem2 : MainTheorem2_Prop` — All-winning equivalence on homogeneous `(n - k)`-of-`n`
   rules, universal min-total-stake lower bound `yStar n k η < ∑ y_i` (normalized &
   unnormalized), division/sqrt-free AM-GM lower bound, constructive `δ`-tight `r`-core
   realizability, seamless 3-regime phase transition with seam continuity, general proper
   monotone blocking-set bounds with strict `veto1_1of3` / `veto1_2of3` separation, and the
   universal Non-Convexity & Symmetrization-Destroys-Deterrence Theorem across all
   `η ∈ [0, (n - k - 1) / (n - 1))`.
4. `mainTheorem3 : MainTheorem3_Prop` — Unaudited hierarchy equivalence `IRCP = NE = VetoCover`
   (`A1 Prop. 6` extended to `IRCP`), infinitesimal `CCE` safety jump and `A3 Thm. 4.1`
   strategic enforcement for all `τ_i > 0`, pure = mixed = correlated maximin collapse,
   division-free `IRCP` cartel ceiling with constructive attainment, extortion cartel floor,
   and sharp `τ = x` pure-NE vs. `(n / (n - k))`-multiplier rotating-scapegoat separation
   with `A3 Thm. 3.1` affine enforcement.
5. `mainTheorem4 : MainTheorem4_Prop` — Non-terminal Bellman fixed-point uniqueness, exact
   4-step dynamic separation chain `fAct < fPass < fPV < fEnd` and `fPass < fNoRev` with
   algebraic `δ^w` convergence rate solving `A2 Sec. 7`, statewise all-winning discounted
   MDP `η`-collusion lifting (finite & infinite horizon), reward-space potential-shaping
   invariance, and 1-state 4-action MDP breakdown of `A1 Cor. 7` unanimity safety (`M > 2`).
6. `nvSuite : NVSuite_Prop` — Constructive rational extremal realizability and non-vacuity
   witness suite `NV1`–`NV5` across all four headline theorems.
7. `collusionAuthMaster` — Master conjunction of all six top-level specifications.
-/

namespace CollusionAuth

@[expose] public section

/-- **FoundationSpec:** Pure algebraic Fourier–Motzkin Strong Farkas duality and exact recovery
of Canonical Anchors A1, A2, and A3. -/
theorem foundationSpec : FoundationSpec_Prop :=
  foundationSpec_proved

/-- **Main Theorem 1:** Exact `η`-transfer bilateral equivalence, condition-number conical
cover `IFF` with endogenous stake duality, `1 / η` slashing amplification, and 3-outcome
Non-Monotonicity Paradox. -/
theorem mainTheorem1 : MainTheorem1_Prop :=
  mainTheorem1_proved

/-- **Main Theorem 2:** Exact min-total-stake `yStar`, seamless 3-regime phase transition,
general proper monotone minimal-vs-all separation, and universal non-convexity /
symmetrization-destroys-deterrence theorem. -/
theorem mainTheorem2 : MainTheorem2_Prop :=
  mainTheorem2_proved

/-- **Main Theorem 3:** Unaudited `IRCP = NE` equivalence, infinitesimal `CCE` safety jump,
maximin collapse, division-free `IRCP` cartel ceiling, extortion floor, and
`(n / (n - k))`-multiplier rotating-scapegoat separation. -/
theorem mainTheorem3 : MainTheorem3_Prop :=
  mainTheorem3_proved

/-- **Main Theorem 4a–4b:** Exact non-terminal 4-step dynamic separation chain with `δ^w`
rate, discounted MDP `η`-collusion lifting, potential-shaping invariance, and 1-state MDP
`A1 Cor. 7` unanimity breakdown. -/
theorem mainTheorem4 : MainTheorem4_Prop :=
  mainTheorem4_proved

/-- **Main Theorem 4c (`NV1`–`NV5`):** Constructive rational extremal realizability and
non-vacuity kernel witness suite across all four headline theorems. -/
theorem nvSuite : NVSuite_Prop :=
  nvSuite_proved

/-- **Master Conjunction:** All six top-level `: Prop` specifications from
`CollusionAuth/Statement.lean` discharged verbatim across Modules 0–7. -/
theorem collusionAuthMaster :
    FoundationSpec_Prop ∧
    MainTheorem1_Prop ∧
    MainTheorem2_Prop ∧
    MainTheorem3_Prop ∧
    MainTheorem4_Prop ∧
    NVSuite_Prop :=
  ⟨foundationSpec, mainTheorem1, mainTheorem2, mainTheorem3, mainTheorem4, nvSuite⟩

/-- Explicit universal `∀` summary projecting the headline `η`-collusion cover `IFF`,
universal non-convex symmetrization failure, `(n / (n - k))` rotating-scapegoat `IRCP`
multiplier, and 4-step dynamic separation chain. -/
theorem collusionAuth_universal_summary :
    (∀ (Ω A : Type) [Fintype Ω] [Fintype A] (n : ℕ)
        (devs : A → Ω → ℝ) (uP : Ω → ℝ) (u : Fin n → Ω → ℝ)
        (W : Finset (Fin n)) (ε η p : ℝ) (s : Fin n → ℝ),
      W.Nonempty → 0 ≤ ε → 0 ≤ η → η ≤ 1 → 0 ≤ p → (∀ i ∈ W, 0 ≤ s i) →
      (EtaCollusionSound devs uP u W ε η p s ↔ HasEtaCover devs uP u W ε η p s)) ∧
    (∀ (n k : ℕ) (η : ℝ),
      2 ≤ n → k ≤ n - 2 → 0 ≤ η → η ≤ 1 →
      η * ((n - 1 : ℕ) : ℝ) < ((n - k - 1 : ℕ) : ℝ) →
      ∃ y ybar : Fin n → ℝ,
        (∀ i, 0 ≤ y i) ∧
        (∀ π : Equiv.Perm (Fin n),
          StrictlyDetersAllWinning (thresholdRule n k) (fun i => y (π i)) η) ∧
        IsPermSymAvg y ybar ∧
        (∀ i, ybar i < 1) ∧
        ∀ W : Finset (Fin n), thresholdRule n k W →
          0 ≤ phiEta W (fun i => 1 - ybar i) η ∧
          HasEtaTransfer W (fun i => 1 - ybar i) η ∧
          (0 < η → 0 < phiEta W (fun i => 1 - ybar i) η)) ∧
    (∀ (n k : ℕ) (xv tv : ℝ),
      1 ≤ k → k + 2 ≤ n → 0 < xv → 0 ≤ tv →
      ((∀ μ, IsIRCP (payoffVarII (thresholdRule n k) (fun _ => xv) (fun _ => tv)) μ →
          μ = pointMass (zeroProfile n)) ↔ (n : ℝ) * xv < ((n - k : ℕ) : ℝ) * tv)) ∧
    (∀ (w : ℕ) (v p δ : ℝ),
      2 ≤ w → 0 < v → 0 < p → p < 1 → 0 < δ → δ < 1 →
      fAct v p < fPass w v p δ ∧
      fPass w v p δ < fPV w v p δ ∧
      fPV w v p δ < fEnd w v p δ ∧
      fPass w v p δ < fNoRev v p δ ∧
      (1 - (δ * (1 - p)) ^ w) * (fNoRev v p δ - fPass w v p δ) =
        (δ ^ w - (δ * (1 - p)) ^ w) * fNoRev v p δ ∧
      fNoRev v p δ - fPass w v p δ ≤ δ ^ w * fNoRev v p δ) :=
  ⟨mainTheorem1.2.1,
   mainTheorem2.2.2.2.2.2.2.2.2.2.2,
   fun n k xv tv hk hn hxv htv => (mainTheorem3.2.2.2.2.2 n k xv tv hk hn hxv htv).2.2.2.2.2,
   mainTheorem4.2.2.1⟩

end

end CollusionAuth
