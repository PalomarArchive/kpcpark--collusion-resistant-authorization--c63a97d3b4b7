module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Auditable Collusion-Resistant Delegated Authorization:
# Imperfect-Transfer Cones, Non-Convex Staking Phase Transitions,
# and Mediated-Equilibrium Separation
## Module 0: Proof-Free Formal Specification (`CollusionAuth/Statement.lean`)

This proof-free specification module isolates every mathematical definition,
free model parameter `(η, p, w)`, canonical anchor recovery (`FoundationSpec_Prop`),
headline `∀` theorem specification (`MainTheorem1_Prop`–`MainTheorem4_Prop`), and
constructive rational extremal witness suite (`NVSuite_Prop`) for auditable collusion-resistant delegated authorization:

- **Main Theorem 1:** Exact bilateral transfer-matrix equivalence
  `HasEtaTransfer W x η ↔ phiEta W x η ≥ 0 ↔ ∀ θ ∈ {η, 1}^W, ∑ θ_i x_i ≥ 0`,
  exact finite algebraic Fourier–Motzkin `IFF` characterization of
  `(ε, η, p, s)`-collusion-soundness via condition-number-bounded conical covers
  (`η Λ ≤ λ_i ≤ Λ`), one-way `A2 Cor. 4.9` covering recovery, reluctant-reviewer
  `1 / η` slashing amplification, and the universal 3-outcome lottery
  Non-Monotonicity Paradox (`η⋆(N) = 2 / M → 0`).
- **Main Theorem 2:** Exact min-total-stake characterization `yStar n k η` and
  all-winning equivalence for homogeneous `(n - k)`-of-`n` rules, continuous
  division/sqrt-free AM-GM lower bound, constructive `δ`-tight `r`-core hostage
  profiles, seamless 3-regime phase transition across `η = 2 / (k m + 2)` and
  `η = (m - 1) / (n - 1)`, general proper monotone all-winning vs. minimal-only
  bounds with strict separation on `veto1_1of3` and `veto1_2of3`, and the
  universal Non-Convexity & Symmetrization-Destroys-Deterrence Theorem across
  all `η ∈ [0, (n - k - 1) / (n - 1))`.
- **Main Theorem 3:** Mediated delegation hierarchy `NE ⊆ CE ⊆ CCE ⊆ IRCP` under
  Execution-Triggered (`Variant I`) and Unconditional (`Variant II`) accountable
  auditing: unaudited `IRCP = NE` equivalence extending `A1 Prop. 6`, infinitesimal
  `CCE` safety jump and `A3 Thm. 4.1` strategic enforcement for all `τ_i > 0`,
  exact pure = mixed = correlated maximin collapse, division-free `q_IRCP⋆` LP
  characterization with attainment, the Extortion Cartel floor, and the sharp
  `τ = x` pure-NE vs. `(n / (n - k))`-multiplier Rotating-Scapegoat Cartel with
  `A3 Thm. 3.1` affine enforcement.
- **Main Theorem 4:** Exact non-terminal Bellman 4-step dynamic separation chain
  `fAct < fPass < fPV < fEnd` and `fPass < fNoRev` with `δ^w` convergence rate
  solving `A2 Sec. 7`, statewise all-winning discounted MDP `η`-collusion lifting
  and reward-space potential-shaping invariance, 1-state 4-action MDP breakdown
  of `A1 Cor. 7` unanimity safety for `M > 2`, and the constructive rational
  extremal witness suite `NV1`–`NV5`.

It uses **Mathlib-only imports** and contains **zero** local imports and **zero**
proofs (`theorem` / `lemma` / `example` / `by` count = `0`), verified via
`scripts/check_axioms.lean` (Tier 0 standalone `.olean` isolation). Every top-level `: Prop`
specification is proved verbatim in `CollusionAuth/Master.lean`.

### Canonical Anchors (`Citation & Convention Sheet`)

- **A1:** Natalie Collina, Surbhi Goel, Aaron Roth, Sikata Bela Sengupta,
  *"Delegating Authorization to Misaligned Agents: Coalitional Alignment and Safe Control"*
  (`arXiv:2609.15803v2`, 11 Nov 2026, 60 pp., `sha256[:16] = e02a21d210c9239c`;
  `Def. 2.1–2.9`, `Thm. 1`, `Thm. 2`, `Thm. 3`, `Cor. 7`, `Prop. 3`, `Thm. 5`,
  `Def. B.1`, `Thm. 6`, `Prop. 6`).
- **A2:** Tingyi Lin, Shawn Yu, Ruoran Lai, Huanxi Zhang,
  *"When One Leak Pays Forever: Context Binding and the Price of Deterring Collusion"*,
  NeurIPS 2026 (`arXiv:2609.36667v2`, 13 Oct 2026, 25 pp., `sha256[:16] = 5aa2ea166c084c67`;
  `Def. 3.1–3.7`, `Thm. 4.1`, `Thm. 4.5`, `Cor. 4.7–4.9`, `Sec. 7–8`, `Cor. B.1`).
- **A3:** Fedor Sandomirskiy, Ben Wincelberg,
  *"Delegation in Strategic Environments and Equilibrium Uniqueness"*
  (`arXiv:2602.21470v1`, 25 Feb 2026, 43 pp., `sha256[:16] = fddc2307ea52b3e4`;
  `Sec. 2`, `Def. 3.1`, `Lem. 3.1`, `Thm. 3.1`, `Lem. 4.1`, `Thm. 4.1`, Eq. `(4.1)`).

### Classical Attribution & Explicitly Preserved Open Boundaries

- **Classical foundations (credited, isolated in `FoundationSpec_Prop`):**
  Farkas (1902) / Fourier–Motzkin algebraic elimination, Becker (1968),
  Aumann (1959, 1974), Hannan (1957) / Moulin–Vial (1978), Myerson (1991 Ch. 6),
  Kakade–Langford (2002), Ng–Harada–Russell (1999), and the base theorems of A1, A2, A3.
- **Preserved Open Boundaries (5):**
  1. Exact min-total-stake characterization for arbitrary asymmetric weighted rules and
     heterogeneous signed gains `x_i` under `η ∈ (0, 1)` beyond blocking-set upper bounds.
  2. Unified `(η, IRCP)` transferable-mediator cartels combining imperfect side transfers
     with mediated punishment threats.
  3. Multi-principal or endogenous-budget dynamic tracing with partial transfer observability.
  4. Continuous-action / nonlinear risk-averse utility extensions.
  5. Cryptographic instantiation of accountable slashing and tracing probability `p`.
-/

namespace CollusionAuth

@[expose] public section

open Finset
open scoped Classical

set_option genInjectivity false
set_option genSizeOfSpec false

/-! ### 1. Algebraic Linear Systems, Finite Distributions & Monotone Authorization Rules -/

/-- Feasibility of a finite linear inequality system `A x ≤ b` over `ℝ^n`. -/
def LinearSysFeasible {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : Prop :=
  ∃ x : Fin n → ℝ, ∀ i : Fin m, ∑ j : Fin n, A i j * x j ≤ b i

/-- Algebraic Farkas refutation certificate `y ≥ 0`, `Aᵀ y = 0`, `bᵀ y < 0`. -/
def FarkasRefuted {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : Prop :=
  ∃ y : Fin m → ℝ,
    (∀ i : Fin m, 0 ≤ y i) ∧
    (∀ j : Fin n, ∑ i : Fin m, y i * A i j = 0) ∧
    ∑ i : Fin m, y i * b i < 0

/-- Feasibility of a nonnegative-variable linear system `A x ≤ b, x ≥ 0`. -/
def NonnegSysFeasible {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : Prop :=
  ∃ x : Fin n → ℝ,
    (∀ j : Fin n, 0 ≤ x j) ∧
    (∀ i : Fin m, ∑ j : Fin n, A i j * x j ≤ b i)

/-- Farkas refutation certificate for a nonnegative-variable system `A x ≤ b, x ≥ 0`. -/
def NonnegFarkasRefuted {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : Prop :=
  ∃ y : Fin m → ℝ,
    (∀ i : Fin m, 0 ≤ y i) ∧
    (∀ j : Fin n, 0 ≤ ∑ i : Fin m, y i * A i j) ∧
    ∑ i : Fin m, y i * b i < 0

/-- A finite probability mass function on a finite type `α`. -/
def IsPMF {α : Type} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ a : α, 0 ≤ μ a) ∧ ∑ a : α, μ a = 1

/-- Point-mass distribution `δ_{a0}` on a finite type. -/
def pointMass {α : Type} [DecidableEq α] (a0 : α) : α → ℝ :=
  fun a => if a = a0 then 1 else 0

/-- Euclidean inner product on a finite outcome space `Ω`. -/
def dot {Ω : Type} [Fintype Ω] (u d : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, u ω * d ω

/-- Deviation polytope `D = conv({0} ∪ {devs a})` (`A1 Def. 2.2`). -/
def InDevPolytope {Ω A : Type} [Fintype A] (devs : A → Ω → ℝ) (d : Ω → ℝ) : Prop :=
  ∃ α : A → ℝ,
    (∀ a : A, 0 ≤ α a) ∧
    (∑ a : A, α a) ≤ 1 ∧
    ∀ ω : Ω, d ω = ∑ a : A, α a * devs a ω

/-- Conical hull `C = cone({devs a})` of finitely many action deviations. -/
def InDevCone {Ω A : Type} [Fintype A] (devs : A → Ω → ℝ) (d : Ω → ℝ) : Prop :=
  ∃ α : A → ℝ, (∀ a : A, 0 ≤ α a) ∧ ∀ ω : Ω, d ω = ∑ a : A, α a * devs a ω

/-- Approximate negative polar `v ∈ R^-_ε(D)`, i.e. `⟨v, d_a⟩ ≥ -ε` for all generator actions `a`. -/
def InApproxPolar {Ω A : Type} [Fintype Ω] (devs : A → Ω → ℝ) (ε : ℝ) (v : Ω → ℝ) : Prop :=
  ∀ a : A, -ε ≤ dot v (devs a)

/-- Monotonicity of a coalitional authorization / access structure (`A1 Def. 2.4`, `A2 Def. 3.1`). -/
def IsMonotoneRule {n : ℕ} (Wrule : Finset (Fin n) → Prop) : Prop :=
  ∀ S T : Finset (Fin n), S ⊆ T → Wrule S → Wrule T

/-- Proper monotone authorization rule: monotone, `∅ ∉ W`, and `N ∈ W`. -/
def IsProperMonotoneRule {n : ℕ} (Wrule : Finset (Fin n) → Prop) : Prop :=
  IsMonotoneRule Wrule ∧ ¬ Wrule ∅ ∧ Wrule Finset.univ

/-- Non-dictatorial rule: no singleton coalition `{i}` is winning. -/
def IsNonDictatorial {n : ℕ} (Wrule : Finset (Fin n) → Prop) : Prop :=
  ∀ i : Fin n, ¬ Wrule {i}

/-- Minimal winning coalition `W ∈ M(Wrule)`. -/
def IsMinimalWinning {n : ℕ} (Wrule : Finset (Fin n) → Prop) (W : Finset (Fin n)) : Prop :=
  Wrule W ∧ ∀ W' : Finset (Fin n), W' ⊂ W → ¬ Wrule W'

/-- Blocking set `B ∈ B(Wrule)`: intersects every winning coalition. -/
def IsBlockingSet {n : ℕ} (Wrule : Finset (Fin n) → Prop) (B : Finset (Fin n)) : Prop :=
  ∀ W : Finset (Fin n), Wrule W → (B ∩ W).Nonempty

/-- Veto reviewer `i ∈ V(Wrule)`: removing `i` from the grand coalition breaks winning. -/
def IsVetoPlayer {n : ℕ} (Wrule : Finset (Fin n) → Prop) (i : Fin n) : Prop :=
  ¬ Wrule (Finset.univ.erase i)

/-- Veto set `V(Wrule)` as a finite subset of `Fin n`. -/
noncomputable def vetoSet {n : ℕ} (Wrule : Finset (Fin n) → Prop) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ¬ Wrule (Finset.univ.erase i))

/-- Symmetric `k`-tolerant `(n - k)`-out-of-`n` committee authorization rule. -/
def thresholdRule (n k : ℕ) : Finset (Fin n) → Prop :=
  fun S => n - k ≤ S.card

/-- Concrete 4-reviewer weighted veto rule `veto1_1of3`: weights `(3, 1, 1, 1)`, quota `4` (`M = 2`). -/
def veto1Of3Rule : Finset (Fin 4) → Prop :=
  fun S => 4 ≤ ∑ i ∈ S, (if i.val = 0 then (3 : ℕ) else 1)

/-- Concrete 4-reviewer weighted veto rule `veto1_2of3`: weights `(3, 1, 1, 1)`, quota `5` (`M = 3`). -/
def veto2Of3Rule : Finset (Fin 4) → Prop :=
  fun S => 5 ≤ ∑ i ∈ S, (if i.val = 0 then (3 : ℕ) else 1)

/-! ### 2. Main Theorem 1 Objects: `η`-Transfers, Conical Condition-Number Covers & 3-Outcome Paradox -/

/-- Bilateral `η`-transfer feasibility on coalition `W`: nonnegative zero-diagonal transfer
matrix `T` delivering `η` units received per `1` unit paid so every member nets `≥ 0`. -/
def HasEtaTransfer {n : ℕ} (W : Finset (Fin n)) (x : Fin n → ℝ) (η : ℝ) : Prop :=
  ∃ T : Fin n → Fin n → ℝ,
    (∀ i j : Fin n, 0 ≤ T i j) ∧
    (∀ i : Fin n, T i i = 0) ∧
    ∀ i ∈ W, 0 ≤ x i - (∑ j ∈ W, T i j) + η * (∑ j ∈ W, T j i)

/-- Concave piecewise-linear `η`-transfer potential `Φ_η(W, x) = ∑_{i ∈ W} min(η x_i, x_i)`. -/
def phiEta {n : ℕ} (W : Finset (Fin n)) (x : Fin n → ℝ) (η : ℝ) : ℝ :=
  ∑ i ∈ W, min (η * x i) (x i)

/-- Coalition `W` is `(ε, η, p, s)`-collusion-sound on `D = conv({0} ∪ {devs a})`. -/
def EtaCollusionSound {Ω A : Type} [Fintype Ω] [Fintype A] {n : ℕ}
    (devs : A → Ω → ℝ) (uP : Ω → ℝ) (u : Fin n → Ω → ℝ)
    (W : Finset (Fin n)) (ε η p : ℝ) (s : Fin n → ℝ) : Prop :=
  ∀ d : Ω → ℝ,
    InDevPolytope devs d →
    HasEtaTransfer W (fun i => dot (u i) d - p * s i) η →
    -ε ≤ dot uP d

/-- Condition-number-bounded conical cover `η Λ ≤ λ_i ≤ Λ` with stake-adjusted polar slack. -/
def HasEtaCover {Ω A : Type} [Fintype Ω] {n : ℕ}
    (devs : A → Ω → ℝ) (uP : Ω → ℝ) (u : Fin n → Ω → ℝ)
    (W : Finset (Fin n)) (ε η p : ℝ) (s : Fin n → ℝ) : Prop :=
  ∃ (Λ : ℝ) (lam : Fin n → ℝ),
    0 ≤ Λ ∧
    (∀ i ∈ W, η * Λ ≤ lam i ∧ lam i ≤ Λ) ∧
    InApproxPolar devs (ε + p * ∑ i ∈ W, lam i * s i)
      (fun ω => uP ω - ∑ i ∈ W, lam i * u i ω)

/-- Concrete 3-outcome baseline lottery `μ_0 = (1/3, 1/3, 1/3)` (`A1 Def. 2.1`). -/
noncomputable def baselineLottery3 : Fin 3 → ℝ :=
  fun _ => (1 : ℝ) / 3

/-- Pure non-baseline lottery deviations `d_a = e_a - μ_0` on `Ω = Fin 3`. -/
noncomputable def pureDev3 (a ω : Fin 3) : ℝ :=
  (if ω = a then (1 : ℝ) else 0) - baselineLottery3 ω

/-- Principal utility `u_P = (1, 0, 0)` on `Ω = Fin 3`. -/
def uPParadox : Fin 3 → ℝ :=
  fun ω => if ω.val = 0 then 1 else 0

/-- Reviewer 1 utility `u_1 = (1, 1, -1)` on `Ω = Fin 3`. -/
def u1Paradox : Fin 3 → ℝ :=
  fun ω => if ω.val = 2 then -1 else 1

/-- Reviewer 2 utility `u_2 = (1, -1, 1)` on `Ω = Fin 3`. -/
def u2Paradox : Fin 3 → ℝ :=
  fun ω => if ω.val = 1 then -1 else 1

/-- Reviewer 3 misaligned utility `u_3(M) = (-M, 0, 0)` on `Ω = Fin 3`. -/
def u3Paradox (M : ℝ) : Fin 3 → ℝ :=
  fun ω => if ω.val = 0 then -M else 0

/-- Combined 3-reviewer panel `(u_1, u_2, u_3(M))` on `Ω = Fin 3`. -/
def uPanel3 (M : ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  if i.val = 0 then u1Paradox
  else if i.val = 1 then u2Paradox
  else u3Paradox M

/-- Concrete harmful lottery deviation `d_dev = (1/2) d_1 + (1/2) d_2 = (-1/3, 1/6, 1/6)`. -/
noncomputable def dDevParadox : Fin 3 → ℝ :=
  fun ω => (1 / 2 : ℝ) * pureDev3 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ω +
           (1 / 2 : ℝ) * pureDev3 ⟨2, Nat.lt_succ_self 2⟩ ω

/-! ### 3. Main Theorem 2 Objects: Imperfect-Transfer Staking & 3-Regime Core Cost -/

/-- Strict deterrence of coalition `W` at normalized stake profile `y` (`Φ_η(W, 1 - y) < 0`). -/
def StrictlyDetersCoalition {n : ℕ} (W : Finset (Fin n)) (y : Fin n → ℝ) (η : ℝ) : Prop :=
  phiEta W (fun i => 1 - y i) η < 0

/-- Strict deterrence of every winning coalition `W ∈ Wrule` at normalized stakes `y`. -/
def StrictlyDetersAllWinning {n : ℕ} (Wrule : Finset (Fin n) → Prop)
    (y : Fin n → ℝ) (η : ℝ) : Prop :=
  ∀ W : Finset (Fin n), Wrule W → StrictlyDetersCoalition W y η

/-- Strict deterrence of every minimal winning coalition `W ∈ M(Wrule)` at normalized stakes `y`. -/
def StrictlyDetersMinimalWinning {n : ℕ} (Wrule : Finset (Fin n) → Prop)
    (y : Fin n → ℝ) (η : ℝ) : Prop :=
  ∀ W : Finset (Fin n), IsMinimalWinning Wrule W → StrictlyDetersCoalition W y η

/-- Unnormalized strict deterrence for homogeneous per-reviewer gain `v > 0` and audit prob `p > 0`. -/
def UnnormStrictlyDeters {n : ℕ} (W : Finset (Fin n))
    (v p : ℝ) (s : Fin n → ℝ) (η : ℝ) : Prop :=
  phiEta W (fun i => v - p * s i) η < 0

/-- Core-size objective `f_{n,k,η}(r) = (1 - η) r + η k (n - k) / r + k + η (n - 2k)`. -/
noncomputable def fCore (n k r : ℕ) (η : ℝ) : ℝ :=
  (1 - η) * (r : ℝ) +
    (η * (k : ℝ) * ((n - k : ℕ) : ℝ)) / (r : ℝ) +
    (k : ℝ) + η * (((n - k : ℕ) : ℝ) - (k : ℝ))

/-- Proof-free structural minimum of `fCore n k r η` over `r ∈ {1, ..., m}`. -/
noncomputable def minCoreAux (n k : ℕ) (η : ℝ) : ℕ → ℝ
  | 0 => fCore n k 1 η
  | 1 => fCore n k 1 η
  | r + 2 => min (minCoreAux n k η (r + 1)) (fCore n k (r + 2) η)

/-- Optimal normalized total stake `Y⋆(n, k, η) = min_{1 ≤ r ≤ n - k} f_{n,k,η}(r)`. -/
noncomputable def yStar (n k : ℕ) (η : ℝ) : ℝ :=
  minCoreAux n k η (n - k)

/-- Constructive `δ`-tight `r`-core hostage profile: `k + r` staked reviewers, `n - k - r` unstaked. -/
noncomputable def rCoreProfile (n k r : ℕ) (η δ : ℝ) : Fin n → ℝ :=
  fun i =>
    if i.val < k + r then
      1 + (η * ((n - k - r : ℕ) : ℝ) + δ) / (r : ℝ)
    else
      0

/-- Blocking-set all-winning hostage profile `1 + η (n - |B|) + δ` on `B` and `0` off `B`. -/
def blockingAllProfile {n : ℕ} (B : Finset (Fin n)) (η δ : ℝ) : Fin n → ℝ :=
  fun i => if i ∈ B then 1 + η * ((n - B.card : ℕ) : ℝ) + δ else 0

/-- Blocking-set minimal-only hostage profile `1 + η (M - 1) + δ` on `B` and `0` off `B`. -/
def blockingMinProfile {n : ℕ} (B : Finset (Fin n)) (M : ℕ) (η δ : ℝ) : Fin n → ℝ :=
  fun i => if i ∈ B then 1 + η * ((M - 1 : ℕ) : ℝ) + δ else 0

/-- Exact `S_n`-symmetrized convex average predicate (division-free). -/
def IsPermSymAvg {n : ℕ} (y ybar : Fin n → ℝ) : Prop :=
  ∀ i : Fin n,
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ybar i =
      ∑ π : Equiv.Perm (Fin n), y (π i)

/-! ### 4. Main Theorem 3 Objects: Voting Games, Equilibrium Hierarchy & A3 Enforcement -/

/-- Binary approval voting profile `a ∈ {0, 1}^n` (`true` = approve, `false` = reject). -/
abbrev VoteProfile (n : ℕ) := Fin n → Bool

/-- Set of approving reviewers `S(a) = {i : a_i = true}`. -/
def approveSet {n : ℕ} (a : VoteProfile n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a i = true)

/-- All-reject profile `0 = (false, ..., false)`. -/
def zeroProfile (n : ℕ) : VoteProfile n :=
  fun _ => false

/-- Indicator profile `1_W` approving exactly on coalition `W`. -/
def coalitionProfile {n : ℕ} (W : Finset (Fin n)) : VoteProfile n :=
  fun i => decide (i ∈ W)

/-- Variant I (Execution-Triggered Accountable Audit): `1[S(a) ∈ W] * (x_i - τ_i a_i)`. -/
noncomputable def payoffVarI {n : ℕ} (Wrule : Finset (Fin n) → Prop)
    (x τ : Fin n → ℝ) (a : VoteProfile n) (i : Fin n) : ℝ :=
  if Wrule (approveSet a) then x i - (if a i then τ i else 0) else 0

/-- Variant II (Unconditional Accountable Vote-Audit): `1[S(a) ∈ W] * x_i - τ_i a_i`. -/
noncomputable def payoffVarII {n : ℕ} (Wrule : Finset (Fin n) → Prop)
    (x τ : Fin n → ℝ) (a : VoteProfile n) (i : Fin n) : ℝ :=
  (if Wrule (approveSet a) then x i else 0) - (if a i then τ i else 0)

/-- Expected payoff of player `i` under correlated profile distribution `μ`. -/
def expPayoff {n : ℕ} (U : VoteProfile n → Fin n → ℝ)
    (μ : VoteProfile n → ℝ) (i : Fin n) : ℝ :=
  ∑ a : VoteProfile n, μ a * U a i

/-- Execution probability `Pr_μ[S(a) ∈ Wrule]` under profile distribution `μ`. -/
noncomputable def execProb {n : ℕ} (Wrule : Finset (Fin n) → Prop)
    (μ : VoteProfile n → ℝ) : ℝ :=
  ∑ a : VoteProfile n, if Wrule (approveSet a) then μ a else 0

/-- Pure Nash equilibrium (`NE`). -/
def IsPureNE {n : ℕ} (U : VoteProfile n → Fin n → ℝ) (a : VoteProfile n) : Prop :=
  ∀ (i : Fin n) (b : Bool), U (Function.update a i b) i ≤ U a i

/-- Independent product distribution over `VoteProfile n`. -/
def IsProductDist {n : ℕ} (μ : VoteProfile n → ℝ) : Prop :=
  ∃ σ : Fin n → Bool → ℝ,
    (∀ i : Fin n, IsPMF (σ i)) ∧
    ∀ a : VoteProfile n, μ a = ∏ i : Fin n, σ i (a i)

/-- Mixed Nash equilibrium (`MixedNE`). -/
def IsMixedNE {n : ℕ} (U : VoteProfile n → Fin n → ℝ) (μ : VoteProfile n → ℝ) : Prop :=
  IsPMF μ ∧ IsProductDist μ ∧
  ∀ (i : Fin n) (b : Bool),
    ∑ a : VoteProfile n, μ a * U (Function.update a i b) i ≤ expPayoff U μ i

/-- Correlated equilibrium (`CE`, Aumann 1974). -/
def IsCE {n : ℕ} (U : VoteProfile n → Fin n → ℝ) (μ : VoteProfile n → ℝ) : Prop :=
  IsPMF μ ∧
  ∀ (i : Fin n) (bRec bDev : Bool),
    (∑ a : VoteProfile n, if a i = bRec then μ a * U (Function.update a i bDev) i else 0) ≤
      (∑ a : VoteProfile n, if a i = bRec then μ a * U a i else 0)

/-- Coarse correlated equilibrium (`CCE`, Hannan 1957 / Moulin–Vial 1978). -/
def IsCCE {n : ℕ} (U : VoteProfile n → Fin n → ℝ) (μ : VoteProfile n → ℝ) : Prop :=
  IsPMF μ ∧
  ∀ (i : Fin n) (b : Bool),
    ∑ a : VoteProfile n, μ a * U (Function.update a i b) i ≤ expPayoff U μ i

/-- Pure maximin guarantee predicate for player `i`. -/
def IsPureGuaranteed {n : ℕ} (U : VoteProfile n → Fin n → ℝ) (i : Fin n) (v : ℝ) : Prop :=
  ∃ b : Bool, ∀ a : VoteProfile n, v ≤ U (Function.update a i b) i

/-- Mixed maximin guarantee predicate for player `i`. -/
def IsMixedGuaranteed {n : ℕ} (U : VoteProfile n → Fin n → ℝ) (i : Fin n) (v : ℝ) : Prop :=
  ∃ σi : Bool → ℝ, IsPMF σi ∧
    ∀ a : VoteProfile n, v ≤ ∑ b : Bool, σi b * U (Function.update a i b) i

/-- Correlated minmax upper-bound predicate for player `i`. -/
def IsCorrMinmaxBound {n : ℕ} (U : VoteProfile n → Fin n → ℝ) (i : Fin n) (v : ℝ) : Prop :=
  ∃ ν : VoteProfile n → ℝ, IsPMF ν ∧
    ∀ b : Bool, ∑ a : VoteProfile n, ν a * U (Function.update a i b) i ≤ v

/-- Individually rational correlated profile (`IRCP`, Myerson 1991 / `A3 Sec. 2`). -/
def IsIRCP {n : ℕ} (U : VoteProfile n → Fin n → ℝ) (μ : VoteProfile n → ℝ) : Prop :=
  IsPMF μ ∧
  ∀ (i : Fin n) (v : ℝ), IsMixedGuaranteed U i v → v ≤ expPayoff U μ i

/-- Exact reservation payoff `v_i` for non-dictatorial proper monotone voting games. -/
noncomputable def reservationVal {n : ℕ} (Wrule : Finset (Fin n) → Prop)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if ¬ IsVetoPlayer Wrule i ∧ x i < 0 then x i else 0

/-- Affine equivalence to an enforcement game (`A3 Def. 3.1`, `Lem. 3.1`, `Thm. 3.1`). -/
def HasAffineEnforcement {n : ℕ} (U : VoteProfile n → Fin n → ℝ)
    (aStar : VoteProfile n) : Prop :=
  (∀ i : Fin n, IsPureGuaranteed U i (U aStar i)) ∧
  ∃ w : Fin n → ℝ,
    (∀ i : Fin n, 0 < w i) ∧
    ∀ a : VoteProfile n, a ≠ aStar →
      ∑ i : Fin n, w i * U a i < ∑ i : Fin n, w i * U aStar i

/-- Strategic equivalence to an enforcement game (`A3 Thm. 4.1`, Eq. `(4.1)`, `Lem. 4.1`). -/
def HasStrategicEnforcement {n : ℕ} (U : VoteProfile n → Fin n → ℝ)
    (aStar : VoteProfile n) : Prop :=
  ∃ w : Fin n → ℝ,
    (∀ i : Fin n, 0 < w i) ∧
    ∀ a : VoteProfile n, a ≠ aStar →
      ∑ i : Fin n, w i * (U a i - U (Function.update a i (aStar i)) i) < 0

/-- Division-free `IRCP` cartel feasibility predicate at scalar `t ≥ 0` over minimal winning coalitions. -/
def CartelFeasible {n : ℕ} (Wrule : Finset (Fin n) → Prop)
    (x τ : Fin n → ℝ) (t : ℝ) : Prop :=
  0 ≤ t ∧
  (∀ i : Fin n, IsVetoPlayer Wrule i → 0 ≤ x i) ∧
  ∃ π : Finset (Fin n) → ℝ,
    (∀ W : Finset (Fin n), 0 ≤ π W) ∧
    (∀ W : Finset (Fin n), ¬ IsMinimalWinning Wrule W → π W = 0) ∧
    (∑ W : Finset (Fin n), π W = 1) ∧
    (∀ i : Fin n, 0 ≤ x i →
      τ i * (∑ W : Finset (Fin n), if i ∈ W then π W else 0) ≤ x i) ∧
    (∀ i : Fin n, ¬ IsVetoPlayer Wrule i → x i < 0 →
      τ i * (∑ W : Finset (Fin n), if i ∈ W then π W else 0) ≤ t * (-x i))

/-! ### 5. Main Theorem 4 Objects: Non-Terminal Dynamic Chain, Finite MDPs & Concrete Witnesses -/

/-- Division-free finite geometric sum `A(w, δ) = ∑_{j=0}^{w-1} δ^j`. -/
def geomSumA (w : ℕ) (δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range w, δ ^ j

/-- Division-free surviving geometric sum `B(w, p, δ) = ∑_{j=0}^{w-1} (δ(1 - p))^j`. -/
def geomSumB (w : ℕ) (p δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range w, (δ * (1 - p)) ^ j

/-- Non-terminal re-entry Bellman fixed-point equation `V = max(0, G - K + ρ V)`. -/
def IsBellmanFixedPoint (G K ρ V : ℝ) : Prop :=
  V = max 0 (G - K + ρ * V)

/-- Regime 1 (Active Per-Round Revocation-on-Trace): `F_act⋆ = v / p`. -/
noncomputable def fAct (v p : ℝ) : ℝ :=
  v / p

/-- Regime 2 (Passive Geometric Tracing, `A2 Cor. B.1`): `F_pass⋆(w) = (v / p) (A / B)`. -/
noncomputable def fPass (w : ℕ) (v p δ : ℝ) : ℝ :=
  (v / p) * (geomSumA w δ / geomSumB w p δ)

/-- Regime 3a (PV-Escrowed Single-Audit Window): `F_pv⋆(w) = (v / p) A(w, δ)`. -/
noncomputable def fPV (w : ℕ) (v p δ : ℝ) : ℝ :=
  (v / p) * geomSumA w δ

/-- Regime 3b (Discounted Epoch-End Audit Window): `F_end⋆(w) = (v / p) (A / δ^{w-1})`. -/
noncomputable def fEnd (w : ℕ) (v p δ : ℝ) : ℝ :=
  (v / p) * (geomSumA w δ / δ ^ (w - 1))

/-- Regime 4 (Non-Revocable One-Time Bond, `A2 Sec. 7`): `F_no-rev⋆ = (v/p)((1 - δ(1-p))/(1 - δ))`. -/
noncomputable def fNoRev (v p δ : ℝ) : ℝ :=
  (v / p) * ((1 - δ * (1 - p)) / (1 - δ))

/-- Finite discrete discounted Markov Decision Process `(S, A, P, δ)`. -/
structure FiniteMDP (S A : Type) where
  P : S → A → S → ℝ
  δ : ℝ

/-- Validity of a finite discounted MDP: `δ ∈ [0, 1)` and stochastic transitions `P s a`. -/
def FiniteMDP.Valid {S A : Type} [Fintype S] (mdp : FiniteMDP S A) : Prop :=
  0 ≤ mdp.δ ∧ mdp.δ < 1 ∧ ∀ (s : S) (a : A), IsPMF (mdp.P s a)

/-- History-adaptive randomized policy mapping `(t, h_t, s_t)` to a distribution on `A`. -/
abbrev HistPolicy (S A : Type) := (t : ℕ) → (Fin t → S × A) → S → A → ℝ

/-- Validity of a history-adaptive randomized policy. -/
def HistPolicy.Valid {S A : Type} [Fintype A] (π : HistPolicy S A) : Prop :=
  ∀ (t : ℕ) (h : Fin t → S × A) (s : S), IsPMF (π t h s)

/-- Stationary Markov randomized policy `S → Δ(A)`. -/
abbrev MarkovPolicy (S A : Type) := S → A → ℝ

/-- Validity of a stationary Markov policy. -/
def MarkovPolicy.Valid {S A : Type} [Fintype A] (π0 : MarkovPolicy S A) : Prop :=
  ∀ s : S, IsPMF (π0 s)

/-- Embedding of a stationary Markov policy as a history-adaptive policy. -/
def markovToHist {S A : Type} (π0 : MarkovPolicy S A) : HistPolicy S A :=
  fun _ _ s a => π0 s a

/-- Exact probability of realizing trajectory `h : Fin t → S × A` ending at state `s`. -/
def trajProb {S A : Type} [DecidableEq S] (mdp : FiniteMDP S A) (π : HistPolicy S A)
    (s0 : S) : (t : ℕ) → (Fin t → S × A) → S → ℝ
  | 0, _, s => if s = s0 then 1 else 0
  | t + 1, h, s' =>
      trajProb mdp π s0 t (Fin.init h) (h (Fin.last t)).1 *
        π t (Fin.init h) (h (Fin.last t)).1 (h (Fin.last t)).2 *
        mdp.P (h (Fin.last t)).1 (h (Fin.last t)).2 s'

/-- Marginal state occupancy probability at step `t`. -/
def stepStateOcc {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S) (t : ℕ) (s : S) : ℝ :=
  ∑ h : Fin t → S × A, trajProb mdp π s0 t h s

/-- Marginal state-action occupancy probability at step `t`. -/
def stepOcc {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S) (t : ℕ) (s : S) (a : A) : ℝ :=
  ∑ h : Fin t → S × A, trajProb mdp π s0 t h s * π t h s a

/-- Expected one-step reward at step `t`. -/
def stepReward {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S) (r : S → A → ℝ) (t : ℕ) : ℝ :=
  ∑ s : S, ∑ a : A, stepOcc mdp π s0 t s a * r s a

/-- Finite-horizon `T`-step discounted return `J_T(π | s_0)`. -/
def finiteReturn {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S) (r : S → A → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, mdp.δ ^ t * stepReward mdp π s0 r t

/-- Infinite-horizon discounted return `J(π | s_0) = ∑'_{t=0}^∞ δ^t E_π[r(s_t, a_t)]`. -/
noncomputable def discountedReturn {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : FiniteMDP S A) (π : HistPolicy S A) (s0 : S) (r : S → A → ℝ) : ℝ :=
  ∑' t : ℕ, mdp.δ ^ t * stepReward mdp π s0 r t

/-- State-action Q-value `Q(s, a) = r(s, a) + δ ∑_{s'} P(s, a, s') V(s')`. -/
def qVal {S A : Type} [Fintype S] (mdp : FiniteMDP S A)
    (r : S → A → ℝ) (V : S → ℝ) (s : S) (a : A) : ℝ :=
  r s a + mdp.δ * ∑ s' : S, mdp.P s a s' * V s'

/-- Baseline Bellman value equation for Markov policy `π0`. -/
def IsBellmanValue {S A : Type} [Fintype S] [Fintype A] (mdp : FiniteMDP S A)
    (π0 : MarkovPolicy S A) (r : S → A → ℝ) (V : S → ℝ) : Prop :=
  ∀ s : S, V s = ∑ a : A, π0 s a * qVal mdp r V s a

/-- Expected baseline-relative advantage of an action distribution `q ∈ Δ(A)` at state `s`. -/
def distAdv {S A : Type} [Fintype S] [Fintype A] (mdp : FiniteMDP S A)
    (r : S → A → ℝ) (V : S → ℝ) (s : S) (q : A → ℝ) : ℝ :=
  ∑ a : A, q a * (qVal mdp r V s a - V s)

/-- Potential shaping term `(T h)(s, a) = h(s) - δ ∑_{s'} P(s, a, s') h(s')` (`A1 Def. B.1`). -/
def potentialShaping {S A : Type} [Fintype S] (mdp : FiniteMDP S A)
    (h : S → ℝ) (s : S) (a : A) : ℝ :=
  h s - mdp.δ * ∑ s' : S, mdp.P s a s' * h s'

/-- Concrete 1-state 4-action MDP embedding the 3-outcome paradox (`A1 Cor. 7` breakdown). -/
def mdpParadox1 (δ : ℝ) : FiniteMDP (Fin 1) (Fin 4) :=
  { P := fun _ _ _ => 1, δ := δ }

/-- Baseline policy on `mdpParadox1` executing baseline lottery action `0`. -/
def pi0Paradox1 : MarkovPolicy (Fin 1) (Fin 4) :=
  fun _ a => if a.val = 0 then 1 else 0

/-- Evaluation of a 3-outcome utility vector on the 4 actions `(μ_0, e_0, e_1, e_2)`. -/
noncomputable def evalActionParadox (u : Fin 3 → ℝ) (a : Fin 4) : ℝ :=
  if a.val = 0 then dot u baselineLottery3
  else if a.val = 1 then u ⟨0, Nat.zero_lt_succ 2⟩
  else if a.val = 2 then u ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  else u ⟨2, Nat.lt_succ_self 2⟩

/-- Principal reward on `mdpParadox1`. -/
noncomputable def rPParadox1 : Fin 1 → Fin 4 → ℝ :=
  fun _ a => evalActionParadox uPParadox a

/-- Reviewer `i` reward on `mdpParadox1` with misaligned weight `M`. -/
noncomputable def rRevParadox1 (M : ℝ) (i : Fin 3) : Fin 1 → Fin 4 → ℝ :=
  fun _ a => evalActionParadox (uPanel3 M i) a

/-- Concrete 2-state 2-action MDP (`δ = 4/5`) for `NV5` lifting and shaping verification. -/
noncomputable def mdpWitness2 : FiniteMDP (Fin 2) (Fin 2) :=
  { P := fun s a s' =>
      if a.val = 0 then
        if s.val = 0 then (if s'.val = 0 then 3 / 4 else 1 / 4)
        else (if s'.val = 0 then 1 / 5 else 4 / 5)
      else
        if s.val = 0 then (if s'.val = 0 then 1 / 2 else 1 / 2)
        else (if s'.val = 0 then 3 / 5 else 2 / 5)
    δ := 4 / 5 }

/-- Principal reward for `mdpWitness2`: action `0` gives `(2, 1)`, action `1` gives `(3/2, 1/2)`. -/
noncomputable def rPWitness2 (s a : Fin 2) : ℝ :=
  if a.val = 0 then (if s.val = 0 then 2 else 1)
  else (if s.val = 0 then 3 / 2 else 1 / 2)

/-- Potential function `h = (7/3, -5/2)` for `NV5` shaping invariance check. -/
noncomputable def hWitness2 (s : Fin 2) : ℝ :=
  if s.val = 0 then 7 / 3 else -(5 / 2)

/-! ### 6. Top-Level `: Prop` Specifications (`FoundationSpec`, `MainTheorem1`–`MainTheorem4`, `NVSuite`) -/

/-- **FoundationSpec:** Pure algebraic Fourier–Motzkin Strong Farkas duality and exact recovery
of Canonical Anchors A1 (`Thm. 1`, `Thm. 5`), A2 (`Thm. 4.1`, `Thm. 4.5`, `Cor. 4.8`,
`Cor. 4.9`, `Cor. B.1`), and A3 (`NE ⊆ CE ⊆ CCE ⊆ IRCP`, `Lem. 3.1`, `Lem. 4.1`). -/
def FoundationSpec_Prop : Prop :=
  -- (F1) Pure algebraic Fourier–Motzkin Strong Farkas (unconstrained & nonneg)
  (∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
    ¬ LinearSysFeasible A b ↔ FarkasRefuted A b) ∧
  (∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
    ¬ NonnegSysFeasible A b ↔ NonnegFarkasRefuted A b) ∧
  -- (F2) Exact A1 Thm. 1 (ε = 0) & Thm. 5 (ε ≥ 0) recovery at η = 0, p = 0
  (∀ (Ω A : Type) [Fintype Ω] [Fintype A] (n : ℕ)
      (devs : A → Ω → ℝ) (uP : Ω → ℝ) (u : Fin n → Ω → ℝ)
      (W : Finset (Fin n)) (ε : ℝ) (s : Fin n → ℝ),
    W.Nonempty → 0 ≤ ε →
    (EtaCollusionSound devs uP u W ε 0 0 s ↔
      ∃ lam : Fin n → ℝ, (∀ i ∈ W, 0 ≤ lam i) ∧
        InApproxPolar devs ε (fun ω => uP ω - ∑ i ∈ W, lam i * u i ω))) ∧
  -- (F3) Exact A2 recovery: Thm. 4.1 / Cor. 4.9 TU deterrence, Thm. 4.5 w-fold separation,
  -- Cor. 4.8 uniform optimality at η = 1, and Cor. B.1 passive geometric tracing
  (∀ (n : ℕ) (W : Finset (Fin n)) (x s : Fin n → ℝ) (p : ℝ),
    (¬ HasEtaTransfer W (fun i => x i - p * s i) 1 ↔
      ∑ i ∈ W, x i < p * ∑ i ∈ W, s i)) ∧
  (∀ (w : ℕ) (v p : ℝ), fPV w v p 1 = (w : ℝ) * fAct v p) ∧
  (∀ (n k : ℕ), 2 ≤ n → k ≤ n - 1 → yStar n k 1 = (n : ℝ)) ∧
  (∀ (w : ℕ) (v p δ F : ℝ),
    1 ≤ w → 0 < v → 0 < p → p ≤ 1 → 0 < δ → δ < 1 →
    (v * geomSumA w δ ≤ p * F * geomSumB w p δ ↔ fPass w v p δ ≤ F)) ∧
  -- (F4) Exact A3 Sec. 2 hierarchy NE ⊆ MixedNE ⊆ CE ⊆ CCE ⊆ IRCP, Lem. 3.1, and Lem. 4.1
  (∀ (n : ℕ) (U : VoteProfile n → Fin n → ℝ) (μ : VoteProfile n → ℝ),
    ((∃ a : VoteProfile n, μ = pointMass a ∧ IsPureNE U a) → IsMixedNE U μ) ∧
    (IsMixedNE U μ → IsCE U μ) ∧
    (IsCE U μ → IsCCE U μ) ∧
    (IsCCE U μ → IsIRCP U μ)) ∧
  (∀ (n : ℕ) (U : VoteProfile n → Fin n → ℝ) (aStar : VoteProfile n),
    HasAffineEnforcement U aStar → ∀ μ, IsIRCP U μ → μ = pointMass aStar) ∧
  (∀ (n : ℕ) (U : VoteProfile n → Fin n → ℝ) (aStar : VoteProfile n),
    HasStrategicEnforcement U aStar → ∀ μ, IsCCE U μ → μ = pointMass aStar)

/-- **Main Theorem 1:** Exact `η`-transfer bilateral matrix equivalence (1a), exact
`(ε, η, p, s)`-collusion-soundness condition-number conical cover `IFF` with one-way
`A2 Cor. 4.9` recovery and `1 / η` reluctant-reviewer slashing amplification (1b), and the
universal 3-outcome lottery Non-Monotonicity Paradox (1c). -/
def MainTheorem1_Prop : Prop :=
  -- (1a) Bilateral transfer-matrix equivalence
  (∀ (n : ℕ) (W : Finset (Fin n)) (x : Fin n → ℝ) (η : ℝ),
    0 ≤ η → η ≤ 1 →
    (HasEtaTransfer W x η ↔ 0 ≤ phiEta W x η) ∧
    (0 ≤ phiEta W x η ↔
      ∀ θ : Fin n → ℝ, (∀ i ∈ W, θ i = η ∨ θ i = 1) → 0 ≤ ∑ i ∈ W, θ i * x i)) ∧
  -- (1b-i) Exact (ε, η, p, s)-collusion-soundness & endogenous stake duality IFF
  (∀ (Ω A : Type) [Fintype Ω] [Fintype A] (n : ℕ)
      (devs : A → Ω → ℝ) (uP : Ω → ℝ) (u : Fin n → Ω → ℝ)
      (W : Finset (Fin n)) (ε η p : ℝ) (s : Fin n → ℝ),
    W.Nonempty → 0 ≤ ε → 0 ≤ η → η ≤ 1 → 0 ≤ p → (∀ i ∈ W, 0 ≤ s i) →
    (EtaCollusionSound devs uP u W ε η p s ↔ HasEtaCover devs uP u W ε η p s)) ∧
  -- (1b-ii) Exact strict-separation IFF & one-way A2 Cor. 4.9 covering corollary at ε = 0, η = 1
  (∀ (Ω A : Type) [Fintype Ω] [Fintype A] (n : ℕ)
      (devs : A → Ω → ℝ) (uP : Ω → ℝ) (u : Fin n → Ω → ℝ)
      (W : Finset (Fin n)) (p : ℝ) (s : Fin n → ℝ),
    0 ≤ p →
    (EtaCollusionSound devs uP u W 0 1 p s ↔
      ∀ d : Ω → ℝ, InDevPolytope devs d → dot uP d < 0 →
        (∑ i ∈ W, dot (u i) d) < p * ∑ i ∈ W, s i)) ∧
  -- (1b-iii) Reluctant-reviewer 1/η slashing amplification law
  (∀ η g1 g2 : ℝ,
    0 < η → η < 1 → 0 < g1 → 0 < g2 → g2 < η * g1 →
    ∃ τ1 τ2 : ℝ,
      0 < τ2 ∧ τ2 < τ1 ∧ τ2 = η * g1 - g2 ∧ η * τ1 = τ2 ∧
      (∀ t : ℝ, 0 ≤ t →
        (phiEta (Finset.univ : Finset (Fin 2))
          (fun i => if i.val = 0 then g1 else -g2 - t) η < 0 ↔ τ2 < t)) ∧
      (∀ t : ℝ, 0 ≤ t →
        (phiEta (Finset.univ : Finset (Fin 2))
          (fun i => if i.val = 0 then g1 - t else -g2) η < 0 ↔ τ1 < t))) ∧
  -- (1c) Universal 3-outcome Non-Monotonicity Paradox
  (∀ M η : ℝ, 0 < M → 0 ≤ η → η ≤ 1 →
    InDevPolytope pureDev3 dDevParadox ∧
    dot uPParadox dDevParadox = -(1 / 3) ∧
    phiEta (Finset.univ : Finset (Fin 3)) (fun i => dot (uPanel3 M i) dDevParadox) η =
      (η * M - 2) / 3 ∧
    EtaCollusionSound pureDev3 uPParadox (uPanel3 M)
      ({⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩} : Finset (Fin 3))
      0 η 0 (fun _ => 0) ∧
    (EtaCollusionSound pureDev3 uPParadox (uPanel3 M) Finset.univ 0 η 0 (fun _ => 0) ↔
      η * M < 2))

/-- **Main Theorem 2:** Exact `yStar` characterization and all-winning equivalence (2a),
seamless 3-regime phase transition & general proper monotone bounds with minimal-vs-all-winning
separation (2b), and universal Non-Convexity / Symmetrization-Destroys-Deterrence (2c). -/
def MainTheorem2_Prop : Prop :=
  -- (2a-i) All-winning equivalence on homogeneous (n - k)-of-n rules
  (∀ (n k : ℕ) (η : ℝ) (y : Fin n → ℝ),
    2 ≤ n → k ≤ n - 1 → 0 ≤ η → η ≤ 1 → (∀ i, 0 ≤ y i) →
    (StrictlyDetersMinimalWinning (thresholdRule n k) y η ↔
      StrictlyDetersAllWinning (thresholdRule n k) y η)) ∧
  -- (2a-ii) Universal lower bound (normalized & unnormalized) + division/sqrt-free AM-GM bound
  (∀ (n k : ℕ) (η : ℝ) (y : Fin n → ℝ),
    2 ≤ n → k ≤ n - 1 → 0 ≤ η → η ≤ 1 → (∀ i, 0 ≤ y i) →
    StrictlyDetersAllWinning (thresholdRule n k) y η →
    yStar n k η < ∑ i : Fin n, y i) ∧
  (∀ (n k : ℕ) (η v p : ℝ) (s : Fin n → ℝ),
    2 ≤ n → k ≤ n - 1 → 0 ≤ η → η ≤ 1 → 0 < v → 0 < p → (∀ i, 0 ≤ s i) →
    (∀ W : Finset (Fin n), thresholdRule n k W → UnnormStrictlyDeters W v p s η) →
    v * yStar n k η < p * ∑ i : Fin n, s i) ∧
  (∀ (n k : ℕ) (η : ℝ),
    2 ≤ n → k ≤ n - 1 → 0 ≤ η → η ≤ 1 →
    0 ≤ yStar n k η - ((k : ℝ) + η * (((n - k : ℕ) : ℝ) - (k : ℝ))) ∧
    4 * η * (1 - η) * (k : ℝ) * ((n - k : ℕ) : ℝ) ≤
      (yStar n k η - ((k : ℝ) + η * (((n - k : ℕ) : ℝ) - (k : ℝ)))) ^ 2) ∧
  -- (2a-iii) Constructive δ-tight r-core realizability
  (∀ (n k r : ℕ) (η δ : ℝ),
    2 ≤ n → k ≤ n - 1 → 1 ≤ r → r ≤ n - k → 0 ≤ η → η ≤ 1 → 0 < δ →
    (∀ i, 0 ≤ rCoreProfile n k r η δ i) ∧
    StrictlyDetersAllWinning (thresholdRule n k) (rCoreProfile n k r η δ) η ∧
    (r : ℝ) * (∑ i : Fin n, rCoreProfile n k r η δ i) =
      (r : ℝ) * fCore n k r η + ((k + r : ℕ) : ℝ) * δ) ∧
  -- (2b-i) Exact 3-regime seamless phase transition & seam continuity
  (∀ (n k : ℕ) (η : ℝ),
    2 ≤ n → k ≤ n - 1 → 0 ≤ η → η ≤ 1 →
    (yStar n k η = (n : ℝ) ↔ ((n - k - 1 : ℕ) : ℝ) ≤ η * ((n - 1 : ℕ) : ℝ)) ∧
    (yStar n k η = fCore n k 1 η ↔
      k = 0 ∨ n - k = 1 ∨ η * ((k * (n - k) + 2 : ℕ) : ℝ) ≤ 2) ∧
    (1 ≤ k → 3 ≤ n - k →
      2 < η * ((k * (n - k) + 2 : ℕ) : ℝ) →
      η * ((n - 1 : ℕ) : ℝ) < ((n - k - 1 : ℕ) : ℝ) →
      yStar n k η < min (fCore n k 1 η) (fCore n k (n - k) η) ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ n - k → fCore n k r η = yStar n k η → 2 ≤ r ∧ r ≤ n - k - 1)) ∧
  (∀ (n k : ℕ) (η1 η2 : ℝ),
    2 ≤ n → k ≤ n - 2 →
    η1 * ((k * (n - k) + 2 : ℕ) : ℝ) = 2 →
    η2 * ((n - 1 : ℕ) : ℝ) = ((n - k - 1 : ℕ) : ℝ) →
    fCore n k 1 η1 = fCore n k 2 η1 ∧
    fCore n k (n - k - 1) η2 = fCore n k (n - k) η2 ∧
    fCore n k (n - k) η2 = (n : ℝ)) ∧
  -- (2b-ii) General proper monotone blocking-set bounds & strict minimal-vs-all-winning gap
  (∀ (n : ℕ) (Wrule : Finset (Fin n) → Prop) (B : Finset (Fin n)) (η δ : ℝ),
    IsProperMonotoneRule Wrule → IsBlockingSet Wrule B → 0 ≤ η → η ≤ 1 → 0 < δ →
    StrictlyDetersAllWinning Wrule (blockingAllProfile B η δ) η ∧
    ∑ i : Fin n, blockingAllProfile B η δ i =
      (B.card : ℝ) * (1 + η * ((n - B.card : ℕ) : ℝ) + δ)) ∧
  (∀ (n M : ℕ) (Wrule : Finset (Fin n) → Prop) (B : Finset (Fin n)) (η δ : ℝ),
    IsProperMonotoneRule Wrule → IsBlockingSet Wrule B →
    1 ≤ M → (∀ W, IsMinimalWinning Wrule W → W.card ≤ M) →
    0 ≤ η → η ≤ 1 → 0 < δ →
    StrictlyDetersMinimalWinning Wrule (blockingMinProfile B M η δ) η ∧
    ∑ i : Fin n, blockingMinProfile B M η δ i =
      (B.card : ℝ) * (1 + η * ((M - 1 : ℕ) : ℝ) + δ)) ∧
  (∀ η δ : ℝ, 0 < η → η ≤ 1 → 0 < δ → δ < η →
    let B0 : Finset (Fin 4) := {⟨0, Nat.zero_lt_succ 3⟩}
    StrictlyDetersMinimalWinning veto1Of3Rule (blockingMinProfile B0 2 η δ) η ∧
    0 < phiEta Finset.univ (fun i => 1 - blockingMinProfile B0 2 η δ i) η ∧
    StrictlyDetersAllWinning veto1Of3Rule (blockingAllProfile B0 η δ) η ∧
    StrictlyDetersMinimalWinning veto2Of3Rule (blockingMinProfile B0 3 η δ) η ∧
    0 < phiEta Finset.univ (fun i => 1 - blockingMinProfile B0 3 η δ i) η ∧
    StrictlyDetersAllWinning veto2Of3Rule (blockingAllProfile B0 η δ) η) ∧
  -- (2c) Universal Non-Convexity & Symmetrization-Destroys-Deterrence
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
        (0 < η → 0 < phiEta W (fun i => 1 - ybar i) η))

/-- **Main Theorem 3:** Unaudited hierarchy equivalence `IRCP = NE = VetoCover` (3a),
infinitesimal `CCE` safety jump & `A3 Thm. 4.1` strategic enforcement for all `τ_i > 0` (3b),
and exact maximin collapse, division-free `IRCP` cartel ceiling with attainment, extortion floor,
and sharp `τ = x` vs. `(n / (n - k))`-multiplier rotating-scapegoat separation with `A3 Thm. 3.1`
affine enforcement (3c). -/
def MainTheorem3_Prop : Prop :=
  -- (3a) Unaudited hierarchy equivalence extending A1 Prop. 6 to IRCP
  (∀ (Ω A : Type) [Fintype Ω] [Fintype A] (n : ℕ)
      (devs : A → Ω → ℝ) (uP : Ω → ℝ) (u : Fin n → Ω → ℝ)
      (Wrule : Finset (Fin n) → Prop),
    IsProperMonotoneRule Wrule →
    ((∀ d, InDevCone devs d →
        ∀ μ, IsIRCP (payoffVarI Wrule (fun i => dot (u i) d) (fun _ => 0)) μ →
          0 < execProb Wrule μ → 0 ≤ dot uP d) ↔
      (∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i, ¬ IsVetoPlayer Wrule i → lam i = 0) ∧
        InApproxPolar devs 0 (fun ω => uP ω - ∑ i : Fin n, lam i * u i ω))) ∧
    ((∀ d, InDevCone devs d →
        ∀ μ, IsMixedNE (payoffVarI Wrule (fun i => dot (u i) d) (fun _ => 0)) μ →
          0 < execProb Wrule μ → 0 ≤ dot uP d) ↔
      (∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i, ¬ IsVetoPlayer Wrule i → lam i = 0) ∧
        InApproxPolar devs 0 (fun ω => uP ω - ∑ i : Fin n, lam i * u i ω)))) ∧
  -- (3b) Infinitesimal accountable-audit jump for CCE & A3 Thm. 4.1 strategic enforcement
  (∀ (n : ℕ) (Wrule : Finset (Fin n) → Prop) (x τ : Fin n → ℝ),
    IsProperMonotoneRule Wrule →
    (∀ i, 0 < τ i) →
    (∀ W : Finset (Fin n), Wrule W → ∃ i ∈ W, x i ≤ 0) →
    (∀ μ, IsCCE (payoffVarI Wrule x τ) μ → execProb Wrule μ = 0) ∧
    HasStrategicEnforcement (payoffVarII Wrule x τ) (zeroProfile n) ∧
    (∀ μ, IsCCE (payoffVarII Wrule x τ) μ → μ = pointMass (zeroProfile n))) ∧
  -- (3c-i) Exact pure = mixed = correlated maximin collapse
  (∀ (n : ℕ) (Wrule : Finset (Fin n) → Prop) (x τ : Fin n → ℝ),
    IsProperMonotoneRule Wrule → IsNonDictatorial Wrule → (∀ i, 0 ≤ τ i) →
    ∀ i : Fin n,
      IsPureGuaranteed (payoffVarI Wrule x τ) i (reservationVal Wrule x i) ∧
      IsCorrMinmaxBound (payoffVarI Wrule x τ) i (reservationVal Wrule x i) ∧
      IsPureGuaranteed (payoffVarII Wrule x τ) i (reservationVal Wrule x i) ∧
      IsCorrMinmaxBound (payoffVarII Wrule x τ) i (reservationVal Wrule x i)) ∧
  -- (3c-ii) Division-free IRCP cartel ceiling & constructive attainment
  (∀ (n : ℕ) (Wrule : Finset (Fin n) → Prop) (x τ : Fin n → ℝ),
    IsProperMonotoneRule Wrule → IsNonDictatorial Wrule → (∀ i, 0 ≤ τ i) →
    ((¬ ∃ t : ℝ, CartelFeasible Wrule x τ t) →
      (∀ μ, IsIRCP (payoffVarI Wrule x τ) μ → execProb Wrule μ = 0) ∧
      (∀ μ, IsIRCP (payoffVarII Wrule x τ) μ → execProb Wrule μ = 0)) ∧
    ((∃ t : ℝ, CartelFeasible Wrule x τ t) →
      ∃ ΛStar : ℝ,
        CartelFeasible Wrule x τ ΛStar ∧
        (∀ t : ℝ, CartelFeasible Wrule x τ t → ΛStar ≤ t) ∧
        (∀ μ, IsIRCP (payoffVarI Wrule x τ) μ → execProb Wrule μ * (1 + ΛStar) ≤ 1) ∧
        (∀ μ, IsIRCP (payoffVarII Wrule x τ) μ → execProb Wrule μ * (1 + ΛStar) ≤ 1) ∧
        (∃ μ1, IsIRCP (payoffVarI Wrule x τ) μ1 ∧ execProb Wrule μ1 * (1 + ΛStar) = 1) ∧
        (∃ μ2, IsIRCP (payoffVarII Wrule x τ) μ2 ∧ execProb Wrule μ2 * (1 + ΛStar) = 1))) ∧
  -- (3c-iii) Extortion cartel floor & Rotating-Scapegoat multiplier (1 ≤ k ≤ n - 2)
  (∀ (n k : ℕ) (xv tv : ℝ),
    1 ≤ k → k + 2 ≤ n → 0 < xv → 0 < tv →
    (∀ μ, IsCCE (payoffVarI (thresholdRule n k) (fun _ => -xv) (fun _ => tv)) μ →
      execProb (thresholdRule n k) μ = 0) ∧
    (∀ μ, IsCCE (payoffVarII (thresholdRule n k) (fun _ => -xv) (fun _ => tv)) μ →
      execProb (thresholdRule n k) μ = 0) ∧
    (∀ μ, IsIRCP (payoffVarII (thresholdRule n k) (fun _ => -xv) (fun _ => tv)) μ →
      execProb (thresholdRule n k) μ * ((n : ℝ) * xv + ((n - k : ℕ) : ℝ) * tv) ≤ (n : ℝ) * xv) ∧
    (∃ μ, IsIRCP (payoffVarII (thresholdRule n k) (fun _ => -xv) (fun _ => tv)) μ ∧
      0 < execProb (thresholdRule n k) μ ∧
      execProb (thresholdRule n k) μ * ((n : ℝ) * xv + ((n - k : ℕ) : ℝ) * tv) = (n : ℝ) * xv)) ∧
  (∀ (n k : ℕ) (xv tv : ℝ),
    1 ≤ k → k + 2 ≤ n → 0 < xv → 0 ≤ tv →
    (tv ≤ xv → ∀ W : Finset (Fin n), W.card = n - k →
      IsPureNE (payoffVarII (thresholdRule n k) (fun _ => xv) (fun _ => tv)) (coalitionProfile W)) ∧
    (HasStrategicEnforcement (payoffVarII (thresholdRule n k) (fun _ => xv) (fun _ => tv))
        (zeroProfile n) ↔ xv < tv) ∧
    ((∀ μ, IsCCE (payoffVarII (thresholdRule n k) (fun _ => xv) (fun _ => tv)) μ →
        μ = pointMass (zeroProfile n)) ↔ xv < tv) ∧
    (((n - k : ℕ) : ℝ) * tv ≤ (n : ℝ) * xv →
      ∃ μ, IsIRCP (payoffVarII (thresholdRule n k) (fun _ => xv) (fun _ => tv)) μ ∧
        execProb (thresholdRule n k) μ = 1) ∧
    (HasAffineEnforcement (payoffVarII (thresholdRule n k) (fun _ => xv) (fun _ => tv))
        (zeroProfile n) ↔ (n : ℝ) * xv < ((n - k : ℕ) : ℝ) * tv) ∧
    ((∀ μ, IsIRCP (payoffVarII (thresholdRule n k) (fun _ => xv) (fun _ => tv)) μ →
        μ = pointMass (zeroProfile n)) ↔ (n : ℝ) * xv < ((n - k : ℕ) : ℝ) * tv))

/-- **Main Theorem 4a–4b:** Exact non-terminal Bellman 4-step dynamic separation chain with
`δ^w` convergence rate (4a), statewise all-winning discounted MDP `η`-collusion lifting,
reward-space potential-shaping invariance, and 1-state 4-action MDP `A1 Cor. 7` breakdown (4b). -/
def MainTheorem4_Prop : Prop :=
  -- (4a-i) Non-terminal Bellman fixed-point uniqueness
  (∀ G K ρ : ℝ, 0 ≤ ρ → ρ < 1 →
    ((∀ V : ℝ, 0 ≤ V → IsBellmanFixedPoint G K ρ V → V = 0) ↔ G ≤ K) ∧
    (∃ V : ℝ, 0 ≤ V ∧ IsBellmanFixedPoint G K ρ V)) ∧
  -- (4a-ii) Exact 4-step strict separation chain & algebraic δ^w convergence gap
  (∀ (w : ℕ) (v p δ F : ℝ),
    1 ≤ w → 0 < v → 0 < p → p ≤ 1 → 0 < δ → δ < 1 →
    (v * geomSumB w p δ ≤ p * F * geomSumB w p δ ↔ fAct v p ≤ F) ∧
    (v * geomSumA w δ ≤ p * F * geomSumB w p δ ↔ fPass w v p δ ≤ F) ∧
    (v * geomSumA w δ ≤ p * F ↔ fPV w v p δ ≤ F) ∧
    (v * geomSumA w δ ≤ δ ^ (w - 1) * p * F ↔ fEnd w v p δ ≤ F) ∧
    (v * (1 - δ * (1 - p)) ≤ p * F * (1 - δ) ↔ fNoRev v p δ ≤ F)) ∧
  (∀ (w : ℕ) (v p δ : ℝ),
    2 ≤ w → 0 < v → 0 < p → p < 1 → 0 < δ → δ < 1 →
    fAct v p < fPass w v p δ ∧
    fPass w v p δ < fPV w v p δ ∧
    fPV w v p δ < fEnd w v p δ ∧
    fPass w v p δ < fNoRev v p δ ∧
    (1 - (δ * (1 - p)) ^ w) * (fNoRev v p δ - fPass w v p δ) =
      (δ ^ w - (δ * (1 - p)) ^ w) * fNoRev v p δ ∧
    fNoRev v p δ - fPass w v p δ ≤ δ ^ w * fNoRev v p δ) ∧
  -- (4b-i) Statewise all-winning discounted MDP η-collusion lifting (finite & infinite horizon)
  (∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] (n : ℕ)
      (mdp : FiniteMDP S A) (π0 : MarkovPolicy S A)
      (rP : S → A → ℝ) (r : Fin n → S → A → ℝ)
      (V0P : S → ℝ) (V0 : Fin n → S → ℝ)
      (Wrule : S → Finset (Fin n) → Prop)
      (ε : S → ℝ) (stake : S → Fin n → ℝ) (η p : ℝ),
    mdp.Valid → π0.Valid →
    IsBellmanValue mdp π0 rP V0P → (∀ i, IsBellmanValue mdp π0 (r i) (V0 i)) →
    0 ≤ η → η ≤ 1 → 0 ≤ p → (∀ st, 0 ≤ ε st) → (∀ st i, 0 ≤ stake st i) →
    (∀ (st : S) (W : Finset (Fin n)), Wrule st W →
      ∃ (Λ : ℝ) (lam : Fin n → ℝ), 0 ≤ Λ ∧ (∀ i ∈ W, η * Λ ≤ lam i ∧ lam i ≤ Λ) ∧
        ∀ a : A, -(ε st + p * ∑ i ∈ W, lam i * stake st i) ≤
          (qVal mdp rP V0P st a - V0P st) -
            ∑ i ∈ W, lam i * (qVal mdp (r i) (V0 i) st a - V0 i st)) →
    ∀ (s0 : S) (π : HistPolicy S A),
      π.Valid →
      (∀ (t : ℕ) (h : Fin t → S × A) (st : S),
        0 ≤ distAdv mdp rP V0P st (π t h st) ∨
        ∃ W : Finset (Fin n), Wrule st W ∧
          HasEtaTransfer W (fun i => distAdv mdp (r i) (V0 i) st (π t h st) - p * stake st i) η) →
      (∀ T : ℕ,
        -(∑ t ∈ Finset.range T, mdp.δ ^ t * ∑ st : S, stepStateOcc mdp π s0 t st * ε st) ≤
          finiteReturn mdp π s0 rP T +
            mdp.δ ^ T * (∑ st : S, stepStateOcc mdp π s0 T st * V0P st) - V0P s0) ∧
      (-(∑' t : ℕ, mdp.δ ^ t * ∑ st : S, stepStateOcc mdp π s0 t st * ε st) ≤
        discountedReturn mdp π s0 rP - V0P s0)) ∧
  -- (4b-ii) Reward-space η-coverage modulo potential shaping
  (∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] (n : ℕ)
      (mdp : FiniteMDP S A) (π0 : MarkovPolicy S A)
      (rP : S → A → ℝ) (r : Fin n → S → A → ℝ)
      (η Λ : ℝ) (lam : Fin n → ℝ) (h : S → ℝ),
    mdp.Valid → π0.Valid → 0 ≤ η → η ≤ 1 → 0 ≤ Λ →
    (∀ i : Fin n, η * Λ ≤ lam i ∧ lam i ≤ Λ) →
    (∀ st a, rP st a = (∑ i : Fin n, lam i * r i st a) + potentialShaping mdp h st a) →
    ∀ (s0 : S) (π : HistPolicy S A), π.Valid →
      let ΔP := discountedReturn mdp π s0 rP - discountedReturn mdp (markovToHist π0) s0 rP
      let Δ := fun i : Fin n =>
        discountedReturn mdp π s0 (r i) - discountedReturn mdp (markovToHist π0) s0 (r i)
      ΔP = ∑ i : Fin n, lam i * Δ i ∧
      (HasEtaTransfer Finset.univ Δ η → 0 ≤ ΔP)) ∧
  -- (4b-iii) Concrete 1-state 4-action MDP breakdown of A1 Cor. 7 unanimity safety
  (∀ (δ M η : ℝ), 0 ≤ δ → δ < 1 → 2 ≤ M → 0 ≤ η → η ≤ 1 →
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
              (∑ j : Fin 3, T i j) + η * (∑ j : Fin 3, T j i)))

/-- **Main Theorem 4c (`NV1`–`NV5`):** Constructive rational extremal realizability and
non-vacuity kernel witness suite spanning all four headline theorems. -/
def NVSuite_Prop : Prop :=
  -- NV1: 3-outcome paradox at M = 4 (sound at η = 1/3, unsound at η = 1/2) + 1/η law at η = 1/3
  (EtaCollusionSound pureDev3 uPParadox (uPanel3 4) Finset.univ 0 (1 / 3) 0 (fun _ => 0) ∧
   ¬ EtaCollusionSound pureDev3 uPParadox (uPanel3 4) Finset.univ 0 (1 / 2) 0 (fun _ => 0) ∧
   phiEta (Finset.univ : Finset (Fin 2)) (fun i => if i.val = 0 then (5 : ℝ) else -(1 / 2) - 7 / 6) (1 / 3) = 0 ∧
   phiEta (Finset.univ : Finset (Fin 2)) (fun i => if i.val = 0 then (5 : ℝ) - 7 / 2 else -(1 / 2)) (1 / 3) = 0) ∧
  -- NV2: n = 4, k = 1, η = 1/2 strict interior core (15/4 < 4) + veto1_1of3 / veto1_2of3 gap
  (yStar 4 1 (1 / 2) = 15 / 4 ∧ fCore 4 1 1 (1 / 2) = 4 ∧ fCore 4 1 3 (1 / 2) = 4 ∧
   StrictlyDetersMinimalWinning veto1Of3Rule (blockingMinProfile {⟨0, Nat.zero_lt_succ 3⟩} 2 (1 / 2) (1 / 100)) (1 / 2) ∧
   0 < phiEta Finset.univ (fun i => 1 - blockingMinProfile {⟨0, Nat.zero_lt_succ 3⟩} 2 (1 / 2) (1 / 100) i) (1 / 2) ∧
   StrictlyDetersMinimalWinning veto2Of3Rule (blockingMinProfile {⟨0, Nat.zero_lt_succ 3⟩} 3 (1 / 2) (1 / 100)) (1 / 2) ∧
   0 < phiEta Finset.univ (fun i => 1 - blockingMinProfile {⟨0, Nat.zero_lt_succ 3⟩} 3 (1 / 2) (1 / 100) i) (1 / 2)) ∧
  -- NV3: n = 3, k = 1 extortion floor (q_IRCP = 3/4) + sharp τ = 2 pure-NE & rotating scapegoat gap
  ((∃ μ, IsIRCP (payoffVarII (thresholdRule 3 1) (fun _ => -2) (fun _ => 1)) μ ∧
      execProb (thresholdRule 3 1) μ = 3 / 4) ∧
   IsPureNE (payoffVarII (thresholdRule 3 1) (fun _ => 2) (fun _ => 2))
     (coalitionProfile ({⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩} : Finset (Fin 3))) ∧
   HasStrategicEnforcement (payoffVarII (thresholdRule 3 1) (fun _ => 2) (fun _ => 5 / 2)) (zeroProfile 3) ∧
   (∃ μ, IsIRCP (payoffVarII (thresholdRule 3 1) (fun _ => 2) (fun _ => 5 / 2)) μ ∧
      execProb (thresholdRule 3 1) μ = 1) ∧
   HasAffineEnforcement (payoffVarII (thresholdRule 3 1) (fun _ => 2) (fun _ => 31 / 10)) (zeroProfile 3)) ∧
  -- NV4: Exact rational 4-step dynamic chain at v = 1, p = 1/2, δ = 4/5, w = 2
  (fAct 1 (1 / 2) = 2 ∧
   fPass 2 1 (1 / 2) (4 / 5) = 18 / 7 ∧
   fPV 2 1 (1 / 2) (4 / 5) = 18 / 5 ∧
   fEnd 2 1 (1 / 2) (4 / 5) = 9 / 2 ∧
   fNoRev 1 (1 / 2) (4 / 5) = 6) ∧
  -- NV5: Concrete 2-state MDP validity & shaping invariance + 1-state MDP Cor. 7 breakdown (M = 4, δ = 3/4, η = 3/4)
  (mdpWitness2.Valid ∧
   (∀ π : HistPolicy (Fin 2) (Fin 2), π.Valid →
     discountedReturn mdpWitness2 π ⟨0, Nat.zero_lt_two⟩ (potentialShaping mdpWitness2 hWitness2) = 7 / 3) ∧
   (∃ (π : HistPolicy (Fin 1) (Fin 4)) (T : Fin 3 → Fin 3 → ℝ),
     π.Valid ∧ (∀ i j, 0 ≤ T i j) ∧ (∀ i, T i i = 0) ∧
     let s0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
     discountedReturn (mdpParadox1 (3 / 4)) π s0 rPParadox1 -
       discountedReturn (mdpParadox1 (3 / 4)) (markovToHist pi0Paradox1) s0 rPParadox1 = -(4 / 3) ∧
     ∀ i : Fin 3,
       0 < (discountedReturn (mdpParadox1 (3 / 4)) π s0 (rRevParadox1 4 i) -
             discountedReturn (mdpParadox1 (3 / 4)) (markovToHist pi0Paradox1) s0 (rRevParadox1 4 i)) -
           (∑ j : Fin 3, T i j) + (3 / 4) * (∑ j : Fin 3, T j i)))

end

end CollusionAuth
