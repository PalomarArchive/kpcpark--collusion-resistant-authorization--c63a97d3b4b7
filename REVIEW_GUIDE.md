# Human Specification Review Guide (`REVIEW_GUIDE.md`)

This guide maps every mathematical definition, side condition, boundary case, and headline theorem
of the accompanying self-contained standalone manuscript (`paper/Main.tex`)—unifying and extending
three canonical anchors under three free parameters $`(\eta, p, w)`$:

> - **Canonical Anchor A1:** Natalie Collina, Surbhi Goel, Aaron Roth, and Sikata Bela Sengupta, *Delegating Authorization to Misaligned Agents: Coalitional Alignment and Safe Control* ([`arXiv:2609.15803v2`](https://arxiv.org/abs/2609.15803), 11 Nov 2026, 60 pp.; `Defs. 2.1–2.9`, `Thms. 1–4`, `Cors. 1–7`, `Props. 1–3`, `App. A Thm. 5`, `App. B Def. B.1`, `Thm. 6`, `Prop. 6`).
> - **Canonical Anchor A2:** Tingyi Lin, Shawn Yu, Ruoran Lai, and Huanxi Zhang, *When One Leak Pays Forever: Context Binding and the Price of Deterring Collusion*, NeurIPS 2026 ([`arXiv:2609.36667v2`](https://arxiv.org/abs/2609.36667), 13 Oct 2026, 25 pp.; `Defs. 3.1–3.7`, `Thms. 4.1 & 4.5`, `Cors. 4.7–4.9`, `Sec. 7`, `Sec. 8 Open Problems 1 & 4`, `Cor. B.1`).
> - **Canonical Anchor A3:** Fedor Sandomirskiy and Ben Wincelberg, *Delegation in Strategic Environments and Equilibrium Uniqueness* ([`arXiv:2602.21470v1`](https://arxiv.org/abs/2602.21470), 25 Feb 2026, 43 pp.; `Sec. 2`, `Def. 3.1`, `Lem. 3.1`, `Thm. 3.1`, `Lem. 4.1`, `Thm. 4.1`, `Eq. (4.1)`).

one-to-one onto the **single proof-free Lean 4.36.0 `module` specification file**
[`CollusionAuth/Statement.lean`](CollusionAuth/Statement.lean):

- **File:** `CollusionAuth/Statement.lean`
- **Size:** `982` lines, `55,815` bytes (`≤ 1,000` lines / `≤ 100 KiB` cap)
- **Full SHA-256:** `fcd42d3dea1549013134a0b0cbb628e07c005e06ba704edfb212e8ce18651be8`
- **Imports & Purity:** `6` explicit `public import Mathlib.*` lines (`L3–L8`; `8` direct header imports including Lean 4's `2` implicit `Init` modules), `0` local imports, `0` user theorems/proofs (`16` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`, `113` non-internal / `139` total kernel declarations).
- **Archival Deposit:** Zenodo Concept DOI [`10.5281/zenodo.25260758`](https://doi.org/10.5281/zenodo.25260758) · Version DOI (`v1.0.0`) [`10.5281/zenodo.25260759`](https://doi.org/10.5281/zenodo.25260759) *(on this `palomar` branch, archival `v1.0.0` `paper/Main.pdf` and `CollusionAuth/Statement.lean` remain unchanged, while Round 2 prose/metadata scope clarifications appear in `paper/Main.tex`, `formalization.yaml`, `README.md`, `REVIEW_GUIDE.md`, and `Challenge.lean` docstrings)*

A human referee does **not** need to read the `6,323` lines of downstream proofs across Modules 1–8 to trust logical validity: once the definitions and `: Prop` statements in `CollusionAuth/Statement.lean` are accepted as faithful to A1/A2/A3 and standard linear-programming, game-theoretic, and discounted-MDP semantics, the Lean 4.36.0 kernel, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, and sequential `lake env leanchecker -v` replay establish every theorem from the standard axioms `{propext, Classical.choice, Quot.sound}` alone.

---

## 1. Quick-Reference Audit Commands

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 cache (no Mathlib source compilation)
lake exe cache get

# 2. Build all 9 acyclic Lean 4.36 module-header declaration modules + thin root barrel
lake build

# 3. Fail-closed Tier 0 (Statement .olean isolation), Tier 1a/1b (78 computable defs:
#    72 real/Finset/game/MDP/spec defs + 6 choice-free discrete defs), Tier 2 (75 principal
#    theorems across 8 proof modules), Tier 3 (11 non-exempt .lean files clean of
#    compiler overrides and extended meta/IO/partial tokens)
lake env lean scripts/check_axioms.lean

# 4. Machine-checked specification sanity & edge-case checks (zero IO.)
lake env lean scripts/specification_checks.lean

# 5. Independent sequential kernel replay (all 9 declaration modules; thin barrel excluded)
for mod in Statement AlgebraicFarkas FoundationSpec EtaCollusionCone \
           NonConvexStaking MediatedEquilibria DynamicMDP Witnesses Master; do
  lake env leanchecker -v "CollusionAuth.$mod"
done

# 6. Pure-stdlib Zero-Float exact Python verification suite (max_abs_error = 0)
PYTHONDONTWRITEBYTECODE=1 pytest verify/test_verify.py -v
```

---

## 2. Compact Notation Table (Aligned with `paper/Main.tex`)

| Symbol | Lean Identifier (`CollusionAuth/Statement.lean`) | Meaning & Domain |
| :--- | :--- | :--- |
| $`Ax \le b,\; y^\top A = 0`$ | `LinearSysFeasible`, `FarkasRefuted`, `NonnegSysFeasible`, `NonnegFarkasRefuted` (`L101–L122`) | Finite linear inequality systems and algebraic Farkas refutation certificates (unconstrained & nonnegative) |
| $`\mathcal{D}, \mathcal{C}, \mathcal{R}_\varepsilon^-(\mathcal{D})`$ | `IsPMF`, `pointMass`, `dot`, `InDevPolytope`, `InDevCone`, `InApproxPolar` (`L125–L149`) | Finite probability mass functions, Euclidean inner product, deviation polytope/cone, and approximate negative polar (`A1 Def. 2.2`) |
| $`\mathcal{W}, \mathcal{M}(\mathcal{W}), \mathcal{B}(\mathcal{W}), V(\mathcal{W})`$ | `IsMonotoneRule`, `IsProperMonotoneRule`, `IsNonDictatorial`, `IsMinimalWinning`, `IsBlockingSet`, `IsVetoPlayer`, `vetoSet`, `thresholdRule`, `veto1Of3Rule`, `veto2Of3Rule` (`L152–L189`) | Proper monotone authorization rules ($`\varnothing \notin \mathcal{W} \wedge N \in \mathcal{W}`$), minimal winning coalitions, blocking sets, veto set, $`(n-k)\text{-of-}n`$ threshold rules, and weighted veto rules |
| $`\eta, T_{ij}, \Phi_\eta(W, x)`$ | `HasEtaTransfer`, `phiEta`, `EtaCollusionSound`, `HasEtaCover` (`L195–L222`) | Bilateral transfer-efficiency parameter $`\eta \in [0, 1]`$, zero-diagonal transfer matrix $`T \ge 0`$, concave piecewise-linear potential $`\sum_{i\in W}\min(\eta x_i, x_i)`$, collusion-soundness, and condition-number conical cover ($`\eta\Lambda \le \lambda_i \le \Lambda`$) |
| $`y_i, f_{n,k,\eta}(r), Y^\star(n,k,\eta)`$ | `StrictlyDetersCoalition`, `StrictlyDetersAllWinning`, `StrictlyDetersMinimalWinning`, `fCore`, `minCoreAux`, `yStar`, `rCoreProfile`, `blockingAllProfile`, `blockingMinProfile`, `IsPermSymAvg` (`L262–L316`) | Normalized stakes $`y_i = p s_i / v`$, strict deterrence $`\Phi_\eta(W, \mathbf{1} - y) < 0`$, core objective, strict-deterrence total-stake **infimum** $`Y^\star`$, $`r`$-core hostage profile, blocking-set profiles, and division-free $`S_n`$ symmetrization |
| $`U_i^{\mathrm{I}}, U_i^{\mathrm{II}}, \mathrm{NE}, \mathrm{CE}, \mathrm{CCE}, \mathrm{IRCP}`$ | `VoteProfile`, `approveSet`, `zeroProfile`, `coalitionProfile`, `payoffVarI`, `payoffVarII`, `expPayoff`, `execProb`, `IsPureNE`, `IsMixedNE`, `IsCE`, `IsCCE`, `IsPureGuaranteed`, `IsMixedGuaranteed`, `IsCorrMinmaxBound`, `IsIRCP`, `reservationVal`, `HasAffineEnforcement`, `HasStrategicEnforcement`, `CartelFeasible` (`L321–L437`) | Execution-triggered (`Variant I`) and unconditional (`Variant II`) auditable voting games, mediated equilibrium hierarchy, reservation value, A3 enforcement predicates, and division-free cartel LP feasibility |
| $`A(w,\delta), B(w,p,\delta), F_{\mathrm{act}}^\star,\dots,F_{\mathrm{no\text{-}rev}}^\star`$ | `geomSumA`, `geomSumB`, `IsBellmanFixedPoint`, `fAct`, `fPass`, `fPV`, `fEnd`, `fNoRev` (`L442–L471`) | Division-free finite geometric sums, non-terminal Bellman equation $`V = \max(0, G - K + \rho V)`$, and the five dynamic accountability deterrence thresholds |
| $`(\mathcal{S}, A, \mathsf{P}, \delta), J(\pi\mid s_0), \mathcal{T}h`$ | `FiniteMDP`, `HistPolicy`, `MarkovPolicy`, `markovToHist`, `trajProb`, `stepStateOcc`, `stepOcc`, `stepReward`, `finiteReturn`, `discountedReturn`, `qVal`, `IsBellmanValue`, `distAdv`, `potentialShaping` (`L474–L552`) | Finite discrete discounted MDPs, history-adaptive and stationary Markov policies, occupancy measures, discounted returns, Bellman Q-values, advantage, and `A1 Def. B.1` potential shaping |

---

## 3. Three-Column Boundary Sheet (Canonical Anchors & Manuscript ↔ Lean 4 ↔ Exact Side Conditions)

| Mathematical Concept / Source Ref | Lean Identifier (`Module:Line`) | Exact Inequality / Side Condition / Boundary |
| :--- | :--- | :--- |
| **FoundationSpec** (Algebraic Strong Farkas & exact `A1`/`A2`/`A3` recovery) | `FoundationSpec_Prop` / `foundationSpec` (`Statement.lean:602–635`; `AlgebraicFarkas.lean:279,311`; `FoundationSpec.lean:48,305,311,345,371,517,572,625`) | Unconstrained & nonneg Strong Farkas (`0` topology); `A1 Thm. 1`/`5` at $`\eta = 0, p = 0`$; `A2 Thm. 4.1`/`Cor. 4.9` at $`\eta = 1`$, `Thm. 4.5` ($`w`$-fold identity at $`\delta = 1`$, interpreted as deterrence thresholds strictly for $`v > 0, 0 < p \le 1, w \ge 1`$; at $`p = 0`$, Lean totalized division yields $`0 = 0`$ while no finite stake deters $`v > 0`$), `Cor. 4.8` ($`Y^\star(n,k,1)=n`$), `Cor. B.1`; `A3 Sec. 2` hierarchy `PureNE ⊆ MixedNE ⊆ CE ⊆ CCE ⊆ IRCP` & `Lems. 3.1, 4.1` |
| **Main Thm 1(a)** (Bilateral $`\eta`$-transfer equivalence) | `MainTheorem1_Prop` cl. 1 (`Statement.lean:643–647`; `EtaCollusionCone.lean:78,129`) | $`\forall \eta \in [0, 1]`$: $`\mathsf{HasEtaTransfer}(W, x, \eta) \iff 0 \le \Phi_\eta(W, x) \iff \forall \theta \in \{\eta, 1\}^W,\; 0 \le \sum_{i\in W}\theta_i x_i`$ |
| **Main Thm 1(b)** (Condition-number conical cover `IFF`, `A2 Cor. 4.9`, $`1/\eta`$ slashing) | `MainTheorem1_Prop` cl. 2–4 (`Statement.lean:649–672`; `EtaCollusionCone.lean:257,517,550`) | $`W \ne \varnothing, \varepsilon \ge 0, \eta \in [0, 1], p \ge 0, s_i \ge 0`$: `EtaCollusionSound ↔ HasEtaCover` ($`\exists \Lambda \ge 0, \eta\Lambda \le \lambda_i \le \Lambda`$); at $`\varepsilon = 0, \eta = 1`$: strict $`\sum \langle u_i, d\rangle < p \sum s_i`$ on all harmful $`d`$; for $`\eta \in (0, 1), g_2 < \eta g_1`$: $`\tau_2^\star = \eta g_1 - g_2 = \eta \tau_1^\star`$ |
| **Main Thm 1(c)** (3-outcome lottery Non-Monotonicity Paradox) | `MainTheorem1_Prop` cl. 5 (`Statement.lean:674–683`; `EtaCollusionCone.lean:613,657`) | $`\forall M > 0, \eta \in [0, 1]`$: $`\{1, 2\}`$ is sound for all $`\eta \in [0, 1]`$, whereas adding $`u_3 = (-M, 0, 0)`$ to unanimity $`\{1, 2, 3\}`$ is sound **iff** $`\eta M < 2`$ (open boundary; breaks at $`d_{\mathrm{dev}} = (-1/3, 1/6, 1/6)`$ with $`\langle u_P, d_{\mathrm{dev}}\rangle = -1/3`$ and $`\Phi_\eta = (\eta M - 2)/3`$) |
| **Main Thm 2(a)** (All-winning equivalence, strict-deterrence infimum $`Y^\star`$, AM-GM & $`\delta`$-tight $`r`$-core) | `MainTheorem2_Prop` cl. 1–5 (`Statement.lean:689–714`; `NonConvexStaking.lean:157,242,373,405,441`) | $`n \ge 2, 0 \le k \le n - 1, \eta \in [0, 1], y_i \ge 0`$: minimal-winning $`\iff`$ all-winning on $`(n-k)\text{-of-}n`$; strict lower bound $`Y^\star(n, k, \eta) < \sum y_i`$ (exact **infimum** for strict deterrence); squared AM-GM $`(Y^\star - k - \eta(n-2k))^2 \ge 4\eta(1-\eta)km`$; $`r`$-core profiles approach $`f(r)`$ with total stake $`f(r) + \frac{k+r}{r}\delta`$ as positive slack $`\delta \to 0^+`$ |
| **Main Thm 2(b)** (3-regime phase transition, seams & general proper monotone bounds) | `MainTheorem2_Prop` cl. 6–10 (`Statement.lean:716–753`; `NonConvexStaking.lean:569,758,790,866,938`) | Regime 1 ($`Y^\star = n`$, uniform envelope) iff $`\eta \ge \frac{m-1}{n-1}`$; Regime 3 ($`Y^\star = f(1)`$, 1-core envelope) iff $`k = 0 \vee m = 1 \vee \eta \le \frac{2}{km+2}`$; Regime 2 ($`k \ge 1, m \ge 3`$): strict interior $`2 \le r^\star \le m - 1`$; exact seam equalities at $`\eta_1, \eta_2`$; general proper monotone blocking-set upper bounds + strict minimal-vs-all gap on `veto1Of3Rule` / `veto2Of3Rule` for $`0 < \delta < \eta \le 1`$ |
| **Main Thm 2(c)** (Universal non-convexity & $`S_n`$ symmetrization failure) | `MainTheorem2_Prop` cl. 11 (`Statement.lean:755–767`; `NonConvexStaking.lean:1063,1107`) | $`\forall n \ge 2, 0 \le k \le n - 2, \eta \in [0, \frac{n-k-1}{n-1})`$: every permutation $`\pi \cdot y`$ strictly deters all winning coalitions, yet $`S_n`$-average $`\bar{y}_i < 1`$ satisfies $`\Phi_\eta(W, \mathbf{1}-\bar{y}) \ge 0`$ (`> 0` for $`\eta > 0`$) and `HasEtaTransfer` on **every** winning $`W`$ |
| **Main Thm 3(a)–(b)** (Unaudited `IRCP` vs. `MixedNE` safety equivalence & infinitesimal `CCE` jump) | `MainTheorem3_Prop` cl. 1–2 (`Statement.lean:776–797`; `MediatedEquilibria.lean:136,337`) | At $`\tau = 0`$: safety against all `IRCP` distributions $`\iff`$ safety against all `MixedNE` distributions $`\iff`$ veto-set conical cover (`A1 Prop. 6` extended to `IRCP` safety; note equilibrium sets themselves differ on zero-payoff games). Under $`\forall i, \tau_i > 0`$ and $`\forall W \in \mathcal{W}, \exists i \in W, x_i \le 0`$: `Variant I` `CCE` has `execProb = 0`, `Variant II` has `HasStrategicEnforcement` (`A3 Thm. 4.1`) & unique `CCE = {0}` |
| **Main Thm 3(c)** (Maximin collapse, division-free `IRCP` ceiling, extortion & scapegoat) | `MainTheorem3_Prop` cl. 3–6 (`Statement.lean:799–846`; `MediatedEquilibria.lean:577,1155,1329,1433`) | Proper non-dictatorial $`\mathcal{W}`$, $`\tau_i \ge 0`$: pure = mixed = correlated maximin = `reservationVal`; `execProb · (1 + Λ★) ≤ 1` with constructive attainment in both Variants; symmetric $`1 \le k \le n - 2`$: extortion ($`x = -x_v < 0`$) floor $`q^\star = \frac{n x_v}{n x_v + (n-k)\tau}`$; rotating scapegoat ($`x = +x_v > 0`$) pure NE for $`\tau \le x_v`$, unique `CCE` iff $`\tau > x_v`$, `IRCP` w.p. `1` up to $`\frac{n}{n-k}x_v`$, unique `IRCP` (`HasAffineEnforcement`) iff $`\tau > \frac{n}{n-k}x_v`$ |
| **Main Thm 4(a)** (Scalar re-entry Bellman zero-uniqueness & 4-step geometric-sum threshold comparison, motivated by `A2 Sec. 7`) | `MainTheorem4_Prop` cl. 1–3 (`Statement.lean:853–872`; `DynamicMDP.lean:41,96,131`) | $`\rho \in [0, 1)`$: unique nonnegative fixed point $`V = 0 \iff G \le K`$; $`\forall w \ge 2, v > 0, p, \delta \in (0, 1)`$: $`F_{\mathrm{act}}^\star < F_{\mathrm{pass}}^\star(w) < F_{\mathrm{pv}}^\star(w) < F_{\mathrm{end}}^\star(w)`$, $`F_{\mathrm{pass}}^\star(w) < F_{\mathrm{no\text{-}rev}}^\star`$, exact $`(1 - (\delta(1-p))^w)(F_{\mathrm{no\text{-}rev}}^\star - F_{\mathrm{pass}}^\star) = (\delta^w - (\delta(1-p))^w)F_{\mathrm{no\text{-}rev}}^\star \le \delta^w(1 - (\delta(1-p))^w)F_{\mathrm{no\text{-}rev}}^\star`$ |
| **Main Thm 4(b)** (Conditional discounted MDP $`\eta`$-lifting, shaping identity vs. transfer sign & positive-transfer unanimity failure) | `MainTheorem4_Prop` cl. 4–6 (`Statement.lean:874–935`; `DynamicMDP.lean:517,697,878`) | Statewise all-winning $`\eta`$-cover lifts to finite-$`T`$ & infinite-horizon returns **for every valid history-adaptive policy $`\pi`$ whose action distribution at each $`(t, h, s)`$ satisfies either $`\mathrm{Adv}_P \ge 0`$ or $`\mathsf{HasEtaTransfer}(W, \mathrm{Adv}_i - p\,\mathrm{stake}(s,i), \eta)`$ for some $`W \in \mathcal{W}_s`$**; reward-space $`r_P = \sum \lambda_i r_i + \mathcal{T}h`$ yields the exact return-shift identity $`\Delta_P = \sum_i \lambda_i \Delta_i`$ for every valid policy $`\pi`$, and implies $`\Delta_P \ge 0`$ **whenever** $`\mathsf{HasEtaTransfer}(\mathrm{univ}, \Delta, \eta)`$ holds; in the positive-transfer extension ($`\eta > 0`$), 1-state 4-action MDP breaks unanimity safety with $`\Delta_P < 0`$ and nonnegative ($`\ge 0`$) post-transfer gains at $`\eta M = 2`$ ($`M \ge 2`$) and strictly positive ($`> 0`$) gains for all 3 reviewers when $`\eta M > 2`$ ($`M > 2`$) |
| **Main Thm 4(c) (`NV1`–`NV5`)** (Concrete rational witnesses for selected clauses) | `NVSuite_Prop` / `nvSuite` (`Statement.lean:939–978`; `Witnesses.lean:46,78,101,135,167,213,260`) | `NV1` (`1b-iii`, `1c`: $`M=4`$ sound at $`1/3`$, unsound at $`1/2`$; $`7/6`$ vs. $`7/2`$); `NV2` (`2a–2b`: $`Y^\star(4,1,1/2)=15/4 < 4`$, `veto1Of3`/`veto2Of3` gaps $`99/100, 49/100`$); `NV3` (`3c-iii–iv`: $`q=3/4`$, $`\tau=2`$ pure NE, $`\tau=5/2`$ gap, $`\tau=31/10`$ affine); `NV4` (`4a`: $`2 < 18/7 < 18/5 < 9/2 < 6`$); `NV5` (`mdpWitness2` checks MDP validity and policy-independent shaping return $`7/3`$ for `4b-ii` without instantiating `(4b-i)` lifting premises; `4b-iii` positive-transfer counterexample $`\Delta_P = -4/3`$ with post-transfer gains $`[1/6, 1/6, 4/3]`$) |

---

## 4. Specification Sanity Checks (`SpecSanity`) & Implicit Conventions

Every check below is machine-checked in `CollusionAuth/Master.lean` (`nvSuite`) or in [`scripts/specification_checks.lean`](scripts/specification_checks.lean) (executed in CI, zero `IO.`).

### 4.1 Positive Examples & Negative Trap Counterexamples
- **Negative traps formally refuted (`scripts/specification_checks.lean` §1):** 3-outcome non-monotonicity collapse at $`M = 4, \eta = 1/2`$ (`invalid_paradox_m4_eta_half_unsound`), $`S_n`$-symmetrization destroying deterrence across all winning coalitions at $`n = 4, k = 1, \eta = 1/2`$ (`invalid_symmetrization_destroys_deterrence_n4_k1`), minimal-only hostage profiles failing strictly on the grand coalition for `veto1Of3Rule` and `veto2Of3Rule` (`invalid_veto_minimal_only_fails_grand_coalition`), `IRCP` extortion floor $`q = 3/4 > 0`$ while `CCE` executes w.p. `0` (`invalid_extortion_floor_never_zero`), and 1-state 4-action MDP positive-transfer ($`\eta > 0`$) unanimity-safety failure at $`M = 4, \delta = 3/4, \eta = 3/4`$ (`invalid_a1_cor7_unanimity_breakdown_m4`).
- **Positive & worked-example checks (`scripts/specification_checks.lean` §2):** `NV1` soundness at $`M = 4, \eta = 1/3`$ & exact $`3\times`$ slashing amplification (`positive_nv1_paradox_sound_and_amplification`), `NV2` strict interior core $`15/4 < 4`$ (`positive_nv2_strict_interior_core`), `NV3` sharp $`\tau = 2`$ / $`5/2`$ / $`31/10`$ rotating-scapegoat regimes (`positive_nv3_scapegoat_regime_transitions`), `NV4` exact 4-step dynamic chain $`2 < 18/7 < 18/5 < 9/2 < 6`$ (`positive_nv4_four_step_dynamic_chain`), and `NV5` 2-state MDP validity & exact $`7/3`$ potential-shaping invariance (`positive_nv5_mdp2_potential_shaping`).

### 4.2 Dual-Definition & Derived Equivalences
- Bilateral transfer-matrix existence equals both the concave piecewise-linear potential $`\Phi_\eta \ge 0`$ and the $`2^{\lvert W\rvert}`$ corner linear inequalities: `hasEtaTransfer_iff_phiEta` (`EtaCollusionCone.lean:129`) & `phiEta_nonneg_iff_corners` (`EtaCollusionCone.lean:78`).
- Pure algebraic Fourier–Motzkin Strong Farkas Lemma (`0` topology) for unconstrained, nonnegative, homogenized bounded-implication, and conical systems: `farkas_iff`, `nonneg_farkas_iff`, `bounded_nonneg_implication_iff`, `cone_implication_iff` (`AlgebraicFarkas.lean:279,311,384,470`).
- Minimal-winning strict deterrence equals all-winning strict deterrence on homogeneous $`(n-k)\text{-of-}n`$ threshold rules: `strictlyDetersMinimal_iff_all_threshold` (`NonConvexStaking.lean:157`).
- Pure maximin = mixed maximin = correlated minmax = `reservationVal`, yielding `isIRCP_iff_reservation`: `maximin_collapse` & `isIRCP_iff_reservation` (`MediatedEquilibria.lean:577,674`).
- Finite-horizon telescoping performance-difference identity for arbitrary history-adaptive policies: `mdp_finite_telescoping` (`DynamicMDP.lean:496`).

### 4.3 Primary-Source Baseline Reproductions (`A1`, `A2`, `A3`)
- **Collina–Goel–Roth–Sengupta `A1 Thm. 1 / Thm. 5` (at $`\eta = 0, p = 0`$):** `foundation_a1_recovery` (`FoundationSpec.lean:48`) recovers conical coverage soundness verbatim; `unaudited_hierarchy_iff` (`MediatedEquilibria.lean:136`) recovers `A1 Prop. 6` and extends it to `IRCP`.
- **Lin–Yu–Lai–Zhang `A2 Thm. 4.1 / Thm. 4.5 / Cor. 4.8–4.9 / Cor. B.1` (at $`\eta = 1`$):** `foundation_a2_tu_deterrence`, `foundation_a2_thm45`, `foundation_a2_cor48`, and `foundation_a2_corB1` (`FoundationSpec.lean:305,311,345,371`) recover every A2 boundary verbatim.
- **Sandomirskiy–Wincelberg `A3 Sec. 2 / Lem. 3.1 / Lem. 4.1`:** `pureNE_to_mixedNE`, `mixedNE_to_ce`, `ce_to_cce`, `cce_to_ircp`, `a3_lem31_affine_enforcement`, and `a3_lem41_strategic_enforcement` (`FoundationSpec.lean:404–572`) reproduce the complete equilibrium inclusion chain and enforcement uniqueness lemmas.

### 4.4 Condition Mutation Audit Table

| Dropped / Weakened Hypothesis | What Breaks (Concrete Counterexample / Failure) |
| :--- | :--- |
| Drop `η * M < 2` in `MainTheorem1_Prop` `(1c)` | At $`M = 4, \eta = 1/2`$, `NV1` proves $`\neg\mathrm{EtaCollusionSound}`$ on the 3-reviewer unanimous panel via $`d_{\mathrm{dev}} = (-1/3, 1/6, 1/6)`$ (`Phi_eta = 0`, `dot uP d = -1/3`) |
| Drop `η * (n - 1) < n - k - 1` in `MainTheorem2_Prop` `(2c)` | For $`\eta \ge \frac{n-k-1}{n-1}`$, the uniform staking envelope achieves the infimum $`Y^\star = n`$ (approached by $`y_i \equiv 1 + \delta/m`$), so $`S_n`$-symmetrization preserves deterrence for uniform profiles |
| Replace all-winning by minimal-winning on non-threshold rules | On `veto1Of3Rule` ($`M = 2`$) and `veto2Of3Rule` ($`M = 3`$) at $`\eta = 1/2, \delta = 1/100`$, minimal-only hostage profiles deter all minimal winning coalitions yet fail strictly on the grand coalition $`N`$ with $`\Phi_{1/2} = 99/100, 49/100 > 0`$ |
| Drop `IsNonDictatorial Wrule` in `MainTheorem3_Prop` `(3c)` | If $`\{i\} \in \mathcal{W}`$ (dictator), reviewer $`i`$ with $`x_i > \tau_i`$ can unilaterally enforce execution by voting `true`, raising pure maximin to $`x_i - \tau_i > 0`$ above `reservationVal = 0` |
| Drop `2 ≤ w` or `p < 1` in `MainTheorem4_Prop` `(4a)` | At $`w = 1`$, $`A = B = 1`$ and $`\delta^{w-1} = 1`$, so $`F_{\mathrm{act}}^\star = F_{\mathrm{pass}}^\star = F_{\mathrm{pv}}^\star = F_{\mathrm{end}}^\star = v/p`$; at $`p = 1`$, $`B = 1`$, so $`F_{\mathrm{pass}}^\star = F_{\mathrm{pv}}^\star`$ |
| Drop `2 < M` in strict positive-transfer unanimity failure (`MainTheorem4_Prop` `(4b-iii)`) | When $`M = 2`$, the maximum possible $`\eta M`$ over $`\eta \in [0, 1]`$ is $`2`$, allowing only nonnegative ($`\ge 0`$) post-transfer gains at $`\eta = 1`$ rather than strictly positive (`> 0`) gains for all three reviewers |

### 4.5 Implicit Conventions & Edge-Case Notes
1. **Finite discrete domains & zero-based indexing:** Outcome spaces $`\Omega`$, action sets $`A`$, state spaces $`\mathcal{S}`$, and reviewer panels `Fin n` are arbitrary `[Fintype]` finite types with `0`-based indexing (`i = 0, 1, ..., n - 1`), avoiding measure-theoretic overhead while preserving exactness over all finite distributions.
2. **Division-free specifications:** `IsPermSymAvg`, `CartelFeasible`, `geomSumA`, `geomSumB`, `MainTheorem2_Prop` AM-GM, and `MainTheorem3_Prop` extortion/scapegoat boundaries are stated in cleared-denominator form so zero-division edge cases never arise.
3. **Computable vs. noncomputable split:** `24` real-division / `if`-prop / `tsum` definitions in `CollusionAuth/Statement.lean` are `noncomputable def`, whereas `78` exported computable definitions (`72` Tier 1a real/`Finset`/game/MDP/spec defs under standard three axioms, `6` Tier 1b strictly choice-free discrete defs inside `[propext, Quot.sound]`) are audited `!isNoncomputable && !isUnsafe` in `scripts/check_axioms.lean`.
4. **Lean 4.36 `module` headers & zero compiler warnings:** All `12` `.lean` files (`CollusionAuth.lean`, 9 modules in `CollusionAuth/`, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`) carry Lean 4.36 `module` headers (`Statement.lean` uses `@[expose] public section` at `982` lines / `55,815` bytes), and `lake build` completes with **zero** errors and **zero** compiler warnings.

---

## 5. Manuscript-to-Lean Deviations

Every mathematical theorem in `paper/Main.tex` is proved verbatim in Lean 4.36.0 (`CollusionAuth/Master.lean`) with **zero** unproven hypotheses, **zero** `sorry`s, and **zero** custom axioms. The following five transparent specification and scope conventions bridge prose and Lean syntax:

1. **Scope qualification of Clause `(3b)` vs. `(3c-iii)` (`[m1]`):** `MainTheorem3_Prop` clause `(3b)` (`infinitesimal_cce_jump`) formalizes the infinitesimal accountable-audit `CCE` safety jump and `Variant II` strategic enforcement specifically for **A1-sound harmful profiles** ($`\forall W \in \mathcal{W},\; \exists i \in W,\; x_i \le 0`$) under arbitrary strictly positive slashes $`\tau_i > 0`$. The separate positive-gain regime $`0 < x_i < \tau_i`$ on symmetric $`(n-k)\text{-of-}n`$ committees is proved in clause `(3c-iii)` (`rotating_scapegoat_multiplier`); we do not claim a general heterogeneous $`x_i < \tau_i`$ dominance theorem inside clause `(3b)`.
2. **Pure vs. mixed maximin inside `HasAffineEnforcement` (`[n1]`):** `HasAffineEnforcement` (`CollusionAuth/Statement.lean:409`) uses `IsPureGuaranteed` rather than `IsMixedGuaranteed`. This is completely sound for `FoundationSpec`'s sufficiency direction (`a3_lem31_affine_enforcement`, reproducing `A3 Lem. 3.1`) and matches mixed maximin **identically** on `payoffVarII` in clause `(3c-iii)` because `maximin_collapse` (`(3c-i)`) proves pure maximin = mixed maximin = correlated minmax = `0` whenever $`x_i \ge 0`$; on arbitrary abstract normal-form games without maximin collapse, Sandomirskiy–Wincelberg's general `A3 Thm. 3.1` uses mixed maximin.
3. **Bellman baseline return, policy condition, shaping witness scope & $`\eta = 0`$ link (`[n2]`):** In `MainTheorem4_Prop` clause `(4b-i)` (`mdp_eta_collusion_lifting`), the lifting bound is stated directly against `V0P s0` under `IsBellmanValue mdp π0 rP V0P` (where `V0P s0 = discountedReturn mdp (markovToHist π0) s0 rP` is an immediate one-line corollary of `mdp_finite_telescoping` at `π = markovToHist π0`) and applies specifically to valid history-adaptive policies obeying the history-by-history, state-by-state principal-advantage or winning-coalition transfer condition. In `(4b-ii)`, the reward decomposition gives the exact return-shift identity $`\Delta_P = \sum_i \lambda_i \Delta_i`$ for every valid policy, while $`\Delta_P \ge 0`$ additionally requires `HasEtaTransfer Finset.univ Δ η`. In `(4b-iii)`, the counterexample operates in the positive-transfer extension ($`\eta > 0`$), whereas the $`\eta = 0`$ unanimity soundness link follows directly by combining `(1c)` with `(4b-ii)`. In `NV5`, `mdpWitness2` verifies MDP validity and policy-independent potential-shaping invariance ($`7/3`$) for `(4b-ii)` (without instantiating a winning rule, reviewers, or stakes for `(4b-i)`), while the existential `(4b-iii)` counterexample is witnessed in Lean (`nv5_witness`) by $`T_{2,0} = T_{2,1} = 2`$ (post-transfer gains $`[1/6, 1/6, 4/3]`$), and `verify/verify_collusion_auth.py` checks both that exact Lean witness and the balanced witness $`T_{2,0} = T_{2,1} = 20/9`$ (post-transfer gains $`[1/3, 1/3, 8/9]`$).
4. **`(F3)` deterrence-threshold domain & Lean totalized division at $`p = 0`$ (`[n3]`):** Inside `FoundationSpec_Prop` clause `(F3)`, the unrestricted Lean identity `∀ w v p, fPV w v p 1 = (w : ℝ) * fAct v p` interprets as a comparison of deterrence thresholds strictly for $`v > 0`$, $`0 < p \le 1`$, and $`w \ge 1`$. At $`p = 0`$, Lean's totalized real division evaluates $`v / 0 = 0`$, reducing both sides to $`0 = 0`$, whereas economically zero audit probability produces zero expected penalty $`p F = 0`$ on every finite stake and cannot offset any positive harm gain $`v > 0`$.
5. **Finite discrete domains, exploratory solver disclosure, and five preserved open boundaries:** All theorems are formalized over arbitrary finite discrete spaces (`[Fintype]`) with linear risk-neutral utilities and exogenous audit probability $`p`$. During preliminary hypothesis discovery (not shipped as proof evidence), exploratory exact rational LP/Farkas scripts were used solely for candidate-parameter discovery prior to exact verification. All **five** open boundaries—(1) exact strict-deterrence total-stake infimum characterization for arbitrary asymmetric weighted rules and heterogeneous signed gains $`x_i`$ under $`\eta \in (0, 1)`$ beyond blocking-set upper bounds, (2) unified $`(\eta, \mathrm{IRCP})`$ transferable-mediator cartels combining imperfect monetary transfers with mediated punishment threats, (3) multi-principal or endogenous-budget dynamic tracing games with partial transfer-graph observability, (4) continuous-action and nonlinear risk-averse utility extensions, and (5) cryptographic instantiation of accountable slashing and tracing probability $`p`$—remain explicitly open and unproved.

---

## 6. Complete 9-Module & Barrel SHA-256 Manifest

| # | File | Lines | Bytes | Src Thms | SHA-256 (first 16 hex; full for `Statement.lean` above) |
| :-: | :--- | --: | --: | --: | :--- |
| — | `CollusionAuth.lean` *(thin barrel)* | 22 | 847 | 0 | `289c06e29ecf8c95` |
| 0 | `CollusionAuth/Statement.lean` | 982 | 55,815 | 0 | `fcd42d3dea1549013134a0b0cbb628e07c005e06ba704edfb212e8ce18651be8` |
| 1 | `CollusionAuth/AlgebraicFarkas.lean` | 696 | 34,576 | 13 | `c0454b1020f5d4bd` |
| 2 | `CollusionAuth/FoundationSpec.lean` | 641 | 33,508 | 20 | `de21f72dac14e5a9` |
| 3 | `CollusionAuth/EtaCollusionCone.lean` | 763 | 40,042 | 11 | `e82455370f097e22` |
| 4 | `CollusionAuth/NonConvexStaking.lean` | 1,195 | 62,887 | 27 | `17788c623dea879e` |
| 5 | `CollusionAuth/MediatedEquilibria.lean` | 1,636 | 87,831 | 23 | `59d5a1b1b4866358` |
| 6 | `CollusionAuth/DynamicMDP.lean` | 978 | 53,435 | 28 | `9f483a44e6252fee` |
| 7 | `CollusionAuth/Witnesses.lean` | 265 | 12,923 | 10 | `5f427fa09c9edacc` |
| 8 | `CollusionAuth/Master.lean` | 149 | 8,034 | 8 | `a393cac217473c8f` |
| **Total** | **9 declaration modules + thin barrel** | **7,327** | **389,898** | **140** | *(147 non-internal kernel theorems / 261 non-internal / 535 total decls)* |
