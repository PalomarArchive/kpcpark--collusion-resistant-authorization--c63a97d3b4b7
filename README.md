# Auditable Collusion-Resistant Delegated Authorization: Imperfect-Transfer Cones, Non-Convex Staking Phase Transitions, and Mediated-Equilibrium Separation

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Human Audit: Statement.lean (982 lines)](https://img.shields.io/badge/Human%20Audit-Statement.lean%20(982%20lines)-blueviolet)](CollusionAuth/Statement.lean)
[![Verify CI](https://github.com/kpcpark/collusion-resistant-authorization/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/collusion-resistant-authorization/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25260758.svg)](https://doi.org/10.5281/zenodo.25260758)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`7,305` lines across `9` strictly acyclic Lean 4.36 `module`-header declaration modules plus `22`-line zero-declaration thin root barrel `CollusionAuth.lean` = `7,327` total lines in independent namespace `CollusionAuth`; `140` source theorems / `147` non-internal kernel theorems / `535` total kernel declarations; `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides, `0` compiler warnings; fail-closed `scripts/check_axioms.lean` with Tier 0 `.olean` isolation on `CollusionAuth.Statement`, Tier 1a/1b computability audit on `78` definitions [`6` strictly choice-free inside `[propext, Quot.sound]`, `72` under standard three axioms], Tier 2 audit on `75` principal theorems across all `8` proof modules strictly inside `[propext, Classical.choice, Quot.sound]`, Tier 3 extended source guard across all `11` non-exempt `.lean` files, machine-checked `scripts/specification_checks.lean` with zero `IO.`, and required sequential `lake env leanchecker -v` `.olean` replay) paired with a **proof-free human-auditable specification [`CollusionAuth/Statement.lean`](CollusionAuth/Statement.lean) (`982` lines, `55,815` bytes, `6` Mathlib-only public imports; mapped 1:1 to canonical anchors and the manuscript in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md))**, a **100% pure Python 3.10+ standard-library Zero-Float** exact verification suite (`verify/verify_collusion_auth.py` & `verify/test_verify.py`, `max_abs_error = "0"`), a self-contained full-proof standalone original manuscript (`paper/Main.tex`), and structured project metadata (`formalization.yaml` v0.4).

> **Auditable Collusion-Resistant Delegated Authorization: Imperfect-Transfer Cones, Non-Convex Staking Phase Transitions, and Mediated-Equilibrium Separation**
> Yoon-Jong Lee (2026) — Source-based formalization and extension unifying Natalie Collina, Surbhi Goel, Aaron Roth, and Sikata Bela Sengupta ([`arXiv:2609.15803v2`](https://arxiv.org/abs/2609.15803)), Tingyi Lin, Shawn Yu, Ruoran Lai, and Huanxi Zhang (NeurIPS 2026, [`arXiv:2609.36667v2`](https://arxiv.org/abs/2609.36667)), and Fedor Sandomirskiy and Ben Wincelberg ([`arXiv:2602.21470v1`](https://arxiv.org/abs/2602.21470)) via three free parameters $`(\eta, p, w)`$: recovering baseline theorems of all three works in `FoundationSpec` while adding imperfect-transfer criteria, homogeneous threshold-rule staking infima & general monotone blocking-set bounds addressing Lin et al.\ Section 8 Open Problem 4, mediated-equilibrium separations, and scalar re-entry / geometric-sum threshold comparisons & conditional discounted MDP lifting motivated by Lin et al.\ Section 7.

- **Zenodo Archive (Concept DOI, all versions):** [`10.5281/zenodo.25260758`](https://doi.org/10.5281/zenodo.25260758)
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25260759`](https://doi.org/10.5281/zenodo.25260759)
- **Repository:** [`kpcpark/collusion-resistant-authorization`](https://github.com/kpcpark/collusion-resistant-authorization)
- **Manuscript:** [`paper/Main.tex`](paper/Main.tex) · archival `v1.0.0` PDF [`paper/Main.pdf`](paper/Main.pdf) *(on this `palomar` branch, `paper/Main.pdf` is retained unchanged as the archival `v1.0.0` deposit while Round 2 prose scope clarifications are applied directly in `paper/Main.tex`, `formalization.yaml`, `README.md`, `REVIEW_GUIDE.md`, and `Challenge.lean` docstrings with zero Lean theorem/proof edits)*
- **Proof-free specification & audit map:** [`CollusionAuth/Statement.lean`](CollusionAuth/Statement.lean) · [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)
- **Formalization metadata:** [`formalization.yaml`](formalization.yaml)

---

## What a Human Must Check

Machine checking guarantees that every derivation obeys Lean 4's kernel rules, but human inspection is essential to confirm that the formal definitions faithfully capture imperfect bilateral side-transfer efficiency $`\eta \in [0, 1]`$, accountable audit/tracing probability $`p \in [0, 1]`$, context-reuse persistence window $`w \ge 1`$, proper monotone authorization rules $`\mathcal{W}`$, mediated equilibrium concepts (`NE ⊆ CE ⊆ CCE ⊆ IRCP`), and discounted MDP lifting. Inspect the single proof-free file **[`CollusionAuth/Statement.lean`](CollusionAuth/Statement.lean)** (`982` lines, `55,815` bytes, SHA-256 `fcd42d3dea1549013134a0b0cbb628e07c005e06ba704edfb212e8ce18651be8`) together with **[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)** (notation table, three-column boundary sheet, specification sanity checks, mutation audit table, and Manuscript-to-Lean deviations):

1. **Zero proof code & Mathlib-only isolation (Tier 0 `.olean` check):** `CollusionAuth/Statement.lean` carries a Lean 4.36 `module` header, declares `6` explicit `public import Mathlib.*` lines (`L3–L8`; `8` direct header imports including Lean 4's `2` implicit `Init` entries), `0` local imports (`0` other `CollusionAuth.*` modules), `0` user `theorem`/`lemma`/`example`/`by` proofs (`16` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`), and `113` non-internal / `139` total kernel declarations.
2. **Conservative three-parameter model fidelity (`FoundationSpec_Prop`):** Three free parameters $`(\eta, p, w)`$ unify and extend A1/A2/A3 verbatim: setting $`\eta = 0, p = 0`$ recovers `A1 Thm. 1` and `Thm. 5`; setting $`\eta = 1`$ recovers `A2 Thm. 4.1`, `Thm. 4.5`, `Cor. 4.8`, `Cor. 4.9`, and `Cor. B.1`; and `FoundationSpec_Prop` reproduces the full `A3 Sec. 2` equilibrium hierarchy (`PureNE ⊆ MixedNE ⊆ CE ⊆ CCE ⊆ IRCP`) plus `Lem. 3.1` and `Lem. 4.1`.
3. **Fail-closed kernel, computability, metadata & extended Tier 3 source audit (`scripts/check_axioms.lean` & `.github/workflows/verify.yml`):**
   - **Compile-time specification locks:** definitional equality between `collusionAuthMaster` (`CollusionAuth/Master.lean`) + all `6` top-level specification theorems and the `: Prop` specs in `CollusionAuth/Statement.lean`.
   - **Tier 0:** standalone `.olean` isolation of `CollusionAuth.Statement` (`trustLevel := 0, loadExts := false`).
   - **Tier 1a (`72` defs) & Tier 1b (`6` defs):** `78` exported computable definitions checked `!isNoncomputable && !isUnsafe`; `6` discrete definitions (`thresholdRule`, `veto1Of3Rule`, `veto2Of3Rule`, `IsNonDictatorial`, `VoteProfile`, `zeroProfile`) are strictly free of `Classical.choice` (`[propext, Quot.sound]`), while `72` real/`Finset`/game/MDP/specification definitions use standard `[propext, Classical.choice, Quot.sound]`.
   - **Tier 2 (`75` theorems):** principal theorems spanning all `8` proof modules strictly inside `[propext, Classical.choice, Quot.sound]` with `!isUnsafe`.
   - **Tier 3 & Lean 4.36 `module` guard:** verifies Lean 4.36 `module` headers, line/byte caps, zero `unsafe`/`implemented_by`/`extern`/`csimp` and zero extended forbidden tokens (`partial`/`initialize`/`run_cmd`/`IO.`/`Lean.Elab`/`opaque`/`macro`/`syntax`) across all `11` non-exempt `.lean` files, pure-stdlib `formalization.yaml` v0.4 cross-check, machine-checked `scripts/specification_checks.lean` (zero `IO.`), and required sequential `lake env leanchecker -v` `.olean` replay across all `9` declaration modules.

---

## 1. Summary of Main Results

| Result | Scope & Exact Statement | Lean Spec Theorem |
| :--- | :--- | :--- |
| **FoundationSpec (Algebraic Farkas & `A1`/`A2`/`A3` Recovery)** | Pure algebraic finite Fourier–Motzkin Strong Farkas duality (unconstrained & nonnegative, `0` topology) plus exact recovery of `A1 Thms. 1, 5`, `A2 Thms. 4.1, 4.5, Cors. 4.8–4.9, B.1`, and `A3 Sec. 2` (`PureNE ⊆ MixedNE ⊆ CE ⊆ CCE ⊆ IRCP`) & `Lems. 3.1, 4.1` | `foundationSpec` (`Master.lean` / `AlgebraicFarkas.lean` / `FoundationSpec.lean`) |
| **Main Theorem 1 ($`\eta`$-Collusion Cones, Stake Duality, $`1/\eta`$ Amplification & $`2/M`$ Paradox)** | **(1a)** Bilateral transfer-matrix existence `HasEtaTransfer W x η` $`\iff \Phi_\eta(W, x) = \sum_{i\in W}\min(\eta x_i, x_i) \ge 0 \iff \forall \theta \in \{\eta, 1\}^W, \sum \theta_i x_i \ge 0`$; **(1b)** $`(\varepsilon, \eta, p, s)`$-collusion-soundness $`\iff`$ condition-number conical cover ($`\exists \Lambda \ge 0, \eta\Lambda \le \lambda_i \le \Lambda`$ with polar slack $`\varepsilon + p\sum \lambda_i s_i`$), one-way `A2 Cor. 4.9` recovery at $`\varepsilon = 0, \eta = 1`$, and exact $`1/\eta`$ reluctant-reviewer slashing amplification ($`\tau_2^\star = \eta g_1 - g_2 = \eta \tau_1^\star`$); **(1c)** 3-outcome lottery Non-Monotonicity Paradox: adding $`u_3 = (-M, 0, 0)`$ to an always-sound 2-reviewer unanimous panel collapses soundness to $`\eta < 2/M \to 0`$ | `mainTheorem1` (`Master.lean` / `EtaCollusionCone.lean`) |
| **Main Theorem 2 (Non-Convex Staking Phase Transition & $`S_n`$ Symmetrization Failure — `A2 OP#4` Scoped Results)** | **(2a)** On homogeneous $`(n-k)\text{-of-}n`$ committees ($`m = n - k`$, homogeneous positive gain $`v > 0`$), minimal-winning $`\iff`$ all-winning strict deterrence; exact strict-deterrence total-stake **infimum** $`Y^\star(n, k, \eta) = \min_{1 \le r \le m} f_{n,k,\eta}(r)`$ (every strictly deterring profile obeys $`\sum y_i > Y^\star`$, approached arbitrarily closely by $`\delta`$-tight $`r`$-core hostage profiles as positive slack $`\delta \to 0^+`$), plus squared AM-GM bound $`(Y^\star - k - \eta(n-2k))^2 \ge 4\eta(1-\eta)km`$; **(2b)** seamless 3-regime phase transition for $`Y^\star`$: uniform envelope ($`r=m`$, infimum $`n`$) achieves $`Y^\star`$ iff $`\eta \ge \frac{m-1}{n-1}`$, minimal-blocking hostage envelope ($`r=1`$) achieves $`Y^\star`$ iff $`k = 0 \vee m = 1 \vee \eta \le \frac{2}{km+2}`$, strict interior $`2 \le r^\star \le m-1`$ between seams, plus general proper monotone blocking-set upper bounds and strict minimal-vs-all gap on `veto1Of3Rule`/`veto2Of3Rule` (exact asymmetric/heterogeneous stakes remain open in §4 #1); **(2c)** across all $`\eta \in [0, \frac{n-k-1}{n-1})`$, every permutation $`\pi \cdot y`$ deters all winning coalitions yet the $`S_n`$-average $`\bar{y}`$ fails deterrence on **every** winning coalition | `mainTheorem2` (`Master.lean` / `NonConvexStaking.lean`) |
| **Main Theorem 3 (Mediated Hierarchy, Infinitesimal `CCE` Jump, Extortion & $`\frac{n}{n-k}\times`$ Scapegoat)** | **(3a)** At $`\tau = 0`$, safety against all `IRCP` distributions $`\iff`$ safety against all `MixedNE` distributions $`\iff`$ veto-set conical cover (`A1 Prop. 6` extended to `IRCP` safety); **(3b)** on every A1-sound harmful profile ($`\forall W \in \mathcal{W}, \exists i \in W, x_i \le 0`$), any $`\tau_i > 0`$ forces `Variant I` `CCE` `execProb = 0` and `Variant II` `HasStrategicEnforcement` (`A3 Thm. 4.1`, unique `CCE = {0}`); **(3c)** for proper non-dictatorial rules, pure = mixed = correlated maximin = `reservationVal`; division-free `IRCP` cartel ceiling $`\Pr_\mu[S(a)\in\mathcal{W}](1 + \Lambda_{\mathrm{IRCP}}^\star) \le 1`$ with attainment; extortion floor $`q^\star = \frac{nx}{nx+(n-k)\tau} > 0`$ for $`x_i = -x < 0`$; and for $`x_i = +x > 0`$, sharp $`\tau \le x`$ pure NE / $`\tau > x`$ `CCE = {0}` vs. $`\tau \le \frac{n}{n-k}x`$ `IRCP` w.p. `1` / $`\tau > \frac{n}{n-k}x`$ `HasAffineEnforcement` (`A3 Thm. 3.1`) | `mainTheorem3` (`Master.lean` / `MediatedEquilibria.lean`) |
| **Main Theorem 4 & `NV1`–`NV5` (Scalar Re-Entry & 4-Step Thresholds, Conditional MDP $`\eta`$-Lifting & Positive-Transfer Unanimity Counterexample)** | **(4a)** Motivated by `A2 Sec. 7`, scalar re-entry Bellman zero-uniqueness ($`V = 0 \iff G \le K`$) and exact 4-step geometric-sum audit-threshold comparison $`F_{\mathrm{act}}^\star < F_{\mathrm{pass}}^\star(w) < F_{\mathrm{pv}}^\star(w) < F_{\mathrm{end}}^\star(w)`$ plus $`F_{\mathrm{pass}}^\star(w) < F_{\mathrm{no\text{-}rev}}^\star`$ with algebraic $`\delta^w`$ convergence rate; **(4b)** conditional statewise all-winning discounted MDP $`\eta`$-collusion lifting (finite & infinite horizon, for valid history-adaptive policies satisfying the history- and state-wise principal-advantage or winning-coalition $`\eta`$-transfer condition), reward-space `A1 Def. B.1` potential-shaping return identity (and nonnegativity under feasible $`\eta`$-transfers), and a 1-state 4-action MDP counterexample in the positive-transfer extension ($`\eta > 0`$) showing unanimity safety fails with nonnegative post-transfer reviewer gains at $`\eta M = 2`$ ($`M \ge 2`$) and strictly positive gains when $`\eta M > 2`$ ($`M > 2`$); **(4c)** five concrete rational kernel witnesses `NV1`–`NV5` checking selected clauses (`1b-iii`, `1c`, `2a–2b`, `3c-iii–iv`, `4a`, `4b-ii` shaping via `mdpWitness2`, and `4b-iii`) | `mainTheorem4` & `nvSuite` (`Master.lean` / `DynamicMDP.lean` / `Witnesses.lean`) |

---

## 2. Lean-vs-Prose & Transparency Boundaries

Full details are tabulated in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §5 (`Manuscript-to-Lean Deviations`):

- **Clause `(3b)` vs. `(3c-iii)` scope (`[m1]`):** Clause `(3b)` (`infinitesimal_cce_jump`) proves the infinitesimal `CCE` safety jump and `Variant II` strategic enforcement for A1-sound harmful profiles ($`\forall W \in \mathcal{W}, \exists i \in W, x_i \le 0`$) under any $`\tau_i > 0`$; the positive-gain regime $`0 < x_i < \tau_i`$ is established separately in clause `(3c-iii)` (`rotating_scapegoat_multiplier`).
- **Pure vs. mixed maximin in `HasAffineEnforcement` (`[n1]`):** `HasAffineEnforcement` uses `IsPureGuaranteed`, which is completely sound for `A3 Lem. 3.1` sufficiency and exact on `payoffVarII` via maximin collapse (`(3c-i)`), whereas general normal-form `A3 Thm. 3.1` uses mixed maximin.
- **Bellman baseline return, policy condition & $`\eta = 0`$ link (`[n2]`):** Clause `(4b-i)` directly bounds `discountedReturn mdp π s0 rP - V0P s0` under `IsBellmanValue mdp π0 rP V0P` (`V0P s0 = discountedReturn mdp (markovToHist π0) s0 rP` is a one-line corollary) for valid policies obeying the history-by-history, state-by-state principal-advantage or winning-coalition transfer condition, and `(4b-iii)`'s $`\eta = 0`$ soundness link follows from `(1c)` + `(4b-ii)`.
- **`(F3)` totalized division at $`p = 0`$ (`[n3]`):** The unrestricted Lean identity `fPV w v p 1 = (w : ℝ) * fAct v p` inside `FoundationSpec_Prop` is interpreted as a deterrence-threshold comparison strictly for $`v > 0`$, $`0 < p \le 1`$, and $`w \ge 1`$; at $`p = 0`$, Lean's totalized real division evaluates $`v / 0 = 0`$ (yielding $`0 = 0`$), whereas economically zero audit probability imposes zero expected penalty on every finite stake and cannot deter any positive gain $`v > 0`$.

---

## 3. Standalone Python Verification Suite & Exploratory Solver Disclosure

The standalone verifier in [`verify/verify_collusion_auth.py`](verify/verify_collusion_auth.py) (`verify/test_verify.py`, `7` pytest tests, `< 1s`) uses **100% Python 3.10+ standard library only** under **strict Zero-Float exact arithmetic** (`fractions.Fraction` and arbitrary-precision integers, `0` float literals, `0` true-division `/` operators, `max_abs_error = "0"`; `pytest` is used solely as the optional test runner; see [`verify/requirements.txt`](verify/requirements.txt)).

- **Exploratory solver disclosure:** During preliminary hypothesis discovery (not shipped as proof evidence), exploratory exact rational LP and Farkas scripts were used solely for heuristic candidate-parameter search prior to exact verification. Every check in `verify/verify_collusion_auth.py` is 100% pure-stdlib Zero-Float exact arithmetic, and every theorem in the paper is proved in the Lean 4.36.0 kernel.

---

## 4. Open Boundaries Preserved

The following **five** questions remain **open** and are not claimed:

1. **Asymmetric weighted authorization rules and heterogeneous signed gains $`x_i`$ under $`\eta \in (0, 1)`$:** Main Theorem 2's exact 3-regime strict-deterrence total-stake infimum $`Y^\star(n, k, \eta)`$ and $`S_n`$-symmetrization failure assume symmetric $`(n-k)\text{-of-}n`$ committees with homogeneous positive gains $`v > 0`$; exact total-stake infimum characterization for arbitrary asymmetric weighted rules and mixed-sign gains $`x_i`$ beyond the universal blocking-set upper bound remains open.
2. **Unified $`(\eta, \mathrm{IRCP})`$ transferable-mediator cartels:** Main Theorem 3 analyzes mediated `IRCP` cartels without monetary side transfers, while Main Theorems 1, 2, and 4b analyze $`\eta`$-transfer coalitions without mediated punishment threats; exact harm ceilings and enforcement thresholds for unified $`(\eta, \mathrm{IRCP})`$ cartels combining both mechanisms simultaneously remain open.
3. **Multi-principal or endogenous-budget dynamic tracing games:** Extending the dynamic accountability chain to multi-principal oversight or endogenous audit-budget allocation under partial observability of side-transfer graphs remains open.
4. **Continuous action spaces and nonlinear risk-averse utilities:** Extending the $`\eta`$-cone condition-number duality and `IRCP` cartel ceiling beyond finite discrete domains and linear risk-neutral utilities to continuous actions or risk-averse preferences remains open.
5. **Cryptographic instantiation of accountable slashing and tracing probability $`p`$:** Concrete cryptographic commitment, tracing, and stake-slashing protocols realizing exogenous tracing hazard $`p`$ remain future work.

---

## 5. Repository Layout

```text
collusion-resistant-authorization/
├── CollusionAuth.lean                  # Thin 0-declaration root barrel (22L, module header)
├── CollusionAuth/
│   ├── Statement.lean                  # Module 0: Proof-free Mathlib-only spec (982L, 0 user thms)
│   ├── AlgebraicFarkas.lean            # Module 1: Pure algebraic Fourier-Motzkin Farkas & attainment (696L)
│   ├── FoundationSpec.lean             # Module 2: Exact A1 / A2 / A3 canonical anchor recovery (641L)
│   ├── EtaCollusionCone.lean           # Module 3: Main Thm 1: transfer IFF, eta-cover, 1/eta & 2/M paradox (763L)
│   ├── NonConvexStaking.lean           # Module 4: Main Thm 2: Y*, 3-regime transition, veto gap & S_n failure (1,195L)
│   ├── MediatedEquilibria.lean         # Module 5: Main Thm 3: IRCP/MixedNE safety equiv, CCE jump, ceiling & scapegoat (1,636L)
│   ├── DynamicMDP.lean                 # Module 6: Main Thm 4a-4b: 4-step Bellman chain, conditional MDP lifting & η>0 counterexample (978L)
│   ├── Witnesses.lean                  # Module 7: Main Thm 4c: constructive rational witnesses NV1-NV5 (265L)
│   └── Master.lean                     # Module 8: All 6 top-level specs & collusionAuthMaster (149L)
├── scripts/
│   ├── check_axioms.lean               # Fail-closed Tier 0 / 1a / 1b / 2 / 3 extended audit (module header)
│   └── specification_checks.lean       # Machine-checked SpecSanity checks, zero IO. (module header)
├── verify/
│   ├── verify_collusion_auth.py        # Pure-stdlib Zero-Float exact verifier (max_abs_error = "0")
│   ├── test_verify.py                  # 7 pytest verification checks (< 1s)
│   └── requirements.txt                # Zero external runtime dependencies
├── paper/
│   ├── Main.tex                        # Self-contained full-proof manuscript (Round 2 textual scope clarifications on palomar)
│   └── Main.pdf                        # Archival v1.0.0 PDF (Zenodo doi:10.5281/zenodo.25260759; preserved unchanged)
├── .github/workflows/verify.yml        # Serial build, module/Tier-3/YAML guards, check_axioms, leanchecker, pytest
├── formalization.yaml                  # Mathlib-initiative v0.4 formalization metadata
├── REVIEW_GUIDE.md                     # Notation, 3-col boundary sheet, SpecSanity, SHA-256 & Deviations
├── CITATION.cff                        # Machine-readable citation metadata
├── lakefile.toml / lake-manifest.json / lean-toolchain
└── LICENSE                             # MIT License
```

---

## AI-Assistance and Methodology Disclosure

In the spirit of full scientific transparency, proof exploration, exact Python verification coding, Lean 4 formalization, and manuscript drafting were predominantly AI-assisted using Google Antigravity under the author's direction. The human author directed problem selection, model minimalism and canonical-anchor fidelity, soundness constraints, line-by-line auditing of `CollusionAuth/Statement.lean` against the rendered PDFs of the canonical anchors (`arXiv:2609.15803v2`, `arXiv:2609.36667v2`, `arXiv:2602.21470v1`), prior-art attribution separating classical foundations, and explicit preservation of Lean-vs-prose and all five open-problem boundaries. All mathematical claims are independently machine-checked by the Lean 4.36.0 kernel against pinned Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) without `sorry`, custom axioms, compiler overrides, or meta/IO escape hatches.

---

## Contact

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
