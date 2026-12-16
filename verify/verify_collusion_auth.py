"""Pure-stdlib Zero-Float exact verifier for Auditable Collusion-Resistant Delegated Authorization.

Standalone companion verification suite for the Lean 4.36.0 + Mathlib4 formalization
in `CollusionAuth/` (`CollusionAuth/Statement.lean` through `CollusionAuth/Master.lean`).
Uses 100% Python 3.10+ standard library only under strict Zero-Float exact arithmetic
(`fractions.Fraction` and arbitrary-precision integers; zero float literals, zero
true-division `/` operators, `max_abs_error == "0"`).
"""

from __future__ import annotations

import itertools
import json
import pathlib
import re
import time
from fractions import Fraction
from typing import Any, Callable, Sequence

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
_Z = Fraction(0)
_ONE = Fraction(1)
_HALF = Fraction(1, 2)

STATEMENT_ONLY_IMPORTS: tuple[str, ...] = (
    "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    "Mathlib.Data.Finset.Card",
    "Mathlib.Data.Fintype.BigOperators",
    "Mathlib.Data.Fintype.Perm",
    "Mathlib.Data.Fintype.Pi",
    "Mathlib.Topology.Algebra.InfiniteSum.Real",
)

EXPECTED_MODULES: tuple[str, ...] = (
    "Statement",
    "AlgebraicFarkas",
    "FoundationSpec",
    "EtaCollusionCone",
    "NonConvexStaking",
    "MediatedEquilibria",
    "DynamicMDP",
    "Witnesses",
    "Master",
)

OPEN_BOUNDARIES: tuple[str, ...] = (
    "Exact min-total-stake characterization for arbitrary asymmetric weighted rules and heterogeneous signed reviewer gains x_i under eta in (0, 1) beyond the universal blocking-set upper bound.",
    "Unified (eta, IRCP) transferable-mediator cartels combining imperfect monetary side transfers with mediated punishment threats.",
    "Multi-principal or endogenous-budget dynamic tracing games with partial observability of side-transfer graphs.",
    "Continuous-action and nonlinear risk-averse utility extensions of the eta-cone and IRCP cartel ceiling.",
    "Cryptographic instantiation of accountable slashing and tracing probability p.",
)


# --- Pure-Stdlib Zero-Float Mathematical Primitives (Zero ast.Div) ---
def frac_div(a: Fraction | int, b: Fraction | int) -> Fraction:
    """Exact rational division without Python true-division `/`."""
    fa, fb = Fraction(a), Fraction(b)
    if fb == _Z:
        raise ZeroDivisionError("exact rational division by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def dot(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    return sum((ui * vi for ui, vi in zip(u, v)), _Z)


def verify_farkas_refuted(
    mat: Sequence[Sequence[Fraction]],
    rhs: Sequence[Fraction],
    y: Sequence[Fraction],
    nonneg: bool = False,
) -> Fraction:
    m, n = len(mat), len(mat[0])
    assert len(rhs) == m and len(y) == m and all(yi >= _Z for yi in y)
    for j in range(n):
        col_val = sum((y[i] * mat[i][j] for i in range(m)), _Z)
        assert col_val >= _Z if nonneg else col_val == _Z
    yb = sum((y[i] * rhs[i] for i in range(m)), _Z)
    assert yb < _Z
    return -yb


def phi_eta(
    x: Sequence[Fraction],
    eta: Fraction,
    coalition: Sequence[int] | None = None,
) -> Fraction:
    idxs = range(len(x)) if coalition is None else coalition
    return sum((min(eta * x[i], x[i]) for i in idxs), _Z)


def build_eta_transfer_matrix(
    x: Sequence[Fraction],
    eta: Fraction,
) -> list[list[Fraction]]:
    k = len(x)
    if phi_eta(x, eta) < _Z:
        raise ValueError("phi_eta(x, eta) < 0: no feasible eta-transfer exists")
    mat = [[_Z] * k for _ in range(k)]
    pos = [i for i, xi in enumerate(x) if xi > _Z]
    neg = [i for i, xi in enumerate(x) if xi < _Z]
    if neg:
        sp = sum((x[i] for i in pos), _Z)
        for i in pos:
            share = frac_div(x[i], sp)
            for j in neg:
                mat[i][j] = share * frac_div(-x[j], eta)
    return mat


def verify_eta_transfer(
    x: Sequence[Fraction],
    eta: Fraction,
    matrix: Sequence[Sequence[Fraction]],
) -> bool:
    k = len(x)
    if len(matrix) != k or any(len(row) != k for row in matrix):
        return False
    for i in range(k):
        if matrix[i][i] != _Z or any(matrix[i][j] < _Z for j in range(k)):
            return False
        net = x[i] - sum(matrix[i], _Z) + eta * sum((matrix[j][i] for j in range(k)), _Z)
        if net < _Z:
            return False
    return True


def verify_eta_cover(
    devs: Sequence[Sequence[Fraction]],
    u_p: Sequence[Fraction],
    u_w: Sequence[Sequence[Fraction]],
    eps: Fraction,
    eta: Fraction,
    p: Fraction,
    stakes: Sequence[Fraction],
    lam_cap: Fraction,
    lam: Sequence[Fraction],
) -> bool:
    w = len(u_w)
    if lam_cap < _Z or len(lam) != w or len(stakes) != w:
        return False
    if any(li < eta * lam_cap or li > lam_cap for li in lam):
        return False
    slack = eps + p * sum((lam[i] * stakes[i] for i in range(w)), _Z)
    return all(
        dot(u_p, d) - sum((lam[i] * dot(u_w[i], d) for i in range(w)), _Z) >= -slack
        for d in devs
    )


def f_core(n: int, k: int, r: int, eta: Fraction) -> Fraction:
    return (_ONE - eta) * r + frac_div(eta * k * (n - k), r) + Fraction(k) + eta * (n - 2 * k)


def y_star(n: int, k: int, eta: Fraction) -> Fraction:
    return min(f_core(n, k, r, eta) for r in range(1, n - k + 1))


def r_core_profile(n: int, k: int, r: int, eta: Fraction, delta: Fraction) -> list[Fraction]:
    hi = _ONE + frac_div(eta * (n - k - r) + delta, r)
    return [hi if i < k + r else _Z for i in range(n)]


def blocking_all_profile(n: int, blocking_set: set[int], eta: Fraction, delta: Fraction) -> list[Fraction]:
    hi = _ONE + eta * (n - len(blocking_set)) + delta
    return [hi if i in blocking_set else _Z for i in range(n)]


def blocking_min_profile(
    n: int,
    blocking_set: set[int],
    max_min_size: int,
    eta: Fraction,
    delta: Fraction,
) -> list[Fraction]:
    hi = _ONE + eta * (max_min_size - 1) + delta
    return [hi if i in blocking_set else _Z for i in range(n)]


def threshold_rule(n: int, k: int) -> frozenset[int]:
    return frozenset(m for m in range(1 << n) if m.bit_count() >= n - k)


def weighted_rule(weights: Sequence[int], quota: int) -> frozenset[int]:
    return frozenset(
        m
        for m in range(1 << len(weights))
        if sum(weights[i] for i in range(len(weights)) if (m >> i) & 1) >= quota
    )


def minimal_winning(win_sets: frozenset[int]) -> list[int]:
    return [w for w in sorted(win_sets) if not any(w2 != w and (w2 & w) == w2 for w2 in win_sets)]


def veto_players(n: int, win_sets: frozenset[int]) -> set[int]:
    return {i for i in range(n) if (((1 << n) - 1) ^ (1 << i)) not in win_sets}


def payoff_var_i(
    win_sets: frozenset[int],
    x: Sequence[Fraction],
    tau: Sequence[Fraction],
    mask: int,
    i: int,
) -> Fraction:
    return _Z if mask not in win_sets else x[i] - (tau[i] if (mask >> i) & 1 else _Z)


def payoff_var_ii(
    win_sets: frozenset[int],
    x: Sequence[Fraction],
    tau: Sequence[Fraction],
    mask: int,
    i: int,
) -> Fraction:
    return (x[i] if mask in win_sets else _Z) - (tau[i] if (mask >> i) & 1 else _Z)


def exec_prob(win_sets: frozenset[int], mu: Sequence[Fraction]) -> Fraction:
    return sum((mu[m] for m in win_sets), _Z)


def _exp_payoff(n: int, payoff_fn: Callable[[int, int], Fraction], mu: Sequence[Fraction], i: int) -> Fraction:
    return sum((mu[m] * payoff_fn(m, i) for m in range(1 << n)), _Z)


def _is_pmf(mu: Sequence[Fraction]) -> bool:
    return all(v >= _Z for v in mu) and sum(mu, _Z) == _ONE


def is_pure_ne(n: int, payoff_fn: Callable[[int, int], Fraction], mask: int) -> bool:
    return all(payoff_fn(mask ^ (1 << i), i) <= payoff_fn(mask, i) for i in range(n))


def is_cce(n: int, payoff_fn: Callable[[int, int], Fraction], mu: Sequence[Fraction]) -> bool:
    if len(mu) != (1 << n) or not _is_pmf(mu):
        return False
    for i in range(n):
        cur, bit = _exp_payoff(n, payoff_fn, mu, i), 1 << i
        if any(
            sum((mu[m] * payoff_fn((m | bit) if dev else (m & ~bit), i) for m in range(1 << n)), _Z) > cur
            for dev in (0, 1)
        ):
            return False
    return True


def _mixed_maximin_exact(n: int, payoff_fn: Callable[[int, int], Fraction], i: int) -> Fraction:
    bit = 1 << i
    lines = [(payoff_fn(m, i), payoff_fn(m | bit, i) - payoff_fn(m, i)) for m in range(1 << n) if not (m & bit)]
    cands: set[Fraction] = {_Z, _ONE}
    for idx_a, (a0, s0) in enumerate(lines):
        for a1, s1 in lines[idx_a + 1 :]:
            if s0 != s1:
                q = frac_div(a1 - a0, s0 - s1)
                if _Z < q < _ONE:
                    cands.add(q)
    return max(min(a0 + s0 * q for a0, s0 in lines) for q in cands)


def is_ircp(n: int, payoff_fn: Callable[[int, int], Fraction], mu: Sequence[Fraction]) -> bool:
    return (
        len(mu) == (1 << n)
        and _is_pmf(mu)
        and all(_exp_payoff(n, payoff_fn, mu, i) >= _mixed_maximin_exact(n, payoff_fn, i) for i in range(n))
    )


def has_strategic_enforcement(
    n: int,
    payoff_fn: Callable[[int, int], Fraction],
    a_star: int,
    weights: Sequence[Fraction],
) -> bool:
    if len(weights) != n or any(wi <= _Z for wi in weights):
        return False
    return all(
        sum(
            (
                weights[i]
                * (
                    payoff_fn(m, i)
                    - payoff_fn((m | (1 << i)) if (a_star & (1 << i)) else (m & ~(1 << i)), i)
                )
                for i in range(n)
            ),
            _Z,
        )
        < _Z
        for m in range(1 << n)
        if m != a_star
    )


def has_affine_enforcement(
    n: int,
    payoff_fn: Callable[[int, int], Fraction],
    a_star: int,
    weights: Sequence[Fraction],
) -> bool:
    if len(weights) != n or any(wi <= _Z for wi in weights):
        return False
    for i in range(n):
        bit, target = 1 << i, payoff_fn(a_star, i)
        if not any(all(target <= payoff_fn((m | bit) if b else (m & ~bit), i) for m in range(1 << n)) for b in (0, 1)):
            return False
    star_sum = sum((weights[i] * payoff_fn(a_star, i) for i in range(n)), _Z)
    return all(sum((weights[i] * payoff_fn(m, i) for i in range(n)), _Z) < star_sum for m in range(1 << n) if m != a_star)


def cartel_feasible_check(
    n: int,
    win_sets: frozenset[int],
    x: Sequence[Fraction],
    tau: Sequence[Fraction],
    t: Fraction,
    pi: dict[int, Fraction],
) -> bool:
    if t < _Z:
        return False
    vetos, mwin = veto_players(n, win_sets), set(minimal_winning(win_sets))
    if any(x[i] < _Z for i in vetos) or any(v < _Z for v in pi.values()):
        return False
    if any(w not in mwin and v != _Z for w, v in pi.items()) or sum(pi.values(), _Z) != _ONE:
        return False
    for i in range(n):
        marg = sum((v for w, v in pi.items() if (w >> i) & 1), _Z)
        if x[i] >= _Z:
            if tau[i] * marg > x[i]:
                return False
        elif i not in vetos and tau[i] * marg > t * (-x[i]):
            return False
    return True


def geom_sum_a(w: int, delta: Fraction) -> Fraction:
    return sum((delta**j for j in range(w)), _Z)


def geom_sum_b(w: int, p: Fraction, delta: Fraction) -> Fraction:
    return sum(((delta * (_ONE - p)) ** j for j in range(w)), _Z)


def f_act(v: Fraction, p: Fraction) -> Fraction:
    return frac_div(v, p)


def f_pass(w: int, v: Fraction, p: Fraction, delta: Fraction) -> Fraction:
    return frac_div(v, p) * frac_div(geom_sum_a(w, delta), geom_sum_b(w, p, delta))


def f_pv(w: int, v: Fraction, p: Fraction, delta: Fraction) -> Fraction:
    return frac_div(v, p) * geom_sum_a(w, delta)


def f_end(w: int, v: Fraction, p: Fraction, delta: Fraction) -> Fraction:
    return frac_div(v, p) * frac_div(geom_sum_a(w, delta), delta ** (w - 1))


def f_no_rev(v: Fraction, p: Fraction, delta: Fraction) -> Fraction:
    return frac_div(v, p) * frac_div(_ONE - delta * (_ONE - p), _ONE - delta)


def _solve_lin_exact(mat: Sequence[Sequence[Fraction]], rhs: Sequence[Fraction]) -> list[Fraction]:
    n = len(rhs)
    aug = [list(mat[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != _Z)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [frac_div(val, pv) for val in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != _Z:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(n + 1)]
    return [aug[i][n] for i in range(n)]


# --- Verification Suites (Main Theorems 1-4 & NV1-NV5) ---
def verify_main_thm1() -> dict[str, Any]:
    """Verify Main Theorem 1: bilateral transfer IFF, Farkas/cover duality, 1/eta law, and 3-outcome paradox."""
    etas = (_Z, Fraction(1, 5), Fraction(1, 3), _HALF, Fraction(3, 4), _ONE)
    vectors = (
        [_Z, _Z],
        [Fraction(-1), Fraction(-2)],
        [Fraction(2), Fraction(3)],
        [Fraction(4), Fraction(-2), _Z],
        [Fraction(3), Fraction(-1), Fraction(-2)],
        [Fraction(5), Fraction(-1), Fraction(-1), _HALF],
        [Fraction(-1, 3), Fraction(-1, 3), Fraction(4, 3)],
        [Fraction(3, 2), Fraction(-1, 2), Fraction(-1, 3)],
    )
    transfer_checks = 0
    for vec in vectors:
        for eta in etas:
            val = phi_eta(vec, eta)
            corner_min = min(
                sum((th[i] * vec[i] for i in range(len(vec))), _Z)
                for th in itertools.product((eta, _ONE), repeat=len(vec))
            )
            assert val == corner_min
            if val >= _Z:
                assert verify_eta_transfer(vec, eta, build_eta_transfer_matrix(vec, eta))
            else:
                assert sum(((eta if xi >= _Z else _ONE) * xi for xi in vec), _Z) < _Z
            transfer_checks += 1
    assert transfer_checks == 48

    fk_un = verify_farkas_refuted([[_ONE, _Z], [-_ONE, _Z]], [Fraction(-1), _Z], [_ONE, _ONE], nonneg=False)
    fk_nn = verify_farkas_refuted([[_ONE, _ONE], [-_ONE, -_ONE]], [Fraction(-1), _Z], [_ONE, _Z], nonneg=True)
    assert fk_un == _ONE and fk_nn == _ONE

    mu0 = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]
    pure_devs = [[(_ONE if o == a else _Z) - mu0[o] for o in range(3)] for a in range(3)]
    d_dev = [_HALF * pure_devs[1][o] + _HALF * pure_devs[2][o] for o in range(3)]
    assert d_dev == [Fraction(-1, 3), Fraction(1, 6), Fraction(1, 6)]
    assert sum(d_dev, _Z) == _Z and all(mu0[o] + d_dev[o] >= _Z for o in range(3))

    u_p, u_1, u_2 = [_ONE, _Z, _Z], [_ONE, _ONE, Fraction(-1)], [_ONE, Fraction(-1), _ONE]
    for eta in etas:
        assert verify_eta_cover(pure_devs, u_p, [u_1, u_2], _Z, eta, _Z, [_Z, _Z], _HALF, [_HALF, _HALF])

    paradox_checks = 0
    for m_val in (Fraction(1), Fraction(3, 2), Fraction(2), Fraction(3), Fraction(4), Fraction(10)):
        panel = [u_1, u_2, [-m_val, _Z, _Z]]
        test_etas = [_Z, _ONE]
        if m_val >= Fraction(2):
            bound = frac_div(2, m_val)
            test_etas.extend(
                [frac_div(1, m_val), bound * Fraction(99, 100), bound, min(_ONE, bound * Fraction(101, 100))]
            )
        for eta in test_etas:
            if m_val < Fraction(2) or eta < frac_div(2, m_val):
                a_coeff = frac_div(_ONE, Fraction(2) - eta * m_val)
                assert verify_eta_cover(
                    pure_devs, u_p, panel, _Z, eta, _Z, [_Z, _Z, _Z], a_coeff, [a_coeff, a_coeff, eta * a_coeff]
                )
            else:
                payoffs = [dot(u_i, d_dev) for u_i in panel]
                assert dot(u_p, d_dev) == Fraction(-1, 3) < _Z
                assert payoffs == [Fraction(-1, 3), Fraction(-1, 3), frac_div(m_val, 3)]
                assert phi_eta(payoffs, eta) == frac_div(eta * m_val - Fraction(2), 3) >= _Z
                assert verify_eta_transfer(payoffs, eta, build_eta_transfer_matrix(payoffs, eta))
            paradox_checks += 1
    assert paradox_checks == 28

    u_panel_m4 = [u_1, u_2, [Fraction(-4), _Z, _Z]]
    assert verify_eta_cover(
        pure_devs, u_p, u_panel_m4, _Z, _HALF, _ONE, [_Z, _Z, Fraction(1, 3)], Fraction(2), [Fraction(2), Fraction(2), _ONE]
    )
    assert verify_eta_cover(
        pure_devs,
        u_p,
        u_panel_m4,
        _Z,
        Fraction(1, 3),
        _Z,
        [_Z, _Z, _Z],
        Fraction(3, 2),
        [Fraction(3, 2), Fraction(3, 2), _HALF],
    )
    m4_payoffs = [dot(u_i, d_dev) for u_i in u_panel_m4]
    assert phi_eta(m4_payoffs, _HALF) == _Z
    assert verify_eta_transfer(m4_payoffs, _HALF, build_eta_transfer_matrix(m4_payoffs, _HALF))

    amp_checks, g1, g2 = 0, Fraction(5), _HALF
    for eta in (Fraction(1, 10), Fraction(1, 3), _HALF, Fraction(4, 5)):
        t2, t1 = eta * g1 - g2, g1 - frac_div(g2, eta)
        assert t1 == frac_div(t2, eta)
        assert phi_eta([g1, -g2 - t2], eta) == _Z and phi_eta([g1 - t1, -g2], eta) == _Z
        amp_checks += 1
    tau1_nv1, tau2_nv1 = g1 - frac_div(g2, Fraction(1, 3)), Fraction(1, 3) * g1 - g2
    assert tau1_nv1 == Fraction(7, 2) and tau2_nv1 == Fraction(7, 6)
    return {
        "passed": True,
        "transfer_iff_checks": transfer_checks,
        "farkas_margins": [str(fk_un), str(fk_nn)],
        "paradox_checks": paradox_checks,
        "amplification_checks": amp_checks,
        "nv1_tau1": str(tau1_nv1),
        "nv1_tau2": str(tau2_nv1),
        "nv1_m4_eta_threshold": "1/2",
    }


def verify_main_thm2() -> dict[str, Any]:
    """Verify Main Theorem 2: Y*, 3-regime phase transition, seams, AM-GM, veto gap, and symmetrization failure."""
    etas = (
        _Z,
        Fraction(1, 10),
        Fraction(1, 5),
        Fraction(1, 3),
        _HALF,
        Fraction(2, 3),
        Fraction(3, 4),
        Fraction(9, 10),
        _ONE,
    )
    grid_checks = interior_checks = seam_checks = sym_checks = 0
    for n in range(2, 8):
        for k in range(n):
            m = n - k
            for eta in etas:
                vals = {r: f_core(n, k, r, eta) for r in range(1, m + 1)}
                ys = y_star(n, k, eta)
                r_opts = [r for r, val in vals.items() if val == ys]
                assert ys == min(vals.values())
                assert (ys == Fraction(n)) == (eta >= frac_div(m - 1, n - 1))
                assert (ys == vals[1]) == (k == 0 or m == 1 or eta <= frac_div(2, k * m + 2))
                if k >= 1 and m >= 3 and frac_div(2, k * m + 2) < eta < frac_div(m - 1, n - 1):
                    assert ys < min(vals[1], vals[m]) and all(2 <= r <= m - 1 for r in r_opts)
                    interior_checks += 1
                diff_amgm = ys - (Fraction(k) + eta * (n - 2 * k))
                assert diff_amgm >= _Z and diff_amgm * diff_amgm >= 4 * eta * (_ONE - eta) * k * m
                r0, delta = r_opts[0], Fraction(1, 1000)
                prof = r_core_profile(n, k, r0, eta, delta)
                assert sum(prof, _Z) == ys + frac_div(k + r0, r0) * delta
                prof_asc = sorted(prof)
                assert all(phi_eta([_ONE - yi for yi in prof_asc[:s]], eta) < _Z for s in range(m, n + 1))
                grid_checks += 1
            if m >= 2:
                e1, e2 = frac_div(2, k * m + 2), frac_div(m - 1, n - 1)
                assert f_core(n, k, 1, e1) == f_core(n, k, 2, e1) and f_core(n, k, m - 1, e2) == Fraction(n)
                seam_checks += 1
            if n <= 6 and k <= n - 2:
                for eta_s in (_Z, frac_div(n - k - 1, 2 * (n - 1))):
                    ys = y_star(n, k, eta_s)
                    r0 = min(range(1, m + 1), key=lambda r: f_core(n, k, r, eta_s))
                    prof = r_core_profile(n, k, r0, eta_s, (Fraction(n) - ys) * frac_div(r0, 2 * (k + r0)))
                    ybar = frac_div(sum(prof, _Z), n)
                    assert sum(prof, _Z) < Fraction(n) and ybar < _ONE
                    prof_asc = sorted(prof)
                    assert all(phi_eta([_ONE - yi for yi in prof_asc[:s]], eta_s) < _Z for s in range(m, n + 1))
                    for s in range(m, n + 1):
                        sym_x = [_ONE - ybar] * s
                        pv = phi_eta(sym_x, eta_s)
                        assert pv == eta_s * s * (_ONE - ybar) and pv >= _Z and (eta_s == _Z or pv > _Z)
                        assert verify_eta_transfer(sym_x, eta_s, build_eta_transfer_matrix(sym_x, eta_s))
                    sym_checks += 1
    assert grid_checks == 243 and interior_checks == 22 and seam_checks == 21 and sym_checks == 30

    nv2_ys, nv2_f1, nv2_f3 = y_star(4, 1, _HALF), f_core(4, 1, 1, _HALF), f_core(4, 1, 3, _HALF)
    assert nv2_ys == Fraction(15, 4) and nv2_f1 == Fraction(4) and nv2_f3 == Fraction(4)
    for eta_w in (_Z, _HALF):
        ys_w = y_star(4, 1, eta_w)
        r0_w = min(range(1, 4), key=lambda r: f_core(4, 1, r, eta_w))
        prof_w = r_core_profile(4, 1, r0_w, eta_w, (Fraction(4) - ys_w) * frac_div(r0_w, 2 * (1 + r0_w)))
        ybar_w = frac_div(sum(prof_w, _Z), 4)
        assert ybar_w < _ONE and phi_eta([_ONE - ybar_w] * 3, eta_w) >= _Z

    veto_gaps: list[str] = []
    for quota, m_max in ((4, 2), (5, 3)):
        w_all = weighted_rule([3, 1, 1, 1], quota)
        y_min = blocking_min_profile(4, {0}, m_max, _HALF, Fraction(1, 100))
        y_all = blocking_all_profile(4, {0}, _HALF, Fraction(1, 100))
        assert all(phi_eta([_ONE - y_min[i] for i in range(4) if (w >> i) & 1], _HALF) < _Z for w in minimal_winning(w_all))
        grand_val = phi_eta([_ONE - y_min[i] for i in range(4)], _HALF)
        assert grand_val > _Z
        assert all(phi_eta([_ONE - y_all[i] for i in range(4) if (w >> i) & 1], _HALF) < _Z for w in w_all)
        veto_gaps.append(str(grand_val))
    return {
        "passed": True,
        "grid_checks": grid_checks,
        "strict_interior_checks": interior_checks,
        "seam_continuity_checks": seam_checks,
        "symmetrization_checks": sym_checks,
        "nv2_y_star": str(nv2_ys),
        "nv2_f1_f3": [str(nv2_f1), str(nv2_f3)],
        "nv2_veto_grand_phi": veto_gaps,
    }


def verify_main_thm3() -> dict[str, Any]:
    """Verify Main Theorem 3: maximin collapse, infinitesimal CCE jump, IRCP ceiling, extortion & scapegoat."""
    rules: tuple[tuple[str, int, frozenset[int]], ...] = (
        ("unam2", 2, threshold_rule(2, 0)),
        ("2of3", 3, threshold_rule(3, 1)),
        ("unam3", 3, threshold_rule(3, 0)),
        ("veto1_1of2", 3, weighted_rule([2, 1, 1], 3)),
        ("2of4", 4, threshold_rule(4, 2)),
        ("3of4", 4, threshold_rule(4, 1)),
        ("wt_3221_4", 4, weighted_rule([3, 2, 2, 1], 4)),
        ("veto1_2of3", 4, weighted_rule([3, 1, 1, 1], 5)),
    )
    maximin_checks = 0
    for _name, n, wset in rules:
        assert 0 not in wset and ((1 << n) - 1) in wset and all((1 << i) not in wset for i in range(n))
        vetos = veto_players(n, wset)
        for x in ([Fraction(-1)] * n, [Fraction(2)] * n, [Fraction(-2) if i == 0 else Fraction(3) for i in range(n)]):
            for tau in ([_Z] * n, [_ONE] * n, [Fraction(5, 2)] * n):
                for variant in (1, 2):
                    if variant == 1:
                        pf = lambda m, i, _w=wset, _x=x, _t=tau: payoff_var_i(_w, _x, _t, m, i)
                    else:
                        pf = lambda m, i, _w=wset, _x=x, _t=tau: payoff_var_ii(_w, _x, _t, m, i)
                    for i in range(n):
                        res_v, bit = (x[i] if (i not in vetos and x[i] < _Z) else _Z), 1 << i
                        others = [m for m in range(1 << n) if not (m & bit)]
                        p_mm = max(min(pf(m | (a << i), i) for m in others) for a in (0, 1))
                        c_mm = min(max(pf(m, i), pf(m | bit, i)) for m in others)
                        assert res_v == p_mm == _mixed_maximin_exact(n, pf, i) == c_mm
                    maximin_checks += 1
    assert maximin_checks == 144

    inf_jump_checks = 0
    for n, wset, x, tau in (
        (3, threshold_rule(3, 1), [Fraction(10), Fraction(-1), Fraction(-1)], [Fraction(1, 10)] * 3),
        (4, threshold_rule(4, 1), [Fraction(8), Fraction(5), Fraction(-1), Fraction(-2)], [Fraction(1, 20)] * 4),
        (4, weighted_rule([3, 2, 2, 1], 4), [Fraction(-1), Fraction(-1), Fraction(6), Fraction(4)], [Fraction(1, 5)] * 4),
    ):
        assert all(any(x[i] <= _Z for i in range(n) if (w >> i) & 1) for w in wset)
        neg_set = [i for i in range(n) if x[i] <= _Z]
        m_wt = frac_div(sum((max(_Z, xi) for xi in x), _Z), min(tau[i] for i in neg_set)) + Fraction(2)
        pf2 = lambda m, i, _w=wset, _x=x, _t=tau: payoff_var_ii(_w, _x, _t, m, i)
        assert has_strategic_enforcement(n, pf2, 0, [m_wt if i in neg_set else _ONE for i in range(n)])
        inf_jump_checks += 1
    assert inf_jump_checks == 3

    extortion_checks = scapegoat_checks = 0
    for n, k in ((3, 1), (4, 1), (4, 2)):
        wset, xv = threshold_rule(n, k), Fraction(2)
        mwin, th = minimal_winning(wset), frac_div(n, n - k) * xv
        for tv in (Fraction(1, 10), _ONE, Fraction(5)):
            t_star = frac_div(n - k, n) * frac_div(tv, xv)
            q_star = frac_div(_ONE, _ONE + t_star)
            pi_unif = {w: frac_div(_ONE, len(mwin)) for w in mwin}
            assert cartel_feasible_check(n, wset, [-xv] * n, [tv] * n, t_star, pi_unif)
            mu = [_ONE - q_star if m == 0 else (q_star * pi_unif[m] if m in pi_unif else _Z) for m in range(1 << n)]
            pf1 = lambda m, i, _w=wset, _x=[-xv] * n, _t=[tv] * n: payoff_var_i(_w, _x, _t, m, i)
            pf2 = lambda m, i, _w=wset, _x=[-xv] * n, _t=[tv] * n: payoff_var_ii(_w, _x, _t, m, i)
            assert is_ircp(n, pf1, mu) and is_ircp(n, pf2, mu) and exec_prob(wset, mu) == q_star
            assert has_strategic_enforcement(n, pf2, 0, [_ONE] * n) and not is_cce(n, pf2, mu)
            extortion_checks += 1
        pf_mid = lambda m, i, _w=wset, _x=[xv] * n, _t=[frac_div(xv + th, 2)] * n: payoff_var_ii(_w, _x, _t, m, i)
        pf_hi = lambda m, i, _w=wset, _x=[xv] * n, _t=[th + Fraction(1, 10)] * n: payoff_var_ii(_w, _x, _t, m, i)
        mu_rot = [frac_div(_ONE, len(mwin)) if m in mwin else _Z for m in range(1 << n)]
        assert has_strategic_enforcement(n, pf_mid, 0, [_ONE] * n) and is_ircp(n, pf_mid, mu_rot)
        assert exec_prob(wset, mu_rot) == _ONE and has_affine_enforcement(n, pf_hi, 0, [_ONE] * n)
        scapegoat_checks += 1
    assert extortion_checks == 9 and scapegoat_checks == 3

    w23 = threshold_rule(3, 1)
    mwin23 = minimal_winning(w23)
    mu_ext_nv3 = [Fraction(1, 4) if (m == 0 or m in mwin23) else _Z for m in range(8)]
    pf_ext_nv3 = lambda m, i: payoff_var_ii(w23, [Fraction(-2)] * 3, [_ONE] * 3, m, i)
    pf_ne_nv3 = lambda m, i: payoff_var_ii(w23, [Fraction(2)] * 3, [Fraction(2)] * 3, m, i)
    pf_gap_nv3 = lambda m, i: payoff_var_ii(w23, [Fraction(2)] * 3, [Fraction(5, 2)] * 3, m, i)
    pf_aff_nv3 = lambda m, i: payoff_var_ii(w23, [Fraction(2)] * 3, [Fraction(31, 10)] * 3, m, i)
    mu_rot_nv3 = [Fraction(1, 3) if m in mwin23 else _Z for m in range(8)]
    assert is_ircp(3, pf_ext_nv3, mu_ext_nv3) and exec_prob(w23, mu_ext_nv3) == Fraction(3, 4)
    assert is_pure_ne(3, pf_ne_nv3, 0b011) and has_strategic_enforcement(3, pf_gap_nv3, 0, [_ONE] * 3)
    assert is_ircp(3, pf_gap_nv3, mu_rot_nv3) and exec_prob(w23, mu_rot_nv3) == _ONE
    assert not is_cce(3, pf_gap_nv3, mu_rot_nv3)
    assert cartel_feasible_check(3, w23, [Fraction(2)] * 3, [Fraction(5, 2)] * 3, _Z, {w: Fraction(1, 3) for w in mwin23})
    assert has_affine_enforcement(3, pf_aff_nv3, 0, [_ONE] * 3)
    return {
        "passed": True,
        "maximin_collapse_checks": maximin_checks,
        "infinitesimal_cce_jump_checks": inf_jump_checks,
        "extortion_checks": extortion_checks,
        "scapegoat_checks": scapegoat_checks,
        "nv3_extortion_q_ircp": "3/4",
        "nv3_sharp_pure_ne_tau": "2",
        "nv3_gap_tau": "5/2",
        "nv3_affine_tau": "31/10",
    }


def verify_main_thm4() -> dict[str, Any]:
    """Verify Main Theorem 4: 4-step dynamic chain + delta^w identity, 2-state MDP shaping, and Cor. 7 breakdown."""
    chain_checks, v_val = 0, Fraction(3)
    for p in (Fraction(1, 10), Fraction(1, 3), _HALF, Fraction(4, 5)):
        for delta in (_HALF, Fraction(3, 4), Fraction(9, 10)):
            fa, fnr = f_act(v_val, p), f_no_rev(v_val, p, delta)
            prev = fa
            for w in (2, 3, 5, 10, 20):
                fp, fpv, fe = f_pass(w, v_val, p, delta), f_pv(w, v_val, p, delta), f_end(w, v_val, p, delta)
                assert fa < fp < fpv < fe and fp < fnr and prev < fp
                prev, dp_w = fp, (delta * (_ONE - p)) ** w
                assert (_ONE - dp_w) * (fnr - fp) == (delta**w - dp_w) * fnr
                assert fnr - fp <= (delta**w) * fnr
                b_sum = geom_sum_b(w, p, delta)
                for f_cand in (fa, fa + _ONE, frac_div(fa, 2)):
                    g_val, k_val = v_val * b_sum, p * f_cand * b_sum
                    vfp = _Z if g_val <= k_val else frac_div(g_val - k_val, _ONE - dp_w)
                    assert vfp == max(_Z, g_val - k_val + dp_w * vfp)
                chain_checks += 1
    assert chain_checks == 60

    nv4_vals = (
        f_act(_ONE, _HALF),
        f_pass(2, _ONE, _HALF, Fraction(4, 5)),
        f_pv(2, _ONE, _HALF, Fraction(4, 5)),
        f_end(2, _ONE, _HALF, Fraction(4, 5)),
        f_no_rev(_ONE, _HALF, Fraction(4, 5)),
    )
    assert nv4_vals == (Fraction(2), Fraction(18, 7), Fraction(18, 5), Fraction(9, 2), Fraction(6))

    delta2 = Fraction(4, 5)
    p0 = [[Fraction(3, 4), Fraction(1, 4)], [Fraction(1, 5), Fraction(4, 5)]]
    p1 = [[_HALF, _HALF], [Fraction(3, 5), Fraction(2, 5)]]
    assert all(sum(row, _Z) == _ONE and all(v >= _Z for v in row) for row in p0 + p1)
    r0, r1, h_w2 = [Fraction(2), _ONE], [Fraction(3, 2), _HALF], [Fraction(7, 3), Fraction(-5, 2)]

    def _resolvent(p_mat: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
        return [[(_ONE if i == j else _Z) - delta2 * p_mat[i][j] for j in range(2)] for i in range(2)]

    v0p, v1p = _solve_lin_exact(_resolvent(p0), r0), _solve_lin_exact(_resolvent(p1), r1)
    adv_p = [r1[s] + delta2 * dot(p1[s], v0p) - v0p[s] for s in range(2)]
    eta2, x_s, lam_s = _HALF, [Fraction(4), Fraction(-1)], [_HALF, _ONE]
    assert phi_eta(x_s, eta2) >= _Z and all(eta2 * max(lam_s) <= li <= max(lam_s) for li in lam_s)
    eps_s, m1_res = [max(_Z, dot(lam_s, x_s) - adv_p[s]) for s in range(2)], _resolvent(p1)
    for s0 in range(2):
        rho = _solve_lin_exact([[m1_res[j][i] for j in range(2)] for i in range(2)], [_ONE if s == s0 else _Z for s in range(2)])
        assert v1p[s0] - v0p[s0] == dot(rho, adv_p) and all(rs >= _Z for rs in rho)
        assert v1p[s0] - v0p[s0] >= -dot(rho, eps_s)

    shaping_checks = 0
    for q_mix in (_Z, Fraction(1, 3), _HALF, _ONE):
        p_mix = [[(_ONE - q_mix) * p0[s][sp] + q_mix * p1[s][sp] for sp in range(2)] for s in range(2)]
        v_sh = _solve_lin_exact(_resolvent(p_mix), [h_w2[s] - delta2 * dot(p_mix[s], h_w2) for s in range(2)])
        assert v_sh == h_w2 and v_sh[0] == Fraction(7, 3)
        shaping_checks += 1
    assert shaping_checks == 4

    m_par, d_par, eta_par = Fraction(4), Fraction(3, 4), Fraction(3, 4)
    disc_scale = frac_div(_ONE, _ONE - d_par)
    delta_p = Fraction(-1, 3) * disc_scale
    delta_rev = [Fraction(-1, 3) * disc_scale, Fraction(-1, 3) * disc_scale, frac_div(m_par, 3) * disc_scale]
    assert delta_p == Fraction(-4, 3)
    assert phi_eta(delta_rev, frac_div(2, m_par)) == _Z
    assert phi_eta(delta_rev, eta_par) == Fraction(4, 3) > _Z
    # Witness 1 (Lean constructive witness): T_{2,0} = T_{2,1} = 2 -> post-transfer gains [1/6, 1/6, 4/3]
    t_lean = [[_Z, _Z, _Z], [_Z, _Z, _Z], [Fraction(2), Fraction(2), _Z]]
    lean_gains = [delta_rev[i] - sum(t_lean[i], _Z) + eta_par * sum((t_lean[j][i] for j in range(3)), _Z) for i in range(3)]
    assert lean_gains == [Fraction(1, 6), Fraction(1, 6), Fraction(4, 3)] and verify_eta_transfer(delta_rev, eta_par, t_lean)
    # Witness 2 (balanced rational witness): T_{2,0} = T_{2,1} = 20/9 -> post-transfer gains [1/3, 1/3, 8/9]
    t3 = Fraction(20, 9)
    t_mat = [[_Z, _Z, _Z], [_Z, _Z, _Z], [t3, t3, _Z]]
    post_gains = [delta_rev[i] - sum(t_mat[i], _Z) + eta_par * sum((t_mat[j][i] for j in range(3)), _Z) for i in range(3)]
    assert post_gains == [Fraction(1, 3), Fraction(1, 3), Fraction(8, 9)] and verify_eta_transfer(delta_rev, eta_par, t_mat)
    return {
        "passed": True,
        "chain_grid_checks": chain_checks,
        "nv4_chain": [str(val) for val in nv4_vals],
        "mdp2_shaping_checks": shaping_checks,
        "nv5_mdp2_shaping_s0": str(h_w2[0]),
        "nv5_cor7_delta_p": str(delta_p),
        "nv5_cor7_lean_gains": [str(g) for g in lean_gains],
        "nv5_cor7_post_gains": [str(g) for g in post_gains],
    }


def verify_nonvacuity(
    t1: dict[str, Any],
    t2: dict[str, Any],
    t3: dict[str, Any],
    t4: dict[str, Any],
) -> dict[str, Any]:
    """Verify all 5 Non-Vacuity witnesses (NV1-NV5) 1:1 matching NVSuite_Prop."""
    assert t1["nv1_tau1"] == "7/2" and t1["nv1_tau2"] == "7/6" and t1["nv1_m4_eta_threshold"] == "1/2"
    assert t2["nv2_y_star"] == "15/4" and t2["nv2_f1_f3"] == ["4", "4"]
    assert t2["nv2_veto_grand_phi"] == ["99/100", "49/100"]
    assert t3["nv3_extortion_q_ircp"] == "3/4" and t3["nv3_sharp_pure_ne_tau"] == "2"
    assert t3["nv3_gap_tau"] == "5/2" and t3["nv3_affine_tau"] == "31/10"
    assert t4["nv4_chain"] == ["2", "18/7", "18/5", "9/2", "6"] and t4["nv5_mdp2_shaping_s0"] == "7/3"
    assert t4["nv5_cor7_delta_p"] == "-4/3"
    assert t4["nv5_cor7_lean_gains"] == ["1/6", "1/6", "4/3"]
    assert t4["nv5_cor7_post_gains"] == ["1/3", "1/3", "8/9"]
    return {
        "passed": True,
        "witness_count": 5,
        "witnesses": {
            "NV1_paradox_and_amplification": {
                "m4_eta_threshold": t1["nv1_m4_eta_threshold"],
                "tau1": t1["nv1_tau1"],
                "tau2": t1["nv1_tau2"],
            },
            "NV2_interior_core_and_veto_gap": {
                "y_star_4_1_half": t2["nv2_y_star"],
                "f1_f3": t2["nv2_f1_f3"],
                "veto_grand_phi": t2["nv2_veto_grand_phi"],
            },
            "NV3_extortion_and_scapegoat": {
                "extortion_q_ircp": t3["nv3_extortion_q_ircp"],
                "sharp_pure_ne_tau": t3["nv3_sharp_pure_ne_tau"],
                "gap_tau": t3["nv3_gap_tau"],
                "affine_tau": t3["nv3_affine_tau"],
            },
            "NV4_dynamic_4step_chain": {"thresholds": t4["nv4_chain"]},
            "NV5_mdp_shaping_and_cor7_breakdown": {
                "mdp2_shaping_s0": t4["nv5_mdp2_shaping_s0"],
                "cor7_delta_p": t4["nv5_cor7_delta_p"],
                "cor7_lean_gains": t4["nv5_cor7_lean_gains"],
                "cor7_post_gains": t4["nv5_cor7_post_gains"],
            },
        },
    }


def _strip_lean_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i : i + 2] == "/-":
            depth, i = depth + 1, i + 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth, i = depth - 1, i + 2
        else:
            if depth == 0 or src[i] == "\n":
                out.append(src[i])
            i += 1
    return "".join(out)


def audit_standalone_lean_layout(repo_root: pathlib.Path = REPO_ROOT) -> dict[str, Any]:
    """Static verification of the 9 standalone CollusionAuth modules and proof-free Statement.lean."""
    pkg_dir = repo_root / "CollusionAuth"
    violations: list[str] = []
    tot_lines = 0
    tot_src_thms = 0
    stmt_lines = 0
    stmt_bytes = 0
    for mod in EXPECTED_MODULES:
        fp = pkg_dir / f"{mod}.lean"
        if not fp.is_file():
            violations.append(f"Missing module: CollusionAuth/{mod}.lean")
            continue
        raw = fp.read_bytes()
        text = raw.decode("utf-8")
        lines = text.splitlines()
        code = _strip_lean_comments(text)
        tot_lines += len(lines)
        src_thms = len(re.findall(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\b", code, re.M))
        tot_src_thms += src_thms
        if not text.lstrip().startswith("module"):
            violations.append(f"CollusionAuth/{mod}.lean missing leading module header")
        if mod == "Statement":
            stmt_lines = len(lines)
            stmt_bytes = len(raw)
            imps = tuple(
                ln.strip().split()[-1]
                for ln in code.splitlines()
                if ln.strip().startswith("public import ") or ln.strip().startswith("import ")
            )
            if imps != STATEMENT_ONLY_IMPORTS:
                violations.append(f"Statement.lean imports mismatch: {imps}")
            if src_thms != 0:
                violations.append(f"Statement.lean contains {src_thms} theorems")
            if stmt_lines > 1000 or stmt_bytes > 102400:
                violations.append(f"Statement.lean exceeds cap: {stmt_lines}L / {stmt_bytes}B")
    barrel = repo_root / "CollusionAuth.lean"
    if not barrel.is_file():
        violations.append("Missing CollusionAuth.lean barrel")
    return {
        "passed": not violations,
        "violations": violations,
        "module_count": len(EXPECTED_MODULES),
        "total_module_lines": tot_lines,
        "total_src_theorems": tot_src_thms,
        "statement_lines": stmt_lines,
        "statement_bytes": stmt_bytes,
    }


def run_all_checks(repo_root: pathlib.Path = REPO_ROOT) -> dict[str, Any]:
    t0_ns = time.perf_counter_ns()
    t1 = verify_main_thm1()
    t2 = verify_main_thm2()
    t3 = verify_main_thm3()
    t4 = verify_main_thm4()
    nv = verify_nonvacuity(t1, t2, t3, t4)
    lean_layout = audit_standalone_lean_layout(repo_root)
    wall_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    all_ok = all(x["passed"] for x in (t1, t2, t3, t4, nv, lean_layout))
    return {
        "status": "PASS" if all_ok else "FAIL",
        "passed": all_ok,
        "max_abs_error": "0",
        "wall_time_ms": wall_ms,
        "open_boundaries": list(OPEN_BOUNDARIES),
        "checks": {
            "MainThm1_EtaCollusionCone_And_Paradox": t1,
            "MainThm2_NonConvexStaking_And_Symmetrization": t2,
            "MainThm3_MediatedEquilibria_And_CartelCeiling": t3,
            "MainThm4_DynamicChain_And_MDPLifting": t4,
            "NonVacuity_5_Witnesses": nv,
            "StandaloneLeanLayout": lean_layout,
        },
    }


if __name__ == "__main__":
    report = run_all_checks()
    print(json.dumps(report, indent=2))
    raise SystemExit(0 if report["passed"] else 1)
