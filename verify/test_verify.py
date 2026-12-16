"""Pytest suite for standalone pure-stdlib Zero-Float verifier (`verify/verify_collusion_auth.py`)."""

from __future__ import annotations

import ast
import json
import pathlib
import subprocess
import sys
from fractions import Fraction
from typing import Any

import pytest

from verify_collusion_auth import (
    OPEN_BOUNDARIES,
    blocking_all_profile,
    blocking_min_profile,
    build_eta_transfer_matrix,
    cartel_feasible_check,
    dot,
    exec_prob,
    f_act,
    f_core,
    f_end,
    f_no_rev,
    f_pass,
    f_pv,
    frac_div,
    geom_sum_a,
    geom_sum_b,
    has_affine_enforcement,
    has_strategic_enforcement,
    is_cce,
    is_ircp,
    is_pure_ne,
    minimal_winning,
    payoff_var_i,
    payoff_var_ii,
    phi_eta,
    r_core_profile,
    run_all_checks,
    threshold_rule,
    verify_eta_cover,
    verify_eta_transfer,
    verify_farkas_refuted,
    veto_players,
    weighted_rule,
    y_star,
)

VERIFY_DIR = pathlib.Path(__file__).resolve().parent
ALLOWED_STDLIB_IMPORTS = frozenset(
    {"__future__", "fractions", "itertools", "json", "pathlib", "re", "time", "typing"}
)


def _assert_no_floats(obj: Any, path: str = "$") -> None:
    assert not isinstance(obj, float), f"Float detected at {path}: {obj!r}"
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _assert_no_floats(v, f"{path}[{idx}]")


@pytest.fixture(scope="module")
def full_report() -> dict[str, Any]:
    return run_all_checks()


def test_01_pure_stdlib_zero_float_ast_hygiene() -> None:
    """Confirm verify_collusion_auth.py uses pure stdlib and zero float literals/calls or true-division."""
    src_path = VERIFY_DIR / "verify_collusion_auth.py"
    src_text = src_path.read_text(encoding="utf-8")
    tree = ast.parse(src_text, filename=str(src_path))
    imports: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                imports.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            imports.add(node.module.split(".")[0])
        elif isinstance(node, ast.Constant):
            assert not isinstance(node.value, (float, complex)), f"Float/complex literal at L{node.lineno}"
        elif isinstance(node, ast.Name):
            assert node.id not in {"float", "complex", "round"}, f"Forbidden float helper {node.id!r} at L{node.lineno}"
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Allow only Path / str joins
            assert isinstance(node.right, (ast.Constant, ast.JoinedStr)), f"Non-Path `/` at L{node.lineno}"
    assert imports.issubset(ALLOWED_STDLIB_IMPORTS), imports - ALLOWED_STDLIB_IMPORTS


def test_02_main_thm1_eta_cone_duality_and_paradox(full_report: dict[str, Any]) -> None:
    t1 = full_report["checks"]["MainThm1_EtaCollusionCone_And_Paradox"]
    assert t1["passed"] is True
    assert t1["transfer_iff_checks"] == 48
    assert t1["farkas_margins"] == ["1", "1"]
    assert t1["paradox_checks"] == 28
    assert t1["amplification_checks"] == 4
    assert t1["nv1_tau1"] == "7/2"
    assert t1["nv1_tau2"] == "7/6"
    assert t1["nv1_m4_eta_threshold"] == "1/2"


def test_03_main_thm2_nonconvex_staking_and_symmetrization(full_report: dict[str, Any]) -> None:
    t2 = full_report["checks"]["MainThm2_NonConvexStaking_And_Symmetrization"]
    assert t2["passed"] is True
    assert t2["grid_checks"] == 243
    assert t2["strict_interior_checks"] == 22
    assert t2["seam_continuity_checks"] == 21
    assert t2["symmetrization_checks"] == 30
    assert t2["nv2_y_star"] == "15/4"
    assert t2["nv2_f1_f3"] == ["4", "4"]
    assert t2["nv2_veto_grand_phi"] == ["99/100", "49/100"]


def test_04_main_thm3_mediated_equilibria_and_cartel_ceiling(full_report: dict[str, Any]) -> None:
    t3 = full_report["checks"]["MainThm3_MediatedEquilibria_And_CartelCeiling"]
    assert t3["passed"] is True
    assert t3["maximin_collapse_checks"] == 144
    assert t3["infinitesimal_cce_jump_checks"] == 3
    assert t3["extortion_checks"] == 9
    assert t3["scapegoat_checks"] == 3
    assert t3["nv3_extortion_q_ircp"] == "3/4"
    assert t3["nv3_sharp_pure_ne_tau"] == "2"
    assert t3["nv3_gap_tau"] == "5/2"
    assert t3["nv3_affine_tau"] == "31/10"


def test_05_main_thm4_dynamic_chain_and_mdp_lifting(full_report: dict[str, Any]) -> None:
    t4 = full_report["checks"]["MainThm4_DynamicChain_And_MDPLifting"]
    assert t4["passed"] is True
    assert t4["chain_grid_checks"] == 60
    assert t4["nv4_chain"] == ["2", "18/7", "18/5", "9/2", "6"]
    assert t4["mdp2_shaping_checks"] == 4
    assert t4["nv5_mdp2_shaping_s0"] == "7/3"
    assert t4["nv5_cor7_delta_p"] == "-4/3"
    assert t4["nv5_cor7_lean_gains"] == ["1/6", "1/6", "4/3"]
    assert t4["nv5_cor7_post_gains"] == ["1/3", "1/3", "8/9"]


def test_06_direct_primitive_spot_checks() -> None:
    assert frac_div(Fraction(7, 2), Fraction(7, 6)) == Fraction(3)
    assert dot([Fraction(1), Fraction(0), Fraction(0)], [Fraction(-1, 3), Fraction(1, 6), Fraction(1, 6)]) == Fraction(-1, 3)

    x_par = [Fraction(-1, 3), Fraction(-1, 3), Fraction(4, 3)]
    assert phi_eta(x_par, Fraction(1, 3)) == Fraction(-2, 9) < Fraction(0)
    assert phi_eta(x_par, Fraction(1, 2)) == Fraction(0)
    assert verify_eta_transfer(x_par, Fraction(1, 2), build_eta_transfer_matrix(x_par, Fraction(1, 2)))
    assert verify_farkas_refuted([[Fraction(1)], [Fraction(-1)]], [Fraction(-1), Fraction(0)], [Fraction(1), Fraction(1)]) == Fraction(1)

    pure_devs = [
        [Fraction(2, 3), Fraction(-1, 3), Fraction(-1, 3)],
        [Fraction(-1, 3), Fraction(2, 3), Fraction(-1, 3)],
        [Fraction(-1, 3), Fraction(-1, 3), Fraction(2, 3)],
    ]
    u_p = [Fraction(1), Fraction(0), Fraction(0)]
    u_panel = [[Fraction(1), Fraction(1), Fraction(-1)], [Fraction(1), Fraction(-1), Fraction(1)], [Fraction(-4), Fraction(0), Fraction(0)]]
    assert verify_eta_cover(
        pure_devs, u_p, u_panel, Fraction(0), Fraction(1, 3), Fraction(0), [Fraction(0)] * 3,
        Fraction(3, 2), [Fraction(3, 2), Fraction(3, 2), Fraction(1, 2)],
    )

    assert f_core(4, 1, 2, Fraction(1, 2)) == Fraction(15, 4) == y_star(4, 1, Fraction(1, 2))
    assert sum(r_core_profile(4, 1, 2, Fraction(1, 2), Fraction(1, 100)), Fraction(0)) == Fraction(15, 4) + Fraction(3, 200)
    assert blocking_all_profile(4, {0}, Fraction(1, 2), Fraction(1, 100))[0] == Fraction(251, 100)
    assert blocking_min_profile(4, {0}, 2, Fraction(1, 2), Fraction(1, 100))[0] == Fraction(151, 100)

    w23 = threshold_rule(3, 1)
    assert minimal_winning(w23) == [3, 5, 6] and veto_players(3, w23) == set()
    assert veto_players(4, weighted_rule([3, 1, 1, 1], 4)) == {0}
    assert payoff_var_i(w23, [Fraction(2)] * 3, [Fraction(1)] * 3, 0b011, 0) == Fraction(1)
    assert payoff_var_ii(w23, [Fraction(2)] * 3, [Fraction(1)] * 3, 0b001, 0) == Fraction(-1)
    pf_ne = lambda m, i: payoff_var_ii(w23, [Fraction(2)] * 3, [Fraction(2)] * 3, m, i)
    assert is_pure_ne(3, pf_ne, 0b011)
    pf_gap = lambda m, i: payoff_var_ii(w23, [Fraction(2)] * 3, [Fraction(5, 2)] * 3, m, i)
    assert has_strategic_enforcement(3, pf_gap, 0, [Fraction(1)] * 3)
    mu_rot = [Fraction(1, 3) if m in (3, 5, 6) else Fraction(0) for m in range(8)]
    assert is_ircp(3, pf_gap, mu_rot) and not is_cce(3, pf_gap, mu_rot) and exec_prob(w23, mu_rot) == Fraction(1)
    assert cartel_feasible_check(3, w23, [Fraction(2)] * 3, [Fraction(5, 2)] * 3, Fraction(0), {3: Fraction(1, 3), 5: Fraction(1, 3), 6: Fraction(1, 3)})
    assert has_affine_enforcement(3, lambda m, i: payoff_var_ii(w23, [Fraction(2)] * 3, [Fraction(31, 10)] * 3, m, i), 0, [Fraction(1)] * 3)

    assert geom_sum_a(2, Fraction(4, 5)) == Fraction(9, 5)
    assert geom_sum_b(2, Fraction(1, 2), Fraction(4, 5)) == Fraction(7, 5)
    assert (f_act(Fraction(1), Fraction(1, 2)), f_pass(2, Fraction(1), Fraction(1, 2), Fraction(4, 5))) == (Fraction(2), Fraction(18, 7))
    assert (f_pv(2, Fraction(1), Fraction(1, 2), Fraction(4, 5)), f_end(2, Fraction(1), Fraction(1, 2), Fraction(4, 5))) == (Fraction(18, 5), Fraction(9, 2))
    assert f_no_rev(Fraction(1), Fraction(1, 2), Fraction(4, 5)) == Fraction(6)


def test_07_nonvacuity_lean_layout_and_cli_zero_float_json(full_report: dict[str, Any]) -> None:
    assert len(OPEN_BOUNDARIES) == 5
    assert full_report["status"] == "PASS" and full_report["passed"] is True
    assert full_report["max_abs_error"] == "0"
    assert full_report["checks"]["NonVacuity_5_Witnesses"]["witness_count"] == 5
    lean = full_report["checks"]["StandaloneLeanLayout"]
    assert lean["passed"] is True, lean["violations"]
    assert lean["module_count"] == 9 and lean["total_src_theorems"] == 140
    assert lean["statement_lines"] <= 1000 and lean["statement_bytes"] <= 102400
    _assert_no_floats(full_report)

    proc = subprocess.run(
        [sys.executable, str(VERIFY_DIR / "verify_collusion_auth.py")],
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    cli_data = json.loads(proc.stdout)
    assert cli_data["status"] == "PASS" and cli_data["max_abs_error"] == "0"
    _assert_no_floats(cli_data)
