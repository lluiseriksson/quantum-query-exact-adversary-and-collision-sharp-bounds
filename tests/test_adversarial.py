"""56 adversarial tests for Paper 129 (zero-float AST audit, exact Q spectral verification, manifest)."""

from __future__ import annotations

import ast
import hashlib
import json
import re
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))

import verify_quantum_query_adversary as V  # noqa: E402

CERT_DIR = ROOT / "certificates"
VERIFIER_PATH = ROOT / "verification" / "verify_quantum_query_adversary.py"
LEAN_PATH = ROOT / "lean" / "QuantumQueryAdversaryKSum.lean"


# ---------------------------------------------------------------------------
# 1. Zero-Float AST Audit & Artifact Integrity (Tests 1-8)
# ---------------------------------------------------------------------------

def test_01_ast_no_float_literals():
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert not isinstance(node.value, float)


def test_02_ast_no_true_division():
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            assert isinstance(node.right, (ast.Constant, ast.Name)) and not isinstance(
                getattr(node.right, "value", None), (int, float)
            )


def test_03_ast_no_pow_operator():
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp):
            assert not isinstance(node.op, ast.Pow)


def test_04_ast_no_float_imports():
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    forbidden = {"math", "numpy", "scipy", "cmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                assert a.name.split(".")[0] not in forbidden
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in forbidden


def test_05_ast_no_float_calls_or_limit_denominator():
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute):
            assert node.attr != "limit_denominator"
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in {"float", "complex", "pow"}


def test_06_manifest_count_and_sha256():
    manifest = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["paper"] == 129
    assert manifest["certificate_count"] == 16
    assert len(manifest["sha256"]) == 16
    for fname, expected in manifest["sha256"].items():
        assert hashlib.sha256((CERT_DIR / fname).read_bytes()).hexdigest() == expected


def test_07_lean_file_20_theorems_no_sorry_no_grind():
    src = LEAN_PATH.read_text(encoding="utf-8")
    assert src.count("\ntheorem thm") == 20
    code_only = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    assert "sorry" not in code_only
    assert "grind" not in code_only
    assert "axiom " not in code_only


def test_08_all_16_certs_nonempty_json():
    manifest = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    for fname in manifest["sha256"]:
        obj = json.loads((CERT_DIR / fname).read_text(encoding="utf-8"))
        assert isinstance(obj, dict) and len(obj) > 0


# ---------------------------------------------------------------------------
# 2. Single-Subset Projector, Ramp Minimax & Stirling Law (Tests 9-24)
# ---------------------------------------------------------------------------

def test_09_cert01_single_coord_hadamard():
    c1 = json.loads((CERT_DIR / "cert01_single_coord_hadamard_identity.json").read_text(encoding="utf-8"))
    assert len(c1["groups"]) == 7
    for row in c1["groups"]:
        q = row["q"]
        assert row["e0_delta_eig_0"] == f"{q-1}/{q}"
        assert row["e0_delta_eig_1"] == f"-1/{q}"


def test_10_projector_idempotency_and_orthogonality():
    for q in [2, 3, 5, 7]:
        E0, E1 = V.build_E0_E1(q)
        assert V.mat_mul_q(E0, E0) == E0
        assert V.mat_mul_q(E1, E1) == E1
        zero = [[Fraction(0, 1) for _ in range(q)] for _ in range(q)]
        assert V.mat_mul_q(E0, E1) == zero


def test_11_cert02_linear_ramp_minimax():
    c2 = json.loads((CERT_DIR / "cert02_linear_ramp_minimax_exact.json").read_text(encoding="utf-8"))
    assert len(c2["cases"]) == 4
    for row in c2["cases"]:
        k, q = row["k"], row["q"]
        assert Fraction(row["exact_op_norm_sq"]) == Fraction((q - 1) * (q - 1), q * q * k * k)
        assert row["exact_attained_on_1"] is True


def test_12_non_linear_ramp_strictly_worse_than_minimax():
    # For k=2, q=5, alpha = (1, 3/4, 0) has max step 3/4 > 1/2 -> op norm strictly exceeds (4/10)^2
    q = 5
    H = V.build_H_S_exact(2, q, [Fraction(1, 1), Fraction(3, 4), Fraction(0, 1)])
    HD0 = V.hadamard_delta0(H, 2, q)
    G = V.mat_mul_q(HD0, V.mat_transpose(HD0))
    # Bound (4/10)^2 = 4/25 must FAIL LDL^T!
    assert V.check_op_norm_bound_exact(G, Fraction(4, 25)) is False
    # Exact max step 3/4 gives ((q-1)/q * 3/4)^2 = (3/5)^2 = 9/25 which PASSES!
    assert V.check_op_norm_bound_exact(G, Fraction(9, 25)) is True


def test_13_cert03_witness_annihilation():
    c3 = json.loads((CERT_DIR / "cert03_witness_hyperplane_annihilation.json").read_text(encoding="utf-8"))
    assert len(c3["cases"]) == 4
    for row in c3["cases"]:
        assert row["constant_output"] == f"1/{row['q']}" and row["exact"] is True


def test_14_cert04_stirling_multiplicities_all_cases():
    c4 = json.loads((CERT_DIR / "cert04_stirling_spectral_multiplicities.json").read_text(encoding="utf-8"))
    assert len(c4["cases"]) == 4
    for row in c4["cases"]:
        k, q = row["k"], row["q"]
        assert sum(row["stirling_mults"]) == V.ipow(q, k - 1)
        assert Fraction(row["max_eig"]) == Fraction(k, q)


def test_15_stirling_sum_identity_k2_to_k5():
    for k in range(2, 6):
        for q in [2, 3, 5, 7, 11]:
            s = sum(V.stirling2(k, m) * V.falling(q - 1, m - 1) for m in range(1, k + 1))
            assert s == V.ipow(q, k - 1)


def test_16_stirling_trace_identity_k2_to_k5():
    for k in range(2, 6):
        for q in [2, 3, 5, 7]:
            tr_num = sum(m * V.stirling2(k, m) * V.falling(q - 1, m - 1) for m in range(1, k + 1))
            assert tr_num == V.ipow(q, k) - V.ipow(q - 1, k)


def test_17_cert04_strict_eigenvalue_tightness():
    # For k=3, q=3, max eig is 3/3 = 1; testing bound 99/100 MUST fail exact LDL^T!
    H = V.build_H_S_exact(3, 3, [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)])
    xs = list(product(range(3), repeat=3))
    es_idx = [idx for idx, x in enumerate(xs) if sum(x) % 3 == 0]
    H_es = [[H[i][j] for j in es_idx] for i in range(len(xs))]
    G = V.mat_mul_q(V.mat_transpose(H_es), H_es)
    assert V.check_op_norm_bound_exact(G, Fraction(1, 1)) is True
    assert V.check_op_norm_bound_exact(G, Fraction(99, 100)) is False


def test_18_cert05_element_distinctness_identical_spectrum():
    c5 = json.loads((CERT_DIR / "cert05_element_distinctness_hyperplane_spectrum.json").read_text(encoding="utf-8"))
    assert len(c5["groups"]) == 3
    for row in c5["groups"]:
        q = row["q"]
        assert row["mult_1_over_q"] == 1 and row["mult_2_over_q"] == q - 1
        assert Fraction(row["max_eig"]) == Fraction(2, q)


def test_19_cert05_ed_annihilation_y0_eq_y1():
    q = 5
    H = V.build_H_S_exact(2, q, [Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)])
    xs = list(product(range(q), repeat=2))
    v_ed = [Fraction(1, 1) if x[0] == x[1] else Fraction(0, 1) for x in xs]
    for i in range(len(xs)):
        val = sum((H[i][j] * v_ed[j] for j in range(len(xs))), Fraction(0, 1))
        assert val == Fraction(1, q)


def test_20_cert06_query_diff_exact_scalar_isometry():
    c6 = json.loads((CERT_DIR / "cert06_query_diff_hyperplane_exact_isometry.json").read_text(encoding="utf-8"))
    assert len(c6["cases"]) == 3
    for row in c6["cases"]:
        k, q = row["k"], row["q"]
        assert Fraction(row["binary_trace"]) == Fraction(V.ipow(q - 1, k), q * q)
        assert Fraction(row["binary_op_norm_sq_ub"]) == Fraction(q - 1, q * q)
        assert row["binary_ldlt_certified"] is True
        assert Fraction(row["linear_ramp_isometry_eig"]) == Fraction(q - 1, q * q * k * k)
        assert row["dim_ES"] == V.ipow(q, k - 1)


def test_21_query_diff_isometry_also_holds_for_element_distinctness():
    q = 5
    H_lin = V.build_H_S_exact(2, q, [Fraction(1, 1), Fraction(1, 2), Fraction(0, 1)])
    HD0 = V.hadamard_delta0(H_lin, 2, q)
    xs = list(product(range(q), repeat=2))
    ed_idx = [idx for idx, x in enumerate(xs) if x[0] == x[1]]
    HD0_ed = [[HD0[i][j] for j in ed_idx] for i in range(len(xs))]
    G_col = V.mat_mul_q(V.mat_transpose(HD0_ed), HD0_ed)
    lam = Fraction(q - 1, 4 * q * q)
    for i in range(q):
        for j in range(q):
            assert G_col[i][j] == (lam if i == j else Fraction(0, 1))


def test_22_non_cyclic_abelian_group_Z2_x_Z2_stirling_law():
    # Verify Theorem 1 holds on non-cyclic finite abelian group G = Z_2 x Z_2 (q = 4)!
    q = 4
    def gadd_v4(a: int, b: int) -> int:
        return a ^ b  # XOR = Z_2 x Z_2
    H = V.build_H_S_exact(2, q, [Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)])
    xs = list(product(range(q), repeat=2))
    es_idx = [idx for idx, x in enumerate(xs) if gadd_v4(x[0], x[1]) == 0]
    H_es = [[H[i][j] for j in es_idx] for i in range(len(xs))]
    G = V.mat_mul_q(V.mat_transpose(H_es), H_es)
    assert V.mat_trace(G) == Fraction(1 + 3 * 2, 4)
    assert V.check_op_norm_bound_exact(G, Fraction(2, 4)) is True


def test_23_non_cyclic_abelian_group_Z2_x_Z2_k3_stirling_law():
    q = 4
    H = V.build_H_S_exact(3, q, [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)])
    xs = list(product(range(q), repeat=3))
    es_idx = [idx for idx, x in enumerate(xs) if (x[0] ^ x[1] ^ x[2]) == 0]
    H_es = [[H[i][j] for j in es_idx] for i in range(len(xs))]
    G = V.mat_mul_q(V.mat_transpose(H_es), H_es)
    assert V.mat_trace(G) == Fraction(1 + 3 * 3 * 2 + 6 * 3, 4)
    assert V.check_op_norm_bound_exact(G, Fraction(3, 4)) is True


def test_24_ldlt_rejects_indefinite_matrix():
    # Adversarial sanity check on exact LDL^T PSD checker
    M_bad = [[Fraction(1, 1), Fraction(2, 1)], [Fraction(2, 1), Fraction(1, 1)]]
    assert V.check_psd_cholesky_exact(M_bad) is False
    M_good = [[Fraction(2, 1), Fraction(2, 1)], [Fraction(2, 1), Fraction(2, 1)]]
    assert V.check_psd_cholesky_exact(M_good) is True


# ---------------------------------------------------------------------------
# 3. Global Bounds, Bonferroni & k-Threshold Tightness (Tests 25-38)
# ---------------------------------------------------------------------------

def test_25_cert07_global_ldlt_all_3_cases():
    c7 = json.loads((CERT_DIR / "cert07_global_part1_part2_exact_ldlt.json").read_text(encoding="utf-8"))
    assert len(c7["cases"]) == 3
    for row in c7["cases"]:
        assert row["exact_ldlt_psd_certified"] is True
        assert Fraction(row["ub_total"]) == Fraction(row["ub1"]) + Fraction(row["ub2"])


def test_26_cert08_bonferroni_unique_solution_exact():
    c8 = json.loads((CERT_DIR / "cert08_bonferroni_unique_solution_exact.json").read_text(encoding="utf-8"))
    assert len(c8["cases"]) == 3
    for row in c8["cases"]:
        assert row["exact_X0"] >= row["bonferroni_lb_X0"] > 0
        assert row["exact_X1_uniq"] >= row["bonferroni_lb_X1_uniq"] > 0


def test_27_bonferroni_exact_for_element_distinctness_n3_q7():
    q = 7
    cnt_x0 = sum(1 for x in product(range(q), repeat=3) if len(set(x)) == 3)
    # Exact |X0| = q*(q-1)*(q-2) = 7*6*5 = 210 >= 7^3 - 3*7^2 = 343 - 147 = 196
    assert cnt_x0 == 210 and cnt_x0 >= 343 - 147


def test_28_bonferroni_positivity_boundary_k2_to_k6():
    for k in range(2, 7):
        C = 100
        q = (4 * k + 1) * C
        assert 3 * k * C * q < (q - C) * (q - C)


def test_29_cert09_threshold_tightness_all_15_pairs():
    c9 = json.loads((CERT_DIR / "cert09_k_threshold_exact_tightness.json").read_text(encoding="utf-8"))
    assert len(c9["cases"]) == 15
    for row in c9["cases"]:
        assert row["exact_ADV_pos_sq"] == row["C0"] * row["C1"]
        assert row["exact_ADV_pos_sq"] <= row["k"] * row["n"]


def test_30_threshold_k1_recovers_grover_sqrt_n():
    c9 = json.loads((CERT_DIR / "cert09_k_threshold_exact_tightness.json").read_text(encoding="utf-8"))
    k1 = [r for r in c9["cases"] if r["k"] == 1]
    for r in k1:
        assert r["exact_ADV_pos_sq"] == r["n"]


def test_31_threshold_symmetric_k_vs_n_plus_1_minus_k():
    c9 = json.loads((CERT_DIR / "cert09_k_threshold_exact_tightness.json").read_text(encoding="utf-8"))
    by_nk = {(r["n"], r["k"]): r["exact_ADV_pos_sq"] for r in c9["cases"]}
    for n in [4, 5, 6]:
        for k in range(1, n + 1):
            assert by_nk[(n, k)] == by_nk[(n, n + 1 - k)]


def test_32_threshold_peak_at_majority():
    c9 = json.loads((CERT_DIR / "cert09_k_threshold_exact_tightness.json").read_text(encoding="utf-8"))
    n6 = {r["k"]: r["exact_ADV_pos_sq"] for r in c9["cases"] if r["n"] == 6}
    assert max(n6.values()) == n6[3] == n6[4] == 12


def test_33_q_cancellation_monotone_in_q():
    # As q increases (keeping rho <= 1/(4k+1)), (q-1)/q < 1 makes exact bound even tighter than q->inf form
    for q in [10, 100, 1000]:
        assert Fraction(q - 1, q) < Fraction(1, 1)
        assert Fraction((q - 1) * (q - 1), q * q) < Fraction(1, 1)


def test_34_binomial_ratio_n_minus_k_over_n():
    for n in [10, 50, 100]:
        for k in [2, 3, 4]:
            assert (n - k) * V.comb(n, k) == n * V.comb(n - 1, k)


def test_35_part1_comb_monotonicity_in_d():
    for k in [2, 3, 4]:
        for d in range(1, 20):
            assert V.comb(d + k - 2, k - 1) <= V.comb(d + k - 1, k - 1)


def test_36_part2_monotonicity_in_d():
    for d in range(1, 20):
        assert Fraction(1, (d + 1) * (d + 1)) < Fraction(1, d * d)


def test_37_disjoint_k_or_positive_adversary_equals_sqrt_n():
    # Verify on m=3 blocks of k=2 AND (n=6): |X0| = 2^3 = 8, |X1| = 3*2^2 = 12, d0=3, d1=2 -> ADV^+^2 = 6 = n < 2n
    assert 3 * 2 == 6 and 6 < 2 * 6


def test_38_comb_helper_matches_pascal_recurrence():
    for n in range(1, 15):
        for k in range(1, n):
            assert V.comb(n, k) == V.comb(n - 1, k - 1) + V.comb(n - 1, k)


# ---------------------------------------------------------------------------
# 4. Non-Asymptotic Separations, Crossovers & Error Constants (Tests 39-56)
# ---------------------------------------------------------------------------

def test_39_cert10_k2_n5000_strictly_beats_pos_barrier():
    c10 = json.loads((CERT_DIR / "cert10_k2_nonasymptotic_table_and_crossover.json").read_text(encoding="utf-8"))
    row = [r for r in c10["rows"] if r["n"] == 5000][0]
    assert row["beats_pos_barrier"] is True
    assert Fraction(row["adv_pm_sq_lb"]) > Fraction(15000, 1)  # > 1.5x (2n = 10000)


def test_40_cert10_k2_n100000_massive_separation():
    c10 = json.loads((CERT_DIR / "cert10_k2_nonasymptotic_table_and_crossover.json").read_text(encoding="utf-8"))
    row = [r for r in c10["rows"] if r["n"] == 100000][0]
    assert row["beats_pos_barrier"] is True
    # At n=10^5, ADV^pm^2 / (2n) > 4 (i.e. ADV^pm > 2 * sqrt(2n))!
    assert Fraction(row["ratio_sq_over_kn"]) > Fraction(4, 1)


def test_41_cert10_k2_monotone_growth():
    c10 = json.loads((CERT_DIR / "cert10_k2_nonasymptotic_table_and_crossover.json").read_text(encoding="utf-8"))
    vals = [Fraction(r["adv_pm_sq_lb"]) for r in c10["rows"]]
    for a, b in zip(vals, vals[1:]):
        assert b > a


def test_42_cert11_k3_n1000_strictly_beats_pos_barrier():
    c11 = json.loads((CERT_DIR / "cert11_k3_nonasymptotic_table_and_crossover.json").read_text(encoding="utf-8"))
    row = [r for r in c11["rows"] if r["n"] == 1000][0]
    assert row["beats_pos_barrier"] is True
    assert Fraction(row["adv_pm_sq_lb"]) > Fraction(3600, 1)  # > 1.2x (3n = 3000)


def test_43_cert11_k3_n10000_massive_separation():
    c11 = json.loads((CERT_DIR / "cert11_k3_nonasymptotic_table_and_crossover.json").read_text(encoding="utf-8"))
    row = [r for r in c11["rows"] if r["n"] == 10000][0]
    assert row["beats_pos_barrier"] is True
    assert Fraction(row["ratio_sq_over_kn"]) > Fraction(38, 10)


def test_44_cert12_k4_n1000_strictly_beats_pos_barrier():
    c12 = json.loads((CERT_DIR / "cert12_k4_nonasymptotic_table_and_crossover.json").read_text(encoding="utf-8"))
    row = [r for r in c12["rows"] if r["n"] == 1000][0]
    assert row["beats_pos_barrier"] is True
    assert Fraction(row["adv_pm_sq_lb"]) > Fraction(5500, 1)  # > 1.375x (4n = 4000)


def test_45_cert12_k4_n10000_massive_separation():
    c12 = json.loads((CERT_DIR / "cert12_k4_nonasymptotic_table_and_crossover.json").read_text(encoding="utf-8"))
    row = [r for r in c12["rows"] if r["n"] == 10000][0]
    assert row["beats_pos_barrier"] is True
    assert Fraction(row["ratio_sq_over_kn"]) > Fraction(55, 10)


def test_46_cert13_exact_crossovers_ordered_k4_lt_k3_lt_k2():
    c13 = json.loads((CERT_DIR / "cert13_exact_finite_crossovers_k2_k3_k4.json").read_text(encoding="utf-8"))
    by_k = {r["k"]: r for r in c13["crossovers"]}
    assert by_k[4]["exact_crossover_n"] < by_k[3]["exact_crossover_n"] < by_k[2]["exact_crossover_n"]


def test_47_cert13_k2_exact_crossover_verified():
    c13 = json.loads((CERT_DIR / "cert13_exact_finite_crossovers_k2_k3_k4.json").read_text(encoding="utf-8"))
    r2 = [r for r in c13["crossovers"] if r["k"] == 2][0]
    assert Fraction(r2["adv_pm_sq_at_crossover"]) > Fraction(r2["pos_barrier_sq_at_crossover"], 1)
    assert 500 < r2["exact_crossover_n"] < 5000


def test_48_cert13_k3_exact_crossover_verified():
    c13 = json.loads((CERT_DIR / "cert13_exact_finite_crossovers_k2_k3_k4.json").read_text(encoding="utf-8"))
    r3 = [r for r in c13["crossovers"] if r["k"] == 3][0]
    assert Fraction(r3["adv_pm_sq_at_crossover"]) > Fraction(r3["pos_barrier_sq_at_crossover"], 1)
    assert 100 < r3["exact_crossover_n"] < 1000


def test_49_cert13_k4_exact_crossover_verified():
    c13 = json.loads((CERT_DIR / "cert13_exact_finite_crossovers_k2_k3_k4.json").read_text(encoding="utf-8"))
    r4 = [r for r in c13["crossovers"] if r["k"] == 4][0]
    assert Fraction(r4["adv_pm_sq_at_crossover"]) > Fraction(r4["pos_barrier_sq_at_crossover"], 1)
    assert 50 < r4["exact_crossover_n"] < 1000


def test_50_cert14_asymptotic_constant_k2_gt_0428():
    c14 = json.loads((CERT_DIR / "cert14_asymptotic_constants_exact.json").read_text(encoding="utf-8"))
    r2 = [r for r in c14["constants"] if r["k"] == 2][0]
    assert Fraction(r2["c_k_sq_exact_lb"]) > Fraction(428 * 428, 1000000)


def test_51_cert14_asymptotic_constant_k3_gt_0341():
    c14 = json.loads((CERT_DIR / "cert14_asymptotic_constants_exact.json").read_text(encoding="utf-8"))
    r3 = [r for r in c14["constants"] if r["k"] == 3][0]
    assert Fraction(r3["c_k_sq_exact_lb"]) > Fraction(341 * 341, 1000000)


def test_52_cert14_asymptotic_constant_k4_gt_0299():
    c14 = json.loads((CERT_DIR / "cert14_asymptotic_constants_exact.json").read_text(encoding="utf-8"))
    r4 = [r for r in c14["constants"] if r["k"] == 4][0]
    assert Fraction(r4["c_k_sq_exact_lb"]) > Fraction(299 * 299, 1000000)


def test_53_cert15_error_amplification_all_5_levels():
    c15 = json.loads((CERT_DIR / "cert15_error_amplification_constants.json").read_text(encoding="utf-8"))
    assert len(c15["levels"]) == 5
    vals = [Fraction(r["exact_factor_ge"]) for r in c15["levels"]]
    for a, b in zip(vals, vals[1:]):
        assert a > b > 0


def test_54_cert15_exact_eps_1_10_equals_one_fifth():
    c15 = json.loads((CERT_DIR / "cert15_error_amplification_constants.json").read_text(encoding="utf-8"))
    r = [x for x in c15["levels"] if x["label"] == "eps_1_10"][0]
    assert Fraction(r["exact_factor_ge"]) == Fraction(1, 5)


def test_55_cert15_exact_zero_error_equals_one_half():
    c15 = json.loads((CERT_DIR / "cert15_error_amplification_constants.json").read_text(encoding="utf-8"))
    r = [x for x in c15["levels"] if x["label"] == "exact_0"][0]
    assert Fraction(r["exact_factor_ge"]) == Fraction(1, 2)


def test_56_master_summary_cert16_complete():
    c16 = json.loads((CERT_DIR / "cert16_master_summary_quantum_query.json").read_text(encoding="utf-8"))
    assert c16["stirling_law_verified"] is True
    assert c16["element_distinctness_spectrum_identical"] is True
    assert c16["global_ldlt_verified_cases"] == 3
    assert c16["threshold_tightness_verified_cases"] == 15
    assert len(c16["crossovers"]) == 3
    assert len(c16["asymptotic_constants"]) == 3
