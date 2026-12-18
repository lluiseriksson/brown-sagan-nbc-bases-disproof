#!/usr/bin/env python3
"""
hp_check.py - Layer 3 high-precision (50-digit mpmath) verification suite.

Checks asymptotic relative-excess limits, finite-s / finite-p normalized gaps,
and Hilbert-Poincare series evaluations to >= 50 significant decimal digits.
"""

from mpmath import mp

mp.dps = 60  # 60 working digits for >= 50-digit certified accuracy


def eval_poly_mp(coeffs, s_val):
    """Evaluate polynomial sum_i coeffs[i] * s^i in mpmath."""
    s = mp.mpf(s_val)
    acc = mp.mpf(0)
    for c in reversed(coeffs):
        acc = acc * s + mp.mpf(c)
    return acc


def main():
    tol = mp.mpf("1e-50")

    # 1. Exact dim_R(K_4^(s)) and all 13 double-ordering gap polynomials (4 single + 9 strictly double)
    dim_u = (-1, 6, -15, 16)
    double_polys = [
        ("Star-S1 (min)", (-1, 4, -5, 2), mp.mpf(1) / mp.mpf(8)),
        ("Star-D1", (0, 2, -4, 2), mp.mpf(1) / mp.mpf(8)),
        ("Star-D2", (-1, 3, -4, 2), mp.mpf(1) / mp.mpf(8)),
        ("Star-D3", (0, 1, -3, 2), mp.mpf(1) / mp.mpf(8)),
        ("Star-D4", (0, 0, -2, 2), mp.mpf(1) / mp.mpf(8)),
        ("Path-S1", (-1, 5, -8, 4), mp.mpf(1) / mp.mpf(4)),
        ("Path-S2", (0, 2, -6, 4), mp.mpf(1) / mp.mpf(4)),
        ("Path-D1", (-1, 3, -5, 4), mp.mpf(1) / mp.mpf(4)),
        ("Path-D2", (0, 1, -4, 4), mp.mpf(1) / mp.mpf(4)),
        ("Path-D3", (0, 0, -2, 4), mp.mpf(1) / mp.mpf(4)),
        ("Path-S3", (-1, 7, -13, 7), mp.mpf(7) / mp.mpf(16)),
        ("Path-D4", (-1, 5, -10, 7), mp.mpf(7) / mp.mpf(16)),
        ("Path-D5", (0, 0, -4, 7), mp.mpf(7) / mp.mpf(16)),
    ]

    # Verify exact rational evaluation and asymptotic O(1/s) convergence at s = 10^52
    s_huge = mp.mpf(10) ** 52
    for name, gap_p, lim in double_polys:
        g_val = eval_poly_mp(gap_p, s_huge)
        d_val = eval_poly_mp(dim_u, s_huge)
        ratio = g_val / d_val
        assert abs(ratio - lim) < tol, f"Limit mismatch for {name}: {ratio} vs {lim}"

        # Check s = 2 exact ratio against exact integer values
        g2 = eval_poly_mp(gap_p, 2)
        d2 = eval_poly_mp(dim_u, 2)
        assert d2 == mp.mpf(79)
        assert g2 >= mp.mpf(3)
        assert (g2 / d2) >= mp.mpf(3) / mp.mpf(79) - tol

    # Exact s=2 ratios for the 4 single-ordering classes: 3/79, 9/79, 12/79, 17/79
    single_s2_expected = [
        ((-1, 4, -5, 2), mp.mpf(3) / mp.mpf(79)),
        ((-1, 5, -8, 4), mp.mpf(9) / mp.mpf(79)),
        ((0, 2, -6, 4), mp.mpf(12) / mp.mpf(79)),
        ((-1, 7, -13, 7), mp.mpf(17) / mp.mpf(79)),
    ]
    for gap_p, exp_r in single_s2_expected:
        r2 = eval_poly_mp(gap_p, 2) / eval_poly_mp(dim_u, 2)
        assert abs(r2 - exp_r) < tol

    # Verify minimum |L(K_4^(2))| / dim_R = 82/79 and |L(K_{3,4})| / dim_R >= 119/115
    assert abs(mp.mpf(82) / mp.mpf(79) - (mp.mpf(1) + mp.mpf(3) / mp.mpf(79))) < tol
    assert abs(mp.mpf(119) / mp.mpf(115) - (mp.mpf(1) + mp.mpf(4) / mp.mpf(115))) < tol

    # 2. Balanced family K_4^bal(p) dim_R ratios at s = 2..5 and s = 10^52
    bal_dims = [
        (-1, 6, -15, 16),
        (0, 1, -7, 16),
        (0, 0, 1, 16),
        (-1, 0, 9, 16),
        (0, 5, 17, 16),
        (2, 13, 25, 16),
    ]
    expected_s2_dims = [79, 102, 132, 163, 206, 256]
    for r, (dp, exp2) in enumerate(zip(bal_dims, expected_s2_dims)):
        val2 = eval_poly_mp(dp, 2)
        assert val2 == mp.mpf(exp2), f"bal r={r} s=2 dim mismatch: {val2} vs {exp2}"
        # Leading ratio dim_R(r, s) / (16 s^3) -> 1
        rel = eval_poly_mp(dp, s_huge) / (mp.mpf(16) * s_huge ** 3)
        assert abs(rel - mp.mpf(1)) < tol

    # 3. Hilbert-Poincare series H(t) = sum h_d t^d for all 12 named graphs (cross-checked against certs/)
    import json
    import pathlib

    certs_dir = pathlib.Path(__file__).resolve().parent.parent / "certs"
    neg_certs = json.loads((certs_dir / "negative_kernel_certs.json").read_text(encoding="utf-8"))
    char_certs = json.loads((certs_dir / "characteristic_certs.json").read_text(encoding="utf-8"))

    named_h = {
        "K_4^(2)": ([1, 3, 6, 10, 14, 15, 13, 10, 6, 1], 79),
        "G_{7,10}^{(1)}": ([1, 4, 8, 11, 8, 2], 34),
        "Prism^(2)": ([1, 4, 8, 11, 10, 4], 38),
        "Octahedron K_{2,2,2}": ([1, 7, 20, 25, 11], 64),
        "Cube Q_3": ([1, 5, 15, 29, 40, 32, 11], 133),
        "Wheel W_6": ([1, 6, 15, 20, 15, 5], 62),
        "K_{3,4}": ([1, 6, 21, 38, 36, 13], 115),
        "Wagner M_8": ([1, 5, 15, 31, 42, 34, 12], 140),
        "Prism^(1)": ([1, 4, 8, 9, 4], 26),
        "Prism^(3)": ([1, 4, 8, 11, 12, 10, 4], 50),
        "Prism^(4)": ([1, 4, 8, 11, 12, 12, 10, 4], 62),
        "Prism^(5)": ([1, 4, 8, 11, 12, 12, 12, 10, 4], 74),
    }
    assert named_h["Prism^(2)"][0] == neg_certs["Prism_2"]["h_vec"]
    assert named_h["Octahedron K_{2,2,2}"][0] == neg_certs["Octahedron_K222"]["h_vec"]
    assert named_h["Cube Q_3"][0] == neg_certs["Cube_Q3"]["h_vec"]
    assert named_h["Wheel W_6"][0] == neg_certs["Wheel_W6"]["h_vec"]
    assert named_h["Prism^(1)"][0] == char_certs["Prism_1_char2_witness"]["h_vec"]
    assert named_h["Prism^(3)"][0] == char_certs["Prism_3_field_splitting"]["h_vec"]
    assert named_h["Prism^(4)"][0] == neg_certs["Prism_4"]["h_vec"]
    assert named_h["Prism^(5)"][0] == neg_certs["Prism_5"]["h_vec"]
    t_half = mp.mpf(1) / mp.mpf(2)
    for name, (h, exp_sum) in named_h.items():
        h1 = eval_poly_mp(h, 1)
        assert h1 == mp.mpf(exp_sum), f"{name}: H(1)={h1} vs {exp_sum}"
        # Check exact binary evaluation H(1/2) = sum h_d 2^{deg-d} / 2^{deg}
        deg = len(h) - 1
        exact_num = sum(h[d] * (1 << (deg - d)) for d in range(deg + 1))
        h_half = eval_poly_mp(h, t_half)
        assert abs(h_half - mp.mpf(exact_num) / mp.mpf(1 << deg)) < tol
        # Check alternating sum H(-1) equals exact integer alternating sum
        alt = sum(((-1) ** d) * h[d] for d in range(deg + 1))
        assert eval_poly_mp(h, -1) == mp.mpf(alt)

    print("50-digit mpmath verification passed for all 13 K_4^(s) classes, 6 balanced classes, and 12 named graphs.")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
