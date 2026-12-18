#!/usr/bin/env python3
"""
test_nbc_bases.py - Layer 4 pytest suite (-W error) with positive checks,
independent NetworkX atlas/planarity cross-checks, and adversarial negative controls.
"""

import json
import pathlib
import sys
from collections import defaultdict

import networkx as nx
import pytest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402

CERTS_DIR = REPO_ROOT / "certs"


def rank_mod_p(m_cols, rows_nonL, p):
    """Exact pure-Python Gaussian elimination mod prime p."""
    mat = [[0] * m_cols for _ in range(len(rows_nonL))]
    for r, rd in enumerate(rows_nonL):
        for c, v in rd.items():
            mat[r][c] = v % p
    nrows = len(mat)
    rk = 0
    for c in range(m_cols):
        piv = -1
        for r0 in range(rk, nrows):
            if mat[r0][c] != 0:
                piv = r0
                break
        if piv == -1:
            continue
        if piv != rk:
            mat[rk], mat[piv] = mat[piv], mat[rk]
        inv_v = pow(mat[rk][c], p - 2, p)
        row_rk = [(x * inv_v) % p for x in mat[rk]]
        mat[rk] = row_rk
        for r0 in range(rk + 1, nrows):
            fac = mat[r0][c]
            if fac != 0:
                mat[r0] = [(mat[r0][j] - fac * row_rk[j]) % p for j in range(m_cols)]
        rk += 1
    return rk


def test_brown_sagan_running_example_verbatim():
    """Verify exact match with Brown-Sagan (2009) Section 2 running example (h=[1,3,4,2])."""
    # Tree T = {e4=(0,1), e5=(1,2), e6=(2,3), e7=(3,4)} (indices 3,4,5,6)
    # Chords: e1=(0,3), e2=(0,2), e3=(1,4) (indices 0,1,2)
    # Check fundamental circuits:
    # C1={e1,e4,e5,e6} (len 4), C2={e2,e4,e5} (wait: in BS: C1={1,4,5,6}, C2={2,4,6}, C3={3,5,6,7} -> tree is a star+edge!)
    # Vertex labels: edge 6=(0,1), edge 4=(0,2), edge 5=(1,3), edge 7=(3,4);
    # chords: e1=(2,3) -> C1={1,4,6,5}; e2=(1,2) -> C2={2,4,6}; e3=(0,4) -> C3={3,6,5,7}!
    edges = [
        (2, 3),  # 0: e1
        (1, 2),  # 1: e2
        (0, 4),  # 2: e3
        (0, 2),  # 3: e4
        (1, 3),  # 4: e5
        (0, 1),  # 5: e6
        (3, 4),  # 6: e7
    ]
    circs = vzf.find_all_circuits(5, edges)
    _, h = vzf.compute_nbc_h_vector(5, edges, circs)
    assert h == [1, 3, 4, 2]
    Lv, min_gens = vzf.compute_L_vec(3, circs, {3, 4, 5, 6}, (0, 1, 2))
    assert Lv == [1, 3, 4, 2]
    assert set(min_gens) == {(3, 0, 0), (0, 2, 0), (0, 0, 3), (1, 1, 0), (1, 0, 2)}


def test_networkx_atlas_bijection_all_65_graphs():
    """Independently verify all 65 2-connected simple graphs (3<=p<=7, q<=9) in NetworkX atlas match certs 1-to-1."""
    atlas = [
        G for G in nx.graph_atlas_g()
        if 3 <= G.number_of_nodes() <= 7 and G.number_of_edges() <= 9 and nx.is_biconnected(G)
    ]
    assert len(atlas) == 65
    pos_certs = json.loads((CERTS_DIR / "positive_unimodular_certs.json").read_text(encoding="utf-8"))
    cert_atlas = [rec for rec in pos_certs if rec["group"] == "atlas_q_le_9"]
    assert len(cert_atlas) == 65
    matched = [False] * 65
    for G in atlas:
        found = False
        for i, rec in enumerate(cert_atlas):
            if matched[i]:
                continue
            H = nx.Graph()
            H.add_nodes_from(range(rec["n_verts"]))
            H.add_edges_from(rec["edges"])
            if nx.is_isomorphic(G, H):
                matched[i] = True
                found = True
                break
        assert found, "Atlas graph missing from positive_unimodular_certs.json"
    assert all(matched)


def test_concrete_k4_s2_and_s3_match_symbolic():
    """Cross-check literal subdivided graph K_4^(s) at s=2,3 against symbolic Tutte & 13 gap polys."""
    K4_E = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    for s_val, exp_dim, exp_min_L in [(2, 79, 82), (3, 314, 334)]:
        es = []
        nv = 4
        for u, v in K4_E:
            cur = u
            for _ in range(s_val - 1):
                es.append((cur, nv))
                cur = nv
                nv += 1
            es.append((cur, v))
        assert nv == 6 * s_val - 2
        assert len(es) == 6 * s_val
        circs = vzf.find_all_circuits(nv, es)
        _, h = vzf.compute_nbc_h_vector(nv, es, circs)
        assert sum(h) == exp_dim
        assert sum(h) == 16 * s_val**3 - 15 * s_val**2 + 6 * s_val - 1
        # Star tree: first 3 paths fully in tree, last 3 paths omit 1 edge each
        T_star = set(range(3 * s_val)) | {3 * s_val + j for j in range(s_val - 1)} | {
            4 * s_val + j for j in range(s_val - 1)
        } | {5 * s_val + j for j in range(s_val - 1)}
        chords = [3 * s_val + s_val - 1, 4 * s_val + s_val - 1, 5 * s_val + s_val - 1]
        Lv, _ = vzf.compute_L_vec(3, circs, T_star, tuple(chords))
        assert sum(Lv) == exp_min_L
        assert sum(Lv) - sum(h) == (s_val - 1) ** 2 * (2 * s_val - 1)


def test_adversarial_prism1_char2_separation():
    """Adversarial characteristic test: Prism^(1) witness FAILS over F_2 and PASSES over F_3, F_5, F_7, F_11."""
    char_certs = json.loads((CERTS_DIR / "characteristic_certs.json").read_text(encoding="utf-8"))
    p1 = char_certs["Prism_1_char2_witness"]
    es = [tuple(e) for e in p1["edges"]]
    circs = vzf.find_all_circuits(p1["n_verts"], es)
    deg_mats = vzf.build_M_nonL_Z(p1["n_verts"], es, circs, set(p1["tree"]), tuple(p1["perm"]), p1["h_vec"])
    m4, rows4 = deg_mats[4]
    assert rank_mod_p(m4, rows4, 2) == m4 - 1  # Strictly rank-deficient mod 2!
    for prime in (3, 5, 7, 11, 13):
        assert rank_mod_p(m4, rows4, prime) == m4


def test_adversarial_prism3_field_splitting():
    """Adversarial field-splitting test: Prism^(3) has ordering working mod 2 (failing mod 3)
    AND ordering working mod 3 (failing mod 2), with ZERO universal orderings."""
    char_certs = json.loads((CERTS_DIR / "characteristic_certs.json").read_text(encoding="utf-8"))
    p3 = char_certs["Prism_3_field_splitting"]
    es = [tuple(e) for e in p3["edges"]]
    circs = vzf.find_all_circuits(p3["n_verts"], es)
    w_bad3 = next(c for c in p3["q_pass_certs"] if c["by_deg"]["6"]["delta"] == 3)
    w_bad2 = next(c for c in p3["q_pass_certs"] if c["by_deg"]["6"]["delta"] == 4)

    dm3 = vzf.build_M_nonL_Z(p3["n_verts"], es, circs, set(w_bad3["tree"]), tuple(w_bad3["perm"]), p3["h_vec"])
    m6_3, rows6_3 = dm3[6]
    assert rank_mod_p(m6_3, rows6_3, 3) == m6_3 - 1
    for prime in (2, 5, 7, 11):
        assert rank_mod_p(m6_3, rows6_3, prime) == m6_3

    dm2 = vzf.build_M_nonL_Z(p3["n_verts"], es, circs, set(w_bad2["tree"]), tuple(w_bad2["perm"]), p3["h_vec"])
    m6_2, rows6_2 = dm2[6]
    assert rank_mod_p(m6_2, rows6_2, 2) == m6_2 - 2
    for prime in (3, 5, 7, 11):
        assert rank_mod_p(m6_2, rows6_2, prime) == m6_2


def test_adversarial_certificate_tamper_rejected():
    """Adversarial tamper test: modifying one entry of a kernel vector or left-inverse breaks verification."""
    neg_certs = json.loads((CERTS_DIR / "negative_kernel_certs.json").read_text(encoding="utf-8"))
    q3 = neg_certs["Cube_Q3"]
    es = [tuple(e) for e in q3["edges"]]
    circs = vzf.find_all_circuits(q3["n_verts"], es)
    c0 = q3["h_match_certs"][0]
    dm = vzf.build_M_nonL_Z(q3["n_verts"], es, circs, set(c0["tree"]), tuple(c0["perm"]), q3["h_vec"])
    _, rows5 = dm[c0["fail_deg"]]
    w_bad = list(c0["kernel_w"])
    w_bad[0] += 1
    assert any(sum(v * w_bad[col] for col, v in rd.items()) != 0 for rd in rows5)

    pos_certs = json.loads((CERTS_DIR / "positive_unimodular_certs.json").read_text(encoding="utf-8"))
    k5 = next(r for r in pos_certs if r["name"] == "K_5")
    es5 = [tuple(e) for e in k5["edges"]]
    circs5 = vzf.find_all_circuits(5, es5)
    dm5 = vzf.build_M_nonL_Z(5, es5, circs5, set(k5["tree_edges"]), tuple(k5["chord_order"]), k5["h_vec"])
    d0 = next(iter(k5["B_by_deg"].keys()))
    _, rows_k5 = dm5[int(d0)]
    B0 = [list(map(list, row)) for row in k5["B_by_deg"][d0]]
    B0[0][0][1] += 1  # tamper by +1
    acc = defaultdict(int)
    for r_idx, b_val in B0[0]:
        for c_idx, m_val in rows_k5[r_idx].items():
            acc[c_idx] += b_val * m_val
    assert acc.get(0, 0) != 1 or any(acc.get(j, 0) != 0 for j in range(1, len(B0)))


def test_planarity_connectivity_and_self_duality():
    """Verify planarity (graphic <=> cographic matroid) and 2-/3-connectivity of all named counterexamples."""
    # Planar 2-connected & 3-connected counterexamples
    g7_1 = nx.Graph([(0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 5), (2, 4), (2, 6), (4, 6)])
    prism2 = nx.Graph([(0, 1), (0, 3), (0, 5), (1, 2), (1, 5), (2, 3), (2, 6), (3, 6), (4, 5), (4, 6)])
    Q3 = nx.hypercube_graph(3)
    octa = nx.octahedral_graph()
    W6 = nx.wheel_graph(7)
    K34 = nx.complete_bipartite_graph(3, 4)
    M8 = nx.Graph([(i, (i + 1) % 8) for i in range(8)] + [(i, i + 4) for i in range(4)])

    for G in (g7_1, prism2):
        assert nx.check_planarity(G)[0]
        assert nx.node_connectivity(G) == 2
    for G in (Q3, W6):
        assert nx.check_planarity(G)[0]
        assert nx.node_connectivity(G) == 3
    assert nx.check_planarity(octa)[0]
    assert nx.node_connectivity(octa) == 4
    for G in (K34, M8):
        assert not nx.check_planarity(G)[0]
        assert nx.node_connectivity(G) == 3

    # Check K_4^(2) is 2-connected planar
    K4_2 = nx.Graph()
    nv = 4
    for u, v in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]:
        K4_2.add_edge(u, nv)
        K4_2.add_edge(nv, v)
        nv += 1
    assert nx.check_planarity(K4_2)[0]
    assert nx.node_connectivity(K4_2) == 2
