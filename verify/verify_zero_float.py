#!/usr/bin/env python3
"""
verify_zero_float.py - Layer 2 exact zero-float verification suite.

Pure Python standard library (int-only exact arithmetic).
Zero float literals, zero float() calls, zero floating-point modules: AST=(0,0,0).
Verifies every finite, symbolic, threshold, kernel, unimodular, and characteristic
claim in:
  "Disproof of the Brown-Sagan and Egilsson-Kubitzke NBC-Basis Conjectures
   via Planar Subdivisions of K_4, Exact Thresholds, and Characteristic Obstructions"
  Author: Lluis Eriksson (2026)
"""

import ast
import itertools
import json
import math
import pathlib
from collections import defaultdict
from functools import reduce


# ---------------------------------------------------------------------------
# 0. Self-AST zero-float audit: AST=(float_literals, float_calls, float_imports)
# ---------------------------------------------------------------------------
def audit_zero_float_ast(filepath: pathlib.Path):
    src = filepath.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(filepath))
    float_lits = 0
    float_calls = 0
    float_imports = 0
    banned_modules = {"numpy", "scipy", "mpmath", "cmath", "statistics", "random"}
    banned_math_attrs = {
        "exp", "log", "log2", "log10", "sqrt", "sin", "cos", "tan",
        "asin", "acos", "atan", "atan2", "pow", "fabs", "floor", "ceil",
        "inf", "nan", "pi", "e", "tau", "isclose", "isfinite", "isnan",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute):
                if isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    if node.func.attr in banned_math_attrs:
                        float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                float_imports += 1
    assert (float_lits, float_calls, float_imports) == (0, 0, 0), (
        f"AST zero-float audit failed: {(float_lits, float_calls, float_imports)}"
    )
    return (float_lits, float_calls, float_imports)


# ---------------------------------------------------------------------------
# 1. Pure-int Graph, Circuit, NBC h-Vector, Kirchhoff Matrix-Tree & Orbit Engine
# ---------------------------------------------------------------------------
def bareiss_det_int(mat):
    """Exact integer determinant via fraction-free Bareiss algorithm."""
    n = len(mat)
    if n == 0:
        return 1
    A = [list(row) for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n):
        piv_row = -1
        for i in range(k, n):
            if A[i][k] != 0:
                piv_row = i
                break
        if piv_row == -1:
            return 0
        if piv_row != k:
            A[k], A[piv_row] = A[piv_row], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * piv - A[i][k] * A[k][j]
                assert num % prev_piv == 0
                A[i][j] = num // prev_piv
            A[i][k] = 0
        prev_piv = piv
    return sign * A[n - 1][n - 1]


def kirchhoff_spanning_tree_count(n_verts, edges):
    """Exact spanning tree count tau(G) via reduced Laplacian determinant."""
    L = [[0] * n_verts for _ in range(n_verts)]
    for u, v in edges:
        L[u][u] += 1
        L[v][v] += 1
        L[u][v] -= 1
        L[v][u] -= 1
    minor = [row[:-1] for row in L[:-1]]
    return bareiss_det_int(minor)


def find_all_circuits(n_verts, edges):
    adj = [[] for _ in range(n_verts)]
    for ei, (u, v) in enumerate(edges):
        adj[u].append((v, ei))
        adj[v].append((u, ei))
    circuits = set()
    for s in range(n_verts):
        def dfs(u, visited_v, path_e):
            for v, ei in adj[u]:
                if v == s and len(path_e) >= 2:
                    circuits.add(frozenset(path_e + [ei]))
                elif v > s and v not in visited_v:
                    visited_v.add(v)
                    path_e.append(ei)
                    dfs(v, visited_v, path_e)
                    path_e.pop()
                    visited_v.remove(v)
        dfs(s, {s}, [])
    return [set(c) for c in circuits]


def compute_nbc_h_vector(n_verts, edges, circuits=None):
    if circuits is None:
        circuits = find_all_circuits(n_verts, edges)
    r = n_verts - 1
    q = len(edges)
    bcs = [c - {min(c)} for c in circuits]
    bcs_sorted = sorted(bcs, key=len)
    min_bcs = []
    for b in bcs_sorted:
        if not any(mb.issubset(b) for mb in min_bcs):
            min_bcs.append(b)
    bc_masks = []
    for b in min_bcs:
        m = 0
        for e in b:
            m |= (1 << e)
        bc_masks.append(m)
    f = [0] * (r + 1)

    def rec(idx, mask, sz):
        f[sz] += 1
        if sz == r:
            return
        for e in range(idx, q):
            nm = mask | (1 << e)
            bad = False
            for bm in bc_masks:
                if (nm & bm) == bm:
                    bad = True
                    break
            if not bad:
                rec(e + 1, nm, sz + 1)

    rec(0, 0, 0)
    h = [0] * (r + 1)
    for j in range(r + 1):
        s_val = 0
        for i in range(j + 1):
            s_val += ((-1) ** (j - i)) * math.comb(r - i, j - i) * f[i]
        h[j] = s_val
    while len(h) > 1 and h[-1] == 0:
        h.pop()
    return f, h


def canonical_spanning_trees_checked(n_verts, edges):
    """Compute spanning tree orbits under Aut(G) and certify sum(orbit_sizes) == tau(G)."""
    e_to_idx = {tuple(sorted(e)): i for i, e in enumerate(edges)}
    deg = [0] * n_verts
    adj = [set() for _ in range(n_verts)]
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
        adj[u].add(v)
        adj[v].add(u)
    by_deg = defaultdict(list)
    for v in range(n_verts):
        by_deg[deg[v]].append(v)
    order = sorted(range(n_verts), key=lambda v: len(by_deg[deg[v]]))
    mapping = [-1] * n_verts
    used = [False] * n_verts
    auts = []

    def bt(idx):
        if idx == n_verts:
            ep = [0] * len(edges)
            for ei, (u, v) in enumerate(edges):
                a, b = mapping[u], mapping[v]
                key = (a, b) if a < b else (b, a)
                assert key in e_to_idx
                ep[ei] = e_to_idx[key]
            auts.append(tuple(ep))
            return
        v = order[idx]
        for cand in by_deg[deg[v]]:
            if used[cand]:
                continue
            ok = True
            for j in range(idx):
                u = order[j]
                if (u in adj[v]) != (mapping[u] in adj[cand]):
                    ok = False
                    break
            if ok:
                mapping[v] = cand
                used[cand] = True
                bt(idx + 1)
                used[cand] = False
                mapping[v] = -1

    bt(0)
    # Enumerate all spanning trees
    q = len(edges)
    r = n_verts - 1
    trees = []
    for comb_e in itertools.combinations(range(q), r):
        parent = list(range(n_verts))
        ok = True
        for e in comb_e:
            u, v = edges[e]
            while parent[u] != u:
                parent[u] = parent[parent[u]]
                u = parent[u]
            while parent[v] != v:
                parent[v] = parent[parent[v]]
                v = parent[v]
            if u == v:
                ok = False
                break
            parent[u] = v
        if ok:
            trees.append(set(comb_e))
    tau = kirchhoff_spanning_tree_count(n_verts, edges)
    assert len(trees) == tau, f"Tree count mismatch: {len(trees)} vs Kirchhoff {tau}"

    seen = set()
    unique_trees = []
    orbit_sizes = []
    for T in trees:
        mask = 0
        for e in T:
            mask |= (1 << e)
        if mask in seen:
            continue
        orb = set()
        for ep in auts:
            m2 = 0
            for e in T:
                m2 |= (1 << ep[e])
            orb.add(m2)
        seen |= orb
        unique_trees.append(T)
        orbit_sizes.append(len(orb))
    assert sum(orbit_sizes) == tau, f"Orbit sum mismatch: {sum(orbit_sizes)} vs {tau}"
    return unique_trees, orbit_sizes, tau, len(auts)


def compute_L_vec(k, circuits, tree_edges, chord_order, fund_circs=None, target_h=None):
    rank_of = {e: idx for idx, e in enumerate(chord_order)}
    if fund_circs is None:
        fund_circs = {}
        for c in circuits:
            ch = [e for e in c if e not in tree_edges]
            if len(ch) == 1:
                fund_circs[ch[0]] = c
    d_of_edge = {e: idx for idx, e in enumerate(chord_order)}
    for e in tree_edges:
        d_val = -1
        for idx, ch in enumerate(chord_order):
            if e in fund_circs[ch]:
                d_val = idx
                break
        d_of_edge[e] = d_val
    gens = set()
    for c in circuits:
        chords_in_c = [e for e in c if e not in tree_edges]
        if len(chords_in_c) == 1:
            i = rank_of[chords_in_c[0]]
            exp = [0] * k
            exp[i] = len(c) - 1
            gens.add(tuple(exp))
        else:
            min_e = min(chords_in_c, key=lambda e: rank_of[e])
            exp = [0] * k
            for e in c:
                if e == min_e:
                    continue
                exp[d_of_edge[e]] += 1
            gens.add(tuple(exp))
    gens_list = sorted(gens, key=sum)
    min_gens = []
    for g in gens_list:
        if not any(all(mg[i] <= g[i] for i in range(k)) for mg in min_gens):
            min_gens.append(g)
    if target_h is not None and len(target_h) > 2:
        # Exact degree-2 necessary condition (simple graph => all min_gens have deg >= 2):
        # L_2 = C(k+1, 2) - #{g in min_gens : deg(g) == 2}.
        if all(sum(g) >= 2 for g in min_gens):
            deg2_killed = sum(1 for g in min_gens if sum(g) == 2)
            if math.comb(k + 1, 2) - deg2_killed != target_h[2]:
                return None, min_gens
    bounds = [len(fund_circs[ch]) - 1 for ch in chord_order]
    L_deg = defaultdict(int)

    def enum_mon(idx, cur):
        if idx == k:
            L_deg[sum(cur)] += 1
            return
        for v in range(bounds[idx]):
            cur[idx] = v
            bad = False
            for g in min_gens:
                ok_div = True
                for j in range(idx + 1):
                    if g[j] > cur[j]:
                        ok_div = False
                        break
                if ok_div:
                    for j in range(idx + 1, k):
                        if g[j] > 0:
                            ok_div = False
                            break
                if ok_div:
                    bad = True
                    break
            if not bad:
                enum_mon(idx + 1, cur)
        cur[idx] = 0

    enum_mon(0, [0] * k)
    max_d = max(L_deg.keys()) if L_deg else 0
    L_vec = [L_deg[d] for d in range(max_d + 1)]
    return L_vec, min_gens


def enum_monomials_of_deg(k, d):
    if k == 1:
        yield (d,)
        return
    for i in range(d + 1):
        for rest in enum_monomials_of_deg(k - 1, d - i):
            yield (i,) + rest


def poly_mul_Z(p1, p2):
    res = defaultdict(int)
    for a, ca in p1.items():
        for b, cb in p2.items():
            c = tuple(a[i] + b[i] for i in range(len(a)))
            res[c] += ca * cb
    return {k: v for k, v in res.items() if v != 0}


def build_M_nonL_Z(nv, edges, circuits, tree_edges, chord_order, h_vec):
    k = len(chord_order)
    L_vec, min_gens = compute_L_vec(k, circuits, tree_edges, chord_order)
    assert L_vec == h_vec, f"L_vec {L_vec} != h_vec {h_vec}"
    t_adj = [[] for _ in range(nv)]
    for e in tree_edges:
        u, v = edges[e]
        t_adj[u].append((v, e))
        t_adj[v].append((u, e))
    sub_poly = {
        e: {tuple(1 if j == idx else 0 for j in range(k)): 1}
        for idx, e in enumerate(chord_order)
    }
    for e in tree_edges:
        u0, v0 = edges[e]
        comp_u = {u0}
        q = [u0]
        while q:
            cur = q.pop()
            for nb, ei in t_adj[cur]:
                if ei == e or nb in comp_u:
                    continue
                comp_u.add(nb)
                q.append(nb)
        poly = {}
        for idx, ch in enumerate(chord_order):
            a, b = edges[ch]
            if a in comp_u and b not in comp_u:
                poly[tuple(1 if j == idx else 0 for j in range(k))] = -1
            elif b in comp_u and a not in comp_u:
                poly[tuple(1 if j == idx else 0 for j in range(k))] = 1
        sub_poly[e] = poly
    rank_of = {e: idx for idx, e in enumerate(chord_order)}
    J_gens = defaultdict(list)
    for c in circuits:
        chords_in_c = [e for e in c if e not in tree_edges]
        min_e = min(chords_in_c, key=lambda e: rank_of[e])
        poly = {tuple([0] * k): 1}
        for e in c:
            if e == min_e:
                continue
            poly = poly_mul_Z(poly, sub_poly[e])
        if poly:
            J_gens[len(c) - 1].append(poly)
    out = {}
    for d in range(2, len(h_vec)):
        mons_d = list(enum_monomials_of_deg(k, d))
        mon_idx = {m: i for i, m in enumerate(mons_d)}
        rows = []
        for g_deg, glist in J_gens.items():
            if g_deg > d:
                continue
            for g in glist:
                for mm in enum_monomials_of_deg(k, d - g_deg):
                    rd = {}
                    for term, coeff in g.items():
                        ci = mon_idx[tuple(term[i] + mm[i] for i in range(k))]
                        rd[ci] = rd.get(ci, 0) + coeff
                    rd = {ci: v for ci, v in rd.items() if v != 0}
                    if rd:
                        rows.append(rd)
        L_set = {
            mon_idx[m]
            for m in mons_d
            if not any(all(mg[i] <= m[i] for i in range(k)) for mg in min_gens)
        }
        nonL = [i for i in range(len(mons_d)) if i not in L_set]
        nonL_map = {old: new for new, old in enumerate(nonL)}
        rows_nonL = [
            {nonL_map[ci]: val for ci, val in rd.items() if ci in nonL_map}
            for rd in rows
        ]
        out[d] = (len(nonL), rows_nonL)
    return out


# ---------------------------------------------------------------------------
# 2. Pure-int Symbolic Polynomial Verification for K_4^(s) and K_4^bal(p)
# ---------------------------------------------------------------------------
K4_EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
K4_CIRCUITS = [
    frozenset([0, 1, 3]),
    frozenset([0, 2, 4]),
    frozenset([1, 2, 5]),
    frozenset([3, 4, 5]),
    frozenset([0, 3, 5, 2]),
    frozenset([0, 4, 5, 1]),
    frozenset([1, 3, 4, 2]),
]
K4_TREES = [
    frozenset(c)
    for c in itertools.combinations(range(6), 3)
    if not any(tri <= frozenset(c) for tri in K4_CIRCUITS[:4])
]


def poly_add(p, q):
    n = max(len(p), len(q))
    r = [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
    while r and r[-1] == 0:
        r.pop()
    return tuple(r)


def poly_sub(p, q):
    return poly_add(p, tuple(-x for x in q))


def poly_mul(p, q):
    if not p or not q:
        return ()
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    while r and r[-1] == 0:
        r.pop()
    return tuple(r)


def poly_eval(p, s_val):
    acc = 0
    for c in reversed(p):
        acc = acc * s_val + c
    return acc


def poly_shift_pos(p, s_min):
    """Shift p(s) to q(t) = p(t + s_min); certify all coeffs >= 0 and q(0) > 0."""
    q = ()
    base = (1,)
    step = (s_min, 1)  # s_min + t
    for c in p:
        q = poly_add(q, tuple(c * x for x in base))
        base = poly_mul(base, step)
    return bool(q) and all(x >= 0 for x in q) and q[0] > 0


def k4_dim_R_poly(a_lins):
    """15-partition Tutte T(1,0) polynomial in s where each a_lins[e] = (c0, c1) = c0 + c1*s."""
    def parts(seq):
        if not seq:
            yield []
            return
        first = seq[0]
        for p in parts(seq[1:]):
            for i in range(len(p)):
                yield p[:i] + [[first] + p[i]] + p[i + 1:]
            yield [[first]] + p

    total = ()
    for pi in parts([0, 1, 2, 3]):
        m = len(pi)
        blk = {v: idx for idx, b in enumerate(pi) for v in b}
        prod = (1,)
        for ei, (u, v) in enumerate(K4_EDGES):
            c0, c1 = a_lins[ei]
            fac = (c0 - 1, c1) if blk[u] == blk[v] else (c0, c1)
            prod = poly_mul(prod, fac)
        sign = 1 if m % 2 == 0 else -1
        coef = sign * math.factorial(m - 1)
        total = poly_add(total, tuple(coef * x for x in prod))
    return total


def lin_nonneg(f, s_min):
    c0, c1 = f
    return c1 >= 0 and c1 * s_min + c0 >= 0


def lin_trunc_sub(x, y, s_min):
    d = (x[0] - y[0], x[1] - y[1])
    if lin_nonneg(d, s_min):
        return d
    d2 = (y[0] - x[0], y[1] - x[1])
    if lin_nonneg(d2, s_min):
        return (0, 0)
    raise ValueError(f"Incomparable linear forms for s>={s_min}: {x} vs {y}")


def ie_poly_3d(L0, L1, L2, gens, s_min):
    if not gens:
        return poly_mul(poly_mul(L0, L1), L2)
    a, b, c = gens[0]
    rest = gens[1:]
    p1 = ie_poly_3d(L0, L1, L2, rest, s_min)
    L0p = lin_trunc_sub(L0, a, s_min)
    L1p = lin_trunc_sub(L1, b, s_min)
    L2p = lin_trunc_sub(L2, c, s_min)
    restp = [
        (lin_trunc_sub(x, a, s_min), lin_trunc_sub(y, b, s_min), lin_trunc_sub(z, c, s_min))
        for (x, y, z) in rest
    ]
    p2 = ie_poly_3d(L0p, L1p, L2p, restp, s_min)
    return poly_sub(p1, p2)


def k4_L_poly(a_lins, tree, del_perm, var_perm, s_min):
    fund = {}
    for ch in var_perm:
        for c in K4_CIRCUITS:
            if ch in c and all((e in tree or e == ch) for e in c):
                fund[ch] = c
                break
    bounds = []
    for ch in var_perm:
        c0 = sum(a_lins[e][0] for e in fund[ch]) - 1
        c1 = sum(a_lins[e][1] for e in fund[ch])
        bounds.append((c0, c1))
    lead_idx = {ch: idx for idx, ch in enumerate(var_perm)}
    for e in tree:
        for idx, ch in enumerate(var_perm):
            if e in fund[ch]:
                lead_idx[e] = idx
                break
    del_rank = {ch: idx for idx, ch in enumerate(del_perm)}
    gens = []
    for c in K4_CIRCUITS:
        ch_in = [e for e in c if e not in tree]
        if len(ch_in) <= 1:
            continue
        min_ch = min(ch_in, key=lambda e: del_rank[e])
        e0 = [0, 0]
        e1 = [0, 0]
        e2 = [0, 0]
        exps = [e0, e1, e2]
        for e in c:
            c0, c1 = a_lins[e]
            if e == min_ch:
                c0 -= 1
            li = lead_idx[e]
            exps[li][0] += c0
            exps[li][1] += c1
        gens.append(((e0[0], e0[1]), (e1[0], e1[1]), (e2[0], e2[1])))
    return ie_poly_3d(bounds[0], bounds[1], bounds[2], gens, s_min)


def verify_k4_symbolic():
    assert len(K4_TREES) == 16
    a_unif = [(0, 1)] * 6
    dim_u = k4_dim_R_poly(a_unif)
    assert dim_u == (-1, 6, -15, 16), f"Unexpected dim_R(K4^(s)): {dim_u}"

    single_counts = defaultdict(int)
    double_counts = defaultdict(int)
    for T in K4_TREES:
        chords = [e for e in range(6) if e not in T]
        for dp in itertools.permutations(chords):
            for vp in itertools.permutations(chords):
                Lp = k4_L_poly(a_unif, T, dp, vp, s_min=2)
                gap = poly_sub(Lp, dim_u)
                assert poly_shift_pos(gap, 2), f"Gap not > 0 for s>=2: {gap}"
                # Check gap >= (s-1)^2*(2s-1) = (-1, 4, -5, 2)
                diff = poly_sub(gap, (-1, 4, -5, 2))
                if diff:
                    assert poly_shift_pos(diff, 2), f"Gap < min star gap: {gap}"
                double_counts[gap] += 1
                if dp == vp:
                    single_counts[gap] += 1

    expected_single = {
        (-1, 4, -5, 2): 24,
        (-1, 5, -8, 4): 24,
        (0, 2, -6, 4): 24,
        (-1, 7, -13, 7): 24,
    }
    expected_double = {
        (-1, 4, -5, 2): 24,
        (0, 2, -4, 2): 24,
        (-1, 3, -4, 2): 24,
        (0, 1, -3, 2): 24,
        (0, 0, -2, 2): 48,
        (-1, 5, -8, 4): 24,
        (0, 2, -6, 4): 144,
        (-1, 3, -5, 4): 24,
        (0, 1, -4, 4): 24,
        (0, 0, -2, 4): 72,
        (-1, 7, -13, 7): 48,
        (-1, 5, -10, 7): 48,
        (0, 0, -4, 7): 48,
    }
    assert dict(single_counts) == expected_single
    assert dict(double_counts) == expected_double

    # Balanced family K_4^bal(p) across all 6 residue classes r=0..5
    bal_cfgs = {
        0: ([(0, 1)] * 6, (-1, 6, -15, 16)),
        1: ([(1, 1)] + [(0, 1)] * 5, (0, 1, -7, 16)),
        2: ([(1, 1)] + [(0, 1)] * 4 + [(1, 1)], (0, 0, 1, 16)),
        3: ([(1, 1)] * 3 + [(0, 1)] * 3, (-1, 0, 9, 16)),
        4: ([(1, 1)] * 4 + [(0, 1)] * 2, (0, 5, 17, 16)),
        5: ([(1, 1)] * 5 + [(0, 1)], (2, 13, 25, 16)),
    }
    bal_summary = {}
    for r, (cfg, exp_dim) in bal_cfgs.items():
        dim_r = k4_dim_R_poly(cfg)
        assert dim_r == exp_dim
        s_gaps = set()
        d_gaps_3 = set()
        d_gaps_2 = set()
        for T in K4_TREES:
            chords = [e for e in range(6) if e not in T]
            for dp in itertools.permutations(chords):
                for vp in itertools.permutations(chords):
                    Lp = k4_L_poly(cfg, T, dp, vp, s_min=2)
                    gap = poly_sub(Lp, dim_r)
                    assert poly_shift_pos(gap, 3), f"Balanced r={r} double gap not >0 for s>=3: {gap}"
                    d_gaps_3.add(gap)
                    if r in (0, 2, 5):
                        assert poly_shift_pos(gap, 2), f"Balanced r={r} double gap not >0 for s>=2: {gap}"
                        d_gaps_2.add(gap)
                    if dp == vp:
                        assert poly_shift_pos(gap, 2), f"Balanced r={r} single gap not >0 for s>=2: {gap}"
                        s_gaps.add(gap)
        bal_summary[r] = {
            "dim_poly": dim_r,
            "single_distinct": len(s_gaps),
            "min_single_s2": min(poly_eval(g, 2) for g in s_gaps),
            "double_distinct": len(d_gaps_3),
            "min_double_s3": min(poly_eval(g, 3) for g in d_gaps_3),
        }
    return bal_summary


# ---------------------------------------------------------------------------
# 3. Main Verification Driver
# ---------------------------------------------------------------------------
def main():
    this_file = pathlib.Path(__file__).resolve()
    repo_root = this_file.parent.parent
    certs_dir = repo_root / "certs"

    ast_res = audit_zero_float_ast(this_file)
    print(f"[PASS] AST zero-float self-audit: {ast_res}")

    # Step 1: Symbolic K_4^(s) and K_4^bal(p)
    bal_summary = verify_k4_symbolic()
    print("[PASS] K_4^(s) uniform: all 576 double orderings -> 13 exact cubic gap polys (4 single), all >= (s-1)^2(2s-1) >= 3 for s>=2")
    print(f"[PASS] K_4^bal(p) balanced: all 6 residue classes single>0 (p>=10) & double>0 (p in {{10,12}} U [15,inf)); min_single_s2={[bal_summary[r]['min_single_s2'] for r in range(6)]}")

    # Step 2: Zero-h-match characteristic-free counterexamples (with Kirchhoff Matrix-Tree check!)
    g7_1 = [(0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 5), (2, 4), (2, 6), (4, 6)]
    g7_1_sub12 = [e for e in g7_1 if e != (1, 2)] + [(1, 7), (7, 2)]
    k34 = [(u, v) for u in range(3) for v in range(3, 7)]
    m8 = [(i, (i + 1) % 8) for i in range(8)] + [(i, i + 4) for i in range(4)]

    zero_hm_targets = [
        ("G710_1", 7, g7_1, 96, 30, [1, 4, 8, 11, 8, 2], None),
        ("G710_1_subdiv_12", 8, g7_1_sub12, None, None, [1, 4, 8, 11, 12, 8, 2], None),
        ("K_3_4", 7, k34, 432, 7, [1, 6, 21, 38, 36, 13], 119),
        ("Wagner_M8", 8, m8, 392, 31, [1, 5, 15, 31, 42, 34, 12], None),
    ]
    for name, nv, es, exp_tau, exp_orbs, exp_h, exp_min_L in zero_hm_targets:
        circs = find_all_circuits(nv, es)
        _, h = compute_nbc_h_vector(nv, es, circs)
        assert h == exp_h, f"{name} h-vector mismatch: {h} vs {exp_h}"
        utrees, _, tau, naut = canonical_spanning_trees_checked(nv, es)
        if exp_tau is not None:
            assert tau == exp_tau and len(utrees) == exp_orbs, f"{name}: tau={tau}, orbs={len(utrees)}"
        k = len(es) - (nv - 1)
        hm = 0
        min_L = None
        for T in utrees:
            chords = [e for e in range(len(es)) if e not in T]
            fund = {
                next(e for e in c if e not in T): c
                for c in circs
                if sum(1 for e in c if e not in T) == 1
            }
            for perm in itertools.permutations(chords):
                Lv, _ = compute_L_vec(k, circs, T, perm, fund)
                if Lv == h:
                    hm += 1
                sL = sum(Lv)
                if min_L is None or sL < min_L:
                    min_L = sL
        assert hm == 0, f"{name} unexpectedly had {hm} h-matches"
        if exp_min_L is not None:
            assert min_L == exp_min_L, f"{name} min_L={min_L} vs {exp_min_L}"
        print(f"[PASS] Zero-h-match counterexample {name:17s}: tau={tau:3d}, orbits={len(utrees):2d}, dimR={sum(h):3d}, min|L|={min_L:3d}, h_matches=0")

    # Step 3: Primitive integer kernel counterexamples (all h-matches fail over Q => all fields F)
    neg_certs = json.loads((certs_dir / "negative_kernel_certs.json").read_text(encoding="utf-8"))
    for gname, rec in neg_certs.items():
        nv = rec["n_verts"]
        es = [tuple(e) for e in rec["edges"]]
        exp_h = rec["h_vec"]
        circs = find_all_circuits(nv, es)
        _, h = compute_nbc_h_vector(nv, es, circs)
        assert h == exp_h
        utrees, _, tau, naut = canonical_spanning_trees_checked(nv, es)
        assert tau == rec["num_trees"] and len(utrees) == rec["num_orbits"] and naut == rec["num_auts"]
        k = len(es) - (nv - 1)
        cert_map = {(tuple(c["tree"]), tuple(c["perm"])): c for c in rec["h_match_certs"]}
        found_keys = set()
        for T in utrees:
            chords = [e for e in range(len(es)) if e not in T]
            fund = {
                next(e for e in c if e not in T): c
                for c in circs
                if sum(1 for e in c if e not in T) == 1
            }
            for perm in itertools.permutations(chords):
                Lv, _ = compute_L_vec(k, circs, T, perm, fund, target_h=h)
                if Lv == h:
                    key = (tuple(sorted(T)), tuple(perm))
                    assert key in cert_map, f"Missing kernel cert for {gname} {key}"
                    found_keys.add(key)
                    c_rec = cert_map[key]
                    deg_mats = build_M_nonL_Z(nv, es, circs, T, perm, h)
                    d_fail = c_rec["fail_deg"]
                    m_cols, rows_nonL = deg_mats[d_fail]
                    w = c_rec["kernel_w"]
                    assert len(w) == m_cols and m_cols == c_rec["m_cols"]
                    assert any(x != 0 for x in w), "Zero kernel vector!"
                    g = reduce(math.gcd, [abs(x) for x in w if x != 0])
                    assert g == 1, f"Kernel vector not primitive (gcd={g})!"
                    for rd in rows_nonL:
                        dot = sum(val * w[col] for col, val in rd.items())
                        assert dot == 0, f"M @ w != 0 on {gname} deg {d_fail}"
        assert found_keys == set(cert_map.keys())
        print(f"[PASS] Primitive-kernel counterexample {gname:16s}: tau={tau:3d}, orbits={len(utrees):2d}, dimR={sum(h):3d}, h_matches={len(found_keys):3d}, ALL fail Z-kernel (all fields F)")

    # Step 4: Positive unimodular certificates (65 atlas q<=9 + K_5 + 10 K4{1,2}^6 + G710_sub46)
    pos_certs = json.loads((certs_dir / "positive_unimodular_certs.json").read_text(encoding="utf-8"))
    by_group = defaultdict(int)
    for rec in pos_certs:
        nv = rec["n_verts"]
        es = [tuple(e) for e in rec["edges"]]
        T = set(rec["tree_edges"])
        perm = tuple(rec["chord_order"])
        circs = find_all_circuits(nv, es)
        _, h = compute_nbc_h_vector(nv, es, circs)
        assert h == rec["h_vec"]
        deg_mats = build_M_nonL_Z(nv, es, circs, T, perm, h)
        for d, (m_cols, rows_nonL) in deg_mats.items():
            if m_cols == 0:
                continue
            B_sp = rec["B_by_deg"][str(d)]
            assert len(B_sp) == m_cols
            for a in range(m_cols):
                acc = defaultdict(int)
                for r_idx, b_val in B_sp[a]:
                    for c_idx, m_val in rows_nonL[r_idx].items():
                        acc[c_idx] += b_val * m_val
                for c_idx in range(m_cols):
                    exp_v = 1 if c_idx == a else 0
                    assert acc.get(c_idx, 0) == exp_v, f"B@M != I on {rec['name']} deg {d}"
        by_group[rec["group"]] += 1
    assert by_group["atlas_q_le_9"] == 65
    assert by_group["k5_sharp_p"] == 1
    assert by_group["k4_12_proper"] == 10
    assert by_group["subdiv_restores_basis"] == 1
    print(f"[PASS] Positive unimodular B@M=I certs: {len(pos_certs)} total ({dict(by_group)})")

    # Helper: exact two-sided HNF lattice-index certificate check (U @ M = H and Q @ H = M over Z)
    def verify_two_sided_hnf_cert(m_cols, rows_nonL, hnf_cert, expected_det, expected_nonunit_diag):
        H_sp = hnf_cert["H_lower_sparse"]
        U_sp = hnf_cert["U_sparse"]
        Q_sp = hnf_cert["Q_sparse"]
        assert len(H_sp) == m_cols and len(U_sp) == m_cols and len(Q_sp) == len(rows_nonL)
        H_rows = []
        det = 1
        nonunit = []
        for r in range(m_cols):
            hd = {}
            for c, v in H_sp[r]:
                assert 0 <= c <= r, f"H not lower-triangular at ({r},{c})"
                hd[c] = v
            diag_v = hd.get(r, 0)
            assert diag_v > 0, f"Non-positive HNF diagonal at {r}"
            det *= diag_v
            if diag_v != 1:
                nonunit.append(diag_v)
            H_rows.append(hd)
        assert det == expected_det, f"HNF det {det} != {expected_det}"
        assert nonunit == expected_nonunit_diag, f"HNF nonunit diag {nonunit} != {expected_nonunit_diag}"
        # Verify U @ M == H (proves rowspan_Z(H) <= rowspan_Z(M))
        for r in range(m_cols):
            acc = defaultdict(int)
            for orig_i, uval in U_sp[r]:
                for c, mval in rows_nonL[orig_i].items():
                    acc[c] += uval * mval
            for c in range(m_cols):
                assert acc.get(c, 0) == H_rows[r].get(c, 0), f"U@M != H at ({r},{c})"
        # Verify Q @ H == M (proves rowspan_Z(M) <= rowspan_Z(H))
        for r in range(len(rows_nonL)):
            acc = defaultdict(int)
            for j, qval in Q_sp[r]:
                for c, hval in H_rows[j].items():
                    acc[c] += qval * hval
            for c in range(m_cols):
                assert acc.get(c, 0) == rows_nonL[r].get(c, 0), f"Q@H != M at ({r},{c})"

    # Step 5: Characteristic-2 separation (Prism^(1)) and Field-Splitting (Prism^(3))
    char_certs = json.loads((certs_dir / "characteristic_certs.json").read_text(encoding="utf-8"))
    # 5a: Prism^(1)
    p1 = char_certs["Prism_1_char2_witness"]
    es1 = [tuple(e) for e in p1["edges"]]
    circs1 = find_all_circuits(p1["n_verts"], es1)
    _, h1 = compute_nbc_h_vector(p1["n_verts"], es1, circs1)
    assert h1 == p1["h_vec"]
    deg_mats1 = build_M_nonL_Z(p1["n_verts"], es1, circs1, set(p1["tree"]), tuple(p1["perm"]), h1)
    for d, (m_cols, rows_nonL) in deg_mats1.items():
        if m_cols == 0:
            continue
        ent = p1["by_deg"][str(d)]
        delta = ent["delta"]
        assert delta == (2 if d == 4 else 1)
        B_sp = ent["B_sparse"]
        for a in range(m_cols):
            acc = defaultdict(int)
            for r_idx, b_val in B_sp[a]:
                for c_idx, m_val in rows_nonL[r_idx].items():
                    acc[c_idx] += b_val * m_val
            for c_idx in range(m_cols):
                assert acc.get(c_idx, 0) == (delta if c_idx == a else 0)
        if d == 4:
            verify_two_sided_hnf_cert(m_cols, rows_nonL, ent["hnf_cert"], 2, [2])
            w2 = ent["mod_p_kernels"]["2"]
            assert len(w2) == m_cols and any(x % 2 != 0 for x in w2)
            for rd in rows_nonL:
                assert sum(v * w2[c] for c, v in rd.items()) % 2 == 0
    print("[PASS] Prism^(1) char-2 separation: exact two-sided HNF (U@M=H, Q@H=M) det=2 + B@M=delta*I + mod-2 kernel (basis iff char(F) != 2)")

    # 5b: Prism^(3) exhaustive field-splitting
    p3 = char_certs["Prism_3_field_splitting"]
    nv3 = p3["n_verts"]
    es3 = [tuple(e) for e in p3["edges"]]
    circs3 = find_all_circuits(nv3, es3)
    _, h3 = compute_nbc_h_vector(nv3, es3, circs3)
    assert h3 == p3["h_vec"]
    utrees3, _, tau3, naut3 = canonical_spanning_trees_checked(nv3, es3)
    assert tau3 == p3["num_trees"] and len(utrees3) == p3["num_orbits"] and naut3 == p3["num_auts"]
    qf_map = {(tuple(c["tree"]), tuple(c["perm"])): c for c in p3["q_fail_certs"]}
    qp_map = {(tuple(c["tree"]), tuple(c["perm"])): c for c in p3["q_pass_certs"]}
    assert len(qf_map) == 35 and len(qp_map) == 8
    seen_p3 = set()
    delta6_counts = defaultdict(int)
    for T in utrees3:
        chords = [e for e in range(len(es3)) if e not in T]
        fund = {
            next(e for e in c if e not in T): c
            for c in circs3
            if sum(1 for e in c if e not in T) == 1
        }
        for perm in itertools.permutations(chords):
            Lv, _ = compute_L_vec(4, circs3, T, perm, fund, target_h=h3)
            if Lv == h3:
                key = (tuple(sorted(T)), tuple(perm))
                seen_p3.add(key)
                deg_mats3 = build_M_nonL_Z(nv3, es3, circs3, T, perm, h3)
                if key in qf_map:
                    c_rec = qf_map[key]
                    m_cols, rows_nonL = deg_mats3[c_rec["fail_deg"]]
                    w = c_rec["kernel_w"]
                    assert len(w) == m_cols and reduce(math.gcd, [abs(x) for x in w if x != 0]) == 1
                    for rd in rows_nonL:
                        assert sum(v * w[c] for c, v in rd.items()) == 0
                else:
                    assert key in qp_map
                    c_rec = qp_map[key]
                    for d, (m_cols, rows_nonL) in deg_mats3.items():
                        if m_cols == 0:
                            continue
                        ent = c_rec["by_deg"][str(d)]
                        delta = ent["delta"]
                        if d < 6:
                            assert delta == 1
                        else:
                            assert delta in (3, 4)
                            delta6_counts[delta] += 1
                            exp_nu = [3] if delta == 3 else [2, 2]
                            verify_two_sided_hnf_cert(m_cols, rows_nonL, ent["hnf_cert"], delta, exp_nu)
                            bad_p = 3 if delta == 3 else 2
                            wp = ent["mod_p_kernels"][str(bad_p)]
                            assert len(wp) == m_cols and any(x % bad_p != 0 for x in wp)
                            for rd in rows_nonL:
                                assert sum(v * wp[c] for c, v in rd.items()) % bad_p == 0
                        B_sp = ent["B_sparse"]
                        for a in range(m_cols):
                            acc = defaultdict(int)
                            for r_idx, b_val in B_sp[a]:
                                for c_idx, m_val in rows_nonL[r_idx].items():
                                    acc[c_idx] += b_val * m_val
                            for c_idx in range(m_cols):
                                assert acc.get(c_idx, 0) == (delta if c_idx == a else 0)
    assert seen_p3 == set(qf_map.keys()) | set(qp_map.keys())
    assert dict(delta6_counts) == {3: 4, 4: 4}
    print(f"[PASS] Prism^(3) field-splitting: all 43 h-matches certified by exact two-sided HNF (35 Z-kernel fail + 4 exact det=3 [char!=3] + 4 exact det=4 [char!=2]); 0 universal orderings!")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
