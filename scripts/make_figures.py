#!/usr/bin/env python3
"""
make_figures.py - Generate publication-grade vector PDF figures for paper/main.tex.
All quantitative coordinates are computed via exact arithmetic / 60-digit mpmath.
"""

import pathlib
from mpmath import mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle

mp.dps = 60


def eval_poly_mp(coeffs, s_val):
    s = mp.mpf(s_val)
    acc = mp.mpf(0)
    for c in reversed(coeffs):
        acc = acc * s + mp.mpf(c)
    return acc


def draw_graph_panel(ax, pos, edges, title, subtitle, node_colors=None, highlight_edges=None):
    ax.set_aspect("equal")
    ax.axis("off")
    highlight_edges = set(highlight_edges or [])
    for idx, (u, v) in enumerate(edges):
        x1, y1 = pos[u]
        x2, y2 = pos[v]
        if idx in highlight_edges:
            ax.plot([x1, x2], [y1, y2], color="#C0392B", lw=2.2, zorder=2)
        else:
            ax.plot([x1, x2], [y1, y2], color="#2C3E50", lw=1.4, zorder=1)
    for v, (x, y) in pos.items():
        fc = node_colors.get(v, "#1F618D") if node_colors else "#1F618D"
        ax.add_patch(Circle((x, y), 0.105, facecolor=fc, edgecolor="white", lw=1.0, zorder=3))
        ax.text(x, y, str(v), color="white", fontsize=6.5, fontweight="bold",
                ha="center", va="center", zorder=4)
    xs = [p[0] for p in pos.values()]
    ys = [p[1] for p in pos.values()]
    pad = 0.34
    ax.set_xlim(min(xs) - pad, max(xs) + pad)
    ax.set_ylim(min(ys) - pad - 0.12, max(ys) + pad + 0.05)
    ax.set_title(title, fontsize=8.8, fontweight="bold", pad=3)
    ax.text(0.5, -0.02, subtitle, transform=ax.transAxes,
            ha="center", va="top", fontsize=7.0, color="#34495E")


def make_fig1(out_path: pathlib.Path):
    fig, axes = plt.subplots(2, 4, figsize=(10.4, 5.2))
    fig.subplots_adjust(left=0.02, right=0.98, top=0.92, bottom=0.07, wspace=0.14, hspace=0.28)

    # (a) K_4^(2) (p=10, q=12, k=3)
    # 4 branch vertices: 0=(0,1.0), 1=(-0.95,-0.55), 2=(0.95,-0.55), 3=(0,0.0)
    pos_k42 = {
        0: (0.0, 1.05), 1: (-1.0, -0.65), 2: (1.0, -0.65), 3: (0.0, 0.02),
        4: (-0.55, 0.25), 5: (0.55, 0.25), 6: (0.0, 0.54),
        7: (0.0, -0.65), 8: (-0.50, -0.32), 9: (0.50, -0.32),
    }
    es_k42 = [
        (0, 4), (4, 1), (0, 5), (5, 2), (0, 6), (6, 3),
        (1, 7), (7, 2), (1, 8), (8, 3), (2, 9), (9, 3),
    ]
    nc_k42 = {v: ("#1F618D" if v < 4 else "#D35400") for v in range(10)}
    draw_graph_panel(axes[0, 0], pos_k42, es_k42,
                     r"(a) $K_4^{(2)}$ (planar, $k=3$)",
                     r"$p=10, q=12,\ \dim R=79,\ |L|\geq 82$", node_colors=nc_k42)

    # (b) G_{7,10}^{(1)} (p=7, q=10, k=4)
    pos_g71 = {
        0: (0.0, 0.95), 3: (-0.95, 0.25), 5: (-0.45, -0.15),
        1: (-0.85, -0.85), 2: (0.85, -0.85), 4: (0.45, -0.15), 6: (0.95, 0.25),
    }
    es_g71 = [(0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 5), (2, 4), (2, 6), (4, 6)]
    draw_graph_panel(axes[0, 1], pos_g71, es_g71,
                     r"(b) $G_{7,10}^{(1)}$ (planar, $q=10$)",
                     r"$p=7, q=10,\ \dim R=34,\ 0$ $h$-matches")

    # (c) Prism^(2) (p=7, q=10, k=4)
    pos_pr2 = {
        0: (-0.90, 0.72), 1: (-0.90, -0.72), 5: (-0.28, 0.0),
        3: (0.90, 0.72), 2: (0.90, -0.72), 6: (0.28, 0.0), 4: (0.0, 0.0),
    }
    es_pr2 = [(0, 1), (0, 3), (0, 5), (1, 2), (1, 5), (2, 3), (2, 6), (3, 6), (4, 5), (4, 6)]
    nc_pr2 = {v: ("#D35400" if v == 4 else "#1F618D") for v in range(7)}
    draw_graph_panel(axes[0, 2], pos_pr2, es_pr2,
                     r"(c) $\mathrm{Prism}^{(2)}$ (planar, $q=10$)",
                     r"$p=7, q=10,\ \dim R=38,\ 24$ fail deg 5", node_colors=nc_pr2)

    # (d) Octahedron K_{2,2,2} (p=6, q=12, k=7)
    pos_oct = {
        0: (0.0, 0.98), 1: (-0.98, -0.68), 2: (0.98, -0.68),
        3: (0.0, -0.30), 4: (0.42, 0.30), 5: (-0.42, 0.30),
    }
    es_oct = [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)]
    draw_graph_panel(axes[0, 3], pos_oct, es_oct,
                     r"(d) $K_{2,2,2}=Q_3^*$ (planar, $p=6$)",
                     r"$p=6, q=12,\ \dim R=64,\ 123$ fail deg 3")

    # (e) 3-Cube Q_3 (p=8, q=12, k=5)
    pos_q3 = {
        0: (-0.90, -0.90), 1: (0.90, -0.90), 3: (0.90, 0.90), 2: (-0.90, 0.90),
        4: (-0.42, -0.42), 5: (0.42, -0.42), 7: (0.42, 0.42), 6: (-0.42, 0.42),
    }
    es_q3 = [(a, a ^ (1 << b)) for a in range(8) for b in range(3) if a < (a ^ (1 << b))]
    draw_graph_panel(axes[1, 0], pos_q3, es_q3,
                     r"(e) $Q_3=K_{2,2,2}^*$ (3-conn. planar)",
                     r"$p=8, q=12,\ \dim R=133,\ 2$ fail deg 5")

    # (f) Wheel W_6 (p=7, q=12, k=6, self-dual)
    pos_w6 = {0: (0.0, 0.0)}
    for i in range(6):
        ang = mp.pi / 2 - i * mp.pi / 3
        pos_w6[i + 1] = (float(mp.cos(ang)) * 0.95, float(mp.sin(ang)) * 0.95)
    es_w6 = [(0, i) for i in range(1, 7)] + [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1)]
    draw_graph_panel(axes[1, 1], pos_w6, es_w6,
                     r"(f) $W_6 \cong W_6^*$ (self-dual planar)",
                     r"$p=7, q=12,\ \dim R=62,\ 208$ fail $\mathbb{Q}$-rk")

    # (g) K_{3,4} (p=7, q=12, k=6)
    pos_k34 = {
        0: (-0.75, 0.78), 1: (0.0, 0.78), 2: (0.75, 0.78),
        3: (-0.95, -0.78), 4: (-0.32, -0.78), 5: (0.32, -0.78), 6: (0.95, -0.78),
    }
    es_k34 = [(u, v) for u in range(3) for v in range(3, 7)]
    nc_k34 = {v: ("#1F618D" if v < 3 else "#1E8449") for v in range(7)}
    draw_graph_panel(axes[1, 2], pos_k34, es_k34,
                     r"(g) $K_{3,4}$ (3-conn. bipartite)",
                     r"$p=7, q=12,\ \dim R=115,\ |L|\geq 119$", node_colors=nc_k34)

    # (h) Wagner M_8 (p=8, q=12, k=5)
    pos_m8 = {}
    for i in range(8):
        ang = mp.pi / 2 - i * mp.pi / 4
        pos_m8[i] = (float(mp.cos(ang)) * 0.95, float(mp.sin(ang)) * 0.95)
    es_m8 = [(i, (i + 1) % 8) for i in range(8)] + [(i, i + 4) for i in range(4)]
    draw_graph_panel(axes[1, 3], pos_m8, es_m8,
                     r"(h) Wagner $M_8$ (3-conn. cubic)",
                     r"$p=8, q=12,\ \dim R=140,\ |L|\geq 144$")

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_fig2(out_path: pathlib.Path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1))
    fig.subplots_adjust(left=0.07, right=0.98, top=0.90, bottom=0.14, wspace=0.26)

    # Left panel: relative excess Delta(s) / dim_R(K_4^(s)) for all 13 double-ordering polynomials
    dim_u = (-1, 6, -15, 16)
    s_vals = list(range(2, 21))
    single_curves = [
        ("Star (min, single & double)", (-1, 4, -5, 2), "#1F618D", "-"),
        ("Path-I (single)", (-1, 5, -8, 4), "#1E8449", "-"),
        ("Path-II (single)", (0, 2, -6, 4), "#D35400", "-"),
        ("Path-III (single)", (-1, 7, -13, 7), "#922B21", "-"),
    ]
    double_extra = [
        ((0, 2, -4, 2), "#5DADE2"),
        ((-1, 3, -4, 2), "#5DADE2"),
        ((0, 1, -3, 2), "#5DADE2"),
        ((0, 0, -2, 2), "#5DADE2"),
        ((-1, 3, -5, 4), "#F5B041"),
        ((0, 1, -4, 4), "#F5B041"),
        ((0, 0, -2, 4), "#F5B041"),
        ((-1, 5, -10, 7), "#E6B0AA"),
        ((0, 0, -4, 7), "#E6B0AA"),
    ]
    for poly, col in double_extra:
        ys = [float(eval_poly_mp(poly, sv) / eval_poly_mp(dim_u, sv)) for sv in s_vals]
        ax1.plot(s_vals, ys, color=col, ls="--", lw=1.05, alpha=0.85)
    for label, poly, col, ls in single_curves:
        ys = [float(eval_poly_mp(poly, sv) / eval_poly_mp(dim_u, sv)) for sv in s_vals]
        ax1.plot(s_vals, ys, color=col, ls=ls, lw=2.0, marker="o", ms=3.0, label=label)

    for lim, txt in [(0.125, r"$1/8$"), (0.25, r"$1/4$"), (0.4375, r"$7/16$")]:
        ax1.axhline(lim, color="#7F8C8D", ls=":", lw=1.0)
        ax1.text(20.3, lim, txt, va="center", ha="left", fontsize=7.5, color="#566573")

    ax1.set_xlim(1.6, 21.6)
    ax1.set_ylim(0.0, 0.56)
    ax1.set_xlabel(r"Uniform subdivision parameter $s$", fontsize=9.0)
    ax1.set_ylabel(r"Relative excess $\Delta(s) / \dim_F R_F(K_4^{(s)})$", fontsize=9.0)
    ax1.set_title(r"(a) Uniform $K_4^{(s)}$: all 13 gap classes ($s \geq 2$)", fontsize=9.5, fontweight="bold")
    ax1.legend(loc="lower right", fontsize=7.2, framealpha=0.92)
    ax1.grid(True, alpha=0.25)

    # Right panel: exact minimal single-ordering gap for balanced K_4^bal(p), p = 10..27
    # Import exact symbolic polynomial helper from verify_zero_float
    import sys
    sys.path.insert(0, str(out_path.parent.parent.parent / "verify"))
    import verify_zero_float as vzf

    bal_cfgs = {
        0: [(0, 1)] * 6,
        1: [(1, 1)] + [(0, 1)] * 5,
        2: [(1, 1)] + [(0, 1)] * 4 + [(1, 1)],
        3: [(1, 1)] * 3 + [(0, 1)] * 3,
        4: [(1, 1)] * 4 + [(0, 1)] * 2,
        5: [(1, 1)] * 5 + [(0, 1)],
    }
    # Precompute all single-ordering gap polynomials per residue class r
    single_by_r = {}
    for r, cfg in bal_cfgs.items():
        dim_r = vzf.k4_dim_R_poly(cfg)
        polys = set()
        for T in vzf.K4_TREES:
            chords = [e for e in range(6) if e not in T]
            for perm in __import__("itertools").permutations(chords):
                Lp = vzf.k4_L_poly(cfg, T, perm, perm, s_min=2)
                polys.add(vzf.poly_sub(Lp, dim_r))
        single_by_r[r] = list(polys)

    ps = list(range(10, 28))
    min_gaps = []
    colors_r = ["#1F618D", "#D35400", "#1E8449", "#8E44AD", "#B7950B", "#922B21"]
    bar_cols = []
    for p_val in ps:
        sv = (p_val + 2) // 6
        rv = (p_val + 2) % 6
        mg = min(vzf.poly_eval(gp, sv) for gp in single_by_r[rv])
        min_gaps.append(mg)
        bar_cols.append(colors_r[rv])

    ax2.bar(ps, min_gaps, color=bar_cols, edgecolor="white", width=0.76)
    ax2.set_yscale("log")
    ax2.set_xlabel(r"Vertex count $p$ (all $p \geq 10$, cycle rank $k=3$)", fontsize=9.0)
    ax2.set_ylabel(r"Minimum single-ordering gap $\min |L| - \dim_F R_F$", fontsize=9.0)
    ax2.set_title(r"(b) Balanced $K_4^{\mathrm{bal}}(p)$: strict positivity for all $p \geq 10$", fontsize=9.5, fontweight="bold")
    ax2.set_xticks(range(10, 28, 2))
    ax2.grid(True, axis="y", alpha=0.25)
    for pv, gv in zip(ps[:6], min_gaps[:6]):
        ax2.text(pv, gv * 1.15, str(gv), ha="center", va="bottom", fontsize=7.2, fontweight="bold")

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def main():
    repo_root = pathlib.Path(__file__).resolve().parent.parent
    fig_dir = repo_root / "paper" / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    make_fig1(fig_dir / "fig1_counterexamples.pdf")
    make_fig2(fig_dir / "fig2_k4_gaps.pdf")
    print("FIGURES_GENERATED_OK")


if __name__ == "__main__":
    main()
