# Disproof of the Brown-Sagan and Egilsson-Kubitzke NBC-Basis Conjectures

**Author:** Lluis Eriksson (2026)  
**License:** MIT

Formal verification suite, exact integer certificates, and LaTeX manuscript accompanying the paper:
> *Disproof of the Brown-Sagan and Egilsson-Kubitzke NBC-Basis Conjectures via Planar Subdivisions of $K_4$, Exact Thresholds, and Characteristic Obstructions*

## Main Results Verified

1. **Unconditional Disproof for All Uniform Planar Subdivisions $K_4^{(s)}$ ($s \ge 2$):** Across all $16 s^3$ spanning trees and all $576$ double-ordering classes ($96$ single-ordering classes),
   $$|L(K_4^{(s)})| - \dim_F R_F(K_4^{(s)}) \ge (s - 1)^2 (2s - 1) \ge 3 > 0$$
   over every field $F$ of arbitrary characteristic, falling into exactly $13$ cubic gap polynomials ($4$ for single orderings). Since $K_4^{(s)}$ is planar, $M(K_4^{(s)}) \cong M^*((K_4^{(s)})^*)$ simultaneously disproves Brown and Sagan (2009) Conjecture 6.2, Brown and Sagan's doubly-ordered variant, and both the graphic and cographic cases of Egilsson and Kubitzke (2010) Conjecture 22.
2. **All-Vertex-Count Balanced Planar Family $K_4^{\mathrm{bal}}(p)$ at Minimal Cycle Rank $k = 3$:** Fails all single standard orderings for every integer $p \ge 10$ and all double orderings for every $p \in \{10, 12\} \cup \{p \in \mathbb{Z} : p \ge 15\}$. Among all $64$ subdivisions of $K_4$ with path lengths in $\{1, 2\}^6$, $K_4^{(2)}$ is the unique counterexample (all $10$ proper isomorphism classes admit unimodular $\mathbb{Z}$-NBC bases).
3. **Exact Sharp Minimality Thresholds (All Fields $F$):**
   - Cycle rank $k_{\min} = 3$ (all $k \le 2$ succeed; $K_4^{(2)}$ fails at $k = 3$).
   - Edge count $q_{\min} = 10$ (all simple graphs with $q \le 9$ succeed; $G_{7,10}^{(1)}$ and $\mathrm{Prism}^{(2)}$ fail at $q = 10$).
   - Vertex count $p_{\min} = 6$ (all simple graphs with $p \le 5$ succeed; the 3-connected planar octahedron $K_{2,2,2} = Q_3^*$ fails at $p = 6$).
   - 3-connected named counterexamples: $K_{2,2,2}$, $Q_3 = K_{2,2,2}^*$, self-dual wheel $W_6 \cong W_6^*$, $K_{3,4}$, and Wagner $M_8$.
4. **Non-Monotonicity, Characteristic-2 Separation, and Field-Splitting:**
   - Non-closure under series extensions and minors on $G_{7,10}^{(1)}$ and the $\mathrm{Prism}^{(1..5)}$ chain ($\text{YES} \to \text{NO} \to \text{YES} \to \text{NO} \to \text{NO}$).
   - Characteristic-2 separation on $\mathrm{Prism}^{(1)}$ (exact lattice index $\Delta_4 = 2$: NBC basis iff $\operatorname{char}(F) \ne 2$).
   - Field-splitting on $\mathrm{Prism}^{(3)}$: admits an NBC basis over every field $F$ (4 orderings with $\Delta_6 = 3$ valid iff $\operatorname{char}(F) \ne 3$; 4 orderings with $\Delta_6 = 4$ valid iff $\operatorname{char}(F) \ne 2$), yet admits no universal ($\mathbb{Z}$-unimodular) standard ordering.

## Verification Layers & Exact Coverage

| Layer | Artifact | Scope |
|---|---|---|
| Layer 1 (Lean 4.36.0) | `lean/BrownSaganNBC.lean`, `lean/AuditAxioms.lean` | Pure `Init`, `-DwarningAsError=true`, standard axioms $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$, replayed by `leanchecker --fresh`. Proves general algebraic lemmas, semantic 3D inclusion-exclusion (`ieCount_eq_countBoxMinus`), symbolic compiler soundness (`ieNPoly_sound`), 15-partition Tutte formulas, all-$s \ge 2$ Theorem 3.2 (all 576 double orderings + 13 multiplicities), all-$p \ge 10$ / $p \in \{10,12\} \cup [15,\infty)$ Theorem 4.1(a,b), and concrete $K_4^{(2)}$ check. |
| Layer 2 (Zero-Float) | `verify/verify_zero_float.py` | Pure Python stdlib (`int`-only, AST `=(0,0,0)`). Cross-checks symbolic $K_4^{(s)}$ and $K_4^{\mathrm{bal}}(p)$; Kirchhoff Matrix-Tree + exhaustive symmetry-reduced search on $G_{7,10}^{(1)}$, $G_{7,10}^{(1)} \oplus_{(1,2)} P_2$, $K_{3,4}$, $M_8$; primitive $\mathbb{Z}$-kernel verification ($M_{\mathbb{Z},d} w = 0$, $\gcd(w)=1$) across all 452 $h$-matches of $Q_3, \mathrm{Prism}^{(2)}, K_{2,2,2}, W_6, \mathrm{Prism}^{(4)}, \mathrm{Prism}^{(5)}$; exact unimodular $B_d M_{\mathbb{Z},d} = I_{m_d}$ checks across all 77 positive certs; exact $\mathrm{Prism}^{(1)}$ and $\mathrm{Prism}^{(3)}$ checks. |
| Layer 3 (High-Precision) | `verify/hp_check.py` | 60-digit `mpmath` ($10^{-50}$ tolerance) verification of all 13 asymptotic limits, balanced ratios, and Hilbert-Poincare series for all 12 named graphs. |
| Layer 4 (Tests) | `tests/test_nbc_bases.py` | `pytest -v -W error`: Brown-Sagan running example, NetworkX graph-atlas bijection for all 65 2-connected graphs ($3 \le p \le 7, q \le 9$), concrete $K_4^{(2)}/K_4^{(3)}$, adversarial mod-$p$ rank tests, certificate tamper rejection, planarity/connectivity audit. |
| Layer 5 (TeX Parity) | `scripts/check_tex_parity.py` | Parses numeric cells directly from `paper/main.tex` against verified certificates, checks PDF text and author branding. |

## Reproduction Commands

```bash
sha256sum --check SHA256SUMS
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -v -W error tests/
python3 scripts/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh BrownSaganNBC
```
