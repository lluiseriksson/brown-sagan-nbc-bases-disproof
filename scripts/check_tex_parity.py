#!/usr/bin/env python3
"""
check_tex_parity.py - Layer 5 TeX/PDF parity and branding audit.

Parses real numeric table cells from paper/main.tex against verified JSON
certificates and symbolic formulas, enforces author branding ("Lluis Eriksson"
with zero accented i), and checks zero disallowed dashes in prose.
"""

import json
import pathlib
import re
import subprocess
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
TEX_PATH = REPO_ROOT / "paper" / "main.tex"
PDF_PATH = REPO_ROOT / "paper" / "main.pdf"
CERTS_DIR = REPO_ROOT / "certs"


def strip_verbatim(tex: str) -> str:
    return re.sub(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", "", tex, flags=re.S)


def extract_table_body(tex: str, label: str) -> str:
    m = re.search(
        r"\\label\{" + re.escape(label) + r"\}.*?\\midrule(.*?)\\bottomrule",
        tex,
        flags=re.S,
    )
    assert m, f"Table with label {label} not found in main.tex"
    return m.group(1)


def main():
    tex = TEX_PATH.read_text(encoding="utf-8")

    # 1. Author branding check (zero accented i)
    assert r"\author{Lluis Eriksson}" in tex, "Canonical author 'Lluis Eriksson' missing"
    for pth in [TEX_PATH, REPO_ROOT / "README.md", REPO_ROOT / "LICENSE"]:
        if pth.exists():
            txt = pth.read_text(encoding="utf-8")
            assert "Lluís" not in txt and r"Llu\'is" not in txt and r"Llu\'{\i}s" not in txt, (
                f"Disallowed accented author spelling found in {pth.name}"
            )

    # 2. Zero disallowed dashes (--, ---, en-dash, em-dash) outside verbatim/CLI flags
    prose = strip_verbatim(tex)
    prose = re.sub(r"\\texttt\{[^}]*\}", "", prose)
    for bad in ("---", "--", "\u2013", "\u2014"):
        assert bad not in prose, f"Disallowed dash {bad!r} found in paper/main.tex prose"

    # 3. Parse Table 1 (tab:k4_13) real numeric cells
    t1 = extract_table_body(tex, "tab:k4_13")
    rows1 = []
    for line in t1.splitlines():
        line = line.strip()
        if line.startswith("Star &") or line.startswith("Path &"):
            cells = [c.strip() for c in line.rstrip("\\").split("&")]
            assert len(cells) == 7, f"Unexpected Table 1 row: {line}"
            single_c = int(cells[2])
            double_c = int(cells[3])
            delta2 = int(cells[5])
            rows1.append((cells[0], single_c, double_c, delta2))
    assert len(rows1) == 13, f"Expected 13 rows in Table 1, got {len(rows1)}"
    assert sum(r[1] for r in rows1) == 96
    assert sum(r[2] for r in rows1) == 576
    assert [r[3] for r in rows1] == [3, 4, 5, 6, 8, 9, 12, 17, 17, 18, 24, 25, 40]

    # 4. Parse Table 2 (tab:k4_bal) real numeric cells
    t2 = extract_table_body(tex, "tab:k4_bal")
    rows2 = []
    for line in t2.splitlines():
        line = line.strip()
        if re.match(r"^[0-5]\s*&", line):
            cells = [c.strip() for c in line.rstrip("\\").split("&")]
            assert len(cells) == 7, f"Unexpected Table 2 row: {line}"
            r_idx = int(cells[0])
            s_polys = int(cells[3])
            min_s2 = int(re.match(r"^(\d+)", cells[4]).group(1))
            d_polys = int(cells[5])
            min_d3 = int(re.match(r"^(\d+)", cells[6]).group(1))
            rows2.append((r_idx, s_polys, min_s2, d_polys, min_d3))
    assert rows2 == [
        (0, 4, 3, 13, 20),
        (1, 15, 2, 53, 15),
        (2, 10, 3, 34, 20),
        (3, 10, 4, 35, 18),
        (4, 23, 4, 74, 18),
        (5, 16, 10, 47, 33),
    ], f"Table 2 mismatch: {rows2}"

    # 5. Parse Table 3 (tab:counterexamples) real numeric cells against certificates
    neg_certs = json.loads((CERTS_DIR / "negative_kernel_certs.json").read_text(encoding="utf-8"))
    t3 = extract_table_body(tex, "tab:counterexamples")
    parsed_t3 = {}
    for line in t3.splitlines():
        line = line.strip()
        if "&" not in line or line.startswith("\\"):
            continue
        cells = [c.strip() for c in line.rstrip("\\").split("&")]
        assert len(cells) == 9, f"Unexpected Table 3 row: {line}"
        name = cells[0]
        m_pqk = re.match(r"^\$\((\d+),(\d+),(\d+)\)\$$", cells[3])
        assert m_pqk, f"Bad (p,q,k) cell: {cells[3]}"
        p, q, k = map(int, m_pqk.groups())
        tau = int(cells[4])
        dim_r = int(cells[6])
        hm = int(cells[7])
        parsed_t3[name] = (p, q, k, tau, dim_r, hm)

    expected_t3 = {
        "$K_4^{(2)}$": (10, 12, 3, 128, 79, 0),
        "$G_{7,10}^{(1)}$": (7, 10, 4, 96, 34, 0),
        "$\\Prism^{(2)}$": (
            neg_certs["Prism_2"]["n_verts"],
            len(neg_certs["Prism_2"]["edges"]),
            len(neg_certs["Prism_2"]["edges"]) - neg_certs["Prism_2"]["n_verts"] + 1,
            neg_certs["Prism_2"]["num_trees"],
            sum(neg_certs["Prism_2"]["h_vec"]),
            len(neg_certs["Prism_2"]["h_match_certs"]),
        ),
        "$K_{2,2,2}=Q_3^*$": (
            neg_certs["Octahedron_K222"]["n_verts"],
            len(neg_certs["Octahedron_K222"]["edges"]),
            len(neg_certs["Octahedron_K222"]["edges"]) - neg_certs["Octahedron_K222"]["n_verts"] + 1,
            neg_certs["Octahedron_K222"]["num_trees"],
            sum(neg_certs["Octahedron_K222"]["h_vec"]),
            len(neg_certs["Octahedron_K222"]["h_match_certs"]),
        ),
        "$Q_3=K_{2,2,2}^*$": (
            neg_certs["Cube_Q3"]["n_verts"],
            len(neg_certs["Cube_Q3"]["edges"]),
            len(neg_certs["Cube_Q3"]["edges"]) - neg_certs["Cube_Q3"]["n_verts"] + 1,
            neg_certs["Cube_Q3"]["num_trees"],
            sum(neg_certs["Cube_Q3"]["h_vec"]),
            len(neg_certs["Cube_Q3"]["h_match_certs"]),
        ),
        "$W_6 \\cong W_6^*$": (
            neg_certs["Wheel_W6"]["n_verts"],
            len(neg_certs["Wheel_W6"]["edges"]),
            len(neg_certs["Wheel_W6"]["edges"]) - neg_certs["Wheel_W6"]["n_verts"] + 1,
            neg_certs["Wheel_W6"]["num_trees"],
            sum(neg_certs["Wheel_W6"]["h_vec"]),
            len(neg_certs["Wheel_W6"]["h_match_certs"]),
        ),
        "$K_{3,4}$": (7, 12, 6, 432, 115, 0),
        "$M_8$": (8, 12, 5, 392, 140, 0),
    }
    assert parsed_t3 == expected_t3, f"Table 3 parity mismatch:\n{parsed_t3}\nvs\n{expected_t3}"

    # 6. Check Prism^(3) exact counts and EVERY printed h-vector in main.tex against certified JSONs
    char_certs = json.loads((CERTS_DIR / "characteristic_certs.json").read_text(encoding="utf-8"))
    p3 = char_certs["Prism_3_field_splitting"]
    assert f"\\tau={p3['num_trees']}" in tex, f"Missing Prism^(3) tau={p3['num_trees']} in main.tex"
    assert f"${p3['num_orbits']}$ spanning-tree orbits" in tex, (
        f"Missing Prism^(3) orbits={p3['num_orbits']} in main.tex"
    )
    assert "90 < 94" in tex, "Expected projected Q_3 rank 90 < 94 in main.tex"

    def fmt_h(vec):
        return "(" + ",".join(str(x) for x in vec) + ")"

    expected_h_strings = {
        "G710_1": [1, 4, 8, 11, 8, 2],
        "G710_1_subdiv_12": [1, 4, 8, 11, 12, 8, 2],
        "Prism_1": char_certs["Prism_1_char2_witness"]["h_vec"],
        "Prism_2": neg_certs["Prism_2"]["h_vec"],
        "Prism_3": p3["h_vec"],
        "Prism_4": neg_certs["Prism_4"]["h_vec"],
        "Prism_5": neg_certs["Prism_5"]["h_vec"],
        "Octahedron_K222": neg_certs["Octahedron_K222"]["h_vec"],
        "Cube_Q3": neg_certs["Cube_Q3"]["h_vec"],
        "Wheel_W6": neg_certs["Wheel_W6"]["h_vec"],
        "K_3_4": [1, 6, 21, 38, 36, 13],
        "Wagner_M8": [1, 5, 15, 31, 42, 34, 12],
    }
    # Parse EVERY printed h = (...) tuple in main.tex and verify every single one is in expected_h_strings!
    printed_h = re.findall(r"h\s*=\s*\(([0-9,\s]+)\)", tex)
    assert len(printed_h) >= 13, f"Expected >= 13 printed h-vectors in main.tex, got {len(printed_h)}"
    valid_h_set = {tuple(v) for v in expected_h_strings.values()}
    seen_h_set = set()
    for raw in printed_h:
        tup = tuple(int(x.strip()) for x in raw.split(","))
        assert tup in valid_h_set, f"Invalid/unverified printed h-vector h={tup} in paper/main.tex!"
        seen_h_set.add(tup)
    assert seen_h_set == valid_h_set, f"Missing expected h-vectors in main.tex: {valid_h_set - seen_h_set}"
    # Verify exact Prism^(3), Prism^(4), Prism^(5) strings appear next to their names
    for label, key in [("\\Prism^{(3)}", "Prism_3"), ("\\Prism^{(4)}", "Prism_4"), ("\\Prism^{(5)}", "Prism_5")]:
        h_str = fmt_h(expected_h_strings[key])
        assert re.search(re.escape(label) + r"[^\n]*" + re.escape(f"h = {h_str}").replace(r"\ ", r"\s*"), tex), (
            f"Missing exact {label} h-vector {h_str} in main.tex"
        )

    # 7. Check compiled PDF text if paper/main.pdf exists
    if PDF_PATH.exists():
        out = subprocess.check_output(["pdftotext", str(PDF_PATH), "-"], text=True, encoding="utf-8")
        assert "Lluis Eriksson" in out, "Author 'Lluis Eriksson' not found in PDF"
        assert "Lluís" not in out, "Accented author found in PDF"
        assert "??" not in out, "Unresolved LaTeX reference '??' found in PDF"

    print("TEX_PARITY_ALL_PASS")


if __name__ == "__main__":
    main()
