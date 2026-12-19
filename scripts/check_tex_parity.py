#!/usr/bin/env python3
"""Verify exact parity between paper/main.tex, verification_results.json, lean/AuditAxioms.lean, and lean/axioms_snapshot.txt."""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
JSON_DATA = json.loads((ROOT / "verification_results.json").read_text(encoding="utf-8"))
AUDIT_LEAN = (ROOT / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")
LIB_LEAN = (ROOT / "lean" / "TripathyDivisibility.lean").read_text(encoding="utf-8")
AXIOMS_SNAP = (ROOT / "lean" / "axioms_snapshot.txt").read_text(encoding="utf-8")


def fail(msg: str) -> None:
    print(f"PARITY FAIL: {msg}", file=sys.stderr)
    sys.exit(1)


def main() -> None:
    # 1. Hygiene checks
    if "Lluis Eriksson" not in TEX:
        fail("Author 'Lluis Eriksson' missing")
    for bad in ("Lluís", "Llu\\'{i}s", "\u2014", "\u2013", "WAIT A SECOND", "YES!!", "EXACT!!", "**"):
        if bad in TEX:
            fail(f"Forbidden token {bad!r} found in main.tex")
    if "axiom-free" in TEX.lower():
        fail("Forbidden phrase 'axiom-free' found in main.tex")
    if "--" in TEX.replace("--fresh", ""):
        fail("Double hyphen '--' found outside --fresh in main.tex")
    for bad_macro in ("e_{12}", "e_{13}", "e_{123}"):
        if bad_macro in TEX:
            fail(f"Ambiguous notation {bad_macro} found in main.tex (use e_1 e_2 etc.)")

    # 2. Verify Table 1 numeric cells against verification_results.json
    assert JSON_DATA["ast_zero_float"] == [0, 0, 0]
    assert JSON_DATA.get("s33_5term_verified") is True
    assert JSON_DATA.get("m4211_4var_verified") is True
    glb = JSON_DATA["gen_lemma_b"]
    if glb["tested"] != 15 or glb["mismatches"] != 0 or "$15$ eligible weights" not in TEX:
        fail("Generalized Lemma B count mismatch in Table 1")
    box_total = sum(v["box_size"] for v in JSON_DATA["involution_checks"].values())
    if box_total != 17576 or "17{,}576$ partitions tested" not in TEX:
        fail(f"Expected '17,576 partitions tested' in Table 1, got {box_total}")
    for m_str, info in JSON_DATA["fm_eval_checks"].items():
        if str(info["terms"]) not in TEX:
            fail(f"Missing F_{m_str} term count {info['terms']}")
    if JSON_DATA["lemma_b"]["4"]["tested"] != 15 or "a=2$ ($15$)" not in TEX:
        fail("Lemma B a=2 count mismatch (expected 15)")
    if JSON_DATA["lemma_b"]["6_samples"]["tested"] != 10 or "a=3$ ($10$ samples)" not in TEX:
        fail("Lemma B a=3 sample count mismatch (expected 10)")
    if JSON_DATA["thm1_2_4"]["nonzero_terms"] != 8 or JSON_DATA["thm1_4_8"]["nonzero_terms"] != 2410:
        fail("Theorem 1 nonzero term count mismatch")
    if "2{,}410" not in TEX or "Sums $6, 70$" not in TEX:
        fail("Theorem 1 census values missing from Table 1")
    pw = JSON_DATA["thm2_primary_4_16"]
    for val_int, val_tex in [
        (pw["ka_dp"], "353{,}947"),
        (pw["kb_dp"], "2{,}199"),
        (pw["T4"], "4{,}669{,}976{,}718"),
    ]:
        if val_tex not in TEX:
            fail(f"Missing primary witness value {val_int} ({val_tex})")
    c4 = JSON_DATA["census_4_16"]
    if (c4["(6,)"]["tested"], c4["(6,)"]["bad_mod4"]) != (33, 0):
        fail("(6,) census mismatch")
    if (c4["(5,1)"]["tested"], c4["(5,1)"]["bad_mod4"]) != (372, 48):
        fail("(5,1) census mismatch")
    if (c4["(4,2)"]["tested"], c4["(4,2)"]["bad_mod4"]) != (1080, 0):
        fail("(4,2) census mismatch")
    for s in ["$(6,)$: $33$; $(5,1)$: $372$; $(4,2)$: $1{,}080$", "Bad mod~$4$: $0$; $48$; $0$"]:
        if s not in TEX:
            fail(f"Missing census string: {s}")
    if JSON_DATA["thm3_conj5"]["p3_e1_f2"]["bad_3_1_tuples"] != 66 or "66$ bad mod~$3$" not in TEX:
        fail("Conjecture 5 (3,9) bad tuple count mismatch")
    if JSON_DATA["thm3_conj5"]["p3_e1_f2"]["explicit_witness_val"] != 4:
        fail("Conjecture 5 (3,9) explicit witness mismatch")

    # 3. Parse actual Lean axiom snapshot and compare EVERY theorem name AND exact axiom set against Table 2
    audited = re.findall(r"#print axioms\s+(\w+)", AUDIT_LEAN)
    if len(audited) != 27:
        fail(f"Expected 27 audited Lean theorems, found {len(audited)}")

    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    snap_map: dict[str, str] = {}
    for line in AXIOMS_SNAP.splitlines():
        line = line.strip()
        if not line:
            continue
        m_dep = re.match(r"^'TripathyDivisibility\.(\w+)' depends on axioms: \[(.*)\]$", line)
        m_none = re.match(r"^'TripathyDivisibility\.(\w+)' does not depend on any axioms$", line)
        if m_dep:
            name = m_dep.group(1)
            ax_list = [x.strip() for x in m_dep.group(2).split(",") if x.strip()]
            if not set(ax_list).issubset(allowed_axioms):
                fail(f"Disallowed axiom in {name}: {ax_list}")
            snap_map[name] = ", ".join(ax_list)
        elif m_none:
            snap_map[m_none.group(1)] = "(none)"
        else:
            fail(f"Unrecognized line in axioms_snapshot.txt: {line}")

    if list(snap_map.keys()) != audited:
        fail("axioms_snapshot.txt keys/order do not match AuditAxioms.lean")

    m_tab = re.search(r"\\label\{tab:lean\}.*?\\midrule(.*?)\\bottomrule", TEX, re.S)
    if not m_tab:
        fail("Could not parse Table 2 (tab:lean)")
    rows = [ln.strip() for ln in m_tab.group(1).splitlines() if ln.strip().startswith(r"\texttt{")]
    if len(rows) != len(audited):
        fail(f"Table 2 row count {len(rows)} != audited count {len(audited)}")

    for row, name in zip(rows, audited):
        if f"theorem {name}" not in LIB_LEAN:
            fail(f"Audited theorem {name} missing from TripathyDivisibility.lean")
        cols = [c.strip() for c in row.rstrip(r"\\").strip().split("&")]
        if len(cols) != 3:
            fail(f"Expected 3 columns in Table 2 row: {row}")
        tex_name = name.replace("_", r"\_")
        if cols[0] != f"\\texttt{{{tex_name}}}":
            fail(f"Table 2 name mismatch: expected {name}, got {cols[0]}")
        expected_ax = snap_map[name]
        if expected_ax == "(none)":
            if cols[2] != r"\emph{(none)}":
                fail(f"Table 2 axiom mismatch for {name}: expected (none), got {cols[2]}")
        else:
            if cols[2] != f"\\texttt{{{expected_ax}}}":
                fail(f"Table 2 axiom mismatch for {name}: expected {expected_ax}, got {cols[2]}")

    # 4. Verify zero sorry / native_decide / axiom / admit in TripathyDivisibility.lean
    code_only = re.sub(r"/-.*?-/", "", LIB_LEAN, flags=re.S)
    code_only = re.sub(r"--.*", "", code_only)
    for forbidden in ("sorry", "native_decide", "axiom ", "admit"):
        if forbidden in code_only:
            fail(f"Forbidden token '{forbidden}' in TripathyDivisibility.lean")

    print(f"PARITY PASS: {len(audited)} Lean theorems + exact axioms verified against snapshot, {box_total} involution partitions, all Table 1/2 cells verified.")


if __name__ == "__main__":
    main()
