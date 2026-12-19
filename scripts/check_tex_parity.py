#!/usr/bin/env python3
"""Verify exact parity between paper/main.tex, verification_results.json, and lean/AuditAxioms.lean."""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
JSON_DATA = json.loads((ROOT / "verification_results.json").read_text(encoding="utf-8"))
AUDIT_LEAN = (ROOT / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")
LIB_LEAN = (ROOT / "lean" / "TripathyDivisibility.lean").read_text(encoding="utf-8")


def fail(msg: str) -> None:
    print(f"PARITY FAIL: {msg}", file=sys.stderr)
    sys.exit(1)


def main() -> None:
    # 1. Hygiene checks: no accent in author name, no unicode em/en dashes, no axiom-free claim, no prose '--'
    if "Lluis Eriksson" not in TEX:
        fail("Author 'Lluis Eriksson' missing")
    if "Lluís" in TEX or "Llu\\'{i}s" in TEX:
        fail("Accented author spelling found in main.tex")
    for ch, name in [("\u2014", "em-dash"), ("\u2013", "en-dash")]:
        if ch in TEX:
            fail(f"Unicode {name} found in main.tex")
    if "axiom-free" in TEX.lower():
        fail("Forbidden phrase 'axiom-free' found in main.tex")
    # Allow '--fresh' only inside leanchecker commands
    scrubbed = TEX.replace("--fresh", "")
    if "--" in scrubbed:
        fail("Double hyphen '--' found outside --fresh in main.tex")

    # 2. Verify Table 1 numeric cells against verification_results.json
    assert JSON_DATA["ast_zero_float"] == [0, 0, 0]
    box_total = sum(v["box_size"] for v in JSON_DATA["involution_checks"].values())
    if box_total != 17576 or "17{,}576" not in TEX:
        fail(f"Expected involution box total 17576 in main.tex, got {box_total}")
    for m_str, info in JSON_DATA["fm_eval_checks"].items():
        if str(info["terms"]) not in TEX:
            fail(f"Missing F_{m_str} term count {info['terms']}")
    if JSON_DATA["lemma_b"]["4"]["tested"] != 15 or "a=2$ ($15$)" not in TEX:
        fail("Lemma B a=2 count mismatch (expected 15)")
    if JSON_DATA["lemma_b"]["6_samples"]["tested"] != 10 or "a=3$ ($10$ samples)" not in TEX:
        fail("Lemma B a=3 sample count mismatch (expected 10)")
    t1_24 = JSON_DATA["thm1_2_4"]
    t1_48 = JSON_DATA["thm1_4_8"]
    if t1_24["nonzero_terms"] != 8 or t1_48["nonzero_terms"] != 2410:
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

    # 3. Verify Lean declaration parity between AuditAxioms.lean, TripathyDivisibility.lean, and Table 2
    audited = re.findall(r"#print axioms\s+(\w+)", AUDIT_LEAN)
    if len(audited) != 27:
        fail(f"Expected 27 audited Lean declarations, found {len(audited)}")
    if "all $27$ declarations" not in TEX or "All $27$ declarations" not in TEX:
        fail("Declaration count '27' mismatch in main.tex")
    for name in audited:
        if f"theorem {name}" not in LIB_LEAN:
            fail(f"Audited declaration {name} missing from TripathyDivisibility.lean")
        tex_name = name.replace("_", r"\_")
        if f"\\texttt{{{tex_name}}}" not in TEX:
            fail(f"Lean declaration {name} missing from main.tex Table 2")

    # Verify Table 2 has exactly 27 rows matching audited list
    m_tab = re.search(r"\\label\{tab:lean\}.*?\\midrule(.*?)\\bottomrule", TEX, re.S)
    if not m_tab:
        fail("Could not parse Table 2 (tab:lean)")
    rows = [ln.strip() for ln in m_tab.group(1).splitlines() if ln.strip().startswith(r"\texttt{")]
    if len(rows) != len(audited):
        fail(f"Table 2 row count {len(rows)} != audited count {len(audited)}")
    for row, name in zip(rows, audited):
        tex_name = name.replace("_", r"\_")
        if not row.startswith(f"\\texttt{{{tex_name}}}"):
            fail(f"Table 2 row order mismatch: expected {name}, got {row[:60]}")

    # 4. Verify zero sorry / native_decide / axiom in TripathyDivisibility.lean
    code_only = re.sub(r"/-.*?-/", "", LIB_LEAN, flags=re.S)
    code_only = re.sub(r"--.*", "", code_only)
    for forbidden in ("sorry", "native_decide", "axiom ", "admit"):
        if forbidden in code_only:
            fail(f"Forbidden token '{forbidden}' in TripathyDivisibility.lean")

    print(f"PARITY PASS: {len(audited)} Lean declarations, {box_total} involution boxes, all Table 1/2 cells verified.")


if __name__ == "__main__":
    main()
