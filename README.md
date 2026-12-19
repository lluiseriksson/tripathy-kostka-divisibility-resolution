# Resolution of Tripathy's Elementary-Basis Multinomial Divisibility Conjectures

Companion repository for **"Exact Resolution of Tripathy's Elementary-Basis Multinomial Divisibility Conjectures on Schur Pullbacks"** by Lluis Eriksson (December 2026).

This work resolves Conjecture 4 for `p = 2` and disproves Conjecture 5 of Arnav Tripathy (*A combinatorial divisibility question from noncommutative algebra*, `arXiv:1611.07982v1`), while leaving Conjecture 2 explicitly open outside Tripathy's proved cases (`p = 2, f = e + 1` and `p = 2, e = 1`):

- **Theorem 2.1 (Conjecture 4, true case):** For every even `m >= 2` and `n = 2m`, every grouped elementary-basis multinomial term of `F_m^2` paired with `s_{(m^m)} s'_{(m^m)}` is even.
- **Theorem 2.2 (Conjecture 4, infinite counterexample family):** For every `f >= 4`, taking `(p, e, f) = (2, 2, f)` (`m = 4`, `n = 2^f`, `L = 2^{f-1} - 2`), the grouped `(L-1, 1)` term with `((3,3,2),(4,3,1))` and `((4,3,1),(3,3,2))` has exact 2-adic valuation `1 < f - 2` (deficit `f - 3 -> infinity`). At `f = 4`, the term equals `4,669,976,718 = 2 mod 4`.
- **Theorem 2.3 (Conjecture 5, disproof):** For every even `m = 2a >= 2` and `k >= 2`, the single-triple term `c_{(m^a),(m^a),(m^a)} = 2(k-1)` evaluates to `1` (not divisible by `2^{f-e}`). At `(p, e, f) = (3, 1, 2)`, the `(3,1)` two-triple term `c_{(3),(3),(3,3)} = 3, c_{(3,3,3),(3,3,3),empty} = 1` evaluates to `4 = 1 mod 3`.

## Verification Layers

1. **Exact integer Python (`verify_zero_float.py`):** AST zero-float verified `(0, 0, 0)`, generating `verification_results.json`.
2. **High-precision cross-check (`hp_check.py`):** 50-digit `mpmath` consistency check.
3. **Unit tests (`tests/test_verify.py`):** `pytest -W error`.
4. **Pure-`Init` Lean 4.36.0 (`lean/`):** Zero Mathlib, `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, zero custom axioms; all 27 declarations audited in `AuditAxioms.lean` with axioms strictly contained in `{propext, Classical.choice, Quot.sound}` and verified with `lake env leanchecker --fresh TripathyDivisibility`.
5. **TeX parity & checksums (`scripts/check_tex_parity.py`, `SHA256SUMS`):** Automated parity verification between `paper/main.tex`, `verification_results.json`, and `lean/AuditAxioms.lean`.

## Reproduce

```bash
python3 verify_zero_float.py
python3 hp_check.py
pytest -W error
python3 scripts/check_tex_parity.py
sha256sum -c SHA256SUMS
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh TripathyDivisibility
```

## License

MIT License (c) 2026 Lluis Eriksson.
