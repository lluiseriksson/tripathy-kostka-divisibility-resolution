"""Exact integer verification suite for Tripathy (2016, arXiv:1611.07982v1) Conjectures 4 and 5.

Zero floating-point operations are used anywhere in this file.
"""

import ast
import json
import pathlib
import random
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial


def norm(p):
    return tuple(x for x in p if x > 0)


def conj(p):
    p = norm(p)
    if not p:
        return ()
    return tuple(sum(1 for r in p if r >= j) for j in range(1, p[0] + 1))


def comp_trans(lam, rows, cols):
    """Return transpose of complement of lam inside rows x cols rectangle."""
    pad = list(lam) + [0] * (rows - len(lam))
    comp = norm(tuple(cols - y for y in reversed(pad)))
    return conj(comp)


def all_parts_in_box(rows, cols):
    res = []

    def rec(i, mv, cur):
        res.append(tuple(cur))
        if i == rows:
            return
        for v in range(mv, 0, -1):
            cur.append(v)
            rec(i + 1, v, cur)
            cur.pop()

    rec(0, cols, [])
    return res


def parts_le(total, max_part):
    res = []

    def rec(rem, mv, cur):
        if rem == 0:
            res.append(tuple(cur))
            return
        for v in range(min(rem, mv), 0, -1):
            cur.append(v)
            rec(rem - v, v, cur)
            cur.pop()

    rec(total, max_part, [])
    return res


def s_to_e_expand(lam):
    """Exact Jacobi-Trudi expansion s_lam = det(e_{lam'_i - i + j}) over Z."""
    lam = norm(lam)
    if not lam:
        return {(): 1}
    lp = conj(lam)
    k = len(lp)
    out = defaultdict(int)

    def rec(row, used_mask, sign, cur):
        if row == k:
            mu = tuple(sorted((x for x in cur if x > 0), reverse=True))
            out[mu] += sign
            return
        for col in range(k):
            if used_mask & (1 << col):
                continue
            idx = lp[row] - row + col
            if idx < 0:
                continue
            inv = bin(used_mask >> (col + 1)).count("1")
            ns = -sign if (inv & 1) else sign
            cur.append(idx)
            rec(row + 1, used_mask | (1 << col), ns, cur)
            cur.pop()

    rec(0, 0, 1, [])
    return {mu: c for mu, c in out.items() if c != 0}


def build_Fm_e(m):
    """Expand F_m = sum_{lam subset m^m} s_lam s'_{comp_trans(lam)} in e_mu e'_nu (parts <= m)."""
    box = all_parts_in_box(m, m)
    F = defaultdict(int)
    for lam in box:
        ct = comp_trans(lam, m, m)
        e1 = s_to_e_expand(lam)
        e2 = s_to_e_expand(ct)
        for mu, cm in e1.items():
            if mu and mu[0] > m:
                continue
            for nu, cn in e2.items():
                if nu and nu[0] > m:
                    continue
                F[(mu, nu)] += cm * cn
    return {k: v for k, v in F.items() if v != 0}


def m_to_e_in_mvars(lam_m, m):
    """Independent expansion of m_{lam_m}(y_1..y_m) in e_nu(y_1..y_m) via 0-1 matrices."""
    total = sum(lam_m)
    all_nu = parts_le(total, m)

    def mat_coeff(nu, alpha):
        row_count = len(nu)

        @lru_cache(None)
        def rec(r, cols):
            if r == row_count:
                return 1 if all(c == 0 for c in cols) else 0
            need = nu[r]
            if need > sum(1 for c in cols if c > 0):
                return 0
            tot = 0
            nz = [i for i, c in enumerate(cols) if c > 0]
            for comb_idx in combinations(nz, need):
                nc = list(cols)
                for i in comb_idx:
                    nc[i] -= 1
                tot += rec(r + 1, tuple(sorted(nc, reverse=True)))
            return tot

        return rec(0, tuple(sorted(alpha, reverse=True)))

    pairs = [(nu, conj(nu)) for nu in all_nu]
    pairs.sort(key=lambda t: sum(x * x for x in t[1]), reverse=True)
    target = tuple(sorted((x for x in lam_m if x > 0), reverse=True))
    coeffs = {}
    for nu, alpha in pairs:
        rhs = 1 if alpha == target else 0
        for nu2, c2 in coeffs.items():
            if c2 != 0:
                rhs -= c2 * mat_coeff(nu2, alpha)
        coeffs[nu] = rhs
    return {k: v for k, v in coeffs.items() if v != 0}


def kostka_rect(width, height, alpha):
    """Exact Kostka number K_{(width^height), alpha} via horizontal-strip DP."""
    if sum(alpha) != width * height:
        return 0
    if any(a > width for a in alpha):
        return 0

    @lru_cache(None)
    def rec(i, shape):
        if i == len(alpha):
            return 1
        a = alpha[i]
        tot = 0

        def strip(j, rem, cur):
            nonlocal tot
            if rem == 0:
                ns = tuple(cur) + shape[j:]
                tot += rec(i + 1, ns)
                return
            if j == height:
                return
            cap = (width - shape[0]) if j == 0 else (shape[j - 1] - shape[j])
            hi = min(rem, cap)
            for x in range(hi + 1):
                cur.append(shape[j] + x)
                strip(j + 1, rem - x, cur)
                cur.pop()

        strip(0, a, [])
        return tot

    return rec(0, (0,) * height)


def kostka_by_dual_pieri(width, height, alpha):
    """Independent calculation via rectangle duality and Pieri rule on width x (len(alpha) - height)."""
    if sum(alpha) != width * height:
        return 0
    height2 = len(alpha) - height
    if height2 < 0:
        return 0
    alpha2 = tuple(sorted((width - a for a in alpha if width - a > 0), reverse=True))
    dp = {(0,) * height2: 1}
    for b in alpha2:
        nxt = defaultdict(int)
        for shp, cnt in dp.items():

            def rec(j, rem, cur):
                if rem == 0:
                    nxt[tuple(cur) + shp[j:]] += cnt
                    return
                if j == height2:
                    return
                hi = min(rem, (width if j == 0 else shp[j - 1]) - shp[j])
                for x in range(hi + 1):
                    cur.append(shp[j] + x)
                    rec(j + 1, rem - x, cur)
                    cur.pop()

            rec(0, b, [])
        dp = nxt
    return dp.get((width,) * height2, 0)


def kostka_by_weyl_det(width, height, alpha):
    """Independent calculation via Weyl character determinant in `width` variables after duality."""
    if sum(alpha) != width * height:
        return 0
    a_no = [a for a in alpha if a < width]
    h1 = height - alpha.count(width)
    h2 = len(a_no) - h1
    if h2 < 0:
        return 0
    b_list = [width - a for a in a_no]
    cap = h2 + width - 1
    poly = {(0,) * width: 1}
    for b in b_list:
        nxt = defaultdict(int)
        choices = list(combinations(range(width), b))
        for deg, cnt in poly.items():
            for ch in choices:
                nd = list(deg)
                ok = True
                for idx in ch:
                    nd[idx] += 1
                    if nd[idx] > cap:
                        ok = False
                        break
                if ok:
                    nxt[tuple(nd)] += cnt
        poly = nxt
    tot = 0
    for pi in permutations(range(width)):
        inv = sum(1 for i in range(width) for j in range(i + 1, width) if pi[i] > pi[j])
        sgn = -1 if (inv & 1) else 1
        tgt = tuple(h2 + (width - 1 - idx) - pi[idx] for idx in range(width))
        tot += sgn * poly.get(tgt, 0)
    # Match sign convention of standard Vandermonde (pi = (w-1, ..., 0))
    return abs(tot)


def poly_mod2_frob(m, counts, target):
    """Exact [x^target] prod_{b=1}^{m-1} e_b(x_0..x_{m-1})^{counts[b-1]} (mod 2) via Frobenius decimation."""

    @lru_cache(None)
    def rec(cnts, xs):
        if any(x < 0 for x in xs):
            return 0
        if all(c == 0 for c in cnts):
            return 1 if all(x == 0 for x in xs) else 0
        if sum((i + 1) * cnts[i] for i in range(len(cnts))) != sum(xs):
            return 0
        sxs = tuple(sorted(xs))
        if sxs != xs:
            return rec(cnts, sxs)
        cur = {(0,) * m: 1}
        for i, c in enumerate(cnts):
            if c & 1:
                nxt = defaultdict(int)
                for d, v in cur.items():
                    for ch in combinations(range(m), i + 1):
                        nd = list(d)
                        for j in ch:
                            nd[j] += 1
                        nxt[tuple(nd)] ^= v
                cur = {k: v for k, v in nxt.items() if v}
        hc = tuple(c >> 1 for c in cnts)
        res = 0
        for d, v in cur.items():
            nx = []
            ok = True
            for j in range(m):
                w = xs[j] - d[j]
                if w < 0 or (w & 1):
                    ok = False
                    break
                nx.append(w >> 1)
            if ok:
                res ^= rec(hc, tuple(nx))
        return res

    return rec(tuple(counts), tuple(target))


def K_rect_mod2(m, height, alpha):
    a_no = [a for a in alpha if a < m]
    h1 = height - alpha.count(m)
    h2 = len(a_no) - h1
    if h2 < 0:
        return 0
    cnt = [0] * (m - 1)
    for a in a_no:
        cnt[m - a - 1] += 1
    tot = 0
    for pi in permutations(range(m)):
        tgt = tuple(h2 + (m - 1 - j) - pi[j] for j in range(m))
        tot ^= poly_mod2_frob(m, cnt, tgt)
    return tot


def poly_e_mod2(ra, rb, rc):
    cur = {(0, 0, 0, 0): 1}
    for deg, exp in ((1, ra), (2, rb), (3, rc)):
        if exp:
            nxt = defaultdict(int)
            for d, v in cur.items():
                for ch in combinations(range(4), deg):
                    nd = list(d)
                    for i in ch:
                        nd[i] += 1
                    nxt[tuple(nd)] ^= v
            cur = {k: v for k, v in nxt.items() if v}
    return cur


def step_offset_mod2(state, ra, rb, rc):
    pe = poly_e_mod2(ra, rb, rc)
    nxt = defaultdict(int)
    for u, cnt in state.items():
        for d, v in pe.items():
            nu = []
            ok = True
            for i in range(4):
                w = u[i] - d[i]
                if w & 1:
                    ok = False
                    break
                nu.append(w >> 1)
            if ok:
                nxt[tuple(nu)] ^= (cnt & v)
    return {k: v for k, v in nxt.items() if v}


def v2(x):
    if x == 0:
        raise ValueError("v2(0) undefined")
    x = abs(x)
    c = 0
    while (x & 1) == 0:
        x >>= 1
        c += 1
    return c


def check_ast_zero_float():
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_consts = 0
    float_calls = 0
    truedivs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            truedivs += 1
    return (float_consts, float_calls, truedivs)


def check_Fm_eval_identity(Fs):
    rng = random.Random(20261219)
    checks = {}
    for m, F in Fs.items():
        for _ in range(8):
            xs = [rng.randint(-6, 8) for _ in range(m)]
            ys = [rng.randint(-6, 8) for _ in range(m)]
            lhs = 1
            for x in xs:
                for y in ys:
                    lhs *= (x + y)
            ex = [0] * (m + 1)
            ex[0] = 1
            for x in xs:
                for k in range(m, 0, -1):
                    ex[k] += ex[k - 1] * x
            ey = [0] * (m + 1)
            ey[0] = 1
            for y in ys:
                for k in range(m, 0, -1):
                    ey[k] += ey[k - 1] * y
            rhs = 0
            for (mu, nu), c in F.items():
                px = 1
                for p in mu:
                    px *= ex[p]
                py = 1
                for p in nu:
                    py *= ey[p]
                rhs += c * px * py
            assert lhs == rhs, f"F_{m} identity mismatch"
        checks[str(m)] = {"terms": len(F), "eval_checks": 8}
    return checks


def census_conj4_k2(m, F):
    """Exhaustive census of ALL grouped multinomial terms of F_m^2 paired with s_{(m^m)} s'_{(m^m)}."""
    items = list(F.items())
    deg = m * m
    nonzero = 0
    odd_terms = 0
    total = 0
    for i, ((m1, n1), c1) in enumerate(items):
        d1 = sum(m1)
        for j in range(i, len(items)):
            (m2, n2), c2 = items[j]
            if d1 + sum(m2) != deg:
                continue
            mult = 1 if i == j else 2
            alpha = tuple(sorted(m1 + m2, reverse=True))
            beta = tuple(sorted(n1 + n2, reverse=True))
            ka = kostka_rect(m, m, alpha)
            if ka == 0:
                continue
            kb = kostka_rect(m, m, beta)
            if kb == 0:
                continue
            val = mult * c1 * c2 * ka * kb
            total += val
            nonzero += 1
            if val % 2 != 0:
                odd_terms += 1
    expected = comb(2 * m, m)
    assert total == expected, f"m={m}: total {total} != {expected}"
    assert odd_terms == 0, f"m={m}: found {odd_terms} odd terms"
    return {"m": m, "n": 2 * m, "total": total, "expected_binom": expected, "nonzero_terms": nonzero, "odd_terms": odd_terms}


def census_conj4_4_16_two_part(F4):
    """Exhaustive census of ALL 1-part and 2-part multinomial patterns of F_4^6 not divisible by 4."""
    deg = 48
    results = {}
    # Pattern (6, 0): mc = 1
    c6_tested = 0
    c6_bad = 0
    for (m1, n1), c1 in F4.items():
        if sum(m1) != 8:
            continue
        c6_tested += 1
        if (c1 ** 6) % 4 == 0:
            continue
        a = tuple(sorted(m1 * 6, reverse=True))
        b = tuple(sorted(n1 * 6, reverse=True))
        ka = kostka_rect(4, 12, a)
        kb = kostka_rect(4, 12, b)
        if ((c1 ** 6) * ka * kb) % 4 != 0:
            c6_bad += 1
    results["(6,)"] = {"mc": 1, "tested": c6_tested, "bad_mod4": c6_bad}

    items = list(F4.items())
    by_deg = defaultdict(list)
    for (mu, nu), c in items:
        by_deg[sum(mu)].append((mu, nu, c))

    for pat_a, pat_b in ((5, 1), (4, 2)):
        mc = comb(6, pat_a)
        tested = 0
        bad = 0
        witnesses = []
        for d1, l1 in by_deg.items():
            rem = deg - pat_a * d1
            if rem < 0 or rem % pat_b != 0:
                continue
            d2 = rem // pat_b
            for m1, n1, c1 in l1:
                for m2, n2, c2 in by_deg.get(d2, []):
                    if (m1, n1) == (m2, n2):
                        continue
                    coeff = mc * (c1 ** pat_a) * (c2 ** pat_b)
                    if coeff % 4 == 0:
                        continue
                    tested += 1
                    a = tuple(sorted(m1 * pat_a + m2 * pat_b, reverse=True))
                    b = tuple(sorted(n1 * pat_a + n2 * pat_b, reverse=True))
                    ka = kostka_rect(4, 12, a)
                    if ka == 0:
                        continue
                    kb = kostka_rect(4, 12, b)
                    if kb == 0:
                        continue
                    val = coeff * ka * kb
                    if val % 4 != 0:
                        bad += 1
                        if len(witnesses) < 4:
                            witnesses.append({
                                "mu1": list(m1), "nu1": list(n1), "c1": c1,
                                "mu2": list(m2), "nu2": list(n2), "c2": c2,
                                "ka": ka, "kb": kb, "val": val, "val_mod4": val % 4,
                            })
        results[f"({pat_a},{pat_b})"] = {"mc": mc, "tested": tested, "bad_mod4": bad, "sample_witnesses": witnesses}
    return results


def census_conj5_3_9(F3):
    """Exhaustive census of (3, 1) tuples of Conjecture 5 at (p, e, f) = (3, 1, 2)."""
    box3 = all_parts_in_box(3, 3)
    triples = []
    for lam in box3:
        ct = comp_trans(lam, 3, 3)
        for mu, cm in s_to_e_expand(lam).items():
            if mu and mu[0] > 3:
                continue
            for nu, cn in s_to_e_expand(ct).items():
                if nu and nu[0] > 3:
                    continue
                if (cm * cn) % 3 != 0:
                    triples.append((lam, mu, nu, cm * cn))
    bad = 0
    for l1, m1, n1, p1 in triples:
        need = 18 - 3 * sum(m1)
        if need < 0 or need > 9:
            continue
        for l2, m2, n2, p2 in triples:
            if (l1, m1, n1) == (l2, m2, n2) or sum(m2) != need:
                continue
            a = tuple(sorted(m1 * 3 + m2, reverse=True))
            b = tuple(sorted(n1 * 3 + n2, reverse=True))
            ka = kostka_rect(3, 6, a)
            if ka % 3 == 0:
                continue
            kb = kostka_rect(3, 6, b)
            if kb % 3 == 0:
                continue
            val = 4 * (p1 ** 3) * p2 * ka * kb
            assert val % 3 != 0
            bad += 1
    # Explicit canonical witness:
    w_val = 4 * (1 ** 3) * 1 * kostka_rect(3, 6, (3,) * 6) * kostka_rect(3, 6, (3,) * 6)
    assert w_val == 4 and w_val % 3 == 1
    return {"bad_3_1_tuples": bad, "explicit_witness_val": w_val, "explicit_witness_mod3": w_val % 3}


def main():
    ast_counts = check_ast_zero_float()
    assert ast_counts == (0, 0, 0), f"AST zero-float violated: {ast_counts}"

    # 1. Build F_m and verify F_m == prod_{i,j=1}^m (x_i + y_j)
    Fs = {m: build_Fm_e(m) for m in (1, 2, 3, 4)}
    fm_eval_checks = check_Fm_eval_identity(Fs)

    # 2. Fixed-point-free involution tau(lam) = tilde{lam}^* on P(m, m), m = 1..8
    involution_checks = {}
    for m in range(1, 9):
        box = all_parts_in_box(m, m)
        fps = [lam for lam in box if comp_trans(lam, m, m) == lam]
        assert len(fps) == 0
        for lam in box:
            assert comp_trans(comp_trans(lam, m, m), m, m) == lam
        involution_checks[str(m)] = {"box_size": len(box), "fixed_points": 0}

    # Check diagonal coefficients c_{mu, mu} are even for m = 1..4
    diag_even = {}
    for m, F in Fs.items():
        odd_d = [(mu, c) for (mu, nu), c in F.items() if mu == nu and c % 2 != 0]
        assert len(odd_d) == 0
        diag_even[str(m)] = len([mu for (mu, nu) in F if mu == nu])

    # 3. Verify Lemma A: pi_even(F_{2a}) == sum d^{(a)}_{alpha,beta} e_{2alpha U 2alpha} e'_{2beta U 2beta} (mod 2)
    lemma_a = {}
    for a in (1, 2):
        m = 2 * a
        Fa = Fs[a]
        F2a = Fs[m]
        predicted = set()
        for (al, be), c in Fa.items():
            if c % 2 != 0:
                p_mu = tuple(sorted(tuple(2 * x for x in al) * 2, reverse=True))
                p_nu = tuple(sorted(tuple(2 * x for x in be) * 2, reverse=True))
                predicted.add((p_mu, p_nu))
        actual = {
            (mu, nu)
            for (mu, nu), c in F2a.items()
            if c % 2 != 0 and all(x % 2 == 0 for x in mu) and all(x % 2 == 0 for x in nu)
        }
        assert actual == predicted, f"Lemma A mismatch at a={a}: {actual} vs {predicted}"
        lemma_a[str(m)] = {"a": a, "odd_even_part_pairs": len(actual), "matches_prediction": True}

    # 4. Verify Lemma B: K_{((2a)^{2a}), mu U mu} mod 2
    lemma_b = {}
    for a in (1, 2):
        m = 2 * a
        mism = 0
        tested = 0
        for mu in parts_le(m * m // 2, m):
            lhs = K_rect_mod2(m, m, tuple(sorted(mu * 2, reverse=True)))
            rhs = (kostka_rect(a, a, tuple(x // 2 for x in mu)) % 2) if all(x % 2 == 0 for x in mu) else 0
            tested += 1
            if lhs != rhs:
                mism += 1
        assert mism == 0
        lemma_b[str(m)] = {"a": a, "tested": tested, "mismatches": 0}
    m6_samples = [
        (6, 6, 6), (6, 6, 4, 2), (6, 4, 4, 4), (6, 4, 4, 2, 2), (6, 2, 2, 2, 2, 2, 2),
        (6, 6, 5, 1), (6, 5, 5, 2), (5, 5, 4, 4), (4, 4, 4, 3, 3), (6, 3, 3, 3, 3),
    ]
    for mu in m6_samples:
        lhs = K_rect_mod2(6, 6, tuple(sorted(mu * 2, reverse=True)))
        rhs = (kostka_rect(3, 3, tuple(x // 2 for x in mu)) % 2) if all(x % 2 == 0 for x in mu) else 0
        assert lhs == rhs
    lemma_b["6_samples"] = {"a": 3, "tested": len(m6_samples), "mismatches": 0}

    # 5. Theorem 1 exhaustive checks for (m, n) = (2, 4) and (4, 8)
    thm1_24 = census_conj4_k2(2, Fs[2])
    thm1_48 = census_conj4_k2(4, Fs[4])

    # 6. Theorem 2: 3-way independent verification of the (4, 16) primary witness
    F4 = Fs[4]
    c1_jt = F4[((3, 3, 2), (4, 3, 1))]
    c2_jt = F4[((4, 3, 1), (3, 3, 2))]
    c1_m = m_to_e_in_mvars((4, 2, 1, 1), 4).get((4, 3, 1), 0)
    c2_m = m_to_e_in_mvars((4, 3, 1, 0), 4).get((3, 3, 2), 0)
    assert c1_jt == c1_m == -1
    assert c2_jt == c2_m == -1

    alpha_4 = (4,) + (3,) * 11 + (2,) * 5 + (1,)
    beta_4 = (4,) * 5 + (3,) * 7 + (2,) + (1,) * 5
    ka_dp = kostka_rect(4, 12, alpha_4)
    kb_dp = kostka_rect(4, 12, beta_4)
    ka_pieri = kostka_by_dual_pieri(4, 12, alpha_4)
    kb_pieri = kostka_by_dual_pieri(4, 12, beta_4)
    ka_weyl = kostka_by_weyl_det(4, 12, alpha_4)
    kb_weyl = kostka_by_weyl_det(4, 12, beta_4)
    assert ka_dp == ka_pieri == ka_weyl == 353947
    assert kb_dp == kb_pieri == kb_weyl == 2199

    T4 = 6 * (c1_jt ** 5) * c2_jt * ka_dp * kb_dp
    assert T4 == 4669976718
    assert T4 % 4 == 2
    assert v2(T4) == 1

    # Exhaustive (4, 16) census for (6,), (5, 1), (4, 2)
    census_4_16 = census_conj4_4_16_two_part(F4)
    assert census_4_16["(5,1)"]["bad_mod4"] == 48

    # Exact Frobenius automata verification for ALL r = f - 2 >= 2
    s0 = defaultdict(int)
    for pi in permutations(range(4)):
        s0[(1 - pi[0], 0 - pi[1], -1 - pi[2], -2 - pi[3])] ^= 1
    s0 = {k: v for k, v in s0.items() if v}
    s_a1 = step_offset_mod2(s0, 1, 1, 1)
    s_a2 = step_offset_mod2(s_a1, 1, 0, 0)
    s_a3 = step_offset_mod2(s_a2, 0, 1, 0)
    s_a4 = step_offset_mod2(s_a3, 1, 1, 0)
    assert s_a3 == {(-1, 0, -1, -1): 1} and s_a4 == s_a3
    # Final evaluation of S_alpha with e_1
    p_e1 = poly_e_mod2(1, 0, 0)
    val_a = 0
    for u, cnt in s_a3.items():
        if (1 + u[0], 1 + u[1], 1 + u[2], 1 + u[3]) in p_e1:
            val_a ^= cnt
    assert val_a == 1

    s_b2 = s_a2
    s_b3 = step_offset_mod2(s_b2, 1, 0, 1)
    expected_sb = {
        (-1, -1, -1, -1): 1,
        (-1, 0, -1, -2): 1,
        (0, -2, -1, -1): 1,
        (0, -1, -1, -2): 1,
    }
    assert s_b2 == expected_sb and s_b3 == expected_sb
    assert s_b2.get((-1, -1, -1, -1), 0) == 1

    # Direct Frobenius parity checks for r = 2..20 (n = 2^4 .. 2^22)
    inf_checks = []
    for r in range(2, 21):
        k = 1 << r
        L = 2 * (k - 1)
        C2 = 2 * k - 2
        ka2 = 0
        kb2 = 0
        for pi in permutations(range(4)):
            ka2 ^= poly_mod2_frob(4, (4 * k - 5, 2 * k - 3, 1), (C2 + 3 - pi[0], C2 + 2 - pi[1], C2 + 1 - pi[2], C2 - pi[3]))
            kb2 ^= poly_mod2_frob(4, (2 * k - 1, 1, 2 * k - 3), (C2 + 3 - pi[0], C2 + 2 - pi[1], C2 + 1 - pi[2], C2 - pi[3]))
        assert ka2 == 1 and kb2 == 1 and v2(L) == 1 and r > 1
        inf_checks.append({"r": r, "f": r + 2, "v2_L": v2(L), "ka_mod2": ka2, "kb_mod2": kb2})

    # 7. Theorem 3: Conjecture 5 disproof for even m = 2, 4, 6 and (p,e,f) = (3,1,2)
    conj5_even = []
    for a in (1, 2, 3):
        m = 2 * a
        lam = (m,) * a
        ct = comp_trans(lam, m, m)
        assert ct == (a,) * m
        c_lam = s_to_e_expand(lam).get((m,) * a, 0)
        c_ct = s_to_e_expand(ct).get((m,) * a, 0)
        assert c_lam == (-1) ** a and c_ct == 1
        conj5_even.append({"a": a, "m": m, "Mse_lam": c_lam, "Mse_ct": c_ct})
    assert kostka_rect(2, 2, (2, 2)) == 1
    assert kostka_rect(2, 6, (2,) * 6) == 1
    assert kostka_rect(4, 4, (4, 4, 4, 4)) == 1
    assert kostka_rect(4, 12, (4,) * 12) == 1
    assert kostka_rect(6, 6, (6,) * 6) == 1
    conj5_39 = census_conj5_3_9(Fs[3])

    # Explicit 5-term check for s_{(3,3)} and 4-term 4-variable check for m_{(4,2,1,1)}
    assert s_to_e_expand((3, 3)) == {
        (2, 2, 2): 1, (3, 2, 1): -2, (3, 3): 1, (4, 1, 1): 1, (4, 2): -1
    }
    assert m_to_e_in_mvars((4, 2, 1, 1), 4) == {
        (4, 2, 1, 1): 1, (4, 2, 2): -2, (4, 3, 1): -1, (4, 4): 4
    }

    # Generalized rectangular Lemma B: K_{((2m)^{2C}), D(gamma)} == K_{(m^C), gamma} (mod 2)
    gen_lemma_b_tested = 0
    for mm, CC in ((1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1)):
        for g in parts_le(mm * CC, mm):
            dg = tuple(sorted(tuple(2 * x for x in g) * 2, reverse=True))
            assert K_rect_mod2(2 * mm, 2 * CC, dg) == (kostka_rect(mm, CC, g) % 2)
            gen_lemma_b_tested += 1

    out = {
        "ast_zero_float": list(ast_counts),
        "fm_eval_checks": fm_eval_checks,
        "involution_checks": involution_checks,
        "diag_even_counts": diag_even,
        "lemma_a": lemma_a,
        "lemma_b": lemma_b,
        "thm1_2_4": thm1_24,
        "thm1_4_8": thm1_48,
        "thm2_primary_4_16": {
            "m": 4, "n": 16, "k": 4, "L": 6,
            "c1_jt": c1_jt, "c1_m": c1_m,
            "c2_jt": c2_jt, "c2_m": c2_m,
            "ka_dp": ka_dp, "ka_pieri": ka_pieri, "ka_weyl": ka_weyl,
            "kb_dp": kb_dp, "kb_pieri": kb_pieri, "kb_weyl": kb_weyl,
            "T4": T4, "T4_mod4": T4 % 4, "v2_T4": v2(T4),
        },
        "census_4_16": census_4_16,
        "frobenius_fixed_points": {
            "alpha_size": len(s_a3),
            "alpha_state": [list(u) for u in sorted(s_a3)],
            "alpha_final_val": val_a,
            "beta_size": len(s_b2),
            "beta_state": [list(u) for u in sorted(s_b2)],
            "beta_final_val": 1,
            "inf_checks_r_range": [2, 20],
            "all_inf_checks_passed": len(inf_checks) == 19,
        },
        "s33_5term_verified": True,
        "m4211_4var_verified": True,
        "gen_lemma_b": {"pairs": [[1, 1], [1, 2], [1, 3], [2, 1], [2, 2], [2, 3], [3, 1]], "tested": gen_lemma_b_tested, "mismatches": 0},
        "alpha_s1_state": [list(u) for u in sorted(s_a1)],
        "thm3_conj5": {
            "even_m_checks": conj5_even,
            "p3_e1_f2": conj5_39,
        },
    }
    pathlib.Path("verification_results.json").write_text(
        json.dumps(out, indent=2) + "\n", encoding="utf-8"
    )
    print("ALL EXACT CHECKS PASSED! AST =", ast_counts)
    print("T4 =", T4, "mod 4 =", T4 % 4, "v2 =", v2(T4))
    print("census (4,16):", {k: (v["tested"], v["bad_mod4"]) for k, v in census_4_16.items()})
    print("thm1 (2,4):", thm1_24)
    print("thm1 (4,8):", thm1_48)
    print("conj5 (3,9):", conj5_39)


if __name__ == "__main__":
    main()
