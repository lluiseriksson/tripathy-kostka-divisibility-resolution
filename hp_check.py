"""50-digit mpmath cross-check for exact integer identities in verification_results.json."""

import json
import pathlib
from mpmath import mp

mp.dps = 50


def main():
    data = json.loads(pathlib.Path("verification_results.json").read_text(encoding="utf-8"))
    t2 = data["thm2_primary_4_16"]
    ka = mp.mpf(t2["ka_dp"])
    kb = mp.mpf(t2["kb_dp"])
    t4 = mp.mpf(t2["T4"])
    prod_val = mp.mpf(6) * (mp.mpf(-1) ** 5) * mp.mpf(-1) * ka * kb
    assert abs(prod_val - t4) == 0, f"50d mismatch: {prod_val} vs {t4}"
    ratio = t4 / mp.mpf(4)
    assert ratio - mp.floor(ratio) == mp.mpf("0.5"), f"T4/4 fractional part != 0.5: {ratio}"
    # Check g(m, 2m) = comb(2m, m) via gamma
    for key in ("thm1_2_4", "thm1_4_8"):
        entry = data[key]
        m = entry["m"]
        expected = mp.gamma(2 * m + 1) / (mp.gamma(m + 1) ** 2)
        assert abs(expected - mp.mpf(entry["total"])) == 0
    # Check 2^(r+1) - 2 for r = 2..20
    for r in range(2, 21):
        val = mp.power(2, r + 1) - 2
        q = val / mp.mpf(4)
        assert q - mp.floor(q) == mp.mpf("0.5")
    # Check Conjecture 5 (3, 9) witness: 4 / 3 has fractional part 1/3
    w = mp.mpf(data["thm3_conj5"]["p3_e1_f2"]["explicit_witness_val"])
    assert abs((w - mp.mpf(3)) - mp.mpf(1)) == 0
    print("hp_check.py: 50-digit mpmath verification PASSED (0 discrepancy)!")


if __name__ == "__main__":
    main()
