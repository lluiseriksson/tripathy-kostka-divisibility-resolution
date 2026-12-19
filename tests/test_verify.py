import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
import verify_zero_float as vzf


def test_ast_zero_float():
    assert vzf.check_ast_zero_float() == (0, 0, 0)


def test_primary_witness_three_way():
    assert vzf.m_to_e_in_mvars((4, 2, 1, 1), 4).get((4, 3, 1), 0) == -1
    assert vzf.m_to_e_in_mvars((4, 3, 1, 0), 4).get((3, 3, 2), 0) == -1
    alpha = (4,) + (3,) * 11 + (2,) * 5 + (1,)
    beta = (4,) * 5 + (3,) * 7 + (2,) + (1,) * 5
    assert vzf.kostka_rect(4, 12, alpha) == 353947
    assert vzf.kostka_by_dual_pieri(4, 12, alpha) == 353947
    assert vzf.kostka_by_weyl_det(4, 12, alpha) == 353947
    assert vzf.kostka_rect(4, 12, beta) == 2199
    assert vzf.kostka_by_dual_pieri(4, 12, beta) == 2199
    assert vzf.kostka_by_weyl_det(4, 12, beta) == 2199
    t4 = 6 * ((-1) ** 5) * (-1) * 353947 * 2199
    assert t4 == 4669976718
    assert t4 % 4 == 2
    assert vzf.v2(t4) == 1


def test_frobenius_fixed_points():
    p_e12 = vzf.poly_e_mod2(1, 1, 0)
    assert len(p_e12) == 16
    p_e13 = vzf.poly_e_mod2(1, 0, 1)
    assert len(p_e13) == 12
    sa = {(-1, 0, -1, -1): 1}
    assert vzf.step_offset_mod2(sa, 1, 1, 0) == sa
    sb = {
        (-1, -1, -1, -1): 1,
        (-1, 0, -1, -2): 1,
        (0, -2, -1, -1): 1,
        (0, -1, -1, -2): 1,
    }
    assert vzf.step_offset_mod2(sb, 1, 0, 1) == sb


def test_conj4_positive_and_conj5_disproof():
    F2 = vzf.build_Fm_e(2)
    r2 = vzf.census_conj4_k2(2, F2)
    assert r2["total"] == 6 and r2["odd_terms"] == 0
    for a in (1, 2, 3):
        m = 2 * a
        lam = (m,) * a
        ct = vzf.comp_trans(lam, m, m)
        assert vzf.s_to_e_expand(lam).get((m,) * a, 0) == (-1) ** a
        assert vzf.s_to_e_expand(ct).get((m,) * a, 0) == 1


def test_verification_json_present():
    p = pathlib.Path(__file__).resolve().parent.parent / "verification_results.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    assert data["ast_zero_float"] == [0, 0, 0]
    assert data["thm1_4_8"]["odd_terms"] == 0
    assert data["thm2_primary_4_16"]["T4"] == 4669976718
    assert data["census_4_16"]["(5,1)"]["bad_mod4"] == 48
    assert data["frobenius_fixed_points"]["all_inf_checks_passed"] is True
