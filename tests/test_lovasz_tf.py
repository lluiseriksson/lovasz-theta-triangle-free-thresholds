"""
Deterministic pytest verification suite for:
  Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs
  (Gauss-Dickson Quartic Rigidity, Binary Weil-Kloosterman U(16^k),
   Exhaustive Circulant Minimality at n=40, and Certified 36-Vertex Record G_36).
"""
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MASTER_PATH = ROOT / "results" / "lovasz_tf_master.json"
CERT_PATH = ROOT / "results" / "zero_float_certificate.json"
LEAN_PATH = ROOT / "lean" / "LovaszTriangleFree.lean"


def _load_no_bom(path: Path):
    raw = path.read_bytes()
    assert not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM detected in {path.name}"
    return json.loads(raw.decode("utf-8"))


def test_json_artifacts_bom_free_and_master_sha256():
    master = _load_no_bom(MASTER_PATH)
    cert = _load_no_bom(CERT_PATH)
    assert cert["all_pass"] is True
    assert cert["ast_audit"]["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert cert["ast_audit"]["float_literals"] == 0
    assert cert["ast_audit"]["float_calls"] == 0
    assert cert["ast_audit"]["banned_imports"] == []

    expected_sha = cert["master_sha256"]
    body = {k: v for k, v in cert.items() if k != "master_sha256"}
    recomputed = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    assert recomputed == expected_sha
    assert len(master["circulant_exhaustive_5_to_41"]) == 37


def test_gauss_dickson_rigidity_and_binary_unitary_family():
    cert = _load_no_bom(CERT_PATH)
    sa = cert["suite_A_structure_and_classification"]
    assert sa["pass"] is True
    assert sa["gauss_dickson_primes_le_5000"] == [17, 41]
    assert sa["U16_binary_exact"]["theta_bar_exact"] == "8/3"
    assert sa["U16_binary_exact"]["lmin"] == -3
    assert sa["U256_binary_exact"]["theta_bar_exact"] == "24/7"
    assert sa["U256_binary_exact"]["lmin"] == -7


def test_exact_rational_ldl_primal_certificates_gt_three():
    cert = _load_no_bom(CERT_PATH)
    sb = cert["suite_B_rational_ldl_certificates"]
    assert sb["pass"] is True
    for key in ("Q41_closed_form", "Q41_minus_1v_n40", "Q40_minimal_circulant", "Q36_record_n36"):
        c = sb[key]
        assert c["pass"] is True
        assert c["gt_3"] is True
        assert c["ldl_all_pivots_pos"] is True
    assert sb["Q41_closed_form"]["ratio_exact"] == "149/49"
    assert sb["Q40_minimal_circulant"]["ratio_exact"] == "3785/1251"
    assert sb["Q36_record_n36"]["ratio_exact"] == "3006271/1000577"
    assert sb["U36_dual_upper_n36"]["pass"] is True
    assert sb["U36_dual_upper_n36"]["upper_exact"] == "75143/25000"
    assert sb["G36_bilateral_bracket_valid"] is True


def test_exhaustive_circulant_minimality_and_hoffman_lovasz_gap():
    master = _load_no_bom(MASTER_PATH)
    cert = _load_no_bom(CERT_PATH)
    cs = master["circulant_exhaustive_5_to_41"]
    # Zero triangle-free circulants exceed 3 for 5 <= n <= 39
    assert all(r["num_gt3"] == 0 and r["max_theta_bar"] < 3.0 for r in cs if r["n"] <= 39)
    # First theta(Gbar) > 3 circulant is at n = 40 (with Hoffman < 3!)
    r40 = next(r for r in cs if r["n"] == 40)
    r41 = next(r for r in cs if r["n"] == 41)
    cc = master["circulant_counts"]
    assert cc["total_all_nonempty"] == 23960
    assert cc["total_inclusion_maximal"] == 1898
    assert cc["total_all_nonempty_le_39"] == 16219
    assert cc["total_inclusion_maximal_le_39"] == 1405
    assert r40["num_all_nonempty_circulants"] == 4522
    assert r40["num_inclusion_maximal_circulants"] == 264
    assert r41["num_all_nonempty_circulants"] == 3219
    assert r41["num_inclusion_maximal_circulants"] == 229
    assert r40["num_gt3"] == 2
    assert r40["max_theta_bar"] > 3.027
    assert r40["max_hoffman_overall"] < 3.0
    # First Hoffman > 3 circulant is at n = 41 (G_41)
    assert r41["max_hoffman_overall"] > 3.052
    assert cert["suite_C_spectral_enclosures_and_separation"]["G40_strict_hoffman_lovasz_separation"] is True


def test_red_team_26_mutations_caught():
    cert = _load_no_bom(CERT_PATH)
    sd = cert["suite_D_red_team"]
    assert sd["caught"] == 26
    assert sd["total"] == 26
    assert sd["pass"] is True


def test_lean_source_has_21_public_theorems_and_zero_sorry():
    src = LEAN_PATH.read_text(encoding="utf-8")
    code_only = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code_only = re.sub(r"--.*", "", code_only)
    assert "sorry" not in code_only
    assert "axiom " not in code_only
    public_thms = re.findall(r"^theorem ", code_only, flags=re.M)
    assert len(public_thms) == 21
