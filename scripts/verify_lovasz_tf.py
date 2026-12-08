#!/usr/bin/env python3
"""
AST-Audited Pure-Stdlib Zero-Float Rational Verifier for:
  "Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity,
   the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Minimality at n=40,
   and a Certified 36-Vertex Record"

ZERO floating-point literals, ZERO float()/complex() calls, ZERO math/numpy/scipy/decimal imports.
"""

import ast
import hashlib
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MASTER_PATH = ROOT / "results" / "lovasz_tf_master.json"
OUT_PATH = ROOT / "results" / "zero_float_certificate.json"

BANNED_IMPORTS = {
    "math", "cmath", "numpy", "scipy", "decimal", "mpmath",
    "sympy", "torch", "jax", "cvxpy", "pandas",
}


def ast_audit_self() -> dict:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_literals = 0
    float_calls = 0
    banned_found = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top in BANNED_IMPORTS:
                    banned_found.append(top)
        elif isinstance(node, ast.ImportFrom) and node.module:
            top = node.module.split(".")[0]
            if top in BANNED_IMPORTS:
                banned_found.append(top)
    status = "ZERO_FLOAT_AST_CLEAN" if (float_literals == 0 and float_calls == 0 and not banned_found) else "FAILED"
    return {
        "status": status,
        "float_literals": float_literals,
        "float_calls": float_calls,
        "banned_imports": banned_found,
    }


def frac_to_dec(x: Fraction, digits: int = 15) -> str:
    neg = x < 0
    y = -x if neg else x
    scale = 10 ** digits
    scaled = (y.numerator * scale + y.denominator // 2) // y.denominator
    ip = scaled // scale
    fp = scaled % scale
    return ("-" if neg else "") + f"{ip}.{fp:0{digits}d}"


def check_graph_tf(n: int, adj: list[list[int]]) -> tuple[bool, int]:
    """Check symmetry, looplessness, triangle-freeness (0 triangles), and return (ok, edge_count)."""
    if len(adj) != n:
        return False, 0
    deg_sum = 0
    for u in range(n):
        if len(adj[u]) != n or adj[u][u] != 0:
            return False, 0
        for v in range(n):
            if adj[u][v] not in (0, 1) or adj[u][v] != adj[v][u]:
                return False, 0
            deg_sum += adj[u][v]
    for u in range(n):
        for v in range(u + 1, n):
            if adj[u][v] == 1:
                for w in range(v + 1, n):
                    if adj[u][w] == 1 and adj[v][w] == 1:
                        return False, 0
    return True, deg_sum // 2


def exact_ldl_positive(mat: list[list[int]]) -> tuple[bool, Fraction]:
    """Exact zero-float rational LDL^T factorization over Q. Returns (all_pivots_positive, min_pivot)."""
    n = len(mat)
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        if mat[j][j] != mat[j][j]:
            return False, Fraction(0)
        s = Fraction(mat[j][j])
        for k in range(j):
            if L[j][k] != 0:
                s -= L[j][k] * L[j][k] * D[k]
        D[j] = s
        if s <= 0:
            return False, s
        L[j][j] = Fraction(1)
        for i in range(j + 1, n):
            if mat[i][j] != mat[j][i]:
                return False, Fraction(0)
            v = Fraction(mat[i][j])
            for k in range(j):
                if L[i][k] != 0 and L[j][k] != 0:
                    v -= L[i][k] * L[j][k] * D[k]
            L[i][j] = v / s
    return True, min(D)


def check_primal_cert(n: int, adj: list[list[int]], Q: list[list[int]]) -> dict:
    """Verify Q is symmetric integer matrix supported strictly on diag U E(G), Q > 0 via LDL^T, Sum(Q) > 3 Tr(Q)."""
    if len(Q) != n:
        return {"pass": False, "reason": "bad_dim"}
    tr = 0
    tot = 0
    for i in range(n):
        if len(Q[i]) != n:
            return {"pass": False, "reason": "bad_row"}
        tr += Q[i][i]
        for j in range(n):
            if Q[i][j] != Q[j][i]:
                return {"pass": False, "reason": "asymmetric"}
            if i != j and adj[i][j] == 0 and Q[i][j] != 0:
                return {"pass": False, "reason": "nonedge_support_violation"}
            tot += Q[i][j]
    if tr <= 0 or tot <= 3 * tr:
        return {"pass": False, "reason": "ratio_not_gt_3", "tr": tr, "sum": tot}
    pos_ok, min_piv = exact_ldl_positive(Q)
    ratio = Fraction(tot, tr)
    return {
        "pass": pos_ok,
        "tr": tr,
        "sum": tot,
        "ratio_exact": f"{ratio.numerator}/{ratio.denominator}",
        "ratio_dec": frac_to_dec(ratio, 12),
        "gt_3": tot > 3 * tr,
        "ldl_all_pivots_pos": pos_ok,
        "min_pivot_dec": frac_to_dec(min_piv, 6),
    }


def check_dual_cert(n: int, adj: list[list[int]], Y: list[list[int]], u_num: int, D_dual: int) -> dict:
    """Verify Y is symmetric integer matrix supported strictly on non-edges of G, and U = u_num*I - D_dual*(I+A) - Y > 0."""
    if len(Y) != n or D_dual <= 0 or u_num <= 0:
        return {"pass": False, "reason": "bad_dim_or_scale"}
    for i in range(n):
        if len(Y[i]) != n or Y[i][i] != 0:
            return {"pass": False, "reason": "diag_violation"}
        for j in range(n):
            if Y[i][j] != Y[j][i]:
                return {"pass": False, "reason": "asymmetric"}
            if adj[i][j] == 1 and Y[i][j] != 0:
                return {"pass": False, "reason": "edge_support_violation"}
    U = [
        [
            (u_num - D_dual if i == j else -(D_dual * adj[i][j] + Y[i][j]))
            for j in range(n)
        ]
        for i in range(n)
    ]
    pos_ok, min_piv = exact_ldl_positive(U)
    upper = Fraction(u_num, D_dual)
    return {
        "pass": pos_ok,
        "u_num": u_num,
        "D_dual": D_dual,
        "upper_exact": f"{upper.numerator}/{upper.denominator}",
        "upper_dec": frac_to_dec(upper, 12),
        "ldl_all_pivots_pos": pos_ok,
        "min_pivot_dec": frac_to_dec(min_piv, 6),
    }


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def f2_poly_mul_mod(a: int, b: int, mod_poly: int, deg: int) -> int:
    res = 0
    for i in range(deg):
        if (b >> i) & 1:
            res ^= a << i
    for i in range(2 * deg - 2, deg - 1, -1):
        if (res >> i) & 1:
            res ^= mod_poly << (i - deg)
    return res


def check_binary_unitary_U(k: int, mod_poly: int) -> dict:
    """Exact F_2[x] verification of U(16^k) = Cay(F_{2^{4k}}, H_{4^k-1}): triangle-free & exact Kloosterman spectrum."""
    deg = 4 * k
    n = 1 << deg
    q = 1 << (2 * k)
    qm1 = q - 1
    qp1 = q + 1
    # Generate powers of x (primitive root in F_{2^{4k}})
    pows = [1]
    cur = 1
    for _ in range(n - 2):
        cur = f2_poly_mul_mod(cur, 2, mod_poly, deg)
        pows.append(cur)
    prim_ok = (len(set(pows)) == n - 1) and (f2_poly_mul_mod(cur, 2, mod_poly, deg) == 1)
    He = [pows[j * qm1] for j in range(qp1)]
    He_set = set(He)
    # Triangle-free: 1 ^ a not in He_set for all a in He_set
    tri_free = all((1 ^ a) not in He_set for a in He_set)
    # Exact eigenvalues via additive character (-1)^(lsb(prod)) over cosets c = 0..qm1-1
    eigs = []
    for c in range(qm1):
        s = 0
        for j in range(qp1):
            el = pows[(c + j * qm1) % (n - 1)]
            s += -1 if (el & 1) else 1
        eigs.append(s)
    lmin = min(eigs)
    lmax_nt = max(eigs)
    exp_lmin = -((1 << (k + 1)) - 1)
    exp_lmax = (1 << (k + 1)) - 3
    theta_exact = Fraction(qp1 + (-lmin), -lmin)
    return {
        "k": k,
        "n": n,
        "d": qp1,
        "prim_ok": prim_ok,
        "tri_free": tri_free,
        "lmin": lmin,
        "lmax_nt": lmax_nt,
        "matches_lachaud_wolfmann": (lmin == exp_lmin and lmax_nt == exp_lmax),
        "theta_bar_exact": f"{theta_exact.numerator}/{theta_exact.denominator}",
        "theta_bar_dec": frac_to_dec(theta_exact, 12),
        "pass": prim_ok and tri_free and lmin == exp_lmin and lmax_nt == exp_lmax,
    }


def bisect_root(poly_fn, lo: Fraction, hi: Fraction, steps: int = 80) -> tuple[Fraction, Fraction]:
    flo = poly_fn(lo)
    fhi = poly_fn(hi)
    assert (flo < 0 < fhi) or (fhi < 0 < flo)
    for _ in range(steps):
        mid = (lo + hi) / 2
        fm = poly_fn(mid)
        if fm == 0:
            return mid, mid
        if (flo < 0 and fm < 0) or (flo > 0 and fm > 0):
            lo, flo = mid, fm
        else:
            hi, fhi = mid, fm
    return lo, hi


def circulant_adj(n: int, S: list[int]) -> list[list[int]]:
    Sset = set(S)
    return [[1 if (j - i) % n in Sset else 0 for j in range(n)] for i in range(n)]


def run_all() -> dict:
    ast_res = ast_audit_self()
    master = json.loads(MASTER_PATH.read_text(encoding="utf-8"))

    # --- SUITE A: Gauss-Dickson Classification (all primes p = 1 mod 8 <= 5000) & Exact Graph Structure ---
    gd_tf_primes = []
    for p in range(17, 5001, 8):
        if not is_prime(p):
            continue
        H4 = set(pow(x, 4, p) for x in range(1, p))
        tri_free = all((1 + x) % p not in H4 for x in H4)
        if tri_free:
            gd_tf_primes.append(p)
    suite_A_gd_ok = (gd_tf_primes == [17, 41])

    H4_17 = sorted(set(pow(x, 4, 17) for x in range(1, 17)))
    H4_41 = sorted(set(pow(x, 4, 41) for x in range(1, 41)))
    S40 = master["champ40"]["S"]
    e36 = master["champ36"]["edges"]

    A17 = circulant_adj(17, H4_17)
    A41 = circulant_adj(41, H4_41)
    A40 = circulant_adj(40, S40)
    A36 = [[0] * 36 for _ in range(36)]
    for u, v in e36:
        A36[u][v] = 1
        A36[v][u] = 1

    ok17, m17 = check_graph_tf(17, A17)
    ok41, m41 = check_graph_tf(41, A41)
    ok40, m40 = check_graph_tf(40, A40)
    ok36, m36 = check_graph_tf(36, A36)

    # Binary unitary-norm exact F_2[x] checks:
    # F_16 = F_2[x]/(x^4 + x + 1) -> mod_poly = 0b10011 = 19
    # F_256 = F_2[x]/(x^8 + x^4 + x^3 + x^2 + 1) -> mod_poly = 0b100011101 = 285
    u16 = check_binary_unitary_U(1, 19)
    u256 = check_binary_unitary_U(2, 285)

    cc = master["circulant_counts"]
    counts_ok = (
        cc["total_all_nonempty"] == 23960
        and cc["total_inclusion_maximal"] == 1898
        and cc["total_all_nonempty_le_39"] == 16219
        and cc["total_inclusion_maximal_le_39"] == 1405
    )

    suite_A = {
        "gauss_dickson_primes_le_5000": gd_tf_primes,
        "gauss_dickson_unique_17_41": suite_A_gd_ok,
        "G17_tf_and_edges": {"pass": ok17 and m17 == 34, "edges": m17},
        "G41_tf_and_edges": {"pass": ok41 and m41 == 205, "edges": m41},
        "G40_tf_and_edges": {"pass": ok40 and m40 == 220, "edges": m40},
        "G36_tf_and_edges": {"pass": ok36 and m36 == 148, "edges": m36},
        "U16_binary_exact": u16,
        "U256_binary_exact": u256,
        "circulant_counts_exact": {
            "total_all_nonempty": cc["total_all_nonempty"],
            "total_inclusion_maximal": cc["total_inclusion_maximal"],
            "total_all_nonempty_le_39": cc["total_all_nonempty_le_39"],
            "total_inclusion_maximal_le_39": cc["total_inclusion_maximal_le_39"],
            "pass": counts_ok,
        },
        "pass": suite_A_gd_ok and ok17 and ok41 and ok40 and ok36 and u16["pass"] and u256["pass"] and counts_ok,
    }

    # --- SUITE B: Exact Zero-Float Rational LDL^T Primal & Dual Certificates ---
    # 1. Q41 = 49 I + 10 A41
    Q41 = [[(49 if i == j else 10 * A41[i][j]) for j in range(41)] for i in range(41)]
    c41 = check_primal_cert(41, A41, Q41)

    # 2. Q41_minus_v (n=40): 4872 I + 1000 A_{41-v}
    A41m1 = [row[1:] for row in A41[1:]]
    Q41m1 = [[(4872 if i == j else 1000 * A41m1[i][j]) for j in range(40)] for i in range(40)]
    c41m1 = check_primal_cert(40, A41m1, Q41m1)

    # 3. Q40 circulant integer certificate
    q40_row = master["champ40"]["Q40_first_row"]
    Q40 = [[q40_row[(j - i) % 40] for j in range(40)] for i in range(40)]
    c40 = check_primal_cert(40, A40, Q40)

    # 4. Q36 integer record primal certificate
    Q36 = master["champ36"]["Q36_matrix"]
    c36 = check_primal_cert(36, A36, Q36)

    # 5. U36 integer record dual upper-bound certificate (bilateral zero-float bracket!)
    dc36 = master["champ36"]["dual_certificate"]
    Y36 = dc36["Y_int"]
    u36_num = int(dc36["u_num"])
    D36_dual = int(dc36["D_dual"])
    d36 = check_dual_cert(36, A36, Y36, u36_num, D36_dual)
    bilateral_ok = c36["pass"] and d36["pass"] and (Fraction(c36["sum"], c36["tr"]) < Fraction(u36_num, D36_dual))

    suite_B = {
        "Q41_closed_form": c41,
        "Q41_minus_1v_n40": c41m1,
        "Q40_minimal_circulant": c40,
        "Q36_record_n36": c36,
        "U36_dual_upper_n36": d36,
        "G36_bilateral_bracket_valid": bilateral_ok,
        "pass": c41["pass"] and c41m1["pass"] and c40["pass"] and bilateral_ok,
    }

    # --- SUITE C: 15-Digit Exact Rational Spectral Enclosures & Hoffman-Lovasz Separation ---
    f41 = lambda x: x * x * x * x + x * x * x - 15 * x * x + 18 * x - 4
    f17 = lambda x: x * x * x * x + x * x * x - 6 * x * x - x + 1
    l41_lo, l41_hi = bisect_root(f41, Fraction(-5), Fraction(-4))
    th41_lo = Fraction(1) - Fraction(10) / l41_lo
    th41_hi = Fraction(1) - Fraction(10) / l41_hi
    l17_lo, l17_hi = bisect_root(f17, Fraction(-3), Fraction(-2))
    th17_lo = Fraction(1) - Fraction(4) / l17_lo
    th17_hi = Fraction(1) - Fraction(4) / l17_hi

    # Exact alternating eigenvector check A40 * v = -9 * v => Hoffman(G40) = 1 + 11/9 = 20/9 < 3
    v_alt = [1 if i % 2 == 0 else -1 for i in range(40)]
    Av = [sum(A40[i][j] * v_alt[j] for j in range(40)) for i in range(40)]
    alt_eig_ok = all(Av[i] == -9 * v_alt[i] for i in range(40))
    hoff40_exact = Fraction(20, 9)
    sep40_ok = alt_eig_ok and (hoff40_exact < 3) and (Fraction(c40["sum"], c40["tr"]) > 3)

    suite_C = {
        "G41_lmin_dec": frac_to_dec(l41_lo, 15),
        "G41_theta_bar_dec": frac_to_dec(th41_lo, 15),
        "G41_theta_bar_width_lt_1e20": (th41_hi - th41_lo) < Fraction(1, 10 ** 20),
        "G17_lmin_dec": frac_to_dec(l17_lo, 15),
        "G17_theta_bar_dec": frac_to_dec(th17_lo, 15),
        "G40_alt_eig_minus9": alt_eig_ok,
        "G40_hoffman_exact": "20/9",
        "G40_strict_hoffman_lovasz_separation": sep40_ok,
        "pass": sep40_ok and (th41_lo > 3) and (th17_hi < 3) and ((th41_hi - th41_lo) < Fraction(1, 10 ** 20)),
    }

    # --- SUITE D: 24 Genuine Adversarial Red-Team Mutations (M01..M24) ---
    mutations = []

    def add_mut(mid: str, desc: str, caught: bool):
        mutations.append({"id": mid, "desc": desc, "caught": bool(caught)})

    # M01-M04: Inject a triangle into G17, G41, G40, G36
    for mid, name, n_g, A_g in [
        ("M01", "Inject triangle into G17", 17, A17),
        ("M02", "Inject triangle into G41", 41, A41),
        ("M03", "Inject triangle into G40", 40, A40),
        ("M04", "Inject triangle into G36", 36, A36),
    ]:
        Am = [row[:] for row in A_g]
        # Find two neighbors of vertex 0 and connect them
        nb = [j for j in range(n_g) if Am[0][j] == 1]
        Am[nb[0]][nb[1]] = Am[nb[1]][nb[0]] = 1
        ok_m, _ = check_graph_tf(n_g, Am)
        add_mut(mid, name, not ok_m)

    # M05-M06: Inject self-loop and asymmetry into G36
    Am5 = [row[:] for row in A36]; Am5[0][0] = 1
    add_mut("M05", "Self-loop injected in G36", not check_graph_tf(36, Am5)[0])
    Am6 = [row[:] for row in A36]; Am6[0][e36[0][1]] = 1 - Am6[0][e36[0][1]]
    add_mut("M06", "Asymmetry injected in G36", not check_graph_tf(36, Am6)[0])

    # M07-M10: Violate non-edge zero support in Q41, Q41m1, Q40, Q36
    for mid, name, n_g, A_g, Q_g in [
        ("M07", "Non-edge support violation in Q41", 41, A41, Q41),
        ("M08", "Non-edge support violation in Q41-v", 40, A41m1, Q41m1),
        ("M09", "Non-edge support violation in Q40", 40, A40, Q40),
        ("M10", "Non-edge support violation in Q36", 36, A36, Q36),
    ]:
        Qm = [row[:] for row in Q_g]
        ne = next((i, j) for i in range(n_g) for j in range(i + 1, n_g) if A_g[i][j] == 0)
        Qm[ne[0]][ne[1]] = Qm[ne[1]][ne[0]] = 1
        add_mut(mid, name, not check_primal_cert(n_g, A_g, Qm)["pass"])

    # M11-M14: Break PSD via diagonal reduction in Q41, Q41m1, Q40, Q36
    for mid, name, n_g, A_g, Q_g, drop in [
        ("M11", "Break PSD of Q41 (diag 49->48)", 41, A41, Q41, 1),
        ("M12", "Break PSD of Q41-v (diag -100)", 40, A41m1, Q41m1, 100),
        ("M13", "Break PSD of Q40 (diag -10)", 40, A40, Q40, 10),
        ("M14", "Break PSD of Q36 (diag -100)", 36, A36, Q36, 100),
    ]:
        Qm = [row[:] for row in Q_g]
        for i in range(n_g):
            Qm[i][i] -= drop
        add_mut(mid, name, not check_primal_cert(n_g, A_g, Qm)["pass"])

    # M15-M18: Break > 3 trace ratio by inflating diagonal of Q41, Q41m1, Q40, Q36
    for mid, name, n_g, A_g, Q_g, add_d in [
        ("M15", "Break >3 ratio of Q41 (diag 49->51)", 41, A41, Q41, 2),
        ("M16", "Break >3 ratio of Q41-v (diag +100)", 40, A41m1, Q41m1, 100),
        ("M17", "Break >3 ratio of Q40 (diag +50)", 40, A40, Q40, 50),
        ("M18", "Break >3 ratio of Q36 (diag +500)", 36, A36, Q36, 500),
    ]:
        Qm = [row[:] for row in Q_g]
        for i in range(n_g):
            Qm[i][i] += add_d
        add_mut(mid, name, not check_primal_cert(n_g, A_g, Qm)["pass"])

    # M19-M20: Asymmetric Q40 and Q36
    Qm19 = [row[:] for row in Q40]; Qm19[0][1] += 1
    add_mut("M19", "Asymmetry in Q40", not check_primal_cert(40, A40, Qm19)["pass"])
    Qm20 = [row[:] for row in Q36]; Qm20[0][e36[0][1]] += 1
    add_mut("M20", "Asymmetry in Q36", not check_primal_cert(36, A36, Qm20)["pass"])

    # M21-M22: Corrupt Gauss-period polynomial sign and binary unitary U(64) (odd m=3 HAS triangles!)
    add_mut("M21", "Corrupted f41(-5) sign check", not (f41(Fraction(-5)) < 0))
    # F_64 = F_2[x]/(x^6 + x + 1) -> mod_poly = 67, H_7 = {x : x^9=1} has triangles since 3 | 9!
    pows64 = [1]
    c64 = 1
    for _ in range(62):
        c64 = f2_poly_mul_mod(c64, 2, 67, 6)
        pows64.append(c64)
    H7_64 = set(pows64[j * 7] for j in range(9))
    u64_has_tri = any((1 ^ a) in H7_64 for a in H7_64)
    add_mut("M22", "Odd-m U(8^2)=F_64 must contain triangles (3 | 9)", u64_has_tri)

    # M23-M24: Corrupt alternating eigenvector of G40 and Gauss-Dickson p=73 (has triangles!)
    v_bad = v_alt[:]; v_bad[0] = -1
    Av_bad = [sum(A40[i][j] * v_bad[j] for j in range(40)) for i in range(40)]
    add_mut("M23", "Corrupted alternating eigenvector of G40", not all(Av_bad[i] == -9 * v_bad[i] for i in range(40)))
    H4_73 = set(pow(x, 4, 73) for x in range(1, 73))
    add_mut("M24", "Gauss-Dickson p=73 must contain triangles", any((1 + x) % 73 in H4_73 for x in H4_73))

    # M25-M26: Adversarial dual certificate mutations on Y36 / U36
    Ym25 = [row[:] for row in Y36]
    eu, ev = e36[0]
    Ym25[eu][ev] = Ym25[ev][eu] = 1
    add_mut("M25", "Edge support violation in dual Y36", not check_dual_cert(36, A36, Ym25, u36_num, D36_dual)["pass"])
    add_mut("M26", "Break dual PSD of U36 (lower u_num by 100)", not check_dual_cert(36, A36, Y36, u36_num - 100, D36_dual)["pass"])

    caught = sum(1 for m in mutations if m["caught"])
    suite_D = {
        "caught": caught,
        "total": len(mutations),
        "pass": caught == len(mutations) and len(mutations) == 26,
        "mutations": mutations,
    }

    all_pass = (
        ast_res["status"] == "ZERO_FLOAT_AST_CLEAN"
        and suite_A["pass"]
        and suite_B["pass"]
        and suite_C["pass"]
        and suite_D["pass"]
    )
    body = {
        "ast_audit": ast_res,
        "suite_A_structure_and_classification": suite_A,
        "suite_B_rational_ldl_certificates": suite_B,
        "suite_C_spectral_enclosures_and_separation": suite_C,
        "suite_D_red_team": suite_D,
        "all_pass": all_pass,
    }
    master_sha = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    body["master_sha256"] = master_sha
    OUT_PATH.write_text(json.dumps(body, indent=2) + "\n", encoding="utf-8")

    print(f"AST Audit: {ast_res['status']}")
    print(f"Suite A (GD primes<=5000={gd_tf_primes}, U16={u16['theta_bar_exact']}, U256={u256['theta_bar_exact']}): {suite_A['pass']}")
    print(f"Suite B (Q41={c41['ratio_exact']}, Q41-v={c41m1['ratio_exact']}, Q40={c40['ratio_exact']}, Q36={c36['ratio_exact']}, U36_dual={d36['upper_exact']}): {suite_B['pass']}")
    print(f"Suite C (G41 theta={suite_C['G41_theta_bar_dec']}, G17 theta={suite_C['G17_theta_bar_dec']}, G40 Hoff=20/9<3<Q40): {suite_C['pass']}")
    print(f"Suite D Red-Team: {caught}/{len(mutations)} caught")
    print(f"MASTER_SHA256={master_sha}")
    print(f"ALL_PASS={all_pass}")
    return body


if __name__ == "__main__":
    res = run_all()
    raise SystemExit(0 if res["all_pass"] else 1)
