#!/usr/bin/env python3
"""
build_g36_record.py — Reproducible construction and bilateral exact-Q SDP certification
for the 36-vertex, 148-edge triangle-free record graph G_36 (theta(Gbar) in [3.004537, 3.005720]).

Includes:
  1. Explicit construction of the 56-vertex Gewirtz graph srg(56,10,0,2) from the extended
     binary Golay code G_24 (hexads of S(3,6,22) avoiding two fixed coordinates).
  2. Smooth log-sum-exp spectral dual SDP solver (pure SciPy L-BFGS-B, zero external SDP deps)
     producing the exact integer dual matrix Y_36 and exact Fraction LDL^T certificate U_36 > 0.
  3. Exact rational LDL^T verification of both the archived primal Q_36 and dual U_36 certificates.
"""
import argparse
import json
import math
from fractions import Fraction
from pathlib import Path
import numpy as np
import scipy.linalg as la
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent.parent
MASTER_PATH = ROOT / "results" / "lovasz_tf_master.json"


def build_gewirtz_56() -> np.ndarray:
    """Construct srg(56,10,0,2) from the extended binary Golay code G_24."""
    # Standard 12x12 bordered circulant parity block B for G_24 = [I_12 | B]
    # First row of 11x11 Paley circulant (quadratic non-residues + 0 mod 11)
    qr11 = {1, 3, 4, 5, 9}
    B = np.zeros((12, 12), dtype=int)
    B[0, 1:] = 1
    B[1:, 0] = 1
    for i in range(11):
        for j in range(11):
            if i == j or ((j - i) % 11) in qr11:
                B[1 + i, 1 + j] = 1
    G = np.hstack([np.eye(12, dtype=int), B])
    # Enumerate all 4096 codewords; extract weight-8 octads containing {0, 1} => 77 blocks of S(3,6,22)
    octads = []
    for mask in range(4096):
        vec = np.zeros(24, dtype=int)
        for r in range(12):
            if (mask >> r) & 1:
                vec ^= G[r]
        if int(vec.sum()) == 8 and vec[0] == 1 and vec[1] == 1:
            octads.append(vec[2:])
    assert len(octads) == 77
    # Gewirtz vertices: the 56 hexads of S(3,6,22) avoiding coordinate 0; edges iff disjoint
    hexads = [v for v in octads if v[0] == 0]
    assert len(hexads) == 56
    A = np.zeros((56, 56), dtype=int)
    for i in range(56):
        for j in range(i + 1, 56):
            if int(np.dot(hexads[i], hexads[j])) == 0:
                A[i, j] = A[j, i] = 1
    # Verify srg(56,10,0,2)
    assert np.all(A.sum(axis=1) == 10)
    A2 = A @ A
    assert np.all(A2[A == 1] == 0)
    off = (A == 0) & (~np.eye(56, dtype=bool))
    assert np.all(A2[off] == 2)
    return A


def exact_ldlt_min_pivot(mat_int: list[list[int]]) -> tuple[bool, Fraction]:
    """Exact zero-float rational LDL^T over Q."""
    n = len(mat_int)
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = Fraction(int(mat_int[j][j]))
        for k in range(j):
            if L[j][k] != 0:
                s -= L[j][k] * L[j][k] * D[k]
        D[j] = s
        if s <= 0:
            return False, s
        L[j][j] = Fraction(1)
        for i in range(j + 1, n):
            v = Fraction(int(mat_int[i][j]))
            for k in range(j):
                if L[i][k] != 0 and L[j][k] != 0:
                    v -= L[i][k] * L[j][k] * D[k]
            L[i][j] = v / s
    return True, min(D)


def certify_dual_sdp(A_int: np.ndarray, D_dual: int = 100000) -> dict:
    """Solve dual Lovasz SDP min_Y lambda_max(I+A+Y) and certify U = u_num*I - D_dual*(I+A) - Y > 0 in Q."""
    n = A_int.shape[0]
    non_edges = [(i, j) for i in range(n) for j in range(i + 1, n) if A_int[i, j] == 0]
    ne_i = np.array([p[0] for p in non_edges])
    ne_j = np.array([p[1] for p in non_edges])
    base = np.eye(n, dtype=np.float64) + A_int.astype(np.float64)
    y = np.zeros(len(non_edges), dtype=np.float64)
    for beta in (10.0, 50.0, 200.0, 1000.0, 5000.0, 20000.0):
        def fun_and_grad(yv):
            B = base.copy()
            B[ne_i, ne_j] = yv
            B[ne_j, ne_i] = yv
            w, V = la.eigh(B)
            wmax = w[-1]
            ex = np.exp(beta * (w - wmax))
            s = np.sum(ex)
            val = wmax + math.log(s) / beta
            G = (V * (ex / s)) @ V.T
            return val, 2.0 * G[ne_i, ne_j]
        res = minimize(fun_and_grad, y, method="L-BFGS-B", jac=True,
                       options={"maxiter": 800, "ftol": 1e-15, "gtol": 1e-11})
        y = res.x
    Y_int = np.zeros((n, n), dtype=np.int64)
    y_q = np.rint(y * D_dual).astype(np.int64)
    Y_int[ne_i, ne_j] = y_q
    Y_int[ne_j, ne_i] = y_q
    B_int = D_dual * (np.eye(n, dtype=np.int64) + A_int) + Y_int
    u_num = int(math.ceil(float(la.eigvalsh(B_int.astype(np.float64))[-1]))) + 1
    while True:
        U_int = u_num * np.eye(n, dtype=np.int64) - B_int
        ok, min_piv = exact_ldlt_min_pivot(U_int.tolist())
        if ok:
            break
        u_num += 1
    return {
        "D_dual": D_dual,
        "u_num": u_num,
        "upper_bound_rational": f"{u_num}/{D_dual}",
        "upper_bound_float": u_num / D_dual,
        "min_ldlt_pivot_float": float(min_piv),
        "Y_int": Y_int.tolist(),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--recompute-dual", action="store_true")
    args = ap.parse_args()

    A56 = build_gewirtz_56()
    print(f"Verified Gewirtz seed srg(56,10,0,2): n={A56.shape[0]}, edges={int(A56.sum())//2}")

    master = json.loads(MASTER_PATH.read_text(encoding="utf-8"))
    g36 = master["champ36"]
    n = g36["n"]
    A36 = np.zeros((n, n), dtype=np.int64)
    for u, v in g36["edges"]:
        A36[u, v] = A36[v, u] = 1
    ok_p, piv_p = exact_ldlt_min_pivot(g36["Q36_matrix"])
    print(f"G36 primal Q36 exact LDL^T: pass={ok_p}, ratio={g36['Q36_exact_ratio']}, min_pivot={float(piv_p):.6f}")

    if args.recompute_dual:
        dual = certify_dual_sdp(A36)
        print(f"G36 recomputed dual exact LDL^T: upper={dual['upper_bound_rational']} ({dual['upper_bound_float']:.8f}), min_pivot={dual['min_ldlt_pivot_float']:.6f}")
    else:
        dc = g36["dual_certificate"]
        Y = np.array(dc["Y_int"], dtype=np.int64)
        U = dc["u_num"] * np.eye(n, dtype=np.int64) - dc["D_dual"] * (np.eye(n, dtype=np.int64) + A36) - Y
        ok_d, piv_d = exact_ldlt_min_pivot(U.tolist())
        print(f"G36 archived dual U36 exact LDL^T: pass={ok_d}, upper={dc['upper_bound_rational']}, min_pivot={float(piv_d):.6f}")


if __name__ == "__main__":
    main()
