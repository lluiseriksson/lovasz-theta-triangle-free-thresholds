#!/usr/bin/env python3
"""
sweep_circulants_and_unitary.py — Reproducible generator for:
  1. Exhaustive filter-free HiGHS LP evaluation of all 23,960 nonempty (1,898 inclusion-maximal)
     triangle-free circulants Cay(Z_n, S) for 5 <= n <= 41.
  2. Exact coset DFT spectra and Lovasz theta(Gbar) of the unitary-norm family U(q^2)
     for q in {4, 16, 64, 7, 13, 19, 25, 31, 37}.

Usage:
  python scripts/sweep_circulants_and_unitary.py [--n-max 41] [--out results/sweep_repro.json]
"""
import argparse
import itertools
import json
import math
from pathlib import Path
import numpy as np
from scipy.optimize import linprog


def solve_circulant_theta_lp(n: int, S_list: list[int]) -> tuple[float, float, float]:
    """Exact Fourier-domain LP for theta(Gbar) of Cay(Z_n, S), plus exact Hoffman bound."""
    half = n // 2
    S_set = set(S_list)
    d = len(S_list)
    freqs = np.arange(0, half + 1, dtype=np.float64)
    # Exact eigenvalues at frequencies j = 0..half
    S_arr = np.array(S_list, dtype=np.float64)
    ang = (2.0 * np.pi / n) * np.outer(freqs, S_arr)
    eigs = np.sum(np.cos(ang), axis=1)
    lmin = float(np.min(eigs))
    hoff = 1.0 - d / lmin

    # Non-edge symmetric orbits r in 1..half not in S
    non_r = [r for r in range(1, half + 1) if r not in S_set]
    m = len(non_r)
    # Variables: [t, a_1, ..., a_m]; minimize t
    # Constraints: 1 + eigs[j] + sum_r weight(r) * cos(2*pi*j*r/n) * a_r - t <= 0
    c = np.zeros(1 + m, dtype=np.float64)
    c[0] = 1.0
    A_ub = np.zeros((half + 1, 1 + m), dtype=np.float64)
    A_ub[:, 0] = -1.0
    for idx, r in enumerate(non_r):
        mult = 1.0 if (n % 2 == 0 and r == half) else 2.0
        A_ub[:, 1 + idx] = mult * np.cos((2.0 * np.pi * r / n) * freqs)
    b_ub = -(1.0 + eigs)
    bounds = [(None, None)] * (1 + m)
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        raise RuntimeError(f"HiGHS LP failed for n={n}, S={S_list}: {res.message}")
    return float(res.fun), hoff, lmin


def sweep_circulants(n_max: int = 41) -> list[dict]:
    """Exhaustive filter-free enumeration and exact LP evaluation for 5 <= n <= n_max."""
    rows = []
    for n in range(5, n_max + 1):
        half = n // 2
        self_bad = [False] * (half + 1)
        pair_bad = [[False] * (half + 1) for _ in range(half + 1)]
        for i in range(1, half + 1):
            elems_i = {i, n - i}
            for a in elems_i:
                for b in elems_i:
                    if (a + b) % n in elems_i:
                        self_bad[i] = True
            for j in range(1, i):
                elems = elems_i | {j, n - j}
                bad = any((a + b) % n in elems for a in elems for b in elems)
                pair_bad[i][j] = pair_bad[j][i] = bad

        single_forbid = [0] * (half + 1)
        for i in range(1, half + 1):
            m = 0
            for j in range(1, half + 1):
                if j != i and pair_bad[i][j]:
                    m |= (1 << (j - 1))
            single_forbid[i] = m

        pair_to_forbid = [[0] * (half + 1) for _ in range(half + 1)]
        for j in range(1, half + 1):
            for k in range(j + 1, half + 1):
                m = 0
                for a in (j, n - j):
                    for b in (k, n - k):
                        c = (a + b) % n
                        if c != 0:
                            idx = c if c <= half else n - c
                            m |= (1 << (idx - 1))
                pair_to_forbid[j][k] = pair_to_forbid[k][j] = m

        valid_elems = [i for i in range(1, half + 1) if not self_bad[i]]
        c_all = 0
        c_max = 0
        num_gt3 = 0
        best_th = -1.0
        best_S = []
        best_hoff_of_th = -1.0
        max_hoff = -1.0
        best_hoff_S = []
        chosen = []

        def is_compatible(i: int, cur_mask: int) -> bool:
            if cur_mask & single_forbid[i]:
                return False
            for j in chosen:
                if pair_to_forbid[i][j] & cur_mask:
                    return False
            return True

        def dfs(pos: int, cur_mask: int):
            nonlocal c_all, c_max, num_gt3, best_th, best_S, best_hoff_of_th, max_hoff, best_hoff_S
            if cur_mask != 0:
                c_all += 1
                is_max = not any(
                    (not (cur_mask & (1 << (e - 1)))) and is_compatible(e, cur_mask)
                    for e in valid_elems
                )
                if is_max:
                    c_max += 1
                S_list = sorted({x for e in chosen for x in (e, n - e)})
                th, hoff, _ = solve_circulant_theta_lp(n, S_list)
                if th > 3.0 + 1e-9:
                    num_gt3 += 1
                if th > best_th:
                    best_th = th
                    best_S = S_list
                    best_hoff_of_th = hoff
                if hoff > max_hoff:
                    max_hoff = hoff
                    best_hoff_S = S_list
            for idx_pos in range(pos, len(valid_elems)):
                e = valid_elems[idx_pos]
                if is_compatible(e, cur_mask):
                    chosen.append(e)
                    dfs(idx_pos + 1, cur_mask | (1 << (e - 1)))
                    chosen.pop()

        dfs(0, 0)
        rows.append({
            "n": n,
            "num_all_nonempty_circulants": c_all,
            "num_inclusion_maximal_circulants": c_max,
            "num_gt3": num_gt3,
            "max_theta_bar": best_th,
            "best_d": len(best_S),
            "best_S": best_S,
            "best_hoffman_of_theta_champ": best_hoff_of_th,
            "max_hoffman_overall": max_hoff,
            "best_hoffman_S": best_hoff_S,
        })
        print(f"n={n:2d}: all={c_all:4d}, max={c_max:3d}, gt3={num_gt3}, max_theta={best_th:.6f}, max_hoff={max_hoff:.6f}")
    return rows


def unitary_family_table() -> list[dict]:
    """Exact coset DFT spectra for U(q^2) = Cay(F_{q^2}, {x : x^{q+1}=1}), q = 1 (mod 3)."""
    specs = [
        (2, [1, 1, 0, 0, 1]),                             # q=4
        (2, [1, 0, 1, 1, 1, 0, 0, 0, 1]),                 # q=16
        (2, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]),     # q=64
        (7, [4, 0, 1]),                                   # q=7
        (13, [11, 0, 1]),                                 # q=13
        (19, [17, 0, 1]),                                 # q=19
        (5, [2, 0, 1, 0, 1]),                             # q=25
        (31, [28, 0, 1]),                                 # q=31
        (37, [35, 0, 1]),                                 # q=37
    ]
    out = []
    for p, poly in specs:
        d = len(poly) - 1
        q2 = p ** d
        q = int(round(math.sqrt(q2)))

        def mul(a, b):
            res = [0] * (2 * d - 1)
            for i in range(d):
                if a[i]:
                    for j in range(d):
                        res[i + j] = (res[i + j] + a[i] * b[j]) % p
            for i in range(2 * d - 2, d - 1, -1):
                c = res[i]
                if c:
                    for k in range(d):
                        res[i - d + k] = (res[i - d + k] - c * poly[k]) % p
                    res[i] = 0
            return tuple(res[:d])

        def pow_el(a, e):
            r = (1,) + (0,) * (d - 1)
            base = a
            while e > 0:
                if e & 1:
                    r = mul(r, base)
                base = mul(base, base)
                e >>= 1
            return r

        order = q2 - 1
        tmp, pf, f = order, [], 2
        while f * f <= tmp:
            if tmp % f == 0:
                pf.append(f)
                while tmp % f == 0:
                    tmp //= f
            f += 1
        if tmp > 1:
            pf.append(tmp)
        one = (1,) + (0,) * (d - 1)
        gen = next(
            el for el in itertools.product(range(p), repeat=d)
            if any(el) and all(pow_el(el, order // pr) != one for pr in pf)
        )
        g_step = pow_el(gen, q - 1)
        S, cur = [], one
        for _ in range(q + 1):
            S.append(cur)
            cur = mul(cur, g_step)
        S_set = set(S)
        assert all((((s[0] + 1) % p,) + s[1:]) not in S_set for s in S)
        reps, cur = [], one
        for _ in range(q - 1):
            reps.append(cur)
            cur = mul(cur, gen)
        omega = np.exp(2j * np.pi / p)
        eigs = [float(sum(omega ** (mul(a, s)[0]) for s in S).real) for a in reps]
        lmin, l2 = min(eigs), max(eigs)
        th = 1.0 - (q + 1) / lmin
        out.append({
            "q": q, "n": q2, "d": q + 1,
            "lambda_min": lmin, "lambda_2": l2,
            "theta": th,
            "weil_lb": 1.0 + (q + 1) / (2.0 * math.sqrt(q)),
            "theta_over_n14": th / (q2 ** 0.25),
        })
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-max", type=int, default=41)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()
    circ = sweep_circulants(args.n_max)
    unitary = unitary_family_table()
    if args.out is not None:
        args.out.write_text(json.dumps({"circulants": circ, "unitary": unitary}, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote {args.out}")


if __name__ == "__main__":
    main()
