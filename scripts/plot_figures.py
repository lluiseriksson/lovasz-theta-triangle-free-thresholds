#!/usr/bin/env python3
"""
plot_figures.py — Publication-grade vector figures (PDF + 300-DPI PNG) for:
  Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs.
"""
import json
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
MASTER = json.loads((ROOT / "results" / "lovasz_tf_master.json").read_text(encoding="utf-8"))
CERT = json.loads((ROOT / "results" / "zero_float_certificate.json").read_text(encoding="utf-8"))
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.0,
    "axes.labelsize": 9.6,
    "legend.fontsize": 7.5,
    "xtick.labelsize": 8.6,
    "ytick.labelsize": 8.6,
    "axes.linewidth": 0.9,
    "lines.linewidth": 1.7,
    "lines.markersize": 4.8,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.06,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

C_BLUE = "#1b4f72"
C_RED = "#b03a2e"
C_TEAL = "#117864"
C_AMBER = "#b9770e"
C_PURPLE = "#6c3483"
C_GRAY = "#566573"


def save_both(fig, stem: str):
    fig.savefig(FIG_DIR / f"{stem}.pdf")
    fig.savefig(FIG_DIR / f"{stem}.png", dpi=300)
    plt.close(fig)
    print(f"Saved {stem}.pdf and {stem}.png")


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))
    fig.subplots_adjust(wspace=0.30)

    cs = MASTER["circulant_exhaustive_5_to_41"]
    ns = [r["n"] for r in cs]
    th = [r["max_theta_bar"] for r in cs]
    hb = [r["max_hoffman_overall"] for r in cs]

    ax1.axhline(3.0, color="#17202a", ls="--", lw=1.1, alpha=0.8, label=r"Threshold $\vartheta(\bar{G}) = 3$")
    ax1.plot(ns, th, color=C_RED, marker="o", ms=3.8, label=r"Max exact $\vartheta(\bar{G})$ (all nonempty circulants)")
    ax1.plot(ns, hb, color=C_BLUE, marker="s", ms=3.4, ls="-.", alpha=0.85, label=r"Max Hoffman $\vartheta_{\mathrm{Hoff}}(\bar{G})$")
    ax1.scatter([40, 41], [th[-2], th[-1]], color=C_TEAL, s=75, zorder=6, edgecolors="#17202a", lw=1.0,
                label=r"First crossings: $n=40$ ($\vartheta$), $n=41$ ($\vartheta_{\mathrm{Hoff}}$)")
    ax1.annotate(r"$G_{40}$ ($3.027$)", xy=(40, 3.027), xytext=(30.5, 3.06),
                 arrowprops=dict(arrowstyle="->", color=C_RED, lw=0.9), fontsize=7.8, color=C_RED)
    ax1.annotate(r"$G_{41}$ ($3.053$)", xy=(41, 3.053), xytext=(31.5, 3.13),
                 arrowprops=dict(arrowstyle="->", color=C_TEAL, lw=0.9), fontsize=7.8, color=C_TEAL)
    ax1.set_xlabel(r"Number of vertices $n$ (all $23{,}960$ nonempty TF circulants; $1{,}898$ maximal)")
    ax1.set_ylabel(r"Complement Lovász / Hoffman number")
    ax1.set_xlim(4, 42.5)
    ax1.set_ylim(1.95, 3.22)
    ax1.grid(True, alpha=0.25, lw=0.6)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=6.9)
    ax1.set_title(r"(a) Exhaustive triangle-free circulants ($5 \leq n \leq 41$)")

    # Panel (b): Strict Hoffman-Lovasz separation vs edge-transitive collapse
    names = [r"$G_{17}^{(4)}$", r"$U(4^2)$", r"$G_{40}$", r"$G_{41}^{(4)}$", r"$U(13^2)$", r"$U(16^2)$"]
    hoff_vals = [2.376603, 8 / 3, 20 / 9, 3.052602, 3.223553, 24 / 7]
    theta_vals = [2.376603, 8 / 3, 3.027065, 3.052602, 3.223553, 24 / 7]
    x = np.arange(len(names))
    w = 0.36
    ax2.axhline(3.0, color="#17202a", ls="--", lw=1.0, alpha=0.75)
    ax2.bar(x - w / 2, hoff_vals, width=w, color=C_BLUE, alpha=0.88, label=r"Hoffman bound $1 - d/\lambda_{\min}$")
    ax2.bar(x + w / 2, theta_vals, width=w, color=C_RED, alpha=0.88, label=r"Exact $\vartheta(\bar{G})$")
    ax2.annotate(r"Gap $+0.805$", xy=(2 + w / 2, 3.03), xytext=(1.35, 3.35),
                 arrowprops=dict(arrowstyle="->", color=C_RED, lw=1.0), fontsize=7.8, color=C_RED, fontweight="bold")
    ax2.set_xticks(x)
    ax2.set_xticklabels(names)
    ax2.set_ylabel(r"Value")
    ax2.set_ylim(0.0, 3.72)
    ax2.grid(True, axis="y", alpha=0.25, lw=0.6)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.2)
    ax2.set_title(r"(b) Edge-transitive collapse vs. strict gap at $G_{40}$")

    save_both(fig, "fig1_circulant_phase_transition")


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))
    fig.subplots_adjust(wspace=0.30)

    # Panel (a): Gauss-Dickson circle (a-3)^2 + b^2 = 20 and lattice points (a = 1 mod 4, b even)
    th = np.linspace(0, 2 * math.pi, 400)
    r = math.sqrt(20.0)
    ax1.plot(3.0 + r * np.cos(th), r * np.sin(th), color=C_BLUE, lw=1.8, label=r"$(a-3)^2 + b^2 = 20$ ($(0,0)_4 = 0$)")
    # Plot lattice grid points with a = 1 mod 4, b even
    a_pts, b_pts = [], []
    for a in range(-7, 14, 4):
        for b in range(-6, 8, 2):
            if (a - 3) ** 2 + b ** 2 != 20:
                a_pts.append(a); b_pts.append(b)
    ax1.scatter(a_pts, b_pts, color=C_GRAY, s=24, alpha=0.55, label=r"Admissible $(a\equiv 1\ \mathrm{mod}\ 4,\ 2\mid b)$")
    ax1.scatter([1, 1], [4, -4], color=C_AMBER, s=95, zorder=6, edgecolors="#17202a", lw=1.1, label=r"$p=17$: $(1, \pm 4)$")
    ax1.scatter([5, 5], [4, -4], color=C_RED, s=95, zorder=6, edgecolors="#17202a", lw=1.1, label=r"$p=41$: $(5, \pm 4)$")
    ax1.annotate(r"$p=17$" + "\n" + r"$\vartheta=2.377$", xy=(1, 4), xytext=(-4.8, 4.1),
                 arrowprops=dict(arrowstyle="->", color=C_AMBER, lw=0.9), fontsize=7.8, color=C_AMBER)
    ax1.annotate(r"$p=41$" + "\n" + r"$\vartheta=3.053$", xy=(5, 4), xytext=(7.2, 4.0),
                 arrowprops=dict(arrowstyle="->", color=C_RED, lw=0.9), fontsize=7.8, color=C_RED)
    ax1.set_xlabel(r"Gaussian integer real part $a \equiv 1\ (\mathrm{mod}\ 4)$")
    ax1.set_ylabel(r"Even imaginary part $b$")
    ax1.set_xlim(-6.5, 11.5)
    ax1.set_ylim(-6.2, 6.2)
    ax1.set_aspect("equal", adjustable="box")
    ax1.grid(True, alpha=0.25, lw=0.6)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=6.7)
    ax1.set_title(r"(a) Gauss–Dickson rigidity: unique $p \in \{17, 41\}$")

    # Panel (b): Gauss-period quartic f_41(x) = x^4 + x^3 - 15x^2 + 18x - 4
    xs = np.linspace(-5.25, 2.85, 500)
    ys = xs ** 4 + xs ** 3 - 15 * xs ** 2 + 18 * xs - 4
    ax2.axhline(0.0, color="#17202a", lw=0.8, alpha=0.7)
    ax2.axvline(-5.0, color=C_BLUE, ls="--", lw=1.0, label=r"$x=-5$: $f(-5)=+31>0$ ($\mathbb{Z}[t]$ cert)")
    ax2.axvline(-4.9, color=C_TEAL, ls=":", lw=1.2, label=r"$x=-49/10$: $f(-4.9)=+6.4811>0$")
    ax2.plot(xs, ys, color=C_RED, lw=1.8, label=r"$f_{41}(x)=x^4+x^3-15x^2+18x-4$")
    roots = [-4.87186574, 0.29104177, 1.17030362, 2.41052034]
    ax2.scatter(roots, [0, 0, 0, 0], color="#17202a", s=40, zorder=6, label=r"4 Gauss periods ($\lambda_{\min}=-4.8719$)")
    ax2.set_xlabel(r"Spectral parameter $x$")
    ax2.set_ylabel(r"$f_{41}(x)$")
    ax2.set_xlim(-5.25, 2.85)
    ax2.set_ylim(-45, 70)
    ax2.grid(True, alpha=0.25, lw=0.6)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=6.9)
    ax2.set_title(r"(b) $G_{41}$ Gauss-period polynomial & positivity wall")

    save_both(fig, "fig2_gauss_dickson_and_g41")


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))
    fig.subplots_adjust(wspace=0.30)

    # Panel (a): U(q^2) scaling vs n = q^2
    ks = [1, 2, 3, 4, 5]
    n_bin = [16 ** k for k in ks]
    th_bin = [(2 ** k) * (2 ** k + 2) / (2 ** (k + 1) - 1) for k in ks]

    odd_q = [7, 13, 19, 25, 31, 37]
    n_odd = [q * q for q in odd_q]
    th_odd = [2.780167, 3.223553, 3.628215, 3.638495, 4.000044, 4.312244]

    n_grid = np.logspace(1.1, 6.1, 200)
    weil_curve = 1.0 + 0.5 * (n_grid ** 0.25) + 0.5 * (n_grid ** -0.25)

    ax1.loglog(n_bin, th_bin, color=C_RED, marker="o", label=r"Binary $U(16^k)$ exact $\frac{2^k(2^k+2)}{2^{k+1}-1}$")
    ax1.loglog(n_odd, th_odd, color=C_TEAL, marker="^", ls="", ms=6.0, label=r"Odd $U(q^2)$ exact ($q\equiv 1\ \mathrm{mod}\ 3$)")
    ax1.loglog(n_grid, weil_curve, color=C_BLUE, ls="--", label=r"Weil lower bound $1 + \frac{1}{2}n^{1/4} + \frac{1}{2}n^{-1/4}$")
    ax1.axhline(3.0, color=C_GRAY, ls=":", lw=0.9)
    ax1.axhline(4.0, color=C_GRAY, ls=":", lw=0.9)
    ax1.set_xlabel(r"Number of vertices $n = q^2$ (triangle-free $U(q^2)$)")
    ax1.set_ylabel(r"Exact Lovász number $\vartheta(\overline{U(q^2)})$")
    ax1.grid(True, which="major", alpha=0.25, lw=0.6)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.0)
    ax1.set_title(r"(a) Infinite family $U(q^2)$: exact $\Theta(n^{1/4})$ law")

    # Panel (b): Lachaud-Wolfmann Kloosterman spectral envelope for k=1,2,3,4
    ks4 = np.array([1, 2, 3, 4])
    lmin = -(2 ** (ks4 + 1) - 1)
    lmax = (2 ** (ks4 + 1) - 3)
    weil = 2 ** (ks4 + 1)
    ax2.plot(ks4, -lmin, color=C_RED, marker="o", label=r"$|\lambda_{\min}| = 2^{k+1} - 1$ (exact)")
    ax2.plot(ks4, lmax, color=C_TEAL, marker="s", ls="--", label=r"$\lambda_2 = 2^{k+1} - 3$ (exact)")
    ax2.plot(ks4, weil, color=C_BLUE, marker="^", ls=":", label=r"Weil ceiling $2\sqrt{q} = 2^{k+1}$")
    ax2.set_xticks(ks4)
    ax2.set_xticklabels([r"$k=1$" + "\n" + r"($n=16$)", r"$k=2$" + "\n" + r"($n=256$)",
                         r"$k=3$" + "\n" + r"($n=4096$)", r"$k=4$" + "\n" + r"($n=65536$)"])
    ax2.set_ylabel(r"Nontrivial eigenvalue magnitude")
    ax2.grid(True, alpha=0.25, lw=0.6)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.2)
    ax2.set_title(r"(b) Lachaud–Wolfmann exact spectral envelope on $U(16^k)$")

    save_both(fig, "fig3_unitary_norm_weil_kloosterman")


def make_fig4():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))
    fig.subplots_adjust(wspace=0.32)

    # Panel (a): Record ladder of smallest triangle-free graphs with theta(Gbar) > 3
    labels = [r"$\mathrm{Cay}(\mathbb{Z}_2^{11},w{=}8)$", "Higman–Sims", r"$M_{22}$",
              "Gewirtz", "Hoffman–\nSingleton", r"$G_{41}^{(4)}$", r"$G_{40}$", r"$G_{36}$ (Ours)"]
    verts = [1024, 100, 77, 56, 50, 41, 40, 36]
    cols = [C_GRAY, C_BLUE, C_BLUE, C_BLUE, C_AMBER, C_TEAL, C_PURPLE, C_RED]
    y = np.arange(len(labels))
    bars = ax1.barh(y, verts, color=cols, alpha=0.88, edgecolor="#17202a", lw=0.6)
    ax1.set_xscale("log")
    ax1.set_yticks(y)
    ax1.set_yticklabels(labels, fontsize=7.8)
    ax1.invert_yaxis()
    for b, v in zip(bars, verts):
        ax1.text(v * 1.12, b.get_y() + b.get_height() / 2, f"{v}", va="center", fontsize=7.8, fontweight="bold")
    ax1.set_xlim(20, 2600)
    ax1.set_xlabel(r"Number of vertices $n$ (log scale, all $\vartheta(\bar{G}) > 3$)")
    ax1.grid(True, axis="x", alpha=0.25, lw=0.6)
    ax1.set_title(r"(a) Vertex-count descent for $\vartheta(\bar{G}) > 3$ ($1024 \to 36$)")

    # Panel (b): G_36 primal certificate Q_36 diagonal weights & exact LDL^T pivots
    Q36 = np.array(MASTER["champ36"]["Q36_matrix"], dtype=float)
    tr36 = float(np.trace(Q36))
    diag_w = np.diag(Q36) / tr36
    # Compute LDL^T pivots numerically for plotting (exact verified in Fraction in Suite B)
    n = 36
    L = np.zeros((n, n))
    D = np.zeros(n)
    for j in range(n):
        s = Q36[j, j] - np.sum((L[j, :j] ** 2) * D[:j])
        D[j] = s
        L[j, j] = 1.0
        for i in range(j + 1, n):
            L[i, j] = (Q36[i, j] - np.sum(L[i, :j] * L[j, :j] * D[:j])) / s

    idx = np.arange(1, 37)
    ax2.plot(idx, D, color=C_TEAL, marker="o", ms=3.8, label=r"Exact $LDL^\top$ pivots $D_j$ ($\min=33.30 > 0$)")
    ax2.axhline(0.0, color="#17202a", ls="--", lw=0.9)
    ax2.set_xlabel(r"Vertex / pivot index $j \in \{1,\dots,36\}$ of $G_{36}$")
    ax2.set_ylabel(r"Exact rational pivot $D_j$ of $Q_{36}$", color=C_TEAL)
    ax2.tick_params(axis="y", labelcolor=C_TEAL)
    ax2.grid(True, alpha=0.25, lw=0.6)

    ax2b = ax2.twinx()
    ax2b.plot(idx, diag_w * 100.0, color=C_RED, marker="s", ms=3.2, ls=":", label=r"Primal vertex weight $Q_{jj}/\mathrm{Tr}(Q)$ (%)")
    ax2b.set_ylabel(r"Normalized vertex weight (%)", color=C_RED)
    ax2b.tick_params(axis="y", labelcolor=C_RED)
    ax2b.set_ylim(1.5, 4.2)

    h1, l1 = ax2.get_legend_handles_labels()
    h2, l2 = ax2b.get_legend_handles_labels()
    ax2.legend(h1 + h2, l1 + l2, loc="lower left", frameon=True, framealpha=0.92, fontsize=6.9)
    ax2.set_title(r"(b) $G_{36}$ exact $\mathbb{Q}$ bracket: $\vartheta \in [\frac{3006271}{1000577}, \frac{75143}{25000}]$")

    save_both(fig, "fig4_record_n36_and_vertex_ladder")


def main():
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()


if __name__ == "__main__":
    main()
