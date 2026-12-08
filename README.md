# Exact Lovász $\vartheta(\bar{G})$ Thresholds in Triangle-Free Graphs

**AIRR Record:** `ARR-2026-2PA0G2V562WG5WPN` v1  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Canonical Record:** https://airr.science/papers/ARR-2026-2PA0G2V562WG5WPN/  
**License:** MIT (code) / CC-BY-4.0 (manuscript) / CC0-1.0 (data & metadata)

## Main Results

1. **Gauss–Dickson Quartic Rigidity (Theorem 2.1):** Among all primes $p \equiv 1 \pmod 8$, exactly $p \in \{17, 41\}$ yield triangle-free quartic-residue graphs $G_p^{(4)} = \mathrm{Cay}(\mathbb{F}_p, H_4)$ ($(a-3)^2 + b^2 = 20$). For $G_{41}^{(4)}$, the one-line $\mathbb{Z}[t]$ positivity wall $f_{41}(-5-t) = t^4 + 19t^3 + 120t^2 + 257t + 31 > 0$ certifies $\vartheta(\bar{G}_{41}^{(4)}) = 3.052601720451482\ldots > 3$ (closed-form primal SDP matrix $Q_{41} = 49 I_{41} + 10 A_{41} \succ 0$, ratio `149/49 > 3`).
2. **Infinite Binary Weil–Kloosterman Family $U(16^k)$ (Theorem 2.2):** For every prime power $q \equiv 1 \pmod 3$, $U(q^2) = \mathrm{Cay}(\mathbb{F}_{q^2}, \{x : x^{q+1}=1\})$ is unconditionally triangle-free (3-line proof) and edge-transitive. For $q = 4^k$ ($n = 16^k$), Lachaud–Wolfmann yields the exact closed-form rational law $\vartheta(\overline{U(16^k)}) = \frac{2^k(2^k+2)}{2^{k+1}-1} = \frac{8}{3}, \frac{24}{7}, \frac{16}{3}, \frac{288}{31}, \dots \sim \frac{1}{2}n^{1/4} \to \infty$.
3. **Universal Spectral-Moment Barriers (Theorem 2.3):** Induced-star Cauchy interlacing ($\lambda_{\min} \le -\sqrt{\Delta}$) and $\mathrm{Tr}(A^3)=0$ force $d \ge 5$ and $n > dt \ge t(t-1)^2$ ($n \ge 16$) for every regular triangle-free graph $G \not\cong K_{d,d}$ with $\vartheta_{\mathrm{Hoff}}(\bar{G}) > 3$.
4. **Exhaustive Circulant Minimality & $+0.805$ Gap at $n = 40$ (Theorem 3.1):** Filter-free LP evaluation of all $23{,}960$ nonempty triangle-free circulants on $5 \le n \le 41$ (containing $1{,}898$ inclusion-maximal sets; $16{,}219$ nonempty / $1{,}405$ maximal for $n \le 39$) proves $n = 40$ ($G_{40}$, $d=11$, $\vartheta = 3.027065 > 3$, zero-float certificate `3785/1251 > 3`, while $\vartheta_{\mathrm{Hoff}} = 20/9 < 3$) is the exact circulant minimum for $\vartheta(\bar{G}) > 3$, and $n = 41$ ($G_{41}^{(4)}$) is the exact circulant minimum for $\vartheta_{\mathrm{Hoff}}(\bar{G}) > 3$.
5. **Unbounded Hoffman–Lovász Separation on Vertex-Transitive Cayley Graphs (Theorem 3.2):** The triangle-free Cayley Cartesian product $G_{k,m} = U(16^k) \mathbin{\square} K_{m,m}$ simultaneously achieves $\vartheta_{\mathrm{Hoff}}(\overline{G_{k,m}}) < 2 + \varepsilon$ and $\vartheta(\overline{G_{k,m}}) > M$ for every $\varepsilon > 0$ and $M > 0$.
6. **Bilaterally Certified $36$-Vertex Record $G_{36}$ (Theorem 5.1):** Explicit $36$-vertex, $148$-edge triangle-free graph certified bilaterally over $\mathbb{Q}$ by exact rational $LDL^\top$ factorizations (`36/36` positive pivots in both primal $Q_{36}$ and dual $U_{36}$: `3006271/1000577 = 3.004537 <= theta(Gbar_36) < 75143/25000 = 3.00572`), improving by $14$ vertices on Hoffman–Singleton ($50$) and $28.4\times$ on $\mathrm{Cay}(\mathbb{Z}_2^{11}, w=8)$ ($1024$) of MathOverflow #240116, and giving a co-triangle-free CSW exclusivity graph $\bar{G}_{36}$ ($482$ edges, $\alpha(\bar{G}_{36}) = 2$) with quantum-to-classical ratio $> 3/2$.

## Verification Artifacts

- **Lean 4.36.0 (`-DwarningAsError=true`, Mathlib-free, `0 sorry`):** `lean/LovaszTriangleFree.lean` (21 public theorems, including polymorphic non-vacuous `T6` over `CommRingLite` with $\mathbb{F}_4$ witness and `T21` unbounded separation) + `lean/AuditAxioms.lean`.
- **Zero-Float Certificate (`ZERO_FLOAT_AST_CLEAN`, `26/26` red-team):** `scripts/verify_lovasz_tf.py` -> `results/zero_float_certificate.json` (`MASTER_SHA256 = 0089b6a71a9f862920d9bdd7facb67258aee65a10d5d1d1d99ee00c1e8feaf54`).
- **Reproducible Generators, Figures & Tests:** `scripts/sweep_circulants_and_unitary.py`, `scripts/build_g36_record.py`, `scripts/plot_figures.py` (`figures/fig1..fig4.{pdf,png}`), and `tests/test_lovasz_tf.py` (`6/6 PASSED`).
