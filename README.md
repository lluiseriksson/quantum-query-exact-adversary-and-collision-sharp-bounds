# Sharp Non-Asymptotic Quantum Query Lower Bounds for $k$-Sum and Element Distinctness via Exact Tensor-Projector Adversary Duals and Stirling Spectral Multiplicities

**Author:** Lluis Eriksson (with transparent assistance from Google Antigravity)  
**Licenses:** Code: MIT (`LICENSE`) | Manuscript & Figures: CC-BY-4.0 (`LICENSE-MANUSCRIPT`)

## Key Results

1. **Exact Single-Subset Tensor-Projector Spectrum, Stirling Multiplicities, and Query-Difference Minimax Law (Theorem 1):**
   - For every $k \ge 1$ and finite abelian group $G$ of order $q \ge 2$, the weighted projector $H_S(\alpha) = \sum_{T\subseteq S}\alpha_{|T|}E_T$ ($\alpha_0 = 1, \alpha_k = 0$) satisfies $\|H_S(\alpha)\circ \Delta_i\|_{\mathrm{op}} = \frac{q-1}{q}\max_{0\le j\le k-1}|\alpha_j - \alpha_{j+1}| \ge \frac{q-1}{qk}$ (tight uniquely on the linear ramp $\alpha_j = 1 - j/k$).
   - For $H_S = I_{q^k} - E_1^{\otimes k}$ and the solution hyperplane $E_S = \{y \in G^k : \sum_{j\in S} y_j = 0\}$ ($P_{E_S} := \Pi_{E_S}\Pi_{E_S}^T$, and identically for Element Distinctness $y_1 - y_2 = 0$ at $k=2$), $H_S P_{E_S} H_S^T = (H_S\Pi_{E_S})(H_S\Pi_{E_S})^T$ has exact nonzero eigenvalues $m/q$ ($1 \le m \le \min(k, q)$) with **exact Stirling multiplicities** $S_2(k, m)\prod_{j=1}^{m-1}(q - j)$, hence $\|H_S P_{E_S} H_S^T\|_{\mathrm{op}} = \min(k, q)/q$ identically (equaling $k/q$ for $q \ge k$).
   - The linear ramp $H_S(\mathrm{lin})$ satisfies the exact full-rank scaled-isometry identity $((H_S(\mathrm{lin})\circ\Delta_i)\Pi_{E_S})^T((H_S(\mathrm{lin})\circ\Delta_i)\Pi_{E_S}) = \frac{q-1}{q^2 k^2}I_{q^{k-1}}$, while the binary cutoff $H_S$ satisfies $\|(H_S\circ\Delta_i)\Pi_{E_S}\|_{\mathrm{op}}^2 \le \frac{q-1}{q^2}$ with exact trace $\frac{(q-1)^k}{q^2}$.
2. **Explicit Zero-$O(\cdot)$ Non-Asymptotic $\Omega(n^{k/(k+1)})$ Quantum Query Lower Bound (Theorem 2):**
   - Using the truncated-ramp block adversary $\Gamma_S = (H_S \otimes B_S^{(d)})\Pi_{E_S}$ on $X_0 \times X_1^{\mathrm{uniq}}$ with $q \ge (4k+1)\binom{n}{k}$ and $\rho = \binom{n}{k}/q$, the factor of $1/\sqrt{q}$ cancels identically between numerator and denominator, yielding for BOTH $k$-Sum ($k \ge 2$) and Element Distinctness ($k = 2$):
     $$\mathrm{ADV}^\pm \;\ge\; \frac{1 - \rho - \sqrt{k\rho}}{\sqrt{(1 - \rho)\left(\frac{\binom{d+k-2}{k-1}}{\binom{n}{k}} + \frac{k(n-k)}{n d^2}\right)}}$$
     with certified explicit constants $c_2 > 0.428$ ($n^{2/3}$), $c_3 > 0.341$ ($n^{3/4}$), and $c_4 > 0.299$ ($n^{4/5}$).
3. **Positive-Weight Certificate Barrier, Exact $k$-Threshold Tightness, and Certified Finite-$n$ Separation (Theorem 3):**
   - Self-contained proof of $\mathrm{ADV}^+(f) \le \sqrt{C_0(f)C_1(f)} \le \sqrt{C_1(f)n}$, attained with exact equality $\sqrt{k(n-k+1)}$ on $\mathrm{TH}_k^n$, contrasted against exact zero-float finite-$n$ piercing of $\sqrt{kn}$ certified in Lean 4.36.0 and pure `int`/`Fraction` Python.

## Reproducibility

```bash
lean -DwarningAsError=true lean/QuantumQueryAdversaryKSum.lean
python verification/verify_quantum_query_adversary.py
pytest -q tests/test_adversarial.py
python scripts/generate_figures.py
cd paper && pdflatex main.tex && pdflatex main.tex
```
