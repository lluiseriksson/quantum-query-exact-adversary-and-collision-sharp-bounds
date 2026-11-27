"""Generate 3 publication-grade 300-DPI figures for Paper 129."""

from __future__ import annotations

import json
from fractions import Fraction
from math import comb, sqrt
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 7.8,
    "xtick.labelsize": 8.6,
    "ytick.labelsize": 8.6,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def fig1_stirling_spectrum_and_global_bounds() -> None:
    c4 = json.loads((CERT_DIR / "cert04_stirling_spectral_multiplicities.json").read_text(encoding="utf-8"))
    c7 = json.loads((CERT_DIR / "cert07_global_part1_part2_exact_ldlt.json").read_text(encoding="utf-8"))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.4))

    # Panel A: Exact Stirling multiplicity distribution of H_S Pi_{E_S} H_S^T for k=3, q=5 and k=4, q=5
    q = 5
    ms3 = [1, 2, 3]
    mults3 = [1, 3 * (q - 1), (q - 1) * (q - 2)]  # [1, 12, 12] -> sum 25
    ms4 = [1, 2, 3, 4]
    mults4 = [1, 7 * (q - 1), 6 * (q - 1) * (q - 2), (q - 1) * (q - 2) * (q - 3)]  # [1, 28, 72, 24] -> sum 125

    x3 = np.array(ms3) - 0.18
    x4 = np.array(ms4) + 0.18
    ax1.bar(x3, [m / 25.0 for m in mults3], width=0.34, color="#1f77b4", edgecolor="black", lw=0.7,
            label=r"$k = 3, q = 5$ ($|E_S| = 25$)")
    ax1.bar(x4, [m / 125.0 for m in mults4], width=0.34, color="#ff7f0e", edgecolor="black", lw=0.7,
            label=r"$k = 4, q = 5$ ($|E_S| = 125$)")
    for xi, v in zip(x3, mults3):
        ax1.text(xi, v / 25.0 + 0.015, f"{v}", ha="center", va="bottom", fontsize=8.0, color="#1f77b4", fontweight="bold")
    for xi, v in zip(x4, mults4):
        ax1.text(xi, v / 125.0 + 0.015, f"{v}", ha="center", va="bottom", fontsize=8.0, color="#b35900", fontweight="bold")

    ax1.set_xticks([1, 2, 3, 4])
    ax1.set_xticklabels([r"$1/q$", r"$2/q$", r"$3/q$", r"$4/q$"])
    ax1.set_xlabel(r"Exact eigenvalue $m/q$ of $H_S P_{E_S} H_S^T$")
    ax1.set_ylabel(r"Normalized multiplicity $\mathrm{mult}(m/q) / q^{k-1}$")
    ax1.set_title(r"(a) Exact Stirling Multiplicity Law (Theorem 1)")
    ax1.set_ylim(0.0, 0.72)
    ax1.grid(axis="y", alpha=0.25)
    ax1.legend(loc="upper left", framealpha=0.94)

    # Panel B: Cutoff trade-off Part 1 vs Part 2 normalized denominator at n=5000, k=2
    n = 5000
    k = 2
    cnk = comb(n, k)
    ds = np.unique(np.concatenate([np.logspace(1.4, 3.3, 180).astype(int), np.arange(360, 380)]))
    p1 = np.array([comb(int(d) + k - 2, k - 1) / cnk for d in ds])
    p2 = np.array([k * (n - k) / (n * float(d) * float(d)) for d in ds])
    tot = p1 + p2
    d_opt = int(ds[np.argmin(tot)])
    ax2.loglog(ds, p1, "--", color="#1f77b4", lw=1.8, label=r"Part 1 ($i \in S$): $\binom{d+k-2}{k-1}/\binom{n}{k}$")
    ax2.loglog(ds, p2, "-.", color="#2ca02c", lw=1.8, label=r"Part 2 ($i \notin S$): $\frac{k(n-k)}{n d^2}$")
    ax2.loglog(ds, tot, "-", color="#d62728", lw=2.2, label=r"Total denominator bound (Part 1 + Part 2)")
    ax2.scatter([d_opt], [tot.min()], s=70, color="#d62728", edgecolor="black", zorder=6)
    ax2.annotate(rf"Optimum $d^* = {d_opt}$", xy=(d_opt, tot.min()), xytext=(d_opt * 1.4, tot.min() * 3.8),
                 arrowprops=dict(arrowstyle="->", color="#99000d", lw=1.2), fontsize=8.4, fontweight="bold", color="#99000d")
    ax2.set_xlabel(r"Weight-truncation cutoff $d$ ($n = 5000$, $k = 2$)")
    ax2.set_ylabel(r"Normalized query-difference norm squared")
    ax2.set_title(r"(b) Exact Two-Part Cutoff Trade-Off ($d^* \asymp n^{2/3}$)")
    ax2.grid(True, which="both", alpha=0.22)
    ax2.legend(loc="upper right", framealpha=0.94, fontsize=7.4)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_stirling_spectrum_and_global_bounds.png", bbox_inches="tight")
    plt.close(fig)


def fig2_nonasymptotic_separation_and_crossovers() -> None:
    c13 = json.loads((CERT_DIR / "cert13_exact_finite_crossovers_k2_k3_k4.json").read_text(encoding="utf-8"))
    by_k = {r["k"]: r for r in c13["crossovers"]}

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.4))

    # Panel A: Theorem 2 zero-O(.) ADV^pm vs positive-weight barrier sqrt(k*n) for k=2, 3, 4
    ns = np.unique(np.logspace(2.0, 5.0, 120).astype(int))
    styles = {
        2: ("#1f77b4", 79, r"$k=2$ ($2$-Sum / ED): $\Theta(n^{2/3})$"),
        3: ("#2ca02c", 119, r"$k=3$ ($3$-Sum): $\Theta(n^{3/4})$"),
        4: ("#d62728", 159, r"$k=4$ ($4$-Sum): $\Theta(n^{4/5})$"),
    }
    for k, (col, rden, lbl) in styles.items():
        rho = 1.0 / rden
        num = 1.0 - rho - sqrt(k * rho)
        vals = []
        for n in ns:
            d = max(1, min(int(n) - k, int(round(((2.0 / (k - 1)) ** (1.0 / (k + 1))) * (n ** (k / (k + 1)))))))
            den2 = (1.0 - rho) * (comb(d + k - 2, k - 1) / comb(int(n), k) + k * (n - k) / (n * d * d))
            vals.append(num / sqrt(den2))
        ax1.loglog(ns, vals, "-", color=col, lw=2.0, label=lbl)
        ax1.loglog(ns, np.sqrt(k * ns), ":", color=col, lw=1.3, alpha=0.85)
        nc = by_k[k]["exact_crossover_n"]
        ax1.scatter([nc], [sqrt(k * nc)], s=60, color=col, edgecolor="black", zorder=6)

    ax1.plot([], [], ":", color="black", lw=1.4, label=r"Positive-weight barriers $\sqrt{k\,n}$ (dotted)")
    ax1.annotate(rf"$k=2$ crossover $n^*={by_k[2]['exact_crossover_n']}$",
                 xy=(by_k[2]["exact_crossover_n"], sqrt(2 * by_k[2]["exact_crossover_n"])),
                 xytext=(3800, 22), arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=1.1),
                 fontsize=7.9, color="#1f77b4", fontweight="bold")
    ax1.set_xlabel(r"Input size $n$ (log scale)")
    ax1.set_ylabel(r"Adversary bound $\mathrm{ADV}$ (log scale)")
    ax1.set_title(r"(a) Exact Negative-Weight Bounds vs. $\sqrt{k\,n}$ Barrier")
    ax1.grid(True, which="both", alpha=0.22)
    ax1.legend(loc="upper left", framealpha=0.94, fontsize=7.3)

    # Panel B: Ratio ADV^pm(Thm 2) / sqrt(k*n) showing certified finite-n piercing of 1.0
    for k, (col, rden, _) in styles.items():
        rho = 1.0 / rden
        num = 1.0 - rho - sqrt(k * rho)
        rats = []
        for n in ns:
            d = max(1, min(int(n) - k, int(round(((2.0 / (k - 1)) ** (1.0 / (k + 1))) * (n ** (k / (k + 1)))))))
            den2 = (1.0 - rho) * (comb(d + k - 2, k - 1) / comb(int(n), k) + k * (n - k) / (n * d * d))
            rats.append((num / sqrt(den2)) / sqrt(k * n))
        ax2.semilogx(ns, rats, "-", color=col, lw=2.0,
                     label=rf"$k={k}$ (crosses $1$ at $n^* = {by_k[k]['exact_crossover_n']}$)")

    ax2.axhline(1.0, color="black", ls="--", lw=1.3, label=r"Positive-weight barrier $\mathrm{ADV}^+/\sqrt{k n} = 1$")
    ax2.axhspan(1.0, 4.6, color="#e5f5e0", alpha=0.35)
    ax2.set_xlabel(r"Input size $n$ (log scale)")
    ax2.set_ylabel(r"Separation ratio $\mathrm{ADV}^\pm_{\mathrm{Thm\,2}} / \sqrt{k\,n}$")
    ax2.set_title(r"(b) Certified Finite-$n$ Piercing of Positive-Weight Barrier")
    ax2.set_ylim(0.3, 4.6)
    ax2.grid(True, which="both", alpha=0.22)
    ax2.legend(loc="upper left", framealpha=0.94, fontsize=7.5)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_nonasymptotic_separation_and_crossovers.png", bbox_inches="tight")
    plt.close(fig)


def fig3_threshold_tightness_and_asymptotic_constants() -> None:
    c9 = json.loads((CERT_DIR / "cert09_k_threshold_exact_tightness.json").read_text(encoding="utf-8"))
    c14 = json.loads((CERT_DIR / "cert14_asymptotic_constants_exact.json").read_text(encoding="utf-8"))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.3))

    # Panel A: Exact k-Threshold ADV^+(TH_k^n) = sqrt(k(n-k+1)) vs sqrt(k*n) for n=6, 12, 20
    for n, col, mk in [(6, "#1f77b4", "o"), (12, "#2ca02c", "s"), (20, "#d62728", "^")]:
        ks = np.arange(1, n + 1)
        exact = np.sqrt(ks * (n - ks + 1))
        ax1.plot(ks / float(n), exact / np.sqrt(n), marker=mk, lw=1.8, ms=4.8, color=col,
                 label=rf"$n = {n}$ ($\mathrm{{ADV}}^+(\mathrm{{TH}}_k^n)/\sqrt{{n}}$)")
    xs_u = np.linspace(0.05, 1.0, 200)
    ax1.plot(xs_u, np.sqrt(xs_u * (1.0 - xs_u)) * np.sqrt(20.0), "--", color="#7f7f7f", lw=1.2, alpha=0.7,
             label=r"Asymptotic curve $\sqrt{n\cdot(k/n)(1-k/n)}$ ($n=20$)")
    ax1.set_xlabel(r"Normalized threshold $k / n$")
    ax1.set_ylabel(r"Normalized positive adversary $\mathrm{ADV}^+(\mathrm{TH}_k^n) / \sqrt{n}$")
    ax1.set_title(r"(a) Exact Tightness $\mathrm{ADV}^+(\mathrm{TH}_k^n) = \sqrt{C_0 C_1}$ (Thm. 3)")
    ax1.set_ylim(0.0, 2.55)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="lower center", framealpha=0.94, fontsize=7.3)

    # Panel B: Exact certified asymptotic constants c_k at rho = 1/(40k-1) (cert14) vs large-q limit rho -> 0+
    ks_a = np.array(list(range(2, 9)))
    c_rho = []
    c_inf = []
    for k in ks_a:
        x_opt = (2.0 / (k - 1)) ** (1.0 / (k + 1))
        denom_base = sqrt(k * (x_opt ** (k - 1) + x_opt ** (-2)))
        c_inf.append(1.0 / denom_base)
        rho = 1.0 / (40 * k - 1)
        num = 1.0 - rho - sqrt(k * rho)
        c_rho.append(num / (sqrt(1.0 - rho) * denom_base))

    w = 0.36
    b1 = ax2.bar(ks_a - w / 2, c_rho, width=w, color="#2b8cbe", edgecolor="black", lw=0.7,
                 label=r"Fixed $\rho = \frac{1}{40k-1}$ (Cert. cert14)")
    b2 = ax2.bar(ks_a + w / 2, c_inf, width=w, color="#a6bddb", edgecolor="black", lw=0.7,
                 label=r"Large-$q$ limit ($\rho \to 0^+$)")
    for b, val in zip(b1, c_rho):
        ax2.text(b.get_x() + b.get_width() / 2.0, val + 0.010, f"{val:.3f}",
                 ha="center", va="bottom", fontsize=7.1, fontweight="bold", color="#084081")
    for b, val in zip(b2, c_inf):
        ax2.text(b.get_x() + b.get_width() / 2.0, val + 0.010, f"{val:.3f}",
                 ha="center", va="bottom", fontsize=7.1, color="#333333")
    ax2.set_xticks(ks_a)
    ax2.set_xlabel(r"Subset size $k$ in $k$-Sum ($k = 2$: $2$-Sum / Element Distinctness)")
    ax2.set_ylabel(r"Explicit zero-$O(\cdot)$ asymptotic constant $c_k$")
    ax2.set_title(r"(b) Explicit Non-Asymptotic Constants $c_k$ ($k = 2,\dots,8$)")
    ax2.set_ylim(0.0, 0.62)
    ax2.grid(axis="y", alpha=0.25)
    ax2.legend(loc="upper right", framealpha=0.94, fontsize=7.5)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_threshold_tightness_and_asymptotic_constants.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    fig1_stirling_spectrum_and_global_bounds()
    fig2_nonasymptotic_separation_and_crossovers()
    fig3_threshold_tightness_and_asymptotic_constants()
    print("GENERATED_3_FIGURES_PAPER129")
