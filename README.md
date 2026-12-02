# Asymmetric Stage-Dimension Bounds, Pointed Block Transfer, and the Exact Staircase Barrier for $k$-Sunflowers

[![Lean 4 Verification](https://github.com/lluiseriksson/sunflower-asymmetric-bounds/actions/workflows/lean_verify.yml/badge.svg)](https://github.com/lluiseriksson/sunflower-asymmetric-bounds/actions/workflows/lean_verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete, zero-`sorry`, zero-warning **Lean 4.31.0 + Mathlib** formalization and zero-float rational verification suite accompanying:

> **Lluis Eriksson**, *Asymmetric Stage-Dimension Bounds, Pointed Block Transfer, and the Exact Staircase Barrier for $k$-Sunflowers* (2026).

## Main Results (100% Formally Verified in Lean 4.31.0 + Mathlib)

Building on the October 2026 breakthrough of Bucić, He, and Lee (`arXiv:2610.26686`, solving the Erdős–Szemerédi sunflower conjecture / Erdős Problem #857 with $3(2 - \frac{1}{16k^3})^N$), we establish three structural and quantitative results:

1. **Asymmetric Stage-Dimension Tilted Vector Bound (`Sunflower.AsymmetricBound`):**
   Exploiting the nested staircase subspaces $U_i = \mathrm{Span}\{1, t, \dots, t^{i-1}\}$ ($\dim U_i = i$ for $i = 1, \dots, k-1$) via multi-space slice-rank (`Sunflower.LinearRank`), weighted pigeonhole, and exponential tilting, every $k$-sunflower-free $V \subseteq [D]^n$ satisfies
   $$|V| \le \sum_{i=1}^{k-1} \left(\frac{u_i \cdot i + (D - i)}{u_i^{\alpha_i}}\right)^n$$
   for all $\sum_{i=1}^{k-1} \alpha_i = 1$ and $u_i \ge 1$ (`vector_sunflower_tilted_bound`).
   Setting uniform tilt $u = 5$ and $D = \frac{5}{2}k(k-1)$ yields the closed-form universal bound (`universal_set_sunflower_bound`):
   $$|\mathcal{F}| \le 3(k-1)\left(2 - \frac{8}{25k^3}\right)^N \qquad (\forall k \ge 3, \, \forall N \ge 0),$$
   improving the universal exponent saving over Bucić–He–Lee's $\frac{1}{16k^3}$ by a factor of **$5.12\times$** for all $k \ge 3$.

2. **Pointed $0$-or-$1$-of-$(D-1)$ Block Transfer (`Sunflower.BlockTransfer`):**
   Using blocks of size $D - 1$ where each set selects either $\emptyset$ (state $0$, acting as a sunflower wildcard) or a single element, pure finite double counting over $S_N$ plus the binomial mode lower bound boosts the transfer exponent unconditionally by a factor of $D/(D-1)$ (`transfer_zero_or_one`). Combined with zero-float $Q = 250$ rational tilting certificates (`Sunflower.MainTheorems`), this yields machine-verified exponential bases:

   | $k$ | Bucić–He–Lee (2026) | Lean-Certified Bound (This Work) | Continuous Optimum | Saving Gain vs BHL |
   |---:|---:|---:|---:|---:|
   | $4$ | $1.999023^N$ | $O(N)\cdot\mathbf{1.98839}^N$ (`record_k4`) | $1.988293^N$ | **$11.89\times$** (opt. $11.99\times$) |
   | $5$ | $1.999500^N$ | $O(N)\cdot\mathbf{1.99515}^N$ (`record_k5`) | $1.995077^N$ | **$9.70\times$** (opt. $9.85\times$) |
   | $6$ | $1.999711^N$ | $O(N)\cdot\mathbf{1.99754}^N$ (`record_k6`) | $1.997464^N$ | **$8.50\times$** (opt. $8.77\times$) |

3. **Exact Staircase Universality & Optimality Barrier (`Sunflower.ParetoBarrier`):**
   Over any field $\mathbb{F}$ of characteristic $0$, for every $k \ge 4$, every monotone profile $0 \le d_0 \le d_1 \le \dots \le d_{k-1}$, and every alphabet size $D \ge \max(d_{k-1} + k - 1,\, k(k - 2))$, a diagonally nonvanishing polynomial-slice $k$-sunflower tester $q \in \mathcal{S}(d_0, \dots, d_{k-1})$ exists **if and only if** $d_r \ge r$ for all $0 \le r \le k - 1$ (`staircase_iff`).
   - Thus Naslund–Sawin's symmetric $(1, 1, 1)$ tester is a $k = 3$ phenomenon; for every $k \ge 4$, the staircase $(0, 1, \dots, k - 1)$ is the **unique componentwise minimum** (even $(k - 2, \dots, k - 2)$ fails!).
   - For fixed-reference testers ($d_0 = 0$), the barrier holds for all $k \ge 3$, all $D > d_{k-1}$, and over **any** field (`staircase_barrier_fixed_ref`).
   - **Sharpness Witness (`sharpness_witness_k4_D4`):** At $k = 4, D = 4$ ($D = d_3 + 1$), the non-staircase profile $(1, 1, 1, 3)$ **does** admit an explicit closed-form $4$-sunflower tester over $\mathbb{Q}$, proving that the alphabet-size lower bound is essential.

## Module Structure

| File | Contents |
|---|---|
| [`Sunflower/Defs.lean`](Sunflower/Defs.lean) | Core definitions (`IsVectorSunflowerFree`, `IsSetSunflowerFree`, `HasPolySliceDecomp`, `IsSunflowerTester`) |
| [`Sunflower/LinearRank.lean`](Sunflower/LinearRank.lean) | Common-space and asymmetric multi-space slice-rank lemmas (`card_le_sum_finrank`) |
| [`Sunflower/Interpolation.lean`](Sunflower/Interpolation.lean) | Clean-room successive Lagrange interpolation for staircase testers (`exists_staircase_tester`) |
| [`Sunflower/ParetoBarrier.lean`](Sunflower/ParetoBarrier.lean) | Lagrange annihilators, fixed-reference & general staircase barriers (`staircase_iff`), and $k=4, D=4$ sharpness witness (`sharpness_witness_k4_D4`) |
| [`Sunflower/AsymmetricBound.lean`](Sunflower/AsymmetricBound.lean) | Monomial expansion, weighted pigeonhole, tilted counting (`vector_sunflower_tilted_bound`, `vector_sunflower_closed_form`) |
| [`Sunflower/BlockTransfer.lean`](Sunflower/BlockTransfer.lean) | Pure $S_N$ double counting, 1-of-$D$ transfer (`transfer_one_of_D`), and pointed $0$-or-$1$-of-$(D-1)$ transfer (`transfer_zero_or_one`) |
| [`Sunflower/MainTheorems.lean`](Sunflower/MainTheorems.lean) | Universal closed-form bound (`universal_set_sunflower_bound`) and certified $k=4, 5, 6$ records (`record_k4`, `record_k5`, `record_k6`) |
| [`CheckAxioms.lean`](CheckAxioms.lean) | `#print axioms` verification for all 12 headline theorems |
| [`scripts/verify_certificates.py`](scripts/verify_certificates.py) | Independent zero-float Python `Fraction` verification suite |

## Local Verification

```bash
lake exe cache get
lake build
lake env lean CheckAxioms.lean
python3 scripts/verify_certificates.py
```

All 12 headline theorems depend strictly on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]` with `0 sorry`, `0 admit`, `0 native_decide`, and `0 warnings`.

## Author & AI Assistance Disclosure

**Lluis Eriksson** — Independent Researcher, Östersund, Sweden (`editor@airr.science`).
Conjecture exploration, proof structuring, and Lean 4 formalization were assisted by Google Antigravity AI; every mathematical claim has been independently checked by the Lean 4.31.0 kernel and exact rational verification scripts.
