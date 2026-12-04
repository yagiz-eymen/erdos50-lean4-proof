# Erdős Problem #50 — Lean 4 Formalization

[![Lean 4 Verification CI](https://github.com/yagiz-eymen/erdos50-lean4-proof/actions/workflows/ci.yml/badge.svg)](https://github.com/yagiz-eymen/erdos50-lean4-proof/actions/workflows/ci.yml)

Standalone, zero-`sorry` Lean 4 / Mathlib formalization of structural and local-regularity results for **Erdős Problem #50** (the asymptotic distribution function $f(c)$ of $\varphi(n)/n$), matching `FormalConjectures/ErdosProblems/50.lean` verbatim.

## Proved Modules

- [`proofs/totient_nondiff.lean`](proofs/totient_nondiff.lean):
  - Verbatim definitions `partialDensity`, `HasDensity`, `IsDistributionOfPhiRatio`.
  - Structural properties: `dist_zero` (`f 0 = 0`), `dist_one` (`f 1 = 1`), `dist_mono` (`MonotoneOn f (Icc 0 1)`), `dist_mem_Icc`.
  - Elementary odd-product primorial lower bound `primorial_totient_lower_bound` (no Mertens' theorem required):
    $$\frac{1}{2\sqrt{2M + 1}} \le \frac{\varphi(W_M)}{W_M}.$$
  - Quantitative left-increment lower bound `dist_left_increment_ge_at_totient`:
    $$f(x) - f(x - h) \ge \frac{1}{4 m \sqrt{2 M + 1}} \qquad \left(x = \frac{\varphi(m)}{m},\; M = \max\!\left(m, \lceil 2x/h \rceil + 1\right)\right).$$
  - **Dense Non-Differentiability Theorem (`erdos_50_not_deriv_at_totient_values`):** For every $m \ge 1$, $f$ has **no finite derivative** within $[0, 1]$ at $x = \varphi(m)/m$ (and in particular no positive derivative $f'(x) > 0$ anywhere on the dense set $\{\varphi(m)/m : m \ge 1\} \subseteq (0, 1]$).
- [`proofs/deriv_at_zero.lean`](proofs/deriv_at_zero.lean):
  - Elementary second-moment bound `sum_inv_totient_sq_le`: $\sum_{n=1}^N (n/\varphi(n))^2 \le \frac{5}{2} e^4 N$.
  - Quadratic decay `dist_le_const_mul_sq`: $0 \le f(c) \le \frac{5}{2} e^4 c^2$ for all $c \in [0, 1]$.
  - **Zero Derivative at $0$ (`erdos_50_hasDerivWithinAt_zero` & `erdos_50_no_pos_deriv_at_zero`):** `HasDerivWithinAt f 0 (Set.Icc 0 1) 0`, ruling out $f'(0) > 0$.

## Reproducible Build

```bash
lake exe cache get && lake build
```
