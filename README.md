# Erdős Problem #50 — Verified Lean 4 Proof Suite

[![Lean 4 Verification CI](https://github.com/yagiz-eymen/erdos50-lean4-proof/actions/workflows/ci.yml/badge.svg)](https://github.com/yagiz-eymen/erdos50-lean4-proof/actions/workflows/ci.yml)

Formal Lean 4 (`v4.33.1`) verification suite for **Erdős Problem #50** ([erdosproblems.com/50](https://www.erdosproblems.com/50), matching the exact definitions in `google-deepmind/formal-conjectures` `FormalConjectures/ErdosProblems/50.lean`).

Every module compiles cleanly with `lake build` and passes strict integrity checks (**0 `sorry`**, **0 `admit`**, **0 `axiom`**, **0 `native_decide`**, no monolithic `import Mathlib`).

## Verified Modules

1. **`proofs/deriv_at_zero.lean`** — Quadratic decay & zero derivative at $x = 0$:
   - `sum_inv_totient_sq_le`: $\sum_{n=1}^N (n/\varphi(n))^2 \le \frac{5}{2} e^4 N$
   - `dist_le_const_mul_sq`: $f(c) \le \frac{5}{2} e^4 c^2$ for all $c \in [0, 1]$
   - `erdos_50_hasDerivWithinAt_zero`: `HasDerivWithinAt f 0 (Set.Icc 0 1) 0`
   - `erdos_50_no_pos_deriv_at_zero`: No positive derivative at $x = 0$

2. **`proofs/totient_nondiff.lean`** — Basic structure & dense totient non-differentiability:
   - `dist_zero`, `dist_one`, `dist_mono`, `dist_mem_Icc`
   - `primorial_totient_lower_bound`: $\varphi(W_M)/W_M \ge \frac{1}{2\sqrt{2M+1}}$
   - `dist_left_increment_ge_primorial` & `dist_left_increment_ge_at_totient`
   - `erdos_50_not_deriv_at_totient_values` & `erdos_50_not_deriv_at_one`: No finite derivative at any $x = \varphi(m)/m$ ($m \ge 1$)

3. **`proofs/comeager_nondiff.lean`** — Uncountable dense $G_\delta$ (comeager) non-differentiability:
   - `totient_values_dense_Ioo`: Density of $\{\varphi(m)/m\}$ in $(0, 1)$ with arbitrarily large $m$
   - `erdos_50_not_deriv_of_well_approx`: No finite derivative if $0 < \varphi(m)/m - x \le 1/m^3$ infinitely often
   - `erdos_50_comeager_not_deriv`: Non-differentiability holds on a dense $G_\delta$ (comeager) subset of $(0, 1)$

4. **`proofs/strict_mono_and_atoms.lean`** — Strict monotonicity, $o(1/m^2)$ criterion & smooth fibers:
   - `dist_strictMono`: `StrictMonoOn f (Set.Icc 0 1)`
   - `erdos_50_not_deriv_of_liminf_zero`: Sharp $o(1/m^2)$ non-differentiability criterion
   - `smooth_numbers_hasDensity_zero`: Every finite-prime-support ($S$-smooth) fiber has natural density $0$

5. **`proofs/mertens_exponent.lean`** — Elementary Chebyshev–Mertens bound & exponent-1 theorem:
   - `primorial_le_four_pow` (Erdős 1932): $\prod_{p \le n} p \le 4^n$
   - `primorial_totient_mertens_lb`: $\varphi(W_M)/W_M \ge \frac{e^{-6}}{2(\lfloor\log_2 M\rfloor + 1)^6}$
   - `dist_left_increment_mertens_lb`: Logarithmic left-increment lower bound
   - `erdos_50_not_deriv_mertens_exponent`: Drops approximation exponent to **1** ($0 < \varphi(m)/m - x \le \frac{1}{m(\lfloor\log_2 m\rfloor + 2)^8}$)

6. **`proofs/boundary_continuity.lean`** — Boundary continuity, logarithmic tail decay & mass bounds:
   - `primorial_totient_upper_bound`: $\varphi(W_M)/W_M \le \frac{1}{1 + \frac{1}{2}\lfloor\log_2 M\rfloor}$
   - `dist_ge_one_sub_primorial_ratio` & `dist_one_sub_le_inv_log`: Logarithmic tail decay at $x = 1$
   - `dist_continuousWithinAt_one` & `dist_continuousWithinAt_zero`: Boundary continuity at $0$ and $1$
   - `dist_ge_inv_of_totient`: $1/m \le f(\varphi(m)/m)$ for all $m \ge 1$

7. **`proofs/multi_totient_lower_bound.lean`** — Multi-totient collective mass lower bound (past single-totient barrier):
   - `smooth_coprime_mul_eq_iff`: Unique separation of $M$-smooth part and $W_M$-coprime part
   - `dist_left_increment_multi_totient_primorial` & `dist_left_increment_multi_totient_mertens`: Collective harmonic-weight lower bound over any finite set $T$ of $M$-smooth totients in $(x - h/2, x]$
   - `erdos_50_not_deriv_of_collective_mass`: Non-differentiability whenever collective harmonic weight beats $h(\lfloor\log_2 M\rfloor + 1)^6$

8. **`proofs/all_moments_flat_zero.lean`** — All positive integer moments & infinite flatness at $x = 0$:
   - `sum_inv_totient_pow_le`: $\sum_{n=1}^N (n/\varphi(n))^k \le 2^k e^{2^k} N$ for every $k \in \mathbb{N}$
   - `dist_le_const_mul_pow`: $f(c) \le 2^k e^{2^k} c^k$ for every $k \in \mathbb{N}$
   - `dist_superpoly_decay_at_zero`: $\lim_{c \to 0^+} f(c)/c^k = 0$ for every $k \in \mathbb{N}$

9. **`proofs/fiber_density_zero.lean`** — Zero density of all exact totient fibers & `<` vs `≤` equivalence:
   - `largest_prime_le_denom_of_totient_eq`: Any $n \ge 1$ with $\varphi(n)/n = a/b$ ($b \ge 1$) is $b$-smooth
   - `totient_fiber_hasDensity_zero`: For every $x \in \mathbb{R}$, $\{n \ge 1 : \varphi(n)/n = x\}$ has natural density $0$
   - `dist_le_iff_lt`: Non-strict $\{n : \varphi(n) \le c n\}$ has the exact same natural density $f(c)$ for all $c \in [0, 1]$

10. **`proofs/prime_tail_markov.lean`** — Markov prime-tail bound & two-sided logarithmic asymptotic at $x = 1$:
    - `sum_one_sub_coprime_totient_le`: $\sum_{1 \le n \le N,\, (n, W_M) = 1} (1 - \varphi(n)/n) \le N/M$
    - `dist_one_sub_ge_inv_log_pow`: $1 - f(1 - h) \ge \frac{e^{-6}}{4(78 + 2\lfloor\log_2(\lceil 1/h \rceil + 2)\rfloor)^6}$ for all $0 < h \le 1/2$

11. **`proofs/master_bridge.lean`** — Unified master interface:
    - `erdos_50_master_summary`: Combines all 10 proof modules into a single theorem against `IsDistributionOfPhiRatio f`

12. **`proofs/dyadic_covering_criterion.lean`** — Necessary harmonic-mass upper bound at differentiable points:
    - `harmonic_mass_le_of_hasDerivWithinAt`: Any differentiable point `x ∈ (0, 1]` bounds `∑_{m ∈ T} 1/m ≤ 4 max(1, y+1) e^6 h (⌊log₂ M⌋ + 1)^6`

13. **`proofs/badly_approx_reduction.lean`** — Exact counterexample reduction:
    - `counterexample_reduction`: Any counterexample `(x, y)` with `y > 0` must lie in `(0, 1)`, avoid all `φ(m)/m`, and avoid `1 / (m (⌊log₂ m⌋ + 2)^8)` right-approximations

14. **`proofs/right_increment_barrier.lean`** — Right-increment & symmetric two-sided barrier:
    - `dist_right_increment_multi_totient_mertens` & `dist_symmetric_increment_multi_totient_mertens`: Symmetric two-sided collective-mass lower bounds on `f(x+h) - f(x)` and `f(x+h) - f(x-h)`

15. **`proofs/smooth_totient_counting.lean`** — Logarithmic growth of `M`-smooth harmonic weight:
    - `prod_one_add_inv_prime_ge` & `sum_inv_squarefree_smooth_ge`: `∑_{m ∈ S} 1/m ≥ (1 + ⌊log₂ M⌋ / 2) / 4`

16. **`proofs/erdos_50_conditional_bridge.lean`** — Conditional full closure & exact open-gap isolation:
    - `erdos_50_conditional_full_closure`: Proves `¬ ∃ x ∈ [0, 1], ∃ y > 0, HasDerivWithinAt f y [0, 1] x` modulo `TwoSidedCollectiveMassHypothesis` on `IsReducedBadlyApprox`

## Open Conjecture Status
The full Erdős Problem #50 ($\neg \exists x \in [0, 1],\ \exists y > 0,\ f'(x) = y$ for *all* $x \in [0, 1]$, including badly-approximable irrationals) remains an open \$250 problem in analytic number theory. This repository formalizes unconditional, machine-checked building blocks without `sorry` or hidden assumptions.
