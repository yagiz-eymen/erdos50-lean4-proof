# Erdős Problem #50 — Verified Lean 4 Proof Suite

[![Lean 4 Verification CI](https://github.com/yagiz-eymen/erdos50-lean4-proof/actions/workflows/ci.yml/badge.svg)](https://github.com/yagiz-eymen/erdos50-lean4-proof/actions/workflows/ci.yml)

Formal Lean 4 (`v4.33.1`) verification suite for **Erdős Problem #50** ([erdosproblems.com/50](https://www.erdosproblems.com/50), matching the exact definitions in `google-deepmind/formal-conjectures` `FormalConjectures/ErdosProblems/50.lean`).

Every module compiles cleanly with `lake build` and passes strict integrity checks (**0 `sorry`**, **0 `admit`**, **0 `axiom`**, **0 `native_decide`**, no monolithic `import Mathlib`).

## Verified Modules (24 Modules)

### Core Structure, Boundary Behavior & Non-Differentiability
1. **`proofs/deriv_at_zero.lean`** — Quadratic decay & zero derivative at $x = 0$ (`HasDerivWithinAt f 0 [0,1] 0`).
2. **`proofs/totient_nondiff.lean`** — Basic structure (`f(0)=0, f(1)=1`, monotonicity) & non-differentiability at every $x = \varphi(m)/m$ and $x = 1$.
3. **`proofs/comeager_nondiff.lean`** — Density of $\{\varphi(m)/m\}$ in $(0,1)$ & comeager (dense $G_\delta$) non-differentiability.
4. **`proofs/strict_mono_and_atoms.lean`** — `StrictMonoOn f [0,1]`, $o(1/m^2)$ criterion, and zero density of $S$-smooth fibers.
5. **`proofs/mertens_exponent.lean`** — Erdős (1932) primorial bound `primorialUpTo n ≤ 4^n` & exponent-1 non-differentiability (`^8`).
6. **`proofs/boundary_continuity.lean`** — Continuity at $0$ and $1$, logarithmic tail upper bound at $x = 1$, and $1/m \le f(\varphi(m)/m)$.
7. **`proofs/multi_totient_lower_bound.lean`** — Collective harmonic-mass lower bound over finite sets of $M$-smooth totients.
8. **`proofs/all_moments_flat_zero.lean`** — All positive integer moments & super-polynomial flatness at $x = 0$.
9. **`proofs/fiber_density_zero.lean`** — Zero density of all exact totient fibers $\{n \ge 1 : \varphi(n)/n = x\}$ & `<` vs `≤` equivalence.
10. **`proofs/prime_tail_markov.lean`** — Markov prime-tail bound & two-sided logarithmic lower tail at $x = 1$.
11. **`proofs/master_bridge.lean`** — Unified master summary (`erdos_50_master_summary`) for Modules 1–10.

### Decomposition of the Remaining Open Gap & Sharpened `^2` / `^3` Suite
12. **`proofs/dyadic_covering_criterion.lean`** — Necessary harmonic-mass upper bound at any differentiable point.
13. **`proofs/badly_approx_reduction.lean`** — Reduction of any hypothetical counterexample to `IsReducedBadlyApprox`.
14. **`proofs/right_increment_barrier.lean`** — Right-increment & symmetric two-sided multi-totient lower bounds.
15. **`proofs/smooth_totient_counting.lean`** — Logarithmic growth of $M$-smooth harmonic weight ($\ge \frac{1 + \lfloor\log_2 M\rfloor/2}{4}$).
16. **`proofs/erdos_50_conditional_bridge.lean`** — Conditional full closure (`erdos_50_conditional_full_closure`).
17. **`proofs/mertens_log_sharpen.lean`** — Sharpened Mertens primorial lower bound: exponent `^6` → **`^2`** and `exp(-6)` → **`exp(-3)`**.
18. **`proofs/sharpened_approx_reduction.lean`** — Sharpened right-approximation barrier: `(log₂ m + 2)^8` → **`(log₂ m + 2)^3`** (`IsReducedBadlyApproxSharp`).
19. **`proofs/sharpened_multi_totient.lean`** — Sharpened `(log₂ M + 1)^2` multi-totient bridge & conditional closure (`erdos_50_conditional_full_closure_sharpened`).
20. **`proofs/sharpened_boundary_tail.lean`** — Sharpened `O(1 / log^2(1/h))` lower tail at $x = 1$.
21. **`proofs/master_bridge_v2.lean`** — Unified v2 master bridge (`erdos_50_master_v2_summary`).
22. **`proofs/quantitative_dini_blowup.lean`** — Quantitative $+\infty$ left-Dini derivative blow-up at every $\varphi(m)/m$ and at $x = 1$.
23. **`proofs/quantitative_interval_mass.lean`** — Explicit positive lower bound on $f(b) - f(a)$ for every $0 \le a < b \le 1$.
24. **`proofs/no_lipschitz_anywhere.lean`** — Proof that $f$ is nowhere locally Lipschitz on any open subinterval $(a, b) \subseteq [0, 1]$.
25. **`proofs/totient_double_log_lb.lean`** — Elementary double-logarithmic lower bound $\varphi(n)/n \ge \frac{e^{-3}}{4(\lfloor\log_2(2\lfloor\log_2 n\rfloor + 2)\rfloor + 1)^2}$ for all $n \ge 1$.
26. **`proofs/totient_double_log_decay.lean`** — Doubly-exponential lower bound on the smallest $n \ge 1$ satisfying $\varphi(n)/n < c$.
27. **`proofs/master_bridge_v3.lean`** — Full 27-module unified summary (`erdos_50_master_v3_summary`).
28. **`proofs/totient_mean_value.lean`** — Elementary two-sided mean-value bounds $\frac{2}{5} N \le \sum_{n=1}^N \frac{\varphi(n)}{n} \le \frac{3}{4} N + 1$.
29. **`proofs/totient_mean_value_sharpen.lean`** — Sharpened `{2, 3}` inclusion-exclusion upper bound $\sum_{n=1}^N \frac{\varphi(n)}{n} \le \frac{2}{3} N + 1$.
30. **`proofs/totient_mean_value_lower_sharpen.lean`** — Sharpened `[1/2, 2/3]` mean-value sandwich $\frac{1}{2} N \le \sum_{n=1}^N \frac{\varphi(n)}{n} \le \frac{2}{3} N + 1$.
31. **`proofs/totient_markov_density_bounds.lean`** — Explicit two-sided Markov density bounds $1 - \frac{2}{3c} \le f(c) \le \frac{1}{2(1-c)}$ for $c \in (0, 1)$.
32. **`proofs/totient_mean_value_sharpen_v2.lean`** — Sharpened `{2, 3, 5}` inclusion-exclusion upper bound $\sum_{n=1}^N \frac{\varphi(n)}{n} \le \frac{16}{25} N + 2$.
33. **`proofs/totient_markov_density_v2.lean`** — Sharpened Markov density sandwich $1 - \frac{16}{25c} \le f(c) \le \frac{1}{2(1-c)}$ for $c \in (0, 1)$.
34. **`proofs/totient_mean_value_lower_sharpen_v2.lean`** — Sharpened `[21/40, 16/25]` mean-value sandwich $\frac{21}{40} N \le \sum_{n=1}^N \frac{\varphi(n)}{n} \le \frac{16}{25} N + 2$.
35. **`proofs/totient_markov_density_v3.lean`** — Sharpened Markov density sandwich $1 - \frac{16}{25c} \le f(c) \le \frac{19}{40(1-c)}$ for $c \in (0, 1)$.
36. **`proofs/totient_mean_value_sharpen_v3.lean`** — Sharpened `{2, 3, 5, 7}` inclusion-exclusion upper bound $\sum_{n=1}^N \frac{\varphi(n)}{n} \le \frac{768}{1225} N + 2$.
37. **`proofs/totient_markov_density_v4.lean`** — Sharpened Markov density sandwich $1 - \frac{768}{1225c} \le f(c) \le \frac{19}{40(1-c)}$ and `[21/40, 768/1225]` mean-value bracket.
38. **`proofs/dist_double_exp_lower_bound.lean`** — Explicit doubly-exponential lower bound $4^{-2^{\lceil 2/c \rceil}} \le f(c)$ for all $c \in (0, 1]$ and $\frac{1}{30} \le f(\frac{1}{2}) \le \frac{19}{20}$.
39. **`proofs/master_bridge_v4.lean`** — Full 39-module unified summary (`erdos_50_master_v4_summary`).
40. **`proofs/totient_mean_square_bounds.lean`** — Second-moment sandwich $\frac{441}{1600} N \le \sum_{n=1}^N \left(\frac{\varphi(n)}{n}\right)^2 \le \frac{55}{108} N + 2$ and quadratic Markov lower bound $1 - \frac{55}{108 c^2} \le f(c)$.
41. **`proofs/totient_mean_square_sharpen.lean`** — Sharpened `{2, 3, 5}` second-moment sandwich $\frac{441}{1600} N \le \sum_{n=1}^N \left(\frac{\varphi(n)}{n}\right)^2 \le \frac{319}{675} N + 2$ and $1 - \frac{319}{675 c^2} \le f(c)$.
42. **`proofs/totient_tail_variance_bounds.lean`** — Quadratic tail moment $\sum_{n=1}^N (1 - \frac{\varphi(n)}{n})^2 \le \frac{1141}{2700} N + 2$, empirical variance $\le \frac{8509}{43200} N + 2$, and $f(c) \le \frac{1141}{2700 (1-c)^2}$.
43. **`proofs/totient_third_moment_bounds.lean`** — Third-moment sandwich $\frac{9261}{64000} N \le \sum_{n=1}^N \left(\frac{\varphi(n)}{n}\right)^3 \le \frac{1457}{3750} N + 3$ and cubic Markov lower bound $1 - \frac{1457}{3750 c^3} \le f(c)$.
44. **`proofs/totient_reciprocal_sharpen.lean`** — Sharpened Landau-type reciprocal mean $\sum_{n=1}^N \frac{n}{\varphi(n)} \le \frac{7}{3} N$ (tightening $2 e^2 N \approx 14.78 N$) and $f(c) \le \frac{7}{3} c$.
45. **`proofs/totient_reciprocal_sq_sharpen.lean`** — Sharp second-moment reciprocal mean $\sum_{n=1}^N \left(\frac{n}{\varphi(n)}\right)^2 \le 7 N$ (31× tighter than $4 e^4 N \approx 218.4 N$) and $f(c) \le 7 c^2$.
46. **`proofs/totient_chebyshev_envelope.lean`** — Chebyshev concentration around $\frac{21}{40}$, unified 4-regime lower/upper envelopes, and concrete table ($f(\frac{1}{10}) \le 0.07$, $\frac{1}{30} \le f(\frac{1}{2}) \le \frac{19}{20}$, $f(\frac{9}{10}) \ge \frac{5107}{10935}$).
47. **`proofs/totient_reciprocal_cube_sharpen.lean`** — Sharp third-moment reciprocal mean $\sum_{n=1}^N \left(\frac{n}{\varphi(n)}\right)^3 \le 24 N$ (993× tighter than $8 e^8 N \approx 23848 N$) and $f(c) \le 24 c^3$.
48. **`proofs/totient_reciprocal_fourth_sharpen.lean`** — Sharp fourth-moment reciprocal mean $\sum_{n=1}^N \left(\frac{n}{\varphi(n)}\right)^4 \le 129 N$ ($>10^6\times$ tighter than $16 e^{16} N \approx 1.42 \times 10^8 N$) and $f(c) \le 129 c^4$.
49. **`proofs/master_bridge_v5.lean`** — Full 49-module unified summary (`erdos_50_master_v5_summary`).
50. **`proofs/totient_reciprocal_fifth_sharpen.lean`** — Sharp fifth-moment reciprocal mean $\sum_{n=1}^N \left(\frac{n}{\varphi(n)}\right)^5 \le 196 N$ ($>10^{13}\times$ tighter than $32 e^{32} N \approx 2.53 \times 10^{15} N$) and $f(c) \le 196 c^5$.
51. **`proofs/not_holder_at_one.lean`** — Proof that $f$ is not $\alpha$-Hölder continuous at $x = 1$ for any $\alpha > 0$.
52. **`proofs/not_holder_at_totient.lean`** — Proof that $f$ is nowhere locally $\alpha$-Hölder continuous on any open subinterval $(a, b) \subseteq [0, 1]$ for any $\alpha > 0$.
53. **`proofs/master_bridge_v6.lean`** — Full 53-module unified summary (`erdos_50_master_v6_summary`).

## Open Conjecture Status
The full Erdős Problem #50 ($\neg \exists x \in [0, 1],\ \exists y > 0,\ f'(x) = y$ for *all* $x \in [0, 1]$, including badly-approximable irrationals) remains an open \$250 problem. `proofs/sharpened_multi_totient.lean` isolates the exact remaining gap: proving `TwoSidedCollectiveMassSqHypothesis` on `IsReducedBadlyApproxSharp`.
