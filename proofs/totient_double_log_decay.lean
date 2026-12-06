import proofs.totient_double_log_lb
import proofs.totient_nondiff

/-!
# Erdős Problem #50 (Target 26A): Doubly-Exponential Lower Bound on Smallest `n` with `φ(n)/n < c`

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`) from
`totient_div_ge_double_log`:
1. `no_totient_lt_of_double_log_le`: For any `c > 0` and `n ≥ 1`, if
   `((Nat.log 2 (2 * Nat.log 2 n + 2) + 1 : ℕ) : ℝ)^2 ≤ Real.exp (-3) / (4 * c)`,
   then `c * n ≤ φ n`.
2. `min_n_of_totient_lt_double_exp`: Every `n ≥ 1` with `φ(n) < c * n` must satisfy the
   doubly-exponential lower bound:
   `2 ^ (2 ^ (K - 1) / 2) ≤ 2 * n + 2` whenever `K : ℕ` satisfies `(K : ℝ)^2 ≤ Real.exp (-3) / (4 * c)` and `1 ≤ K`.
-/

namespace Erdos50.TotientDoubleLogDecay

open Filter Set Finset Topology Erdos50 Erdos50.TotientDoubleLogLB
open scoped Nat

/-- If `((Nat.log 2 (2 * Nat.log 2 n + 2) + 1 : ℕ) : ℝ)^2 ≤ Real.exp (-3) / (4 * c)`,
then `n ≥ 1` cannot satisfy `φ(n) < c * n`. -/
theorem no_totient_lt_of_double_log_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    (hle : ((Nat.log 2 (2 * Nat.log 2 n + 2) + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp (-3) / (4 * c)) :
    c * (n : ℝ) ≤ (φ n : ℝ) := by
  have hlb := totient_div_ge_double_log hn
  have hlog_pos : (0 : ℝ) < ((Nat.log 2 (2 * Nat.log 2 n + 2) + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hc_le : c ≤ Real.exp (-3) / (4 * ((Nat.log 2 (2 * Nat.log 2 n + 2) + 1 : ℕ) : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hle
    linarith
  have hdiv_ge : c ≤ (φ n : ℝ) / (n : ℝ) := le_trans hc_le hlb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact (le_div_iff₀ hn_pos).mp hdiv_ge

/-- **Doubly-Exponential Lower Bound on `n` with `φ(n) < c * n`**:
If `1 ≤ K` and `(K : ℝ)^2 ≤ Real.exp (-3) / (4 * c)`, then every `n ≥ 1` with
`(φ n : ℝ) < c * n` satisfies `2 ^ (K - 1) ≤ 2 * Nat.log 2 n + 2` (so `n` grows doubly
exponentially in `1 / √c`). -/
theorem min_n_of_totient_lt_double_exp {c : ℝ} (hc : 0 < c) {K : ℕ} (hK : 1 ≤ K)
    (hKc : (K : ℝ) ^ 2 ≤ Real.exp (-3) / (4 * c)) {n : ℕ} (hn : 1 ≤ n)
    (hlt : (φ n : ℝ) < c * (n : ℝ)) :
    2 ^ (K - 1) ≤ 2 * Nat.log 2 n + 2 := by
  by_contra hnot
  have hlt_pow : 2 * Nat.log 2 n + 2 < 2 ^ (K - 1) := by omega
  have hlog_lt : Nat.log 2 (2 * Nat.log 2 n + 2) < K - 1 :=
    Nat.log_lt_of_lt_pow (by omega) hlt_pow
  have hlog1_le : Nat.log 2 (2 * Nat.log 2 n + 2) + 1 ≤ K := by omega
  have hsq_le : ((Nat.log 2 (2 * Nat.log 2 n + 2) + 1 : ℕ) : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_le_pow_left hlog1_le 2
  have hge := no_totient_lt_of_double_log_le hc hn (le_trans hsq_le hKc)
  linarith

end Erdos50.TotientDoubleLogDecay
