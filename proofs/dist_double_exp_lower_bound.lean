import proofs.boundary_continuity
import proofs.mertens_exponent
import proofs.totient_markov_density_v4

/-!
# Erdős Problem #50 (Target 37A): Doubly-Exponential Lower Bound on `f(c)`

Combines `primorial_totient_upper_bound`, `dist_ge_inv_of_totient` (`boundary_continuity.lean`),
and `primorial_le_four_pow` (`mertens_exponent.lean`) to prove an explicit unconditional
doubly-exponential lower bound on `f(c)` for every `c ∈ (0, 1]`, matching the
doubly-exponential decay of the smallest witness `n` with `φ(n)/n < c`
(`totient_double_log_decay.lean`):

1. `dist_ge_double_exp_inv`: For all `c ∈ (0, 1]`,
   `1 / (4 : ℝ) ^ (2 ^ Nat.ceil (2 / c)) ≤ f c`.
2. `dist_half_explicit_bracket`: Concrete explicit bracket at `c = 1/2`:
   `(1 / 30 : ℝ) ≤ f (1 / 2) ∧ f (1 / 2) ≤ (19 / 20 : ℝ)`.
-/

namespace Erdos50.DistDoubleExpLowerBound

open Filter Set Finset Topology Erdos50 Erdos50.BoundaryContinuity
  Erdos50.MertensExponent Erdos50.TotientMarkovDensityV3
open scoped Nat

private lemma primorialUpTo_pos_local (M : ℕ) : 0 < primorialUpTo M := by
  unfold primorialUpTo
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

/-- **Explicit Doubly-Exponential Lower Bound on `f(c)`**:
For every `c ∈ (0, 1]`, `1 / (4 : ℝ) ^ (2 ^ Nat.ceil (2 / c)) ≤ f c`. -/
theorem dist_ge_double_exp_inv {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    1 / (4 : ℝ) ^ (2 ^ Nat.ceil (2 / c)) ≤ f c := by
  have hc0 : 0 < c := hc.1
  have hc1 : c ≤ 1 := hc.2
  set k : ℕ := Nat.ceil (2 / c)
  set M : ℕ := 2 ^ k
  have hM : 1 ≤ M := Nat.one_le_two_pow
  have h_log : Nat.log 2 M = k := Nat.log_pow (by decide : 1 < 2) k
  have h_prim_ub := primorial_totient_upper_bound hM
  rw [h_log] at h_prim_ub
  have hk_ge : 2 / c ≤ (k : ℝ) := Nat.le_ceil (2 / c)
  have h_denom_pos : (0 : ℝ) < 1 + (k : ℝ) / 2 := by positivity
  have h_mul_gt : 1 < c * (1 + (k : ℝ) / 2) := by
    have h_ck : 2 ≤ c * (k : ℝ) := by
      calc (2 : ℝ) = c * (2 / c) := by field_simp
        _ ≤ c * (k : ℝ) := mul_le_mul_of_nonneg_left hk_ge (le_of_lt hc0)
    linarith
  have h_inv_lt_c : 1 / (1 + (k : ℝ) / 2) < c :=
    (div_lt_iff₀ h_denom_pos).mpr (by linarith)
  set W : ℕ := primorialUpTo M
  have hW_pos : 0 < W := primorialUpTo_pos_local M
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have h_ratio_lt : (φ W : ℝ) / (W : ℝ) < c :=
    lt_of_le_of_lt h_prim_ub h_inv_lt_c
  have h_ratio_mem : (φ W : ℝ) / (W : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hW_posR]
    exact_mod_cast Nat.totient_le W
  have h_mono : f ((φ W : ℝ) / (W : ℝ)) ≤ f c :=
    (dist_mono hf) h_ratio_mem ⟨le_of_lt hc0, hc1⟩ (le_of_lt h_ratio_lt)
  have h_ge_inv : 1 / (W : ℝ) ≤ f ((φ W : ℝ) / (W : ℝ)) :=
    dist_ge_inv_of_totient hf hW_pos
  have hW_le : (W : ℝ) ≤ (4 : ℝ) ^ M := by
    exact_mod_cast primorial_le_four_pow M
  have h_inv_le : 1 / (4 : ℝ) ^ M ≤ 1 / (W : ℝ) :=
    one_div_le_one_div_of_le hW_posR hW_le
  exact h_inv_le.trans (h_ge_inv.trans h_mono)

/-- **Concrete Explicit Bracket at `c = 1/2`**:
`(1 / 30 : ℝ) ≤ f (1 / 2) ∧ f (1 / 2) ≤ (19 / 20 : ℝ)`. -/
theorem dist_half_explicit_bracket {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    (1 / 30 : ℝ) ≤ f (1 / 2) ∧ f (1 / 2) ≤ (19 / 20 : ℝ) := by
  constructor
  · have h_tot30 : φ 30 = 8 := by decide
    have h_ratio : (φ 30 : ℝ) / (30 : ℝ) ≤ 1 / 2 := by
      rw [h_tot30]; norm_num
    have h_mem30 : (φ 30 : ℝ) / (30 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      rw [h_tot30]; norm_num
    have h_mono : f ((φ 30 : ℝ) / (30 : ℝ)) ≤ f (1 / 2) :=
      (dist_mono hf) h_mem30 (by norm_num) h_ratio
    have h_inv := dist_ge_inv_of_totient hf (by decide : 1 ≤ 30)
    linarith [h_inv, h_mono]
  · have h_ub := dist_le_markov_v2 hf (c := 1 / 2) (by norm_num)
    norm_num at h_ub
    exact h_ub

end Erdos50.DistDoubleExpLowerBound
