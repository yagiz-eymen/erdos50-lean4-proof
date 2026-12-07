import proofs.dist_double_exp_lower_bound
import proofs.totient_third_moment_bounds
import proofs.totient_reciprocal_sq_sharpen

/-!
# Erdős Problem #50 (Target 46A): Chebyshev Concentration & Global Analytic Envelope on `f(c)`

Combines all moment, tail, variance, and primorial bounds (`master_bridge_v4`,
`totient_mean_square_sharpen`, `totient_tail_variance_bounds`,
`totient_third_moment_bounds`, `totient_reciprocal_sharpen`,
`totient_reciprocal_sq_sharpen`) into:
1. `dist_le_chebyshev_mean`: Chebyshev concentration around `21/40`:
   for `c ∈ [0, 21/40)`, `f c ≤ 8509 / (43200 * (21 / 40 - c) ^ 2)`.
2. `dist_global_lower_envelope`: Unified 4-regime lower envelope on `(0, 1]`.
3. `dist_global_upper_envelope`: Unified 4-regime upper envelope on `[0, 1)`.
4. `dist_concrete_table`: Explicit numerical bounds at `c = 1/10`, `1/2`, `9/10`.
-/

namespace Erdos50.TotientChebyshevEnvelope

open Filter Set Finset Topology Erdos50
  Erdos50.TotientMarkovDensityV3 Erdos50.TotientMarkovDensityV4
  Erdos50.DistDoubleExpLowerBound Erdos50.TotientMeanSquareSharpen
  Erdos50.TotientTailVarianceBounds Erdos50.TotientThirdMomentBounds
  Erdos50.TotientReciprocalSharpen Erdos50.TotientReciprocalSqSharpen
open scoped Nat

private lemma mem_Iio_succ_iff_Icc_env {c : ℝ} {N n : ℕ} :
    n ∈ {k : ℕ | (φ k : ℝ) < c * k} ∩ Set.Iio (N + 1) ↔
      n ∈ (Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k) := by
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio,
    Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hk, hlt⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hk
    exact ⟨⟨Nat.pos_of_ne_zero hn0, Nat.lt_succ_iff.mp hlt⟩, hk⟩
  · rintro ⟨⟨_, hle⟩, hk⟩
    exact ⟨hk, Nat.lt_succ_iff.mpr hle⟩

private lemma partialDensity_lt_eq_card_div_env (c : ℝ) (N : ℕ) :
    partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)).card : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  rw [partialDensity_univ_eq]
  have hset : {k : ℕ | (φ k : ℝ) < c * k} ∩ Set.Iio (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k) : Finset ℕ) : Set ℕ) := by
    ext n
    simpa [Finset.mem_coe] using (mem_Iio_succ_iff_Icc_env (c := c) (N := N) (n := n))
  rw [hset, Set.ncard_coe_finset]

/-- **Chebyshev Concentration Bound around `21/40`**:
For all `c ∈ [0, 21/40)`, `f c ≤ 8509 / (43200 * (21 / 40 - c) ^ 2)`. -/
theorem dist_le_chebyshev_mean {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc0 : 0 ≤ c) (hc_lt : c < 21 / 40) :
    f c ≤ 8509 / (43200 * (21 / 40 - c) ^ 2) := by
  have hc1 : c ≤ 1 := by linarith
  have h_delta : 0 < 21 / 40 - c := sub_pos.mpr hc_lt
  have h_delta2 : 0 < (21 / 40 - c) ^ 2 := sq_pos_of_pos h_delta
  have h_lim : Tendsto (fun N : ℕ =>
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1))
      atTop (𝓝 (f c)) :=
    (hf c ⟨hc0, hc1⟩).comp (Filter.tendsto_add_atTop_nat 1)
  have h_ub_lim : Tendsto (fun N : ℕ =>
      8509 / (43200 * (21 / 40 - c) ^ 2) +
        (2 / (21 / 40 - c) ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)))
      atTop (𝓝 (8509 / (43200 * (21 / 40 - c) ^ 2))) := by
    have h0 : Tendsto (fun _ : ℕ => (2 / (21 / 40 - c) ^ 2)) atTop
        (𝓝 (2 / (21 / 40 - c) ^ 2)) := tendsto_const_nhds
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmul : Tendsto (fun N : ℕ =>
        (2 / (21 / 40 - c) ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using h0.mul h1
    have hc_const : Tendsto (fun _ : ℕ => (8509 / (43200 * (21 / 40 - c) ^ 2))) atTop
        (𝓝 (8509 / (43200 * (21 / 40 - c) ^ 2))) := tendsto_const_nhds
    simpa using hc_const.add hmul
  have h_bound : ∀ N : ℕ,
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) ≤
        8509 / (43200 * (21 / 40 - c) ^ 2) +
          (2 / (21 / 40 - c) ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)) := by
    intro N
    rw [partialDensity_lt_eq_card_div_env]
    set A : Finset ℕ := (Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)
    have h_card_mul : (A.card : ℝ) * (21 / 40 - c) ^ 2 ≤
        ∑ n ∈ A, ((φ n : ℝ) / (n : ℝ) - 21 / 40) ^ 2 := by
      have h_le : ∑ _n ∈ A, (21 / 40 - c) ^ 2 ≤
          ∑ n ∈ A, ((φ n : ℝ) / (n : ℝ) - 21 / 40) ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [A, Finset.mem_filter, Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1.1
        have h_div : (φ n : ℝ) / (n : ℝ) < c := (div_lt_iff₀ hn_pos).mpr hn.2
        have h_sub : 21 / 40 - c ≤ 21 / 40 - (φ n : ℝ) / (n : ℝ) := by linarith
        have h_sq := pow_le_pow_left₀ (le_of_lt h_delta) h_sub 2
        linarith [show (21 / 40 - (φ n : ℝ) / (n : ℝ)) ^ 2 =
          ((φ n : ℝ) / (n : ℝ) - 21 / 40) ^ 2 by ring]
      calc (A.card : ℝ) * (21 / 40 - c) ^ 2
          = ∑ _n ∈ A, (21 / 40 - c) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ A, ((φ n : ℝ) / (n : ℝ) - 21 / 40) ^ 2 := h_le
    have h_sum_sub : ∑ n ∈ A, ((φ n : ℝ) / (n : ℝ) - 21 / 40) ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ) - 21 / 40) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n _ _
      exact sq_nonneg _
    have h_var := sum_totient_div_variance_le N
    have h_A_le : (A.card : ℝ) ≤
        ((8509 / 43200 : ℝ) * (N : ℝ) + 2) / (21 / 40 - c) ^ 2 :=
      (le_div_iff₀ h_delta2).mpr (h_card_mul.trans (h_sum_sub.trans h_var))
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    calc (A.card : ℝ) / ((N + 1 : ℕ) : ℝ)
        ≤ (((8509 / 43200 : ℝ) * (N : ℝ) + 2) / (21 / 40 - c) ^ 2) / ((N + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h_A_le (le_of_lt hN1_pos)
      _ = ((N : ℝ) / ((N : ℝ) + 1)) * (8509 / (43200 * (21 / 40 - c) ^ 2)) +
            (2 / (21 / 40 - c) ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)) := by
          have hd_ne : (21 / 40 - c) ^ 2 ≠ 0 := ne_of_gt h_delta2
          have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
          push_cast; field_simp
      _ ≤ 1 * (8509 / (43200 * (21 / 40 - c) ^ 2)) +
            (2 / (21 / 40 - c) ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)) := by
          apply add_le_add _ le_rfl
          apply mul_le_mul_of_nonneg_right
          · rw [div_le_one (by positivity)]; linarith
          · positivity
      _ = 8509 / (43200 * (21 / 40 - c) ^ 2) +
            (2 / (21 / 40 - c) ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)) := by rw [one_mul]
  exact le_of_tendsto_of_tendsto h_lim h_ub_lim (Eventually.of_forall h_bound)

/-- **Unified 4-Regime Lower Envelope on `f(c)` for all `c ∈ (0, 1]`**:
Combines the doubly-exponential primorial bound with the 1st, 2nd, and 3rd moment Markov bounds. -/
theorem dist_global_lower_envelope {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    max (1 / (4 : ℝ) ^ (2 ^ Nat.ceil (2 / c)))
      (max (1 - 768 / (1225 * c))
        (max (1 - 319 / (675 * c ^ 2)) (1 - 1457 / (3750 * c ^ 3)))) ≤ f c := by
  refine max_le (dist_ge_double_exp_inv hf hc) ?_
  refine max_le (dist_ge_markov_v3 hf hc) ?_
  exact max_le (dist_ge_markov_sq_v2 hf hc) (dist_ge_markov_cube hf hc)

/-- **Unified 4-Regime Upper Envelope on `f(c)` for all `c ∈ [0, 1)`**:
Combines the `k = 1, 2` reciprocal moment bounds with the linear and quadratic tail Markov bounds. -/
theorem dist_global_upper_envelope {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    f c ≤ min ((7 / 3 : ℝ) * c)
      (min (7 * c ^ 2)
        (min (19 / (40 * (1 - c))) (1141 / (2700 * (1 - c) ^ 2)))) := by
  have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.1, le_of_lt hc.2⟩
  refine le_min (dist_le_seven_thirds_mul hf hc_Icc) ?_
  refine le_min (dist_le_seven_mul_sq hf hc_Icc) ?_
  exact le_min (dist_le_markov_v2 hf hc) (dist_le_markov_sq hf hc)

/-- **Concrete Numerical Brackets** at `c = 1/10`, `1/2`, and `9/10`:
- `f (1 / 10) ≤ 7 / 100` (`0.07`);
- `1 / 30 ≤ f (1 / 2) ≤ 19 / 20`;
- `5107 / 10935 ≤ f (9 / 10)` (`≈ 0.46703`). -/
theorem dist_concrete_table {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    f (1 / 10) ≤ 7 / 100 ∧
      ((1 / 30 : ℝ) ≤ f (1 / 2) ∧ f (1 / 2) ≤ (19 / 20 : ℝ)) ∧
      (5107 / 10935 : ℝ) ≤ f (9 / 10) := by
  refine ⟨?_, dist_half_explicit_bracket hf, ?_⟩
  · have h1 := dist_le_seven_mul_sq hf (c := 1 / 10) (by norm_num)
    norm_num at h1
    exact h1
  · have h2 := dist_ge_markov_cube hf (c := 9 / 10) (by norm_num)
    norm_num at h2
    exact h2

end Erdos50.TotientChebyshevEnvelope
