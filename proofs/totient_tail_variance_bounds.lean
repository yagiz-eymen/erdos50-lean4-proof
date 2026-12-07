import proofs.totient_mean_square_sharpen

/-!
# Erdős Problem #50 (Target 41A): Quadratic Tail Moment, Empirical Variance & Upper Markov Bound

Combines the `[21/40, 768/1225]` first-moment bound (`totient_mean_value_lower_sharpen_v2.lean`)
and the `[441/1600, 319/675]` second-moment bound (`totient_mean_square_sharpen.lean`) to prove:
1. `sum_one_sub_totient_div_sq_le`:
   `∑ n ∈ Finset.Icc 1 N, (1 - (φ n : ℝ) / n) ^ 2 ≤ (1141 / 2700 : ℝ) * N + 2`.
2. `sum_totient_div_variance_le`:
   `∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / n - 21 / 40) ^ 2 ≤ (8509 / 43200 : ℝ) * N + 2`.
3. `dist_le_markov_sq`: For all `c ∈ [0, 1)`, `f c ≤ 1141 / (2700 * (1 - c) ^ 2)`
   (sharper than `19 / (40 * (1 - c))` for `c < 283/2565 ≈ 0.1103`).
-/

namespace Erdos50.TotientTailVarianceBounds

open Filter Set Finset Topology Erdos50 Erdos50.TotientMeanValueLowerSharpenV2
  Erdos50.TotientMeanSquareSharpen
open scoped Nat

/-- **Quadratic Tail-Moment Upper Bound (`1141/2700 ≈ 0.4226`)**:
`∑ n ∈ Finset.Icc 1 N, (1 - (φ n : ℝ) / n) ^ 2 ≤ (1141 / 2700 : ℝ) * N + 2`. -/
theorem sum_one_sub_totient_div_sq_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 - (φ n : ℝ) / (n : ℝ)) ^ 2 ≤ (1141 / 2700 : ℝ) * (N : ℝ) + 2 := by
  have h_expand :
      ∑ n ∈ Finset.Icc 1 N, (1 - (φ n : ℝ) / (n : ℝ)) ^ 2 =
      (N : ℝ) - 2 * ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) +
        ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 2 := by
    have h_pt : ∀ n : ℕ, (1 - (φ n : ℝ) / (n : ℝ)) ^ 2 =
        1 - 2 * ((φ n : ℝ) / (n : ℝ)) + ((φ n : ℝ) / (n : ℝ)) ^ 2 := fun n => by ring
    simp_rw [h_pt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - 1 = N)
    rw [hcard]
  have h1 := sum_totient_div_ge_twenty_one_fortieths N
  have h2 := sum_totient_div_sq_le_319_675 N
  linarith

/-- **Empirical Variance Upper Bound around `21/40` (`8509/43200 ≈ 0.1970`)**:
`∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / n - 21 / 40) ^ 2 ≤ (8509 / 43200 : ℝ) * N + 2`. -/
theorem sum_totient_div_variance_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ) - 21 / 40) ^ 2 ≤
      (8509 / 43200 : ℝ) * (N : ℝ) + 2 := by
  have h_expand :
      ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ) - 21 / 40) ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 2 -
        (21 / 20 : ℝ) * ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) +
        (441 / 1600 : ℝ) * (N : ℝ) := by
    have h_pt : ∀ n : ℕ, ((φ n : ℝ) / (n : ℝ) - 21 / 40) ^ 2 =
        ((φ n : ℝ) / (n : ℝ)) ^ 2 - (21 / 20 : ℝ) * ((φ n : ℝ) / (n : ℝ)) +
          (441 / 1600 : ℝ) := fun n => by ring
    simp_rw [h_pt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - 1 = N)
    rw [hcard]
    ring
  have h1 := sum_totient_div_ge_twenty_one_fortieths N
  have h2 := sum_totient_div_sq_le_319_675 N
  linarith

private lemma mem_Iio_succ_iff_Icc_tail {c : ℝ} {N n : ℕ} :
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

private lemma partialDensity_lt_eq_card_div_tail (c : ℝ) (N : ℕ) :
    partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)).card : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  rw [partialDensity_univ_eq]
  have hset : {k : ℕ | (φ k : ℝ) < c * k} ∩ Set.Iio (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k) : Finset ℕ) : Set ℕ) := by
    ext n
    simpa [Finset.mem_coe] using (mem_Iio_succ_iff_Icc_tail (c := c) (N := N) (n := n))
  rw [hset, Set.ncard_coe_finset]

/-- **Quadratic Tail Markov Upper Bound on `f(c)`**:
For all `c ∈ [0, 1)`, `f c ≤ 1141 / (2700 * (1 - c) ^ 2)`. -/
theorem dist_le_markov_sq {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    f c ≤ 1141 / (2700 * (1 - c) ^ 2) := by
  have hc0 : 0 ≤ c := hc.1
  have hc1 : c < 1 := hc.2
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have h1c2 : 0 < (1 - c) ^ 2 := sq_pos_of_pos h1c
  have h_lim : Tendsto (fun N : ℕ =>
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1))
      atTop (𝓝 (f c)) :=
    (hf c ⟨hc0, le_of_lt hc1⟩).comp (Filter.tendsto_add_atTop_nat 1)
  have h_ub_lim : Tendsto (fun N : ℕ =>
      1141 / (2700 * (1 - c) ^ 2) + (2 / (1 - c) ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)))
      atTop (𝓝 (1141 / (2700 * (1 - c) ^ 2))) := by
    have h0 : Tendsto (fun _ : ℕ => (2 / (1 - c) ^ 2)) atTop (𝓝 (2 / (1 - c) ^ 2)) :=
      tendsto_const_nhds
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmul : Tendsto (fun N : ℕ => (2 / (1 - c) ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using h0.mul h1
    have hc_const : Tendsto (fun _ : ℕ => (1141 / (2700 * (1 - c) ^ 2))) atTop
        (𝓝 (1141 / (2700 * (1 - c) ^ 2))) := tendsto_const_nhds
    simpa using hc_const.add hmul
  have h_bound : ∀ N : ℕ,
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) ≤
        1141 / (2700 * (1 - c) ^ 2) + (2 / (1 - c) ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)) := by
    intro N
    rw [partialDensity_lt_eq_card_div_tail]
    set A : Finset ℕ := (Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)
    have h_card_mul : (A.card : ℝ) * (1 - c) ^ 2 ≤
        ∑ n ∈ A, (1 - (φ n : ℝ) / (n : ℝ)) ^ 2 := by
      have h_le : ∑ _n ∈ A, (1 - c) ^ 2 ≤ ∑ n ∈ A, (1 - (φ n : ℝ) / (n : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [A, Finset.mem_filter, Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1.1
        have h_div : (φ n : ℝ) / (n : ℝ) < c := (div_lt_iff₀ hn_pos).mpr hn.2
        exact sq_le_sq' (by linarith) (by linarith)
      calc (A.card : ℝ) * (1 - c) ^ 2
          = ∑ _n ∈ A, (1 - c) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ A, (1 - (φ n : ℝ) / (n : ℝ)) ^ 2 := h_le
    have h_sum_sub : ∑ n ∈ A, (1 - (φ n : ℝ) / (n : ℝ)) ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 N, (1 - (φ n : ℝ) / (n : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n _ _
      exact sq_nonneg _
    have h_tail := sum_one_sub_totient_div_sq_le N
    have h_A_le : (A.card : ℝ) ≤ ((1141 / 2700 : ℝ) * (N : ℝ) + 2) / (1 - c) ^ 2 :=
      (le_div_iff₀ h1c2).mpr (h_card_mul.trans (h_sum_sub.trans h_tail))
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    calc (A.card : ℝ) / ((N + 1 : ℕ) : ℝ)
        ≤ (((1141 / 2700 : ℝ) * (N : ℝ) + 2) / (1 - c) ^ 2) / ((N + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h_A_le (le_of_lt hN1_pos)
      _ = ((N : ℝ) / ((N : ℝ) + 1)) * (1141 / (2700 * (1 - c) ^ 2)) +
            (2 / (1 - c) ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)) := by
          have h1c_ne : (1 - c) ^ 2 ≠ 0 := ne_of_gt h1c2
          have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
          push_cast; field_simp; ring
      _ ≤ 1 * (1141 / (2700 * (1 - c) ^ 2)) +
            (2 / (1 - c) ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)) := by
          apply add_le_add_right
          apply mul_le_mul_of_nonneg_right
          · rw [div_le_one (by positivity)]; linarith
          · positivity
      _ = 1141 / (2700 * (1 - c) ^ 2) +
            (2 / (1 - c) ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)) := by rw [one_mul]
  exact le_of_tendsto_of_tendsto h_lim h_ub_lim (Eventually.of_forall h_bound)

end Erdos50.TotientTailVarianceBounds
