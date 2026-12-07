import proofs.totient_markov_density_v2
import proofs.totient_mean_value_lower_sharpen_v2

/-!
# Erdős Problem #50 (Target 34A): Sharpened Markov Density Sandwich (`19/40` Upper & `16/25` Lower)

Using `sum_one_sub_totient_div_le_nineteen_fortieths` (`totient_mean_value_lower_sharpen_v2.lean`),
tightens `dist_le_markov` (`totient_markov_density_bounds.lean`) from
`f c ≤ 1 / (2 * (1 - c))` to:
1. `dist_le_markov_v2`: For all `c ∈ [0, 1)`, `f c ≤ 19 / (40 * (1 - c))`
   (nontrivial `< 1` for `c < 21/40 = 0.525`).
2. `dist_markov_sandwich_v3`: For all `c ∈ (0, 1)`,
   `1 - 16 / (25 * c) ≤ f c ∧ f c ≤ 19 / (40 * (1 - c))`.
-/

namespace Erdos50.TotientMarkovDensityV3

open Filter Set Finset Topology Erdos50 Erdos50.TotientMeanValueLowerSharpenV2
  Erdos50.TotientMarkovDensityV2
open scoped Nat

private lemma mem_Iio_succ_iff_Icc_v3 {c : ℝ} {N n : ℕ} :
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

private lemma partialDensity_lt_eq_card_div_v3 (c : ℝ) (N : ℕ) :
    partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)).card : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  rw [partialDensity_univ_eq]
  have hset : {k : ℕ | (φ k : ℝ) < c * k} ∩ Set.Iio (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k) : Finset ℕ) : Set ℕ) := by
    ext n
    simpa [Finset.mem_coe] using (mem_Iio_succ_iff_Icc_v3 (c := c) (N := N) (n := n))
  rw [hset, Set.ncard_coe_finset]

/-- **Sharpened Markov Upper Bound on `f(c)`**: For `c ∈ [0, 1)`,
`f c ≤ 19 / (40 * (1 - c))`. -/
theorem dist_le_markov_v2 {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    f c ≤ 19 / (40 * (1 - c)) := by
  have hc0 : 0 ≤ c := hc.1
  have hc1 : c < 1 := hc.2
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have h_lim : Tendsto (fun N : ℕ =>
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1))
      atTop (𝓝 (f c)) :=
    (hf c ⟨hc0, le_of_lt hc1⟩).comp (Filter.tendsto_add_atTop_nat 1)
  have h_bound : ∀ N : ℕ,
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) ≤ 19 / (40 * (1 - c)) := by
    intro N
    rw [partialDensity_lt_eq_card_div_v3]
    set A : Finset ℕ := (Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)
    have h_card_mul : (A.card : ℝ) * (1 - c) ≤
        ∑ n ∈ A, (1 - (φ n : ℝ) / (n : ℝ)) := by
      have h_le : ∑ _n ∈ A, (1 - c) ≤ ∑ n ∈ A, (1 - (φ n : ℝ) / (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [A, Finset.mem_filter, Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1.1
        have h_div : (φ n : ℝ) / (n : ℝ) < c := (div_lt_iff₀ hn_pos).mpr hn.2
        linarith
      calc (A.card : ℝ) * (1 - c)
          = ∑ _n ∈ A, (1 - c) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ A, (1 - (φ n : ℝ) / (n : ℝ)) := h_le
    have h_sum_sub : ∑ n ∈ A, (1 - (φ n : ℝ) / (n : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 N, (1 - (φ n : ℝ) / (n : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n hn _
      simp only [Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1
      have h_le : (φ n : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact_mod_cast Nat.totient_le n
      linarith
    have h_tail := sum_one_sub_totient_div_le_nineteen_fortieths N
    have h_A_le : (A.card : ℝ) ≤ ((19 / 40 : ℝ) * (N : ℝ)) / (1 - c) :=
      (le_div_iff₀ h1c).mpr (h_card_mul.trans (h_sum_sub.trans h_tail))
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    calc (A.card : ℝ) / ((N + 1 : ℕ) : ℝ)
        ≤ (((19 / 40 : ℝ) * (N : ℝ)) / (1 - c)) / ((N + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h_A_le (le_of_lt hN1_pos)
      _ = ((N : ℝ) / ((N : ℝ) + 1)) * (19 / (40 * (1 - c))) := by
          have h1c_ne : 1 - c ≠ 0 := ne_of_gt h1c
          push_cast; field_simp
      _ ≤ 1 * (19 / (40 * (1 - c))) := by
          apply mul_le_mul_of_nonneg_right
          · rw [div_le_one (by positivity)]; linarith
          · positivity
      _ = 19 / (40 * (1 - c)) := one_mul _
  exact le_of_tendsto h_lim (Eventually.of_forall h_bound)

/-- **Sharpened Markov Density Sandwich v3**: For `c ∈ (0, 1)`,
`1 - 16 / (25 * c) ≤ f c ≤ 19 / (40 * (1 - c))`. -/
theorem dist_markov_sandwich_v3 {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    1 - 16 / (25 * c) ≤ f c ∧ f c ≤ 19 / (40 * (1 - c)) :=
  ⟨dist_ge_markov_v2 hf ⟨hc.1, le_of_lt hc.2⟩, dist_le_markov_v2 hf ⟨le_of_lt hc.1, hc.2⟩⟩

end Erdos50.TotientMarkovDensityV3
