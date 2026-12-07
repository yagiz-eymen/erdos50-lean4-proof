import proofs.totient_markov_density_v3
import proofs.totient_mean_value_sharpen_v3

/-!
# Erdős Problem #50 (Target 36A): Sharpened Markov Density Sandwich (`768/1225` & `19/40`)

Using `sum_totient_div_le_768_1225` (`totient_mean_value_sharpen_v3.lean`),
tightens `dist_ge_markov_v2` (`totient_markov_density_v2.lean`) from
`1 - 16 / (25 * c) ≤ f c` to:
1. `dist_ge_markov_v3`: For all `c ∈ (0, 1]`, `1 - 768 / (1225 * c) ≤ f c`
   (nontrivial `> 0` for `c > 768/1225 ≈ 0.6269`).
2. `dist_markov_sandwich_v4`: For all `c ∈ (0, 1)`,
   `1 - 768 / (1225 * c) ≤ f c ∧ f c ≤ 19 / (40 * (1 - c))`.
3. `sum_totient_div_sandwich_v3`: `[21/40, 768/1225]` (`[0.525, 0.6269]`)
   mean-value bracket around `6 / π² ≈ 0.6079`.
-/

namespace Erdos50.TotientMarkovDensityV4

open Filter Set Finset Topology Erdos50 Erdos50.TotientMeanValueLowerSharpenV2
  Erdos50.TotientMeanValueSharpenV3 Erdos50.TotientMarkovDensityV3
open scoped Nat

private lemma mem_Iio_succ_iff_Icc_v4 {c : ℝ} {N n : ℕ} :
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

private lemma partialDensity_lt_eq_card_div_v4 (c : ℝ) (N : ℕ) :
    partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)).card : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  rw [partialDensity_univ_eq]
  have hset : {k : ℕ | (φ k : ℝ) < c * k} ∩ Set.Iio (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k) : Finset ℕ) : Set ℕ) := by
    ext n
    simpa [Finset.mem_coe] using (mem_Iio_succ_iff_Icc_v4 (c := c) (N := N) (n := n))
  rw [hset, Set.ncard_coe_finset]

/-- **Sharpened Markov Lower Bound v3**: For `c ∈ (0, 1]`,
`1 - 768 / (1225 * c) ≤ f c`. -/
theorem dist_ge_markov_v3 {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    1 - 768 / (1225 * c) ≤ f c := by
  have hc0 : 0 < c := hc.1
  have hc1 : c ≤ 1 := hc.2
  have h_lim : Tendsto (fun N : ℕ =>
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1))
      atTop (𝓝 (f c)) :=
    (hf c ⟨le_of_lt hc0, hc1⟩).comp (Filter.tendsto_add_atTop_nat 1)
  have h_lb_lim : Tendsto (fun N : ℕ =>
      (1 - 768 / (1225 * c)) - (1 - 768 / (1225 * c) + 2 / c) * ((1 : ℝ) / ((N : ℝ) + 1)))
      atTop (𝓝 (1 - 768 / (1225 * c))) := by
    have h0 : Tendsto (fun _ : ℕ => (1 - 768 / (1225 * c) + 2 / c)) atTop
        (𝓝 (1 - 768 / (1225 * c) + 2 / c)) := tendsto_const_nhds
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmul : Tendsto (fun N : ℕ => (1 - 768 / (1225 * c) + 2 / c) * ((1 : ℝ) / ((N : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using h0.mul h1
    have hc_const : Tendsto (fun _ : ℕ => (1 - 768 / (1225 * c))) atTop
        (𝓝 (1 - 768 / (1225 * c))) := tendsto_const_nhds
    simpa using hc_const.sub hmul
  have h_bound : ∀ N : ℕ,
      (1 - 768 / (1225 * c)) - (1 - 768 / (1225 * c) + 2 / c) * ((1 : ℝ) / ((N : ℝ) + 1)) ≤
        partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) := by
    intro N
    rw [partialDensity_lt_eq_card_div_v4]
    set A : Finset ℕ := (Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)
    set B : Finset ℕ := (Finset.Icc 1 N).filter (fun k => ¬ ((φ k : ℝ) < c * k))
    have h_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_filter] at hxA hxB
      exact hxB.2 hxA.2
    have h_union : A ∪ B = Finset.Icc 1 N := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      tauto
    have h_card_add : A.card + B.card = N := by
      rw [← Finset.card_union_of_disjoint h_disj, h_union, Nat.card_Icc]
      omega
    have h_B_mul : (B.card : ℝ) * c ≤ ∑ n ∈ B, (φ n : ℝ) / (n : ℝ) := by
      have h_le : ∑ _n ∈ B, c ≤ ∑ n ∈ B, (φ n : ℝ) / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [B, Finset.mem_filter, Finset.mem_Icc, not_lt] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1.1
        exact (le_div_iff₀ hn_pos).mpr hn.2
      calc (B.card : ℝ) * c
          = ∑ _n ∈ B, c := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ B, (φ n : ℝ) / (n : ℝ) := h_le
    have h_B_sum : ∑ n ∈ B, (φ n : ℝ) / (n : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n _ _
      positivity
    have h_ub := sum_totient_div_le_768_1225 N
    have h_B_le : (B.card : ℝ) ≤ ((768 / 1225 : ℝ) * (N : ℝ) + 2) / c :=
      (le_div_iff₀ hc0).mpr (h_B_mul.trans (h_B_sum.trans h_ub))
    have h_A_eq : (A.card : ℝ) = (N : ℝ) - (B.card : ℝ) := by
      have h_cast : (A.card : ℝ) + (B.card : ℝ) = (N : ℝ) := by exact_mod_cast h_card_add
      linarith
    have h_A_ge : (N : ℝ) - ((768 / 1225 : ℝ) * (N : ℝ) + 2) / c ≤ (A.card : ℝ) := by linarith
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have h_div_ge : ((N : ℝ) - ((768 / 1225 : ℝ) * (N : ℝ) + 2) / c) / ((N + 1 : ℕ) : ℝ) ≤
        (A.card : ℝ) / ((N + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right h_A_ge (le_of_lt hN1_pos)
    have h_id : (1 - 768 / (1225 * c)) -
        (1 - 768 / (1225 * c) + 2 / c) * ((1 : ℝ) / ((N : ℝ) + 1)) =
        ((N : ℝ) - ((768 / 1225 : ℝ) * (N : ℝ) + 2) / c) / ((N + 1 : ℕ) : ℝ) := by
      have hc_ne : c ≠ 0 := ne_of_gt hc0
      have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    linarith
  exact le_of_tendsto_of_tendsto h_lb_lim h_lim (Eventually.of_forall h_bound)

/-- **Sharpened Markov Density Sandwich v4**: For `c ∈ (0, 1)`,
`1 - 768 / (1225 * c) ≤ f c ≤ 19 / (40 * (1 - c))`. -/
theorem dist_markov_sandwich_v4 {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    1 - 768 / (1225 * c) ≤ f c ∧ f c ≤ 19 / (40 * (1 - c)) :=
  ⟨dist_ge_markov_v3 hf ⟨hc.1, le_of_lt hc.2⟩, dist_le_markov_v2 hf ⟨le_of_lt hc.1, hc.2⟩⟩

/-- **Sharpened Mean-Value Sandwich v3 (`[21/40, 768/1225]`)**:
`(21 / 40 : ℝ) * N ≤ ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / n ≤ (768 / 1225 : ℝ) * N + 2`. -/
theorem sum_totient_div_sandwich_v3 (N : ℕ) :
    (21 / 40 : ℝ) * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ∧
      ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ≤ (768 / 1225 : ℝ) * (N : ℝ) + 2 :=
  ⟨sum_totient_div_ge_twenty_one_fortieths N, sum_totient_div_le_768_1225 N⟩

end Erdos50.TotientMarkovDensityV4
