import proofs.totient_mean_value_lower_sharpen

/-!
# Erdős Problem #50 (Target 30A): Explicit Markov Density Bounds on `f(c)`

Using the sharpened mean-value sandwich
`(1/2) * N ≤ ∑_{n=1}^N φ(n)/n ≤ (2/3) * N + 1` (`totient_mean_value_lower_sharpen.lean`),
we prove explicit unconditional two-sided Markov bounds on any Erdős #50 distribution
function `f` (`IsDistributionOfPhiRatio f`):
1. `dist_le_markov`: For all `c ∈ [0, 1)`, `f c ≤ 1 / (2 * (1 - c))` (nontrivial `< 1` for `c < 1/2`).
2. `dist_ge_markov`: For all `c ∈ (0, 1]`, `1 - 2 / (3 * c) ≤ f c` (nontrivial `> 0` for `c > 2/3`).
3. `dist_markov_sandwich`: Combined two-sided bracket for `c ∈ (0, 1)`.
-/

namespace Erdos50.TotientMarkovDensityBounds

open Filter Set Finset Topology Erdos50 Erdos50.TotientMeanValueSharpen
  Erdos50.TotientMeanValueLowerSharpen
open scoped Nat

private lemma mem_Iio_succ_iff_Icc {c : ℝ} {N n : ℕ} :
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

private lemma partialDensity_lt_eq_card_div (c : ℝ) (N : ℕ) :
    partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)).card : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  rw [partialDensity_univ_eq]
  have hset : {k : ℕ | (φ k : ℝ) < c * k} ∩ Set.Iio (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k) : Finset ℕ) : Set ℕ) := by
    ext n
    simpa [Finset.mem_coe] using (mem_Iio_succ_iff_Icc (c := c) (N := N) (n := n))
  rw [hset, Set.ncard_coe_finset]

/-- **Markov Upper Bound on `f(c)`**: For `c ∈ [0, 1)`, `f c ≤ 1 / (2 * (1 - c))`. -/
theorem dist_le_markov {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    f c ≤ 1 / (2 * (1 - c)) := by
  have hc0 : 0 ≤ c := hc.1
  have hc1 : c < 1 := hc.2
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have h_lim : Tendsto (fun N : ℕ =>
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1))
      atTop (𝓝 (f c)) := by
    exact (hf c ⟨hc0, le_of_lt hc1⟩).comp (Filter.tendsto_add_atTop_nat 1)
  have h_bound : ∀ N : ℕ,
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) ≤ 1 / (2 * (1 - c)) := by
    intro N
    rw [partialDensity_lt_eq_card_div]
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
    have h_half := sum_one_sub_totient_div_le_half N
    have h_A_le : (A.card : ℝ) ≤ ((1 / 2 : ℝ) * (N : ℝ)) / (1 - c) :=
      (le_div_iff₀ h1c).mpr (h_card_mul.trans (h_sum_sub.trans h_half))
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    calc (A.card : ℝ) / ((N + 1 : ℕ) : ℝ)
        ≤ (((1 / 2 : ℝ) * (N : ℝ)) / (1 - c)) / ((N + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h_A_le (le_of_lt hN1_pos)
      _ = ((N : ℝ) / ((N : ℝ) + 1)) * (1 / (2 * (1 - c))) := by
          have h1c_ne : 1 - c ≠ 0 := ne_of_gt h1c
          push_cast; field_simp
      _ ≤ 1 * (1 / (2 * (1 - c))) := by
          apply mul_le_mul_of_nonneg_right
          · rw [div_le_one (by positivity)]; linarith
          · positivity
      _ = 1 / (2 * (1 - c)) := one_mul _
  exact le_of_tendsto h_lim (Eventually.of_forall h_bound)

/-- **Markov Lower Bound on `f(c)`**: For `c ∈ (0, 1]`, `1 - 2 / (3 * c) ≤ f c`. -/
theorem dist_ge_markov {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    1 - 2 / (3 * c) ≤ f c := by
  have hc0 : 0 < c := hc.1
  have hc1 : c ≤ 1 := hc.2
  have h_lim : Tendsto (fun N : ℕ =>
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1))
      atTop (𝓝 (f c)) := by
    exact (hf c ⟨le_of_lt hc0, hc1⟩).comp (Filter.tendsto_add_atTop_nat 1)
  have h_lb_lim : Tendsto (fun N : ℕ =>
      (1 - 2 / (3 * c)) - (1 - 2 / (3 * c) + 1 / c) * ((1 : ℝ) / ((N : ℝ) + 1)))
      atTop (𝓝 (1 - 2 / (3 * c))) := by
    have h0 : Tendsto (fun _ : ℕ => (1 - 2 / (3 * c) + 1 / c)) atTop
        (𝓝 (1 - 2 / (3 * c) + 1 / c)) := tendsto_const_nhds
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmul : Tendsto (fun N : ℕ => (1 - 2 / (3 * c) + 1 / c) * ((1 : ℝ) / ((N : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using h0.mul h1
    have hc_const : Tendsto (fun _ : ℕ => (1 - 2 / (3 * c))) atTop (𝓝 (1 - 2 / (3 * c))) :=
      tendsto_const_nhds
    simpa using hc_const.sub hmul
  have h_bound : ∀ N : ℕ,
      (1 - 2 / (3 * c)) - (1 - 2 / (3 * c) + 1 / c) * ((1 : ℝ) / ((N : ℝ) + 1)) ≤
        partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) := by
    intro N
    rw [partialDensity_lt_eq_card_div]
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
      calc (A.card : ℝ) * (1 - c)
          = ∑ _n ∈ A, (1 - c) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ A, (1 - (φ n : ℝ) / (n : ℝ)) := h_le
    have h_B_sum : ∑ n ∈ B, (φ n : ℝ) / (n : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n _ _
      positivity
    have h_ub := sum_totient_div_le_two_thirds N
    have h_B_le : (B.card : ℝ) ≤ ((2 / 3 : ℝ) * (N : ℝ) + 1) / c :=
      (le_div_iff₀ hc0).mpr (h_B_mul.trans (h_B_sum.trans h_ub))
    have h_A_eq : (A.card : ℝ) = (N : ℝ) - (B.card : ℝ) := by
      have h_cast : (A.card : ℝ) + (B.card : ℝ) = (N : ℝ) := by exact_mod_cast h_card_add
      linarith
    have h_A_ge : (N : ℝ) - ((2 / 3 : ℝ) * (N : ℝ) + 1) / c ≤ (A.card : ℝ) := by linarith
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have h_div_ge : ((N : ℝ) - ((2 / 3 : ℝ) * (N : ℝ) + 1) / c) / ((N + 1 : ℕ) : ℝ) ≤
        (A.card : ℝ) / ((N + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right h_A_ge (le_of_lt hN1_pos)
    have h_id : (1 - 2 / (3 * c)) - (1 - 2 / (3 * c) + 1 / c) * ((1 : ℝ) / ((N : ℝ) + 1)) =
        ((N : ℝ) - ((2 / 3 : ℝ) * (N : ℝ) + 1) / c) / ((N + 1 : ℕ) : ℝ) := by
      have hc_ne : c ≠ 0 := ne_of_gt hc0
      have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    linarith
  exact le_of_tendsto_of_tendsto h_lb_lim h_lim (Eventually.of_forall h_bound)

/-- **Combined Markov Density Sandwich**: For `c ∈ (0, 1)`,
`1 - 2 / (3 * c) ≤ f c ≤ 1 / (2 * (1 - c))`. -/
theorem dist_markov_sandwich {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    1 - 2 / (3 * c) ≤ f c ∧ f c ≤ 1 / (2 * (1 - c)) :=
  ⟨dist_ge_markov hf ⟨hc.1, le_of_lt hc.2⟩, dist_le_markov hf ⟨le_of_lt hc.1, hc.2⟩⟩

end Erdos50.TotientMarkovDensityBounds
