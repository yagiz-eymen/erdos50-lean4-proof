import proofs.totient_mean_value_lower_sharpen_v2

/-!
# Erdős Problem #50 (Target 39A): Second-Moment Mean-Value Sandwich & Quadratic Markov Bound

Proves unconditional two-sided bounds on the second moment `∑_{n=1}^N (φ(n)/n)^2`
and the resulting quadratic Markov lower bound on `f(c)`:
1. `totient_div_sq_le_incl_excl_six`: Pointwise `{2, 3}` inclusion-exclusion upper bound
   `(φ n / n)^2 ≤ 1 - (if 2 ∣ n then 3/4 else 0) - (if 3 ∣ n then 5/9 else 0) + (if 6 ∣ n then 5/12 else 0)`.
2. `sum_totient_div_sq_le`: `∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / n) ^ 2 ≤ (55 / 108 : ℝ) * N + 2`.
3. `sum_totient_div_sq_ge`: `(441 / 1600 : ℝ) * N ≤ ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / n) ^ 2`.
4. `dist_ge_markov_sq`: For all `c ∈ (0, 1]`, `1 - 55 / (108 * c ^ 2) ≤ f c`
   (sharper than `1 - 768 / (1225 * c)` for `c > 55 * 1225 / (108 * 768) ≈ 0.812`).
-/

namespace Erdos50.TotientMeanSquareBounds

open Filter Set Finset Topology Erdos50 Erdos50.TotientMeanValueLowerSharpenV2
open scoped Nat

private lemma totient_div_eq_prod_primeFactors_sq {n : ℕ} (hn : 0 < n) :
    ((φ n : ℝ) / (n : ℝ)) ^ 2 = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) ^ 2 := by
  have h_dvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  have h_prod_pos : (0 : ℝ) < ∏ p ∈ n.primeFactors, (p : ℝ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.pos_of_mem_primeFactors hp))
  have h_prod_ne : (∏ p ∈ n.primeFactors, (p : ℝ)) ≠ 0 := ne_of_gt h_prod_pos
  have h_nat_prod_ne : ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ≠ 0 := by
    simpa [Nat.cast_prod] using h_prod_ne
  have h_tot := Nat.totient_eq_div_primeFactors_mul n
  have h_cast : (φ n : ℝ) =
      ((n : ℝ) / ∏ p ∈ n.primeFactors, (p : ℝ)) *
        ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    rw [h_tot, Nat.cast_mul, Nat.cast_div h_dvd h_nat_prod_ne, Nat.cast_prod]
    congr 1
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := Nat.pos_of_mem_primeFactors hp
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have h_mul : ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) =
      (∏ p ∈ n.primeFactors, (p : ℝ)) *
        ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
    field_simp
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have h_lin : (φ n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [h_cast, h_mul]
    field_simp
  rw [h_lin, Finset.prod_pow]

private lemma prod_primeFactors_sq_le_subset {n : ℕ} (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) ^ 2 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 2 := by
  have h_split : ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) ^ 2 =
      (∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 2) *
        ∏ p ∈ n.primeFactors \ S, (1 - 1 / (p : ℝ)) ^ 2 := by
    rw [← Finset.prod_sdiff hS, mul_comm]
  rw [h_split]
  have hS_nonneg : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 2 :=
    Finset.prod_nonneg (fun _ _ => sq_nonneg _)
  have h_rest_le : ∏ p ∈ n.primeFactors \ S, (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 := by
    apply Finset.prod_le_one
    · intro _ _; exact sq_nonneg _
    · intro p hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have h1 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact hp1
      have h2 : 0 ≤ 1 / (p : ℝ) := by positivity
      have h_abs : |1 - 1 / (p : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs (1 - 1 / (p : ℝ))]
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 2) * ∏ p ∈ n.primeFactors \ S, (1 - 1 / (p : ℝ)) ^ 2
      ≤ (∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left h_rest_le hS_nonneg
    _ = ∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 2 := mul_one _

/-- **Pointwise `{2, 3}` Inclusion-Exclusion Upper Bound on `(φ(n)/n)^2`**. -/
theorem totient_div_sq_le_incl_excl_six {n : ℕ} (hn : 0 < n) :
    ((φ n : ℝ) / (n : ℝ)) ^ 2 ≤
      1 - (if 2 ∣ n then (3 / 4 : ℝ) else 0)
        - (if 3 ∣ n then (5 / 9 : ℝ) else 0)
        + (if 6 ∣ n then (5 / 12 : ℝ) else 0) := by
  let S : Finset ℕ := ({2, 3} : Finset ℕ).filter (· ∣ n)
  have hS : S ⊆ n.primeFactors := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp
    have hp_prime : Nat.Prime p := by
      rcases hp.1 with rfl | rfl <;> decide
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp.2, Nat.ne_of_gt hn⟩
  have h_le : ((φ n : ℝ) / (n : ℝ)) ^ 2 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 2 := by
    rw [totient_div_eq_prod_primeFactors_sq hn]
    exact prod_primeFactors_sq_le_subset S hS
  have h6 : 6 ∣ n ↔ 2 ∣ n ∧ 3 ∣ n :=
    ⟨fun h => ⟨dvd_trans (by decide) h, dvd_trans (by decide) h⟩,
     fun ⟨h2, h3⟩ => by omega⟩
  have h_eq : ∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 2 =
      1 - (if 2 ∣ n then (3 / 4 : ℝ) else 0)
        - (if 3 ∣ n then (5 / 9 : ℝ) else 0)
        + (if 6 ∣ n then (5 / 12 : ℝ) else 0) := by
    by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n <;>
    · simp [S, h2, h3, h6, Finset.filter_insert, Finset.filter_singleton]
      try norm_num
  linarith

private lemma card_Icc_filter_dvd_sq (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  have h_bij : ((Finset.Icc 1 N).filter (fun n => d ∣ n)) =
      (Finset.Icc 1 (N / d)).image (fun k => d * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have hk : k = 0 := by omega
        subst hk; omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith)
    · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
      · exact Nat.mul_pos hd hk1
      · calc d * k ≤ d * (N / d) := Nat.mul_le_mul_left d hkN
          _ ≤ N := Nat.mul_div_le N d
  rw [h_bij, Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ (Nat.ne_of_gt hd) h),
    Nat.card_Icc]
  exact Nat.add_sub_cancel (N / d) 1

private lemma sum_Icc_ite_dvd_sq (N d : ℕ) (c : ℝ) (hd : 0 < d) :
    ∑ n ∈ Finset.Icc 1 N, (if d ∣ n then c else 0) = ((N / d : ℕ) : ℝ) * c := by
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul, card_Icc_filter_dvd_sq N d hd]

private lemma div_nat_ge_sq (N d : ℕ) (hd : 0 < d) :
    (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h_nat : N < d * (N / d + 1) := Nat.lt_mul_div_succ N hd
  have h_real : (N : ℝ) < (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by exact_mod_cast h_nat
  linarith [(div_lt_iff₀' hd_pos).mpr h_real]

private lemma div_nat_le_sq (N d : ℕ) (hd : 0 < d) :
    ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h_nat : d * (N / d) ≤ N := Nat.mul_div_le N d
  have h_real : (d : ℝ) * ((N / d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h_nat
  exact (le_div_iff₀' hd_pos).mpr h_real

/-- **Second-Moment Upper Bound**:
`∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / n) ^ 2 ≤ (55 / 108 : ℝ) * N + 2`. -/
theorem sum_totient_div_sq_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 2 ≤ (55 / 108 : ℝ) * (N : ℝ) + 2 := by
  have h_sum_le : ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N,
        (1 - (if 2 ∣ n then (3 / 4 : ℝ) else 0)
          - (if 3 ∣ n then (5 / 9 : ℝ) else 0)
          + (if 6 ∣ n then (5 / 12 : ℝ) else 0)) := by
    apply Finset.sum_le_sum
    intro n hn
    exact totient_div_sq_le_incl_excl_six (Finset.mem_Icc.mp hn).1
  have h_expand :
      ∑ n ∈ Finset.Icc 1 N,
        (1 - (if 2 ∣ n then (3 / 4 : ℝ) else 0)
          - (if 3 ∣ n then (5 / 9 : ℝ) else 0)
          + (if 6 ∣ n then (5 / 12 : ℝ) else 0)) =
      (N : ℝ)
        - ((N / 2 : ℕ) : ℝ) * (3 / 4 : ℝ)
        - ((N / 3 : ℕ) : ℝ) * (5 / 9 : ℝ)
        + ((N / 6 : ℕ) : ℝ) * (5 / 12 : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - 1 = N)
    rw [hcard,
      sum_Icc_ite_dvd_sq N 2 (3 / 4) (by decide),
      sum_Icc_ite_dvd_sq N 3 (5 / 9) (by decide),
      sum_Icc_ite_dvd_sq N 6 (5 / 12) (by decide)]
  have h2 := div_nat_ge_sq N 2 (by decide)
  have h3 := div_nat_ge_sq N 3 (by decide)
  have h6 := div_nat_le_sq N 6 (by decide)
  linarith

/-- **Second-Moment Lower Bound**:
`(441 / 1600 : ℝ) * N ≤ ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / n) ^ 2`. -/
theorem sum_totient_div_sq_ge (N : ℕ) :
    (441 / 1600 : ℝ) * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 2 := by
  have h_sq_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ) - 21 / 40) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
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
  have h_lb := sum_totient_div_ge_twenty_one_fortieths N
  linarith

private lemma mem_Iio_succ_iff_Icc_sq {c : ℝ} {N n : ℕ} :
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

private lemma partialDensity_lt_eq_card_div_sq (c : ℝ) (N : ℕ) :
    partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)).card : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  rw [partialDensity_univ_eq]
  have hset : {k : ℕ | (φ k : ℝ) < c * k} ∩ Set.Iio (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k) : Finset ℕ) : Set ℕ) := by
    ext n
    simpa [Finset.mem_coe] using (mem_Iio_succ_iff_Icc_sq (c := c) (N := N) (n := n))
  rw [hset, Set.ncard_coe_finset]

/-- **Quadratic Markov Lower Bound on `f(c)`**:
For all `c ∈ (0, 1]`, `1 - 55 / (108 * c ^ 2) ≤ f c`. -/
theorem dist_ge_markov_sq {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    1 - 55 / (108 * c ^ 2) ≤ f c := by
  have hc0 : 0 < c := hc.1
  have hc1 : c ≤ 1 := hc.2
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
  have h_lim : Tendsto (fun N : ℕ =>
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1))
      atTop (𝓝 (f c)) :=
    (hf c ⟨le_of_lt hc0, hc1⟩).comp (Filter.tendsto_add_atTop_nat 1)
  have h_lb_lim : Tendsto (fun N : ℕ =>
      (1 - 55 / (108 * c ^ 2)) - (1 - 55 / (108 * c ^ 2) + 2 / c ^ 2) *
        ((1 : ℝ) / ((N : ℝ) + 1)))
      atTop (𝓝 (1 - 55 / (108 * c ^ 2))) := by
    have h0 : Tendsto (fun _ : ℕ => (1 - 55 / (108 * c ^ 2) + 2 / c ^ 2)) atTop
        (𝓝 (1 - 55 / (108 * c ^ 2) + 2 / c ^ 2)) := tendsto_const_nhds
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmul : Tendsto (fun N : ℕ =>
        (1 - 55 / (108 * c ^ 2) + 2 / c ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using h0.mul h1
    have hc_const : Tendsto (fun _ : ℕ => (1 - 55 / (108 * c ^ 2))) atTop
        (𝓝 (1 - 55 / (108 * c ^ 2))) := tendsto_const_nhds
    simpa using hc_const.sub hmul
  have h_bound : ∀ N : ℕ,
      (1 - 55 / (108 * c ^ 2)) - (1 - 55 / (108 * c ^ 2) + 2 / c ^ 2) *
        ((1 : ℝ) / ((N : ℝ) + 1)) ≤
        partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) := by
    intro N
    rw [partialDensity_lt_eq_card_div_sq]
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
    have h_B_mul : (B.card : ℝ) * c ^ 2 ≤ ∑ n ∈ B, ((φ n : ℝ) / (n : ℝ)) ^ 2 := by
      have h_le : ∑ _n ∈ B, c ^ 2 ≤ ∑ n ∈ B, ((φ n : ℝ) / (n : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [B, Finset.mem_filter, Finset.mem_Icc, not_lt] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1.1
        have h_c : c ≤ (φ n : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hn.2
        exact sq_le_sq' (by linarith) h_c
      calc (B.card : ℝ) * c ^ 2
          = ∑ _n ∈ B, c ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ B, ((φ n : ℝ) / (n : ℝ)) ^ 2 := h_le
    have h_B_sum : ∑ n ∈ B, ((φ n : ℝ) / (n : ℝ)) ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n _ _
      exact sq_nonneg _
    have h_ub := sum_totient_div_sq_le N
    have h_B_le : (B.card : ℝ) ≤ ((55 / 108 : ℝ) * (N : ℝ) + 2) / c ^ 2 :=
      (le_div_iff₀ hc2_pos).mpr (h_B_mul.trans (h_B_sum.trans h_ub))
    have h_A_eq : (A.card : ℝ) = (N : ℝ) - (B.card : ℝ) := by
      have h_cast : (A.card : ℝ) + (B.card : ℝ) = (N : ℝ) := by exact_mod_cast h_card_add
      linarith
    have h_A_ge : (N : ℝ) - ((55 / 108 : ℝ) * (N : ℝ) + 2) / c ^ 2 ≤ (A.card : ℝ) := by linarith
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have h_div_ge : ((N : ℝ) - ((55 / 108 : ℝ) * (N : ℝ) + 2) / c ^ 2) / ((N + 1 : ℕ) : ℝ) ≤
        (A.card : ℝ) / ((N + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right h_A_ge (le_of_lt hN1_pos)
    have h_id : (1 - 55 / (108 * c ^ 2)) -
        (1 - 55 / (108 * c ^ 2) + 2 / c ^ 2) * ((1 : ℝ) / ((N : ℝ) + 1)) =
        ((N : ℝ) - ((55 / 108 : ℝ) * (N : ℝ) + 2) / c ^ 2) / ((N + 1 : ℕ) : ℝ) := by
      have hc_ne : c ≠ 0 := ne_of_gt hc0
      have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    linarith
  exact le_of_tendsto_of_tendsto h_lb_lim h_lim (Eventually.of_forall h_bound)

end Erdos50.TotientMeanSquareBounds
