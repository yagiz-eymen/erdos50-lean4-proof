import proofs.totient_tail_variance_bounds

/-!
# Erdős Problem #50 (Target 42A): Third-Moment Sandwich & Cubic Markov Lower Bound

Proves unconditional two-sided bounds on the third moment `∑_{n=1}^N (φ(n)/n)^3`
via `{2, 3, 5}` inclusion-exclusion (upper) and Jensen/tangent-line positivity
`(x - 21/40)^2 * (x + 21/20) ≥ 0` (lower), plus the resulting cubic Markov bound:
1. `totient_div_cube_le_incl_excl_thirty`: Pointwise `{2, 3, 5}` inclusion-exclusion
   upper bound on `(φ(n)/n)^3` for all `n ≥ 1`.
2. `sum_totient_div_cube_le`: `∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / n) ^ 3 ≤ (1457 / 3750 : ℝ) * N + 3`.
3. `sum_totient_div_cube_ge`: `(9261 / 64000 : ℝ) * N ≤ ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / n) ^ 3`.
4. `sum_totient_div_cube_sandwich`: `[9261/64000, 1457/3750]` (`[0.1447, 0.3885]`).
5. `dist_ge_markov_cube`: For all `c ∈ (0, 1]`, `1 - 1457 / (3750 * c ^ 3) ≤ f c`
   (sharper than quadratic Markov `1 - 319/(675*c^2)` for `c > 13113/15950 ≈ 0.8221`).
-/

namespace Erdos50.TotientThirdMomentBounds

open Filter Set Finset Topology Erdos50 Erdos50.TotientMeanValueLowerSharpenV2
open scoped Nat

private lemma totient_div_eq_prod_primeFactors_cube {n : ℕ} (hn : 0 < n) :
    ((φ n : ℝ) / (n : ℝ)) ^ 3 = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) ^ 3 := by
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

private lemma prod_primeFactors_cube_le_subset {n : ℕ} (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) ^ 3 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 3 := by
  have h_split : ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) ^ 3 =
      (∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 3) *
        ∏ p ∈ n.primeFactors \ S, (1 - 1 / (p : ℝ)) ^ 3 := by
    rw [← Finset.prod_sdiff hS, mul_comm]
  rw [h_split]
  have hS_nonneg : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 3 := by
    apply Finset.prod_nonneg
    intro p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast Nat.pos_of_mem_primeFactors (hS hp)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have h1 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact hp1
    exact pow_nonneg (by linarith) 3
  have h_rest_le : ∏ p ∈ n.primeFactors \ S, (1 - 1 / (p : ℝ)) ^ 3 ≤ 1 := by
    apply Finset.prod_le_one
    · intro p hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have h1 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact hp1
      exact pow_nonneg (by linarith) 3
    · intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      have h1 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact hp1
      have h0 : 0 ≤ 1 / (p : ℝ) := by positivity
      exact pow_le_one₀ (by linarith) (by linarith)
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 3) * ∏ p ∈ n.primeFactors \ S, (1 - 1 / (p : ℝ)) ^ 3
      ≤ (∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 3) * 1 :=
        mul_le_mul_of_nonneg_left h_rest_le hS_nonneg
    _ = ∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 3 := mul_one _

private lemma ite_dvd_mul_cube (n p q : ℕ) (a b : ℝ) (hcop : Nat.Coprime p q) :
    (if p ∣ n then a else 0) * (if q ∣ n then b else 0) =
      if (p * q) ∣ n then a * b else 0 := by
  have hdvd : (p * q) ∣ n ↔ p ∣ n ∧ q ∣ n :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩,
     fun ⟨hp, hq⟩ => hcop.mul_dvd_of_dvd_of_dvd hp hq⟩
  by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp, hq, hdvd]

/-- **Pointwise `{2, 3, 5}` Inclusion-Exclusion Upper Bound on `(φ(n)/n)^3`**. -/
theorem totient_div_cube_le_incl_excl_thirty {n : ℕ} (hn : 0 < n) :
    ((φ n : ℝ) / (n : ℝ)) ^ 3 ≤
      1 - (if 2 ∣ n then (7 / 8 : ℝ) else 0)
        - (if 3 ∣ n then (19 / 27 : ℝ) else 0)
        - (if 5 ∣ n then (61 / 125 : ℝ) else 0)
        + (if 6 ∣ n then (133 / 216 : ℝ) else 0)
        + (if 10 ∣ n then (427 / 1000 : ℝ) else 0)
        + (if 15 ∣ n then (1159 / 3375 : ℝ) else 0)
        - (if 30 ∣ n then (8113 / 27000 : ℝ) else 0) := by
  let S : Finset ℕ := ({2, 3, 5} : Finset ℕ).filter (· ∣ n)
  have hS : S ⊆ n.primeFactors := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp
    have hp_prime : Nat.Prime p := by
      rcases hp.1 with rfl | rfl | rfl <;> decide
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp.2, Nat.ne_of_gt hn⟩
  have h_le : ((φ n : ℝ) / (n : ℝ)) ^ 3 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 3 := by
    rw [totient_div_eq_prod_primeFactors_cube hn]
    exact prod_primeFactors_cube_le_subset S hS
  have h_prod_eq : ∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 3 =
      (1 - if 2 ∣ n then (7 / 8 : ℝ) else 0) *
      ((1 - if 3 ∣ n then (19 / 27 : ℝ) else 0) *
      (1 - if 5 ∣ n then (61 / 125 : ℝ) else 0)) := by
    dsimp [S]
    rw [Finset.prod_filter]
    have h_ite : ∀ p : ℕ, (if p ∣ n then (1 - 1 / (p : ℝ)) ^ 3 else 1) =
        1 - (if p ∣ n then (1 - (1 - 1 / (p : ℝ)) ^ 3) else 0) := by
      intro p; split_ifs <;> ring
    simp_rw [h_ite]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
    have h2c : (1 - (1 - 1 / ((2 : ℕ) : ℝ)) ^ 3) = 7 / 8 := by norm_num
    have h3c : (1 - (1 - 1 / ((3 : ℕ) : ℝ)) ^ 3) = 19 / 27 := by norm_num
    have h5c : (1 - (1 - 1 / ((5 : ℕ) : ℝ)) ^ 3) = 61 / 125 := by norm_num
    rw [h2c, h3c, h5c]
  have h6 : (if 2 ∣ n then (7 / 8 : ℝ) else 0) * (if 3 ∣ n then (19 / 27 : ℝ) else 0) =
      if 6 ∣ n then (133 / 216 : ℝ) else 0 := by
    rw [ite_dvd_mul_cube n 2 3 (7 / 8) (19 / 27) (by decide)]; norm_num
  have h10 : (if 2 ∣ n then (7 / 8 : ℝ) else 0) * (if 5 ∣ n then (61 / 125 : ℝ) else 0) =
      if 10 ∣ n then (427 / 1000 : ℝ) else 0 := by
    rw [ite_dvd_mul_cube n 2 5 (7 / 8) (61 / 125) (by decide)]; norm_num
  have h15 : (if 3 ∣ n then (19 / 27 : ℝ) else 0) * (if 5 ∣ n then (61 / 125 : ℝ) else 0) =
      if 15 ∣ n then (1159 / 3375 : ℝ) else 0 := by
    rw [ite_dvd_mul_cube n 3 5 (19 / 27) (61 / 125) (by decide)]; norm_num
  have h30 : (if 2 ∣ n then (7 / 8 : ℝ) else 0) * (if 15 ∣ n then (1159 / 3375 : ℝ) else 0) =
      if 30 ∣ n then (8113 / 27000 : ℝ) else 0 := by
    rw [ite_dvd_mul_cube n 2 15 (7 / 8) (1159 / 3375) (by decide)]; norm_num
  have h_expand :
      (1 - if 2 ∣ n then (7 / 8 : ℝ) else 0) *
      ((1 - if 3 ∣ n then (19 / 27 : ℝ) else 0) *
      (1 - if 5 ∣ n then (61 / 125 : ℝ) else 0)) =
      1 - (if 2 ∣ n then (7 / 8 : ℝ) else 0)
        - (if 3 ∣ n then (19 / 27 : ℝ) else 0)
        - (if 5 ∣ n then (61 / 125 : ℝ) else 0)
        + (if 6 ∣ n then (133 / 216 : ℝ) else 0)
        + (if 10 ∣ n then (427 / 1000 : ℝ) else 0)
        + (if 15 ∣ n then (1159 / 3375 : ℝ) else 0)
        - (if 30 ∣ n then (8113 / 27000 : ℝ) else 0) := by
    rw [← h30, ← h15, ← h10, ← h6]
    ring
  linarith

private lemma card_Icc_filter_dvd_cube (N d : ℕ) (hd : 0 < d) :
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

private lemma sum_Icc_ite_dvd_cube (N d : ℕ) (c : ℝ) (hd : 0 < d) :
    ∑ n ∈ Finset.Icc 1 N, (if d ∣ n then c else 0) = ((N / d : ℕ) : ℝ) * c := by
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul, card_Icc_filter_dvd_cube N d hd]

private lemma div_nat_ge_cube (N d : ℕ) (hd : 0 < d) :
    (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h_nat : N < d * (N / d + 1) := Nat.lt_mul_div_succ N hd
  have h_real : (N : ℝ) < (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by exact_mod_cast h_nat
  linarith [(div_lt_iff₀' hd_pos).mpr h_real]

private lemma div_nat_le_cube (N d : ℕ) (hd : 0 < d) :
    ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h_nat : d * (N / d) ≤ N := Nat.mul_div_le N d
  have h_real : (d : ℝ) * ((N / d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h_nat
  exact (le_div_iff₀' hd_pos).mpr h_real

/-- **Third-Moment Upper Bound (`1457/3750 ≈ 0.3885`)**:
`∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / n) ^ 3 ≤ (1457 / 3750 : ℝ) * N + 3`. -/
theorem sum_totient_div_cube_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 3 ≤ (1457 / 3750 : ℝ) * (N : ℝ) + 3 := by
  have h_sum_le : ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 3 ≤
      ∑ n ∈ Finset.Icc 1 N,
        (1 - (if 2 ∣ n then (7 / 8 : ℝ) else 0)
          - (if 3 ∣ n then (19 / 27 : ℝ) else 0)
          - (if 5 ∣ n then (61 / 125 : ℝ) else 0)
          + (if 6 ∣ n then (133 / 216 : ℝ) else 0)
          + (if 10 ∣ n then (427 / 1000 : ℝ) else 0)
          + (if 15 ∣ n then (1159 / 3375 : ℝ) else 0)
          - (if 30 ∣ n then (8113 / 27000 : ℝ) else 0)) := by
    apply Finset.sum_le_sum
    intro n hn
    exact totient_div_cube_le_incl_excl_thirty (Finset.mem_Icc.mp hn).1
  have h_expand :
      ∑ n ∈ Finset.Icc 1 N,
        (1 - (if 2 ∣ n then (7 / 8 : ℝ) else 0)
          - (if 3 ∣ n then (19 / 27 : ℝ) else 0)
          - (if 5 ∣ n then (61 / 125 : ℝ) else 0)
          + (if 6 ∣ n then (133 / 216 : ℝ) else 0)
          + (if 10 ∣ n then (427 / 1000 : ℝ) else 0)
          + (if 15 ∣ n then (1159 / 3375 : ℝ) else 0)
          - (if 30 ∣ n then (8113 / 27000 : ℝ) else 0)) =
      (N : ℝ)
        - ((N / 2 : ℕ) : ℝ) * (7 / 8 : ℝ)
        - ((N / 3 : ℕ) : ℝ) * (19 / 27 : ℝ)
        - ((N / 5 : ℕ) : ℝ) * (61 / 125 : ℝ)
        + ((N / 6 : ℕ) : ℝ) * (133 / 216 : ℝ)
        + ((N / 10 : ℕ) : ℝ) * (427 / 1000 : ℝ)
        + ((N / 15 : ℕ) : ℝ) * (1159 / 3375 : ℝ)
        - ((N / 30 : ℕ) : ℝ) * (8113 / 27000 : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - 1 = N)
    rw [hcard,
      sum_Icc_ite_dvd_cube N 2 (7 / 8) (by decide),
      sum_Icc_ite_dvd_cube N 3 (19 / 27) (by decide),
      sum_Icc_ite_dvd_cube N 5 (61 / 125) (by decide),
      sum_Icc_ite_dvd_cube N 6 (133 / 216) (by decide),
      sum_Icc_ite_dvd_cube N 10 (427 / 1000) (by decide),
      sum_Icc_ite_dvd_cube N 15 (1159 / 3375) (by decide),
      sum_Icc_ite_dvd_cube N 30 (8113 / 27000) (by decide)]
  have h2 := div_nat_ge_cube N 2 (by decide)
  have h3 := div_nat_ge_cube N 3 (by decide)
  have h5 := div_nat_ge_cube N 5 (by decide)
  have h30 := div_nat_ge_cube N 30 (by decide)
  have h6 := div_nat_le_cube N 6 (by decide)
  have h10 := div_nat_le_cube N 10 (by decide)
  have h15 := div_nat_le_cube N 15 (by decide)
  linarith

/-- **Third-Moment Lower Bound (`9261/64000 = (21/40)^3`)**:
`(9261 / 64000 : ℝ) * N ≤ ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / n) ^ 3`. -/
theorem sum_totient_div_cube_ge (N : ℕ) :
    (9261 / 64000 : ℝ) * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 3 := by
  have h_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 N,
      ((φ n : ℝ) / (n : ℝ) - 21 / 40) ^ 2 * ((φ n : ℝ) / (n : ℝ) + 21 / 20) := by
    apply Finset.sum_nonneg
    intro n _
    apply mul_nonneg (sq_nonneg _)
    positivity
  have h_expand :
      ∑ n ∈ Finset.Icc 1 N,
        ((φ n : ℝ) / (n : ℝ) - 21 / 40) ^ 2 * ((φ n : ℝ) / (n : ℝ) + 21 / 20) =
      ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 3 -
        (1323 / 1600 : ℝ) * ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) +
        (9261 / 32000 : ℝ) * (N : ℝ) := by
    have h_pt : ∀ n : ℕ,
        ((φ n : ℝ) / (n : ℝ) - 21 / 40) ^ 2 * ((φ n : ℝ) / (n : ℝ) + 21 / 20) =
        ((φ n : ℝ) / (n : ℝ)) ^ 3 - (1323 / 1600 : ℝ) * ((φ n : ℝ) / (n : ℝ)) +
          (9261 / 32000 : ℝ) := fun n => by ring
    simp_rw [h_pt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - 1 = N)
    rw [hcard]
    ring
  have h_lb := sum_totient_div_ge_twenty_one_fortieths N
  linarith

/-- **Third-Moment Sandwich (`[9261/64000, 1457/3750]`)**:
`(9261 / 64000 : ℝ) * N ≤ ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / n) ^ 3 ≤ (1457 / 3750 : ℝ) * N + 3`. -/
theorem sum_totient_div_cube_sandwich (N : ℕ) :
    (9261 / 64000 : ℝ) * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 3 ∧
      ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 3 ≤ (1457 / 3750 : ℝ) * (N : ℝ) + 3 :=
  ⟨sum_totient_div_cube_ge N, sum_totient_div_cube_le N⟩

private lemma mem_Iio_succ_iff_Icc_cube {c : ℝ} {N n : ℕ} :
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

private lemma partialDensity_lt_eq_card_div_cube (c : ℝ) (N : ℕ) :
    partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)).card : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  rw [partialDensity_univ_eq]
  have hset : {k : ℕ | (φ k : ℝ) < c * k} ∩ Set.Iio (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k) : Finset ℕ) : Set ℕ) := by
    ext n
    simpa [Finset.mem_coe] using (mem_Iio_succ_iff_Icc_cube (c := c) (N := N) (n := n))
  rw [hset, Set.ncard_coe_finset]

/-- **Cubic Markov Lower Bound on `f(c)`**:
For all `c ∈ (0, 1]`, `1 - 1457 / (3750 * c ^ 3) ≤ f c`. -/
theorem dist_ge_markov_cube {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    1 - 1457 / (3750 * c ^ 3) ≤ f c := by
  have hc0 : 0 < c := hc.1
  have hc1 : c ≤ 1 := hc.2
  have hc3_pos : 0 < c ^ 3 := pow_pos hc0 3
  have h_lim : Tendsto (fun N : ℕ =>
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1))
      atTop (𝓝 (f c)) :=
    (hf c ⟨le_of_lt hc0, hc1⟩).comp (Filter.tendsto_add_atTop_nat 1)
  have h_lb_lim : Tendsto (fun N : ℕ =>
      (1 - 1457 / (3750 * c ^ 3)) - (1 - 1457 / (3750 * c ^ 3) + 3 / c ^ 3) *
        ((1 : ℝ) / ((N : ℝ) + 1)))
      atTop (𝓝 (1 - 1457 / (3750 * c ^ 3))) := by
    have h0 : Tendsto (fun _ : ℕ => (1 - 1457 / (3750 * c ^ 3) + 3 / c ^ 3)) atTop
        (𝓝 (1 - 1457 / (3750 * c ^ 3) + 3 / c ^ 3)) := tendsto_const_nhds
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmul : Tendsto (fun N : ℕ =>
        (1 - 1457 / (3750 * c ^ 3) + 3 / c ^ 3) * ((1 : ℝ) / ((N : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using h0.mul h1
    have hc_const : Tendsto (fun _ : ℕ => (1 - 1457 / (3750 * c ^ 3))) atTop
        (𝓝 (1 - 1457 / (3750 * c ^ 3))) := tendsto_const_nhds
    simpa using hc_const.sub hmul
  have h_bound : ∀ N : ℕ,
      (1 - 1457 / (3750 * c ^ 3)) - (1 - 1457 / (3750 * c ^ 3) + 3 / c ^ 3) *
        ((1 : ℝ) / ((N : ℝ) + 1)) ≤
        partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) := by
    intro N
    rw [partialDensity_lt_eq_card_div_cube]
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
    have h_B_mul : (B.card : ℝ) * c ^ 3 ≤ ∑ n ∈ B, ((φ n : ℝ) / (n : ℝ)) ^ 3 := by
      have h_le : ∑ _n ∈ B, c ^ 3 ≤ ∑ n ∈ B, ((φ n : ℝ) / (n : ℝ)) ^ 3 := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [B, Finset.mem_filter, Finset.mem_Icc, not_lt] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1.1
        have h_c : c ≤ (φ n : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hn.2
        exact pow_le_pow_left₀ (le_of_lt hc0) h_c 3
      calc (B.card : ℝ) * c ^ 3
          = ∑ _n ∈ B, c ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ B, ((φ n : ℝ) / (n : ℝ)) ^ 3 := h_le
    have h_B_sum : ∑ n ∈ B, ((φ n : ℝ) / (n : ℝ)) ^ 3 ≤
        ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 3 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n _ _
      positivity
    have h_ub := sum_totient_div_cube_le N
    have h_B_le : (B.card : ℝ) ≤ ((1457 / 3750 : ℝ) * (N : ℝ) + 3) / c ^ 3 :=
      (le_div_iff₀ hc3_pos).mpr (h_B_mul.trans (h_B_sum.trans h_ub))
    have h_A_eq : (A.card : ℝ) = (N : ℝ) - (B.card : ℝ) := by
      have h_cast : (A.card : ℝ) + (B.card : ℝ) = (N : ℝ) := by exact_mod_cast h_card_add
      linarith
    have h_A_ge : (N : ℝ) - ((1457 / 3750 : ℝ) * (N : ℝ) + 3) / c ^ 3 ≤ (A.card : ℝ) := by linarith
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have h_div_ge : ((N : ℝ) - ((1457 / 3750 : ℝ) * (N : ℝ) + 3) / c ^ 3) / ((N + 1 : ℕ) : ℝ) ≤
        (A.card : ℝ) / ((N + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right h_A_ge (le_of_lt hN1_pos)
    have h_id : (1 - 1457 / (3750 * c ^ 3)) -
        (1 - 1457 / (3750 * c ^ 3) + 3 / c ^ 3) * ((1 : ℝ) / ((N : ℝ) + 1)) =
        ((N : ℝ) - ((1457 / 3750 : ℝ) * (N : ℝ) + 3) / c ^ 3) / ((N + 1 : ℕ) : ℝ) := by
      have hc_ne : c ≠ 0 := ne_of_gt hc0
      have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    linarith
  exact le_of_tendsto_of_tendsto h_lb_lim h_lim (Eventually.of_forall h_bound)

end Erdos50.TotientThirdMomentBounds
