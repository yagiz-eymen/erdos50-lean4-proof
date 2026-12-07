import proofs.totient_mean_value_lower_sharpen_v2

/-!
# Erdős Problem #50 (Target 35A): Sharpened `(768/1225) * N + 2` Mean-Value Upper Bound

Tightens `sum_totient_div_le_sixteen_twentyfifths` (`16/25 * N + 2 = 0.64 * N + 2`) to
`(768 / 1225) * N + 2` (`≈ 0.6269 * N + 2`) via `{2, 3, 5, 7}` inclusion-exclusion:
1. `totient_div_le_incl_excl_210`: Pointwise 16-term `{2, 3, 5, 7}` inclusion-exclusion
   upper bound on `(φ n : ℝ) / n` for all `n ≥ 1`.
2. `sum_totient_div_le_768_1225`:
   `∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / n ≤ (768 / 1225 : ℝ) * N + 2`.
-/

namespace Erdos50.TotientMeanValueSharpenV3

open Filter Set Finset Topology Erdos50
open scoped Nat

private lemma totient_div_eq_prod_primeFactors {n : ℕ} (hn : 0 < n) :
    (φ n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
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
  rw [h_cast, h_mul]
  field_simp

private lemma prod_primeFactors_le_subset {n : ℕ} (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  have h_split : ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))) *
        ∏ p ∈ n.primeFactors \ S, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_sdiff hS, mul_comm]
  rw [h_split]
  have hS_nonneg : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast Nat.pos_of_mem_primeFactors (hS hp)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact hp1
    linarith
  have h_rest_le : ∏ p ∈ n.primeFactors \ S, (1 - 1 / (p : ℝ)) ≤ 1 := by
    apply Finset.prod_le_one
    · intro p hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact hp1
      linarith
    · intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      have : 0 ≤ 1 / (p : ℝ) := by positivity
      linarith
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ))) * ∏ p ∈ n.primeFactors \ S, (1 - 1 / (p : ℝ))
      ≤ (∏ p ∈ S, (1 - 1 / (p : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left h_rest_le hS_nonneg
    _ = ∏ p ∈ S, (1 - 1 / (p : ℝ)) := mul_one _

private lemma ite_dvd_mul (n p q : ℕ) (hcop : Nat.Coprime p q) :
    (if p ∣ n then (1 / (p : ℝ)) else 0) * (if q ∣ n then (1 / (q : ℝ)) else 0) =
      if (p * q) ∣ n then (1 / ((p * q : ℕ) : ℝ)) else 0 := by
  have hdvd : (p * q) ∣ n ↔ p ∣ n ∧ q ∣ n :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩,
     fun ⟨hp, hq⟩ => hcop.mul_dvd_of_dvd_of_dvd hp hq⟩
  by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp, hq, hdvd]
  ring

/-- **Pointwise `{2, 3, 5, 7}` Inclusion-Exclusion Upper Bound** on `φ(n)/n`. -/
theorem totient_div_le_incl_excl_210 {n : ℕ} (hn : 0 < n) :
    (φ n : ℝ) / (n : ℝ) ≤
      1 - (if 2 ∣ n then (1 / 2 : ℝ) else 0)
        - (if 3 ∣ n then (1 / 3 : ℝ) else 0)
        - (if 5 ∣ n then (1 / 5 : ℝ) else 0)
        - (if 7 ∣ n then (1 / 7 : ℝ) else 0)
        + (if 6 ∣ n then (1 / 6 : ℝ) else 0)
        + (if 10 ∣ n then (1 / 10 : ℝ) else 0)
        + (if 14 ∣ n then (1 / 14 : ℝ) else 0)
        + (if 15 ∣ n then (1 / 15 : ℝ) else 0)
        + (if 21 ∣ n then (1 / 21 : ℝ) else 0)
        + (if 35 ∣ n then (1 / 35 : ℝ) else 0)
        - (if 30 ∣ n then (1 / 30 : ℝ) else 0)
        - (if 42 ∣ n then (1 / 42 : ℝ) else 0)
        - (if 70 ∣ n then (1 / 70 : ℝ) else 0)
        - (if 105 ∣ n then (1 / 105 : ℝ) else 0)
        + (if 210 ∣ n then (1 / 210 : ℝ) else 0) := by
  let S : Finset ℕ := ({2, 3, 5, 7} : Finset ℕ).filter (· ∣ n)
  have hS : S ⊆ n.primeFactors := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp
    have hp_prime : Nat.Prime p := by
      rcases hp.1 with rfl | rfl | rfl | rfl <;> decide
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp.2, Nat.ne_of_gt hn⟩
  have h_le : (φ n : ℝ) / (n : ℝ) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    rw [totient_div_eq_prod_primeFactors hn]
    exact prod_primeFactors_le_subset S hS
  have h_prod_eq : ∏ p ∈ S, (1 - 1 / (p : ℝ)) =
      (1 - if 2 ∣ n then (1 / 2 : ℝ) else 0) *
      ((1 - if 3 ∣ n then (1 / 3 : ℝ) else 0) *
      ((1 - if 5 ∣ n then (1 / 5 : ℝ) else 0) *
      (1 - if 7 ∣ n then (1 / 7 : ℝ) else 0))) := by
    dsimp [S]
    rw [Finset.prod_filter]
    have h_ite : ∀ p : ℕ, (if p ∣ n then (1 - 1 / (p : ℝ)) else 1) =
        1 - (if p ∣ n then (1 / (p : ℝ)) else 0) := by
      intro p; split_ifs <;> ring
    simp_rw [h_ite]
    simp [Finset.prod_insert, Finset.prod_singleton]
  have h6 := ite_dvd_mul n 2 3 (by decide)
  have h10 := ite_dvd_mul n 2 5 (by decide)
  have h14 := ite_dvd_mul n 2 7 (by decide)
  have h15 := ite_dvd_mul n 3 5 (by decide)
  have h21 := ite_dvd_mul n 3 7 (by decide)
  have h35 := ite_dvd_mul n 5 7 (by decide)
  have h30 := ite_dvd_mul n 2 15 (by decide)
  have h42 := ite_dvd_mul n 2 21 (by decide)
  have h70 := ite_dvd_mul n 2 35 (by decide)
  have h105 := ite_dvd_mul n 3 35 (by decide)
  have h210 := ite_dvd_mul n 2 105 (by decide)
  simp only [Nat.reduceMul, Nat.cast_ofNat] at h6 h10 h14 h15 h21 h35 h30 h42 h70 h105 h210
  have h_expand :
      (1 - if 2 ∣ n then (1 / 2 : ℝ) else 0) *
      ((1 - if 3 ∣ n then (1 / 3 : ℝ) else 0) *
      ((1 - if 5 ∣ n then (1 / 5 : ℝ) else 0) *
      (1 - if 7 ∣ n then (1 / 7 : ℝ) else 0))) =
      1 - (if 2 ∣ n then (1 / 2 : ℝ) else 0)
        - (if 3 ∣ n then (1 / 3 : ℝ) else 0)
        - (if 5 ∣ n then (1 / 5 : ℝ) else 0)
        - (if 7 ∣ n then (1 / 7 : ℝ) else 0)
        + (if 6 ∣ n then (1 / 6 : ℝ) else 0)
        + (if 10 ∣ n then (1 / 10 : ℝ) else 0)
        + (if 14 ∣ n then (1 / 14 : ℝ) else 0)
        + (if 15 ∣ n then (1 / 15 : ℝ) else 0)
        + (if 21 ∣ n then (1 / 21 : ℝ) else 0)
        + (if 35 ∣ n then (1 / 35 : ℝ) else 0)
        - (if 30 ∣ n then (1 / 30 : ℝ) else 0)
        - (if 42 ∣ n then (1 / 42 : ℝ) else 0)
        - (if 70 ∣ n then (1 / 70 : ℝ) else 0)
        - (if 105 ∣ n then (1 / 105 : ℝ) else 0)
        + (if 210 ∣ n then (1 / 210 : ℝ) else 0) := by
    rw [← h210, ← h105, ← h70, ← h42, ← h30, ← h35, ← h21, ← h15, ← h14, ← h10, ← h6]
    ring
  linarith

private lemma card_Icc_filter_dvd (N d : ℕ) (hd : 0 < d) :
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

private lemma sum_Icc_ite_dvd (N d : ℕ) (c : ℝ) (hd : 0 < d) :
    ∑ n ∈ Finset.Icc 1 N, (if d ∣ n then c else 0) = ((N / d : ℕ) : ℝ) * c := by
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul, card_Icc_filter_dvd N d hd]

private lemma div_nat_ge (N d : ℕ) (hd : 0 < d) :
    (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h_nat : N < d * (N / d + 1) := Nat.lt_mul_div_succ N hd
  have h_real : (N : ℝ) < (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by exact_mod_cast h_nat
  linarith [(div_lt_iff₀' hd_pos).mpr h_real]

private lemma div_nat_le (N d : ℕ) (hd : 0 < d) :
    ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h_nat : d * (N / d) ≤ N := Nat.mul_div_le N d
  have h_real : (d : ℝ) * ((N / d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h_nat
  exact (le_div_iff₀' hd_pos).mpr h_real

/-- **Sharpened Mean-Value Upper Bound (`768/1225 ≈ 0.6269`)**:
`∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / n ≤ (768 / 1225 : ℝ) * N + 2`. -/
theorem sum_totient_div_le_768_1225 (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ≤ (768 / 1225 : ℝ) * (N : ℝ) + 2 := by
  have h_sum_le : ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N,
        (1 - (if 2 ∣ n then (1 / 2 : ℝ) else 0)
          - (if 3 ∣ n then (1 / 3 : ℝ) else 0)
          - (if 5 ∣ n then (1 / 5 : ℝ) else 0)
          - (if 7 ∣ n then (1 / 7 : ℝ) else 0)
          + (if 6 ∣ n then (1 / 6 : ℝ) else 0)
          + (if 10 ∣ n then (1 / 10 : ℝ) else 0)
          + (if 14 ∣ n then (1 / 14 : ℝ) else 0)
          + (if 15 ∣ n then (1 / 15 : ℝ) else 0)
          + (if 21 ∣ n then (1 / 21 : ℝ) else 0)
          + (if 35 ∣ n then (1 / 35 : ℝ) else 0)
          - (if 30 ∣ n then (1 / 30 : ℝ) else 0)
          - (if 42 ∣ n then (1 / 42 : ℝ) else 0)
          - (if 70 ∣ n then (1 / 70 : ℝ) else 0)
          - (if 105 ∣ n then (1 / 105 : ℝ) else 0)
          + (if 210 ∣ n then (1 / 210 : ℝ) else 0)) := by
    apply Finset.sum_le_sum
    intro n hn
    exact totient_div_le_incl_excl_210 (Finset.mem_Icc.mp hn).1
  have h_expand :
      ∑ n ∈ Finset.Icc 1 N,
        (1 - (if 2 ∣ n then (1 / 2 : ℝ) else 0)
          - (if 3 ∣ n then (1 / 3 : ℝ) else 0)
          - (if 5 ∣ n then (1 / 5 : ℝ) else 0)
          - (if 7 ∣ n then (1 / 7 : ℝ) else 0)
          + (if 6 ∣ n then (1 / 6 : ℝ) else 0)
          + (if 10 ∣ n then (1 / 10 : ℝ) else 0)
          + (if 14 ∣ n then (1 / 14 : ℝ) else 0)
          + (if 15 ∣ n then (1 / 15 : ℝ) else 0)
          + (if 21 ∣ n then (1 / 21 : ℝ) else 0)
          + (if 35 ∣ n then (1 / 35 : ℝ) else 0)
          - (if 30 ∣ n then (1 / 30 : ℝ) else 0)
          - (if 42 ∣ n then (1 / 42 : ℝ) else 0)
          - (if 70 ∣ n then (1 / 70 : ℝ) else 0)
          - (if 105 ∣ n then (1 / 105 : ℝ) else 0)
          + (if 210 ∣ n then (1 / 210 : ℝ) else 0)) =
      (N : ℝ)
        - ((N / 2 : ℕ) : ℝ) * (1 / 2 : ℝ)
        - ((N / 3 : ℕ) : ℝ) * (1 / 3 : ℝ)
        - ((N / 5 : ℕ) : ℝ) * (1 / 5 : ℝ)
        - ((N / 7 : ℕ) : ℝ) * (1 / 7 : ℝ)
        + ((N / 6 : ℕ) : ℝ) * (1 / 6 : ℝ)
        + ((N / 10 : ℕ) : ℝ) * (1 / 10 : ℝ)
        + ((N / 14 : ℕ) : ℝ) * (1 / 14 : ℝ)
        + ((N / 15 : ℕ) : ℝ) * (1 / 15 : ℝ)
        + ((N / 21 : ℕ) : ℝ) * (1 / 21 : ℝ)
        + ((N / 35 : ℕ) : ℝ) * (1 / 35 : ℝ)
        - ((N / 30 : ℕ) : ℝ) * (1 / 30 : ℝ)
        - ((N / 42 : ℕ) : ℝ) * (1 / 42 : ℝ)
        - ((N / 70 : ℕ) : ℝ) * (1 / 70 : ℝ)
        - ((N / 105 : ℕ) : ℝ) * (1 / 105 : ℝ)
        + ((N / 210 : ℕ) : ℝ) * (1 / 210 : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - 1 = N)
    rw [hcard,
      sum_Icc_ite_dvd N 2 (1 / 2) (by decide),
      sum_Icc_ite_dvd N 3 (1 / 3) (by decide),
      sum_Icc_ite_dvd N 5 (1 / 5) (by decide),
      sum_Icc_ite_dvd N 7 (1 / 7) (by decide),
      sum_Icc_ite_dvd N 6 (1 / 6) (by decide),
      sum_Icc_ite_dvd N 10 (1 / 10) (by decide),
      sum_Icc_ite_dvd N 14 (1 / 14) (by decide),
      sum_Icc_ite_dvd N 15 (1 / 15) (by decide),
      sum_Icc_ite_dvd N 21 (1 / 21) (by decide),
      sum_Icc_ite_dvd N 35 (1 / 35) (by decide),
      sum_Icc_ite_dvd N 30 (1 / 30) (by decide),
      sum_Icc_ite_dvd N 42 (1 / 42) (by decide),
      sum_Icc_ite_dvd N 70 (1 / 70) (by decide),
      sum_Icc_ite_dvd N 105 (1 / 105) (by decide),
      sum_Icc_ite_dvd N 210 (1 / 210) (by decide)]
  have h2 := div_nat_ge N 2 (by decide)
  have h3 := div_nat_ge N 3 (by decide)
  have h5 := div_nat_ge N 5 (by decide)
  have h7 := div_nat_ge N 7 (by decide)
  have h30 := div_nat_ge N 30 (by decide)
  have h42 := div_nat_ge N 42 (by decide)
  have h70 := div_nat_ge N 70 (by decide)
  have h105 := div_nat_ge N 105 (by decide)
  have h6 := div_nat_le N 6 (by decide)
  have h10 := div_nat_le N 10 (by decide)
  have h14 := div_nat_le N 14 (by decide)
  have h15 := div_nat_le N 15 (by decide)
  have h21 := div_nat_le N 21 (by decide)
  have h35 := div_nat_le N 35 (by decide)
  have h210 := div_nat_le N 210 (by decide)
  linarith

end Erdos50.TotientMeanValueSharpenV3
