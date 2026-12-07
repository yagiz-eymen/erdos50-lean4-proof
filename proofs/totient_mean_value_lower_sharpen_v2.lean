import proofs.totient_mean_value_sharpen_v2

/-!
# Erdős Problem #50 (Target 33A): Sharpened `[21/40, 16/25]` Mean-Value Sandwich

Tightens `sum_totient_div_ge_half` (`1/2 → 21/40 = 0.525`) using primes up to `47`
and `sum_inv_sq_Icc_le 47 N`:
1. `sum_one_sub_totient_div_le_nineteen_fortieths`:
   `∑ n ∈ Finset.Icc 1 N, (1 - (φ n : ℝ) / n) ≤ (19 / 40 : ℝ) * N`.
2. `sum_totient_div_ge_twenty_one_fortieths`:
   `(21 / 40 : ℝ) * N ≤ ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / n`.
3. `sum_totient_div_sandwich_v2`:
   `(21 / 40 : ℝ) * N ≤ ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / n ≤ (16 / 25 : ℝ) * N + 2`
   (tightening `[1/2, 2/3]` to `[0.525, 0.640]` around `6 / π² ≈ 0.6079`).
-/

namespace Erdos50.TotientMeanValueLowerSharpenV2

open Filter Set Finset Topology Erdos50 Erdos50.PrimeTailMarkov
  Erdos50.TotientMeanValueSharpenV2
open scoped Nat

private lemma primes_le_47_eq :
    (Finset.Icc 1 47).filter Nat.Prime =
      ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} : Finset ℕ) := by
  decide

/-- **Sharpened Mean-Value Tail Upper Bound (`19/40`)**:
`∑ n ∈ Finset.Icc 1 N, (1 - (φ n : ℝ) / n) ≤ (19 / 40 : ℝ) * N`. -/
theorem sum_one_sub_totient_div_le_nineteen_fortieths (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 - (φ n : ℝ) / (n : ℝ)) ≤ (19 / 40 : ℝ) * (N : ℝ) := by
  set S := Finset.Icc 1 N
  have hle1 : ∑ n ∈ S, (1 - (φ n : ℝ) / (n : ℝ)) ≤
      ∑ n ∈ S, ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum fun n hn => one_sub_totient_div_le_sum (Finset.mem_Icc.mp hn).1
  set P := (Finset.Icc 1 N).filter Nat.Prime
  have hsub_pf : ∀ n ∈ S, n.primeFactors ⊆ P := fun n hn p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
        le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 (Nat.dvd_of_mem_primeFactors hp))
          (Finset.mem_Icc.mp hn).2⟩,
      Nat.prime_of_mem_primeFactors hp⟩
  have hle2 : ∑ n ∈ S, ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) ≤
      ∑ n ∈ S, ∑ p ∈ P, (if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) := by
    refine Finset.sum_le_sum fun n hn => ?_
    rw [← Finset.sum_filter]
    have hsub' : n.primeFactors ⊆ P.filter (fun p => p ∣ n) := fun p hp =>
      Finset.mem_filter.mpr ⟨hsub_pf n hn hp, Nat.dvd_of_mem_primeFactors hp⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => by positivity)
  have hswap : ∑ n ∈ S, ∑ p ∈ P, (if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) =
      ∑ p ∈ P, ∑ n ∈ S, (if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) := Finset.sum_comm
  have hle3 : ∑ p ∈ P, ∑ n ∈ S, (if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) ≤
      ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard_dvd : (S.filter (fun n => p ∣ n)).card ≤ N / p := by
      have hsub_mult : S.filter (fun n => p ∣ n) ⊆
          (Finset.Icc 1 (N / p)).image (fun k => p * k) := by
        intro n hn
        have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hn).2
        refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Nat.pos_of_ne_zero (fun hk0 => by rw [hk0, mul_zero] at hn_Icc; omega)
        · exact Nat.le_div_iff_mul_le hp_prime.pos |>.mpr (by linarith [hn_Icc.2])
      exact le_trans (Finset.card_le_card hsub_mult) (le_trans Finset.card_image_le (by simp))
    have hcardR : ((S.filter (fun n => p ∣ n)).card : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
      have h1 : ((S.filter (fun n => p ∣ n)).card : ℝ) ≤ ((N / p : ℕ) : ℝ) := by exact_mod_cast hcard_dvd
      have h2 : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self N p
      exact le_trans h1 h2
    calc ((S.filter (fun n => p ∣ n)).card : ℝ) * ((1 : ℝ) / (p : ℝ))
        ≤ ((N : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p : ℝ)) := mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (N : ℝ) / (p : ℝ) ^ 2 := by ring
  set Q15 : Finset ℕ := (Finset.Icc 1 47).filter Nat.Prime
  have hsum_P_sq : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 19 / 40 := by
    have hsub_P : P ⊆ Q15 ∪ Finset.Icc 48 N := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp_Icc := Finset.mem_Icc.mp hp'.1
      have hp_prime := hp'.2
      rw [Finset.mem_union]
      by_cases hp47 : p ≤ 47
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_Icc.1, hp47⟩, hp_prime⟩
      · right
        exact Finset.mem_Icc.mpr ⟨by omega, hp_Icc.2⟩
    have hle_split : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ p ∈ Q15 ∪ Finset.Icc 48 N, (1 : ℝ) / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_P (fun _ _ _ => by positivity)
    have h_disj : Disjoint Q15 (Finset.Icc 48 N) := by
      rw [Finset.disjoint_left]
      intro p hpQ hpI
      have hp47 : p ≤ 47 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpQ).1).2
      have hp48 : 48 ≤ p := (Finset.mem_Icc.mp hpI).1
      omega
    have hle_union : ∑ p ∈ Q15 ∪ Finset.Icc 48 N, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ p ∈ Q15, (1 : ℝ) / (p : ℝ) ^ 2 + ∑ p ∈ Finset.Icc 48 N, (1 : ℝ) / (p : ℝ) ^ 2 :=
      le_of_eq (Finset.sum_union h_disj)
    have hQ15_sum : ∑ p ∈ Q15, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 19 / 40 - 1 / 47 := by
      change ∑ p ∈ (Finset.Icc 1 47).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 19 / 40 - 1 / 47
      rw [primes_le_47_eq]
      simp [Finset.sum_insert, Finset.sum_singleton]
      norm_num
    have htail : ∑ p ∈ Finset.Icc 48 N, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 47 :=
      sum_inv_sq_Icc_le 47 N (by norm_num)
    linarith
  have hle4 : ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ 2 ≤ (19 / 40 : ℝ) * (N : ℝ) := by
    have h_eq : ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ 2 = (N : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h_eq]
    calc (N : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ (N : ℝ) * (19 / 40 : ℝ) := mul_le_mul_of_nonneg_left hsum_P_sq (by positivity)
      _ = (19 / 40 : ℝ) * (N : ℝ) := by ring
  exact hle1.trans (hle2.trans (hswap ▸ (hle3.trans hle4)))

/-- **Sharpened Mean-Value Lower Bound (`21/40`)**:
`(21 / 40 : ℝ) * N ≤ ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / n`. -/
theorem sum_totient_div_ge_twenty_one_fortieths (N : ℕ) :
    (21 / 40 : ℝ) * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) := by
  have h_sub := sum_one_sub_totient_div_le_nineteen_fortieths N
  have h_id : ∑ n ∈ Finset.Icc 1 N, (1 - (φ n : ℝ) / (n : ℝ)) =
      (N : ℝ) - ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
    have hcard : ((N + 1 - 1 : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast (by omega : N + 1 - 1 = N)
    simp [hcard]
  linarith

/-- **Sharpened Mean-Value Sandwich (`[21/40, 16/25]`)**:
`(21 / 40 : ℝ) * N ≤ ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / n ≤ (16 / 25 : ℝ) * N + 2`. -/
theorem sum_totient_div_sandwich_v2 (N : ℕ) :
    (21 / 40 : ℝ) * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ∧
      ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ≤ (16 / 25 : ℝ) * (N : ℝ) + 2 :=
  ⟨sum_totient_div_ge_twenty_one_fortieths N, sum_totient_div_le_sixteen_twentyfifths N⟩

end Erdos50.TotientMeanValueLowerSharpenV2
