import proofs.totient_mean_value

/-!
# Erdős Problem #50 (Target 28A): Sharpened `(2/3) * N + 1` Mean-Value Upper Bound via `{2, 3}` Inclusion-Exclusion

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`):
1. `totient_div_le_third_of_six_dvd`: If `6 ∣ n` (`1 ≤ n`), then `(φ n : ℝ) / n ≤ 1 / 3`.
2. `totient_div_le_two_thirds_of_three_dvd`: If `3 ∣ n` (`1 ≤ n`), then `(φ n : ℝ) / n ≤ 2 / 3`.
3. `totient_div_le_incl_excl_six`: For every `n ≥ 1`,
   `(φ n : ℝ) / n ≤ 1 - (if 2 ∣ n then (1/2 : ℝ) else 0) - (if 3 ∣ n then (1/3 : ℝ) else 0) + (if 6 ∣ n then (1/6 : ℝ) else 0)`.
4. `sum_totient_div_le_two_thirds`:
   `∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / n ≤ (2 / 3) * N + 1` (tightening `(3/4) * N + 1`).
-/

namespace Erdos50.TotientMeanValueSharpen

open Filter Set Finset Topology Erdos50 Erdos50.TotientMeanValue
open scoped Nat

private lemma totient_div_eq_prod_primeFactors4 {k : ℕ} (hk : 0 < k) :
    (φ k : ℝ) / (k : ℝ) = ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hR := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors k)
  rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR
  rw [hR, mul_div_cancel_left₀ _ hk_ne]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  push_cast; field_simp

private lemma prod_one_sub_erase_le_one (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ 1 :=
  Finset.prod_le_one
    (fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
      have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith)
    (fun p _ => by
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith)

/-- If `3 ∣ n` (`1 ≤ n`), then `(φ n : ℝ) / n ≤ 2 / 3`. -/
theorem totient_div_le_two_thirds_of_three_dvd {n : ℕ} (hn : 1 ≤ n) (h3 : 3 ∣ n) :
    (φ n : ℝ) / (n : ℝ) ≤ 2 / 3 := by
  rw [totient_div_eq_prod_primeFactors4 hn]
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, by omega⟩
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => (1 - 1 / (p : ℝ))) h3_mem]
  have h3_val : (1 : ℝ) - 1 / ((3 : ℕ) : ℝ) = 2 / 3 := by norm_num
  rw [h3_val]
  have hle1 := prod_one_sub_erase_le_one (n.primeFactors.erase 3)
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
  linarith

/-- If `6 ∣ n` (`1 ≤ n`), then `(φ n : ℝ) / n ≤ 1 / 3`. -/
theorem totient_div_le_third_of_six_dvd {n : ℕ} (hn : 1 ≤ n) (h6 : 6 ∣ n) :
    (φ n : ℝ) / (n : ℝ) ≤ 1 / 3 := by
  rw [totient_div_eq_prod_primeFactors4 hn]
  have h2_dvd : 2 ∣ n := dvd_trans (by decide : 2 ∣ 6) h6
  have h3_dvd : 3 ∣ n := dvd_trans (by decide : 3 ∣ 6) h6
  have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, by omega⟩
  have h3_mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h3_dvd, by omega⟩⟩
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => (1 - 1 / (p : ℝ))) h2_mem]
  rw [← Finset.mul_prod_erase (n.primeFactors.erase 2) (fun p => (1 - 1 / (p : ℝ))) h3_mem]
  have h2_val : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have h3_val : (1 : ℝ) - 1 / ((3 : ℕ) : ℝ) = 2 / 3 := by norm_num
  rw [h2_val, h3_val]
  have hle1 := prod_one_sub_erase_le_one ((n.primeFactors.erase 2).erase 3)
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
  have hnn : 0 ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 - 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
      linarith
  nlinarith

/-- Pointwise `{2, 3}` inclusion-exclusion upper bound for `φ(n)/n`. -/
theorem totient_div_le_incl_excl_six {n : ℕ} (hn : 1 ≤ n) :
    (φ n : ℝ) / (n : ℝ) ≤
      1 - (if 2 ∣ n then (1 / 2 : ℝ) else 0) - (if 3 ∣ n then (1 / 3 : ℝ) else 0) +
        (if 6 ∣ n then (1 / 6 : ℝ) else 0) := by
  have h1 : (φ n : ℝ) / (n : ℝ) ≤ 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_one hn_pos]; exact_mod_cast Nat.totient_le n
  by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n
  · have h6 : 6 ∣ n := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
    simp only [h2, h3, h6, ↓reduceIte]
    linarith [totient_div_le_third_of_six_dvd hn h6]
  · have h6 : ¬ 6 ∣ n := fun h6 => h3 (dvd_trans (by decide : 3 ∣ 6) h6)
    simp only [h2, h3, h6, ↓reduceIte]
    have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by omega⟩
    have hhalf : (φ n : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [totient_div_eq_prod_primeFactors4 hn]
      rw [← Finset.mul_prod_erase n.primeFactors (fun p => (1 - 1 / (p : ℝ))) h2_mem]
      have h2_val : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      rw [h2_val]
      have hle1 := prod_one_sub_erase_le_one (n.primeFactors.erase 2)
        (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
      linarith
    linarith
  · have h6 : ¬ 6 ∣ n := fun h6 => h2 (dvd_trans (by decide : 2 ∣ 6) h6)
    simp only [h2, h3, h6, ↓reduceIte]
    linarith [totient_div_le_two_thirds_of_three_dvd hn h3]
  · have h6 : ¬ 6 ∣ n := fun h6 => h2 (dvd_trans (by decide : 2 ∣ 6) h6)
    simp only [h2, h3, h6, ↓reduceIte]
    linarith

private lemma card_dvd_Icc_ge (N d : ℕ) (hd : 1 ≤ d) :
    N / d ≤ ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card := by
  have hsub : (Finset.Icc 1 (N / d)).image (fun k => d * k) ⊆
      (Finset.Icc 1 N).filter (fun n => d ∣ n) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    have hk' := Finset.mem_Icc.mp hk
    have hdk_pos : 1 ≤ d * k := by nlinarith
    have hdk_le : d * k ≤ N := le_trans (Nat.mul_le_mul_left d hk'.2) (Nat.mul_div_le N d)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdk_pos, hdk_le⟩, ⟨k, rfl⟩⟩
  have hinj : Set.InjOn (fun k : ℕ => d * k) (Finset.Icc 1 (N / d) : Set ℕ) := by
    intro a _ b _ heq
    exact Nat.eq_of_mul_eq_mul_left hd heq
  calc N / d = (Finset.Icc 1 (N / d)).card := by simp
    _ = ((Finset.Icc 1 (N / d)).image (fun k => d * k)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card := Finset.card_le_card hsub

private lemma card_dvd_Icc_le (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card ≤ N / d := by
  have hsub : (Finset.Icc 1 N).filter (fun n => d ∣ n) ⊆
      (Finset.Icc 1 (N / d)).image (fun k => d * k) := by
    intro n hn
    have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hn).2
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Nat.pos_of_ne_zero (fun hk0 => by rw [hk0, mul_zero] at hn_Icc; omega)
    · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith [hn_Icc.2])
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))

/-- **Sharpened Elementary Mean-Value Upper Bound**:
`∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / n ≤ (2 / 3) * N + 1`. -/
theorem sum_totient_div_le_two_thirds (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ≤ (2 / 3 : ℝ) * (N : ℝ) + 1 := by
  set S := Finset.Icc 1 N
  have hsum1 : ∑ n ∈ S, (φ n : ℝ) / (n : ℝ) ≤
      ∑ n ∈ S, (1 - (if 2 ∣ n then (1 / 2 : ℝ) else 0) - (if 3 ∣ n then (1 / 3 : ℝ) else 0) +
        (if 6 ∣ n then (1 / 6 : ℝ) else 0)) :=
    Finset.sum_le_sum fun n hn => totient_div_le_incl_excl_six (Finset.mem_Icc.mp hn).1
  have hsum_eq : ∑ n ∈ S, (1 - (if 2 ∣ n then (1 / 2 : ℝ) else 0) - (if 3 ∣ n then (1 / 3 : ℝ) else 0) +
        (if 6 ∣ n then (1 / 6 : ℝ) else 0)) =
      (N : ℝ) - (1 / 2 : ℝ) * ((S.filter (fun n => 2 ∣ n)).card : ℝ) -
        (1 / 3 : ℝ) * ((S.filter (fun n => 3 ∣ n)).card : ℝ) +
        (1 / 6 : ℝ) * ((S.filter (fun n => 6 ∣ n)).card : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, mul_one]
    have hS : (S.card : ℝ) = (N : ℝ) := by simp [S]
    rw [hS]
    ring
  have h2_ge : ((N / 2 : ℕ) : ℝ) ≤ ((S.filter (fun n => 2 ∣ n)).card : ℝ) := by
    exact_mod_cast card_dvd_Icc_ge N 2 (by norm_num)
  have h3_ge : ((N / 3 : ℕ) : ℝ) ≤ ((S.filter (fun n => 3 ∣ n)).card : ℝ) := by
    exact_mod_cast card_dvd_Icc_ge N 3 (by norm_num)
  have h6_le : ((S.filter (fun n => 6 ∣ n)).card : ℝ) ≤ ((N / 6 : ℕ) : ℝ) := by
    exact_mod_cast card_dvd_Icc_le N 6 (by norm_num)
  have hN2 : (N : ℝ) - 1 ≤ 2 * ((N / 2 : ℕ) : ℝ) := by
    have h1 : N ≤ 2 * (N / 2) + 1 := by omega
    have h1R : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hN3 : (N : ℝ) - 2 ≤ 3 * ((N / 3 : ℕ) : ℝ) := by
    have h1 : N ≤ 3 * (N / 3) + 2 := by omega
    have h1R : (N : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h1
    linarith
  have hN6 : 6 * ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.mul_div_le N 6
  linarith

end Erdos50.TotientMeanValueSharpen
