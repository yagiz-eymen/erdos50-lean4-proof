import proofs.totient_reciprocal_fourth_sharpen

/-!
# Erdős Problem #50 (Target 50A): Sharp Fifth-Moment Reciprocal Mean `≤ 196 * N`

Tightens the `k = 5` reciprocal mean-value bound `sum_inv_totient_pow_le 5 N`
(`32 * exp 32 * N ≈ 2.526 × 10^{15} * N`) from `all_moments_flat_zero.lean` by
**> 1.28 × 10^{13}×**, down to **`196 * N`**, using
`(n / φ(n))^5 = ∏_{p ∣ n} (1 + (p^5 - (p - 1)^5)/(p - 1)^5)`, literal `{2, 3, 5, 7}`,
and the telescoping tail `∑_{k=11}^N 5/((k-1)*(k-2)) ≤ 5/9`:

1. `sum_div_totient_fifth_le_196`:
   `∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (φ n : ℝ)) ^ 5 ≤ 196 * (N : ℝ)`.
2. `dist_le_196_mul_fifth`:
   For all `c ∈ [0, 1]`, `f c ≤ 196 * c ^ 5` (gives `f(1/10) ≤ 0.00196`).
-/

namespace Erdos50.TotientReciprocalFifthSharpen

open Filter Set Finset Topology Erdos50
open scoped Nat

private lemma num5_nonneg {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ x ^ 5 - (x - 1) ^ 5 := by
  rw [sub_nonneg]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 5

private lemma div_totient_fifth_eq_prod_one_add {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) / (φ n : ℝ)) ^ 5 =
      ∏ p ∈ n.primeFactors,
        (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) - 1) ^ 5) := by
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
  have h_sub_pos : ∀ p ∈ n.primeFactors, (0 : ℝ) < (p : ℝ) - 1 := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have h_prod_sub_ne : (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos h_sub_pos)
  have h_phi_pos : (0 : ℝ) < (φ n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have h_mul : ∏ p ∈ n.primeFactors, (p : ℝ) =
      (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) *
        ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hsp : (p : ℝ) - 1 ≠ 0 := ne_of_gt (h_sub_pos p hp)
    field_simp
    ring
  have h_lin : (n : ℝ) / (φ n : ℝ) = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    rw [h_cast, h_mul]
    field_simp
  rw [h_lin, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  have hsp : (p : ℝ) - 1 ≠ 0 := ne_of_gt (h_sub_pos p hp)
  field_simp
  ring

private lemma sum_five_div_sub_one_sub_two_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 11 N, (5 : ℝ) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) ≤ 5 / 9 := by
  have h_exact : ∀ M : ℕ, 10 ≤ M →
      ∑ k ∈ Finset.Icc 11 M, (5 : ℝ) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) =
        5 / 9 - 5 / ((M : ℝ) - 1) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp; norm_num
    | succ m hm ih =>
      have h_split : Finset.Icc 11 (m + 1) = insert (m + 1) (Finset.Icc 11 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [h_split, Finset.sum_insert (by simp [Finset.mem_Icc]), ih]
      have hm_ge10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
      have hm_ne : (m : ℝ) ≠ 0 := by linarith
      have h_term : (5 : ℝ) / ((((m + 1 : ℕ) : ℝ) - 1) * (((m + 1 : ℕ) : ℝ) - 2)) =
          5 / ((m : ℝ) - 1) - 5 / (m : ℝ) := by
        push_cast
        have h1 : (m : ℝ) + 1 - 1 = (m : ℝ) := by ring
        have h2 : (m : ℝ) + 1 - 2 = (m : ℝ) - 1 := by ring
        rw [h1, h2]
        field_simp
        ring
      rw [h_term]
      push_cast
      rw [add_sub_cancel_right]
      ring
  by_cases hN : 10 ≤ N
  · rw [h_exact N hN]
    have hN10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have : 0 ≤ 5 / ((N : ℝ) - 1) := by
      have : 0 < (N : ℝ) - 1 := by linarith
      positivity
    linarith
  · have h_empty : Finset.Icc 11 N = ∅ := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [h_empty, Finset.sum_empty]
    norm_num

private lemma exp_five_ninths_le_nine_fourths : Real.exp (5 / 9 : ℝ) ≤ 9 / 4 := by
  have h1 : (4 / 9 : ℝ) ≤ Real.exp (-5 / 9 : ℝ) := by
    linarith [Real.add_one_le_exp (-5 / 9 : ℝ)]
  have h2 : Real.exp (-5 / 9 : ℝ) = (Real.exp (5 / 9 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; norm_num
  rw [h2] at h1
  calc Real.exp (5 / 9 : ℝ)
      = 1 / (Real.exp (5 / 9 : ℝ))⁻¹ := by simp only [one_div, inv_inv]
    _ ≤ 1 / (4 / 9 : ℝ) := one_div_le_one_div_of_le (by norm_num) h1
    _ = 9 / 4 := by norm_num

private lemma prod_tail_11_fifth_le (N : ℕ) :
    ∏ k ∈ Finset.Icc 11 N,
      (1 + ((k : ℝ) ^ 5 - ((k : ℝ) - 1) ^ 5) / ((k : ℝ) * ((k : ℝ) - 1) ^ 5)) ≤ 9 / 4 := by
  have h_pt : ∀ k ∈ Finset.Icc 11 N,
      1 + ((k : ℝ) ^ 5 - ((k : ℝ) - 1) ^ 5) / ((k : ℝ) * ((k : ℝ) - 1) ^ 5) ≤
        Real.exp ((5 : ℝ) / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
    intro k hk
    have hk11 : (11 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk_pos : 0 < (k : ℝ) := by linarith
    have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
    have hk2_pos : 0 < (k : ℝ) - 2 := by linarith
    have h_frac : ((k : ℝ) ^ 5 - ((k : ℝ) - 1) ^ 5) / ((k : ℝ) * ((k : ℝ) - 1) ^ 5) ≤
        (5 : ℝ) / (((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h_diff : 5 * (k : ℝ) * ((k : ℝ) - 1) ^ 5 -
          ((k : ℝ) ^ 5 - ((k : ℝ) - 1) ^ 5) * (((k : ℝ) - 1) * ((k : ℝ) - 2)) =
          ((k : ℝ) - 1) * (5 * (k : ℝ) ^ 2 - 6 * (k : ℝ) + 2) := by ring
      have h_poly : 0 ≤ 5 * (k : ℝ) ^ 2 - 6 * (k : ℝ) + 2 := by nlinarith
      nlinarith
    have h_exp := Real.add_one_le_exp ((5 : ℝ) / (((k : ℝ) - 1) * ((k : ℝ) - 2)))
    linarith
  have h_prod_le : ∏ k ∈ Finset.Icc 11 N,
      (1 + ((k : ℝ) ^ 5 - ((k : ℝ) - 1) ^ 5) / ((k : ℝ) * ((k : ℝ) - 1) ^ 5)) ≤
      ∏ k ∈ Finset.Icc 11 N, Real.exp ((5 : ℝ) / (((k : ℝ) - 1) * ((k : ℝ) - 2))) := by
    apply Finset.prod_le_prod
    · intro k hk
      have hk11 : (11 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have : 0 ≤ (k : ℝ) - 1 := by linarith
      have : 0 ≤ (k : ℝ) ^ 5 - ((k : ℝ) - 1) ^ 5 := num5_nonneg (by linarith)
      positivity
    · exact h_pt
  rw [← Real.exp_sum] at h_prod_le
  exact h_prod_le.trans
    ((Real.exp_le_exp.mpr (sum_five_div_sub_one_sub_two_le N)).trans
      exp_five_ninths_le_nine_fourths)

private lemma prod_one_add_fifth_le_196 (N : ℕ) :
    ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) ≤ 196 := by
  set P := (Finset.Icc 1 N).filter Nat.Prime
  have hsub_P : P ⊆ ({2, 3, 5, 7} : Finset ℕ) ∪ Finset.Icc 11 N := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp_Icc := Finset.mem_Icc.mp hp'.1
    have hp_prime := hp'.2
    rw [Finset.mem_union]
    by_cases hp10 : p ≤ 10
    · left
      have hp2 := hp_prime.two_le
      rcases (by omega :
          p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hp_prime (by decide)
      · simp
      · exact absurd hp_prime (by decide)
      · simp
      · exact absurd hp_prime (by decide)
      · exact absurd hp_prime (by decide)
      · exact absurd hp_prime (by decide)
    · right
      exact Finset.mem_Icc.mpr ⟨by omega, hp_Icc.2⟩
  have h_le_union :
      ∏ p ∈ P, (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) ≤
      ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ) ∪ Finset.Icc 11 N,
        (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) := by
    rw [← Finset.prod_sdiff hsub_P, mul_comm]
    apply le_mul_of_one_le_right
    · apply Finset.prod_nonneg
      intro p hp
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : 0 ≤ (p : ℝ) - 1 := by linarith
      have : 0 ≤ (p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5 := num5_nonneg hp_ge2
      positivity
    · have h_one_le : ∀ s : Finset ℕ,
          (∀ p ∈ s, p ∈ (({2, 3, 5, 7} : Finset ℕ) ∪ Finset.Icc 11 N) \ P) →
          1 ≤ ∏ p ∈ s,
            (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have ha_mem : a ∈ ({2, 3, 5, 7} : Finset ℕ) ∪ Finset.Icc 11 N :=
            (Finset.mem_sdiff.mp (hs a (Finset.mem_insert_self a s))).1
          have ha_ge2 : (2 : ℝ) ≤ (a : ℝ) := by
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at ha_mem
            rcases ha_mem with (rfl | rfl | rfl | rfl) | ⟨h11, _⟩
            · norm_num
            · norm_num
            · norm_num
            · norm_num
            · exact_mod_cast (by omega : 2 ≤ a)
          have ha1 : 1 ≤ 1 + ((a : ℝ) ^ 5 - ((a : ℝ) - 1) ^ 5) /
              ((a : ℝ) * ((a : ℝ) - 1) ^ 5) := by
            have : 0 ≤ (a : ℝ) - 1 := by linarith
            have : 0 ≤ (a : ℝ) ^ 5 - ((a : ℝ) - 1) ^ 5 := num5_nonneg ha_ge2
            have : 0 ≤ ((a : ℝ) ^ 5 - ((a : ℝ) - 1) ^ 5) /
                ((a : ℝ) * ((a : ℝ) - 1) ^ 5) := by positivity
            linarith
          have ih' : 1 ≤ ∏ p ∈ s,
              (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) :=
            ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
          calc (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ (1 + ((a : ℝ) ^ 5 - ((a : ℝ) - 1) ^ 5) / ((a : ℝ) * ((a : ℝ) - 1) ^ 5)) *
                  ∏ p ∈ s, (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) /
                    ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) :=
                mul_le_mul ha1 ih' (by norm_num) (by linarith)
      exact h_one_le _ (fun _ hp => hp)
  have h_disj : Disjoint ({2, 3, 5, 7} : Finset ℕ) (Finset.Icc 11 N) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
    have hp11 := (Finset.mem_Icc.mp hp2).1
    rcases hp1 with rfl | rfl | rfl | rfl <;> omega
  have h_split : ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ) ∪ Finset.Icc 11 N,
      (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) =
      (∏ p ∈ ({2, 3, 5, 7} : Finset ℕ),
        (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5))) *
        ∏ p ∈ Finset.Icc 11 N,
          (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) :=
    Finset.prod_union h_disj
  have h2357 : ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ),
      (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) =
      515855124257 / 5945425920 := by
    simp [Finset.prod_insert, Finset.prod_singleton]
    norm_num
  have h_tail := prod_tail_11_fifth_le N
  calc ∏ p ∈ P, (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5))
      ≤ (515855124257 / 5945425920 : ℝ) *
          ∏ p ∈ Finset.Icc 11 N,
            (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) := by
        rw [← h2357, ← h_split]; exact h_le_union
    _ ≤ (515855124257 / 5945425920 : ℝ) * (9 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left h_tail (by norm_num)
    _ ≤ 196 := by norm_num

/-- **Sharp Fifth-Moment Reciprocal Mean Upper Bound (`≤ 196 * N`)**:
`∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (φ n : ℝ)) ^ 5 ≤ 196 * N`. -/
theorem sum_div_totient_fifth_le_196 (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (φ n : ℝ)) ^ 5 ≤ 196 * (N : ℝ) := by
  classical
  set S := Finset.Icc 1 N
  set P := (Finset.Icc 1 N).filter Nat.Prime
  have hsub_pf : ∀ n ∈ S, n.primeFactors ⊆ P := fun n hn p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
        le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 (Nat.dvd_of_mem_primeFactors hp))
          (Finset.mem_Icc.mp hn).2⟩,
      Nat.prime_of_mem_primeFactors hp⟩
  have h_pt : ∀ n ∈ S, ((n : ℝ) / (φ n : ℝ)) ^ 5 ≤
      ∑ T ∈ P.powerset,
        (if (∏ p ∈ T, p) ∣ n then
          ∏ p ∈ T, (((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) - 1) ^ 5) else 0) := by
    intro n hn
    rw [div_totient_fifth_eq_prod_one_add (Finset.mem_Icc.mp hn).1, Finset.prod_one_add]
    rw [← Finset.sum_filter]
    have h_sub : n.primeFactors.powerset ⊆
        P.powerset.filter (fun T => (∏ p ∈ T, p) ∣ n) := by
      intro T hT
      have hT_sub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hT_sub.trans (hsub_pf n hn)), ?_⟩
      exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hT_sub) (Nat.prod_primeFactors_dvd n)
    apply Finset.sum_le_sum_of_subset_of_nonneg h_sub
    intro T hT _
    apply Finset.prod_nonneg
    intro p hp
    have hp_mem : p ∈ P := (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp_mem).2.two_le
    have : 0 ≤ (p : ℝ) - 1 := by linarith
    have : 0 ≤ (p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5 := num5_nonneg hp2
    positivity
  have h_sum1 : ∑ n ∈ S, ((n : ℝ) / (φ n : ℝ)) ^ 5 ≤
      ∑ T ∈ P.powerset,
        ∑ n ∈ S, (if (∏ p ∈ T, p) ∣ n then
          ∏ p ∈ T, (((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) - 1) ^ 5) else 0) := by
    calc ∑ n ∈ S, ((n : ℝ) / (φ n : ℝ)) ^ 5
        ≤ ∑ n ∈ S, ∑ T ∈ P.powerset,
            (if (∏ p ∈ T, p) ∣ n then
              ∏ p ∈ T, (((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) - 1) ^ 5) else 0) :=
          Finset.sum_le_sum h_pt
      _ = ∑ T ∈ P.powerset,
            ∑ n ∈ S, (if (∏ p ∈ T, p) ∣ n then
              ∏ p ∈ T, (((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) - 1) ^ 5) else 0) :=
          Finset.sum_comm
  have h_sum2 : ∑ T ∈ P.powerset,
        ∑ n ∈ S, (if (∏ p ∈ T, p) ∣ n then
          ∏ p ∈ T, (((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) - 1) ^ 5) else 0) ≤
      (N : ℝ) * ∑ T ∈ P.powerset,
        ∏ p ∈ T, (((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T hT
    have hT_sub : T ⊆ P := Finset.mem_powerset.mp hT
    set d : ℕ := ∏ p ∈ T, p
    have hd_pos : 0 < d := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp (hT_sub hp)).2.pos)
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard_dvd : (S.filter (fun n => d ∣ n)).card ≤ N / d := by
      have hsub_mult : S.filter (fun n => d ∣ n) ⊆
          (Finset.Icc 1 (N / d)).image (fun k => d * k) := by
        intro n hn
        have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hn).2
        refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Nat.pos_of_ne_zero (fun hk0 => by rw [hk0, mul_zero] at hn_Icc; omega)
        · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith [hn_Icc.2])
      exact le_trans (Finset.card_le_card hsub_mult) (le_trans Finset.card_image_le (by simp))
    have hcardR : ((S.filter (fun n => d ∣ n)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      have h1 : ((S.filter (fun n => d ∣ n)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) := by
        exact_mod_cast hcard_dvd
      have h2 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_posR]; exact_mod_cast Nat.div_mul_le_self N d
      exact le_trans h1 h2
    have hprod_nonneg : 0 ≤ ∏ p ∈ T,
        (((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) - 1) ^ 5) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (hT_sub hp)).2.two_le
      have : 0 ≤ (p : ℝ) - 1 := by linarith
      have : 0 ≤ (p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5 := num5_nonneg hp2
      positivity
    have hd_eq : (d : ℝ) = ∏ p ∈ T, (p : ℝ) := by simp [d, Nat.cast_prod]
    have h_id : ((N : ℝ) / (d : ℝ)) * ∏ p ∈ T,
          (((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) - 1) ^ 5) =
        (N : ℝ) * ∏ p ∈ T,
          (((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) := by
      rw [hd_eq, div_eq_mul_inv, mul_assoc]
      congr 1
      have h_inv : (∏ p ∈ T, (p : ℝ))⁻¹ = ∏ p ∈ T, (1 / (p : ℝ)) := by
        simp only [one_div, Finset.prod_inv_distrib]
      rw [h_inv, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp (hT_sub hp)).2.pos
      have hp1 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp (hT_sub hp)).2.two_le
      have hsp : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    calc ((S.filter (fun n => d ∣ n)).card : ℝ) *
            ∏ p ∈ T, (((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) - 1) ^ 5)
        ≤ ((N : ℝ) / (d : ℝ)) *
            ∏ p ∈ T, (((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) - 1) ^ 5) :=
          mul_le_mul_of_nonneg_right hcardR hprod_nonneg
      _ = (N : ℝ) * ∏ p ∈ T,
            (((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) := h_id
  have h_prod_eq : ∑ T ∈ P.powerset,
        ∏ p ∈ T, (((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) =
      ∏ p ∈ P, (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) := by
    rw [Finset.prod_one_add]
  have h_final : (N : ℝ) * ∑ T ∈ P.powerset,
        ∏ p ∈ T, (((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5)) ≤
      196 * (N : ℝ) := by
    rw [h_prod_eq]
    calc (N : ℝ) * ∏ p ∈ P,
            (1 + ((p : ℝ) ^ 5 - ((p : ℝ) - 1) ^ 5) / ((p : ℝ) * ((p : ℝ) - 1) ^ 5))
        ≤ (N : ℝ) * 196 :=
          mul_le_mul_of_nonneg_left (prod_one_add_fifth_le_196 N) (by positivity)
      _ = 196 * (N : ℝ) := by ring
  exact h_sum1.trans (h_sum2.trans h_final)

private lemma mem_Iio_succ_iff_Icc_recip_fifth {c : ℝ} {N n : ℕ} :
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

private lemma partialDensity_lt_eq_card_div_recip_fifth (c : ℝ) (N : ℕ) :
    partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)).card : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  rw [partialDensity_univ_eq]
  have hset : {k : ℕ | (φ k : ℝ) < c * k} ∩ Set.Iio (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k) : Finset ℕ) : Set ℕ) := by
    ext n
    simpa [Finset.mem_coe] using (mem_Iio_succ_iff_Icc_recip_fifth (c := c) (N := N) (n := n))
  rw [hset, Set.ncard_coe_finset]

/-- **Sharp Quintic Upper Bound `f(c) ≤ 196 * c ^ 5`** for all `c ∈ [0, 1]`
(tightening `32 * exp 32 * c^5 ≈ 2.526 × 10^{15} * c^5` from `all_moments_flat_zero.lean`). -/
theorem dist_le_196_mul_fifth {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    f c ≤ 196 * c ^ 5 := by
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · rw [dist_zero hf]; norm_num
  have hc5_pos : 0 < c ^ 5 := pow_pos hc_pos 5
  have h_lim : Tendsto (fun N : ℕ =>
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1))
      atTop (𝓝 (f c)) :=
    (hf c hc).comp (Filter.tendsto_add_atTop_nat 1)
  have h_bound : ∀ N : ℕ,
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) ≤ 196 * c ^ 5 := by
    intro N
    rw [partialDensity_lt_eq_card_div_recip_fifth]
    set A : Finset ℕ := (Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)
    have h_card_mul : (A.card : ℝ) / c ^ 5 ≤ ∑ n ∈ A, ((n : ℝ) / (φ n : ℝ)) ^ 5 := by
      have h_le : ∑ _n ∈ A, (1 / c ^ 5) ≤ ∑ n ∈ A, ((n : ℝ) / (φ n : ℝ)) ^ 5 := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [A, Finset.mem_filter, Finset.mem_Icc] at hn
        have hn_pos : 0 < n := hn.1.1
        have hphi_pos : (0 : ℝ) < (φ n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn_pos
        have h_lt : 1 / c < (n : ℝ) / (φ n : ℝ) := by
          rw [one_div, lt_div_iff₀ hphi_pos, inv_mul_lt_iff₀ hc_pos]
          linarith [hn.2]
        have h_fifth : (1 / c) ^ 5 ≤ ((n : ℝ) / (φ n : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) (le_of_lt h_lt) 5
        linarith [show (1 / c : ℝ) ^ 5 = 1 / c ^ 5 by ring]
      calc (A.card : ℝ) / c ^ 5
          = (A.card : ℝ) * (1 / c ^ 5) := by ring
        _ = ∑ _n ∈ A, (1 / c ^ 5) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ A, ((n : ℝ) / (φ n : ℝ)) ^ 5 := h_le
    have h_sum_sub : ∑ n ∈ A, ((n : ℝ) / (φ n : ℝ)) ^ 5 ≤
        ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (φ n : ℝ)) ^ 5 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n _ _
      positivity
    have h_ub := sum_div_totient_fifth_le_196 N
    have h_A_le : (A.card : ℝ) ≤ 196 * c ^ 5 * (N : ℝ) := by
      have h1 : (A.card : ℝ) / c ^ 5 ≤ 196 * (N : ℝ) :=
        h_card_mul.trans (h_sum_sub.trans h_ub)
      have h2 := (div_le_iff₀ hc5_pos).mp h1
      linarith
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    calc (A.card : ℝ) / ((N + 1 : ℕ) : ℝ)
        ≤ (196 * c ^ 5 * (N : ℝ)) / ((N + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h_A_le (le_of_lt hN1_pos)
      _ = ((N : ℝ) / ((N : ℝ) + 1)) * (196 * c ^ 5) := by push_cast; ring
      _ ≤ 1 * (196 * c ^ 5) := by
          apply mul_le_mul_of_nonneg_right
          · rw [div_le_one (by positivity)]; linarith
          · positivity
      _ = 196 * c ^ 5 := one_mul _
  exact le_of_tendsto h_lim (Eventually.of_forall h_bound)

end Erdos50.TotientReciprocalFifthSharpen
