import proofs.totient_reciprocal_sharpen

/-!
# Erdős Problem #50 (Target 44A): Sharp Landau-Type Reciprocal Mean `≤ 2 * N`

Tightens `sum_div_totient_le_seven_thirds` (`7/3 * N ≈ 2.333 * N`) from
`totient_reciprocal_sharpen.lean` down to **`2 * N`** (within 3% of Landau's
asymptotic constant `315 ζ(3) / (2 π^4) ≈ 1.9436`), using primes up to `29`
and the telescoping tail `∑_{k=31}^N 1/(k*(k-1)) ≤ 1/30`:

1. `sum_div_totient_le_two`:
   `∑ n ∈ Finset.Icc 1 N, (n : ℝ) / (φ n : ℝ) ≤ 2 * (N : ℝ)`.
2. `dist_le_two_mul`:
   For all `c ∈ [0, 1]`, `f c ≤ 2 * c`.
-/

namespace Erdos50.TotientReciprocalSharpenV2

open Filter Set Finset Topology Erdos50
open scoped Nat

private lemma div_totient_eq_prod_one_add_v2 {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (φ n : ℝ) = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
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
  rw [h_cast, h_mul]
  field_simp

private lemma sum_inv_mul_sub_one_le_30 (N : ℕ) :
    ∑ k ∈ Finset.Icc 31 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / 30 := by
  have h_exact : ∀ M : ℕ, 30 ≤ M →
      ∑ k ∈ Finset.Icc 31 M, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / 30 - 1 / (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have h_split : Finset.Icc 31 (m + 1) = insert (m + 1) (Finset.Icc 31 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [h_split, Finset.sum_insert (by simp [Finset.mem_Icc]), ih]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      have h_term : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) =
          1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        push_cast
        rw [add_sub_cancel_right]
        field_simp
        ring
      rw [h_term]
      push_cast
      ring
  by_cases hN : 30 ≤ N
  · rw [h_exact N hN]
    have : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith
  · have h_empty : Finset.Icc 31 N = ∅ := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [h_empty, Finset.sum_empty]
    norm_num

private lemma exp_inv_thirty_le : Real.exp (1 / 30 : ℝ) ≤ 30 / 29 := by
  have h1 : (29 / 30 : ℝ) ≤ Real.exp (-1 / 30 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 30 : ℝ)]
  have h2 : Real.exp (-1 / 30 : ℝ) = (Real.exp (1 / 30 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; norm_num
  rw [h2] at h1
  calc Real.exp (1 / 30 : ℝ)
      = 1 / (Real.exp (1 / 30 : ℝ))⁻¹ := by simp only [one_div, inv_inv]
    _ ≤ 1 / (29 / 30 : ℝ) := one_div_le_one_div_of_le (by norm_num) h1
    _ = 30 / 29 := by norm_num

private lemma primes_le_29_split :
    (Finset.Icc 1 29).filter Nat.Prime =
      ({2, 3, 5, 7, 11} : Finset ℕ) ∪ ({13, 17, 19, 23, 29} : Finset ℕ) := by
  decide

private lemma prod_Q5a_le :
    ∏ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      19 / 10 := by
  simp [Finset.prod_insert, Finset.prod_singleton]
  norm_num

private lemma prod_Q5b_le :
    ∏ p ∈ ({13, 17, 19, 23, 29} : Finset ℕ), (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      1017 / 1000 := by
  simp [Finset.prod_insert, Finset.prod_singleton]
  norm_num

private lemma tail_31_le (N : ℕ) :
    ∏ k ∈ Finset.Icc 31 N, (1 + 1 / ((k : ℝ) * ((k : ℝ) - 1))) ≤ 30 / 29 := by
  have h_exp_le : ∏ k ∈ Finset.Icc 31 N, (1 + 1 / ((k : ℝ) * ((k : ℝ) - 1))) ≤
      ∏ k ∈ Finset.Icc 31 N, Real.exp (1 / ((k : ℝ) * ((k : ℝ) - 1))) := by
    apply Finset.prod_le_prod
    · intro k hk
      have hk31 : (31 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have : 0 ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
        have : 0 ≤ (k : ℝ) - 1 := by linarith
        positivity
      linarith
    · intro k _
      linarith [Real.add_one_le_exp (1 / ((k : ℝ) * ((k : ℝ) - 1)))]
  rw [← Real.exp_sum] at h_exp_le
  have h_sum_le := sum_inv_mul_sub_one_le_30 N
  exact h_exp_le.trans ((Real.exp_le_exp.mpr h_sum_le).trans exp_inv_thirty_le)

private lemma prod_one_add_inv_mul_le_two (N : ℕ) :
    ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 2 := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let Q10 := (Finset.Icc 1 29).filter Nat.Prime
  have hsub_P : P ⊆ Q10 ∪ Finset.Icc 31 N := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp_Icc := Finset.mem_Icc.mp hp'.1
    have hp_prime := hp'.2
    rw [Finset.mem_union]
    by_cases hp29 : p ≤ 29
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_Icc.1, hp29⟩, hp_prime⟩
    · right
      have hp30 : p ≠ 30 := fun h30 => by subst h30; exact absurd hp_prime (by decide)
      exact Finset.mem_Icc.mpr ⟨by omega, hp_Icc.2⟩
  have h_le_union : ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      ∏ p ∈ Q10 ∪ Finset.Icc 31 N, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.prod_sdiff hsub_P, mul_comm]
    apply le_mul_of_one_le_right
    · apply Finset.prod_nonneg
      intro p hp
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : 0 ≤ (p : ℝ) - 1 := by linarith
      positivity
    · have h_one_le : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ (Q10 ∪ Finset.Icc 31 N) \ P) →
          1 ≤ ∏ p ∈ s, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have ha_mem : a ∈ Q10 ∪ Finset.Icc 31 N :=
            (Finset.mem_sdiff.mp (hs a (Finset.mem_insert_self a s))).1
          have ha_ge2 : (2 : ℝ) ≤ (a : ℝ) := by
            rw [Finset.mem_union] at ha_mem
            rcases ha_mem with haQ | haI
            · exact_mod_cast (Finset.mem_filter.mp haQ).2.two_le
            · have := (Finset.mem_Icc.mp haI).1
              exact_mod_cast (by omega : 2 ≤ a)
          have ha1 : 1 ≤ 1 + 1 / ((a : ℝ) * ((a : ℝ) - 1)) := by
            have : 0 ≤ (a : ℝ) - 1 := by linarith
            have : 0 ≤ 1 / ((a : ℝ) * ((a : ℝ) - 1)) := by positivity
            linarith
          have ih' : 1 ≤ ∏ p ∈ s, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
            ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
          calc (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ (1 + 1 / ((a : ℝ) * ((a : ℝ) - 1))) *
                  ∏ p ∈ s, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
                mul_le_mul ha1 ih' (by norm_num) (by linarith)
      exact h_one_le _ (fun _ hp => hp)
  have h_disj : Disjoint Q10 (Finset.Icc 31 N) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hp29 : p ≤ 29 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have hp31 : 31 ≤ p := (Finset.mem_Icc.mp hp2).1
    omega
  have h_split : ∏ p ∈ Q10 ∪ Finset.Icc 31 N, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) =
      (∏ p ∈ Q10, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) *
        ∏ p ∈ Finset.Icc 31 N, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
    Finset.prod_union h_disj
  have hQ10_le : ∏ p ∈ Q10, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ (19 / 10 : ℝ) * (1017 / 1000) := by
    change ∏ p ∈ (Finset.Icc 1 29).filter Nat.Prime, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ _
    rw [primes_le_29_split, Finset.prod_union (by decide)]
    have hb_nonneg : 0 ≤ ∏ p ∈ ({13, 17, 19, 23, 29} : Finset ℕ),
        (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      apply Finset.prod_nonneg
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact mul_le_mul prod_Q5a_le prod_Q5b_le hb_nonneg (by norm_num)
  have h_tail : ∏ k ∈ Finset.Icc 31 N, (1 + 1 / ((k : ℝ) * ((k : ℝ) - 1))) ≤ 30 / 29 :=
    tail_31_le N
  have h_tail_nonneg : 0 ≤ ∏ k ∈ Finset.Icc 31 N, (1 + 1 / ((k : ℝ) * ((k : ℝ) - 1))) := by
    apply Finset.prod_nonneg
    intro k hk
    have hk31 : (31 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have : 0 ≤ (k : ℝ) - 1 := by linarith
    positivity
  calc ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)))
      ≤ (∏ p ∈ Q10, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) *
          ∏ p ∈ Finset.Icc 31 N, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [← h_split]; exact h_le_union
    _ ≤ ((19 / 10 : ℝ) * (1017 / 1000)) * (30 / 29 : ℝ) :=
        mul_le_mul hQ10_le h_tail h_tail_nonneg (by norm_num)
    _ ≤ 2 := by norm_num

/-- **Sharp Landau-Type Reciprocal Mean Upper Bound (`≤ 2 * N`)**:
`∑ n ∈ Finset.Icc 1 N, (n : ℝ) / (φ n : ℝ) ≤ 2 * N`. -/
theorem sum_div_totient_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) / (φ n : ℝ) ≤ 2 * (N : ℝ) := by
  classical
  set S := Finset.Icc 1 N
  set P := (Finset.Icc 1 N).filter Nat.Prime
  have hsub_pf : ∀ n ∈ S, n.primeFactors ⊆ P := fun n hn p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
        le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 (Nat.dvd_of_mem_primeFactors hp))
          (Finset.mem_Icc.mp hn).2⟩,
      Nat.prime_of_mem_primeFactors hp⟩
  have h_pt : ∀ n ∈ S, (n : ℝ) / (φ n : ℝ) ≤
      ∑ T ∈ P.powerset,
        (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 / ((p : ℝ) - 1)) else 0) := by
    intro n hn
    rw [div_totient_eq_prod_one_add_v2 (Finset.mem_Icc.mp hn).1, Finset.prod_one_add]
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
    have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    positivity
  have h_sum1 : ∑ n ∈ S, (n : ℝ) / (φ n : ℝ) ≤
      ∑ T ∈ P.powerset,
        ∑ n ∈ S, (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 / ((p : ℝ) - 1)) else 0) := by
    calc ∑ n ∈ S, (n : ℝ) / (φ n : ℝ)
        ≤ ∑ n ∈ S, ∑ T ∈ P.powerset,
            (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 / ((p : ℝ) - 1)) else 0) :=
          Finset.sum_le_sum h_pt
      _ = ∑ T ∈ P.powerset,
            ∑ n ∈ S, (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 / ((p : ℝ) - 1)) else 0) :=
          Finset.sum_comm
  have h_sum2 : ∑ T ∈ P.powerset,
        ∑ n ∈ S, (if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 / ((p : ℝ) - 1)) else 0) ≤
      (N : ℝ) * ∑ T ∈ P.powerset, ∏ p ∈ T, (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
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
    have hprod_nonneg : 0 ≤ ∏ p ∈ T, (1 / ((p : ℝ) - 1)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (hT_sub hp)).2.two_le
      have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
      positivity
    have hd_eq : (d : ℝ) = ∏ p ∈ T, (p : ℝ) := by simp [d, Nat.cast_prod]
    have h_id : ((N : ℝ) / (d : ℝ)) * ∏ p ∈ T, (1 / ((p : ℝ) - 1)) =
        (N : ℝ) * ∏ p ∈ T, (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [hd_eq, div_eq_mul_inv, mul_assoc]
      congr 1
      have h_inv : (∏ p ∈ T, (p : ℝ))⁻¹ = ∏ p ∈ T, (1 / (p : ℝ)) := by
        simp only [one_div, Finset.prod_inv_distrib]
      rw [h_inv, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp (hT_sub hp)).2.pos
      field_simp
    calc ((S.filter (fun n => d ∣ n)).card : ℝ) * ∏ p ∈ T, (1 / ((p : ℝ) - 1))
        ≤ ((N : ℝ) / (d : ℝ)) * ∏ p ∈ T, (1 / ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hcardR hprod_nonneg
      _ = (N : ℝ) * ∏ p ∈ T, (1 / ((p : ℝ) * ((p : ℝ) - 1))) := h_id
  have h_prod_eq : ∑ T ∈ P.powerset, ∏ p ∈ T, (1 / ((p : ℝ) * ((p : ℝ) - 1))) =
      ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [Finset.prod_one_add]
  have h_prod_le : ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 2 :=
    prod_one_add_inv_mul_le_two N
  have h_final : (N : ℝ) * ∑ T ∈ P.powerset, ∏ p ∈ T, (1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      2 * (N : ℝ) := by
    rw [h_prod_eq]
    calc (N : ℝ) * ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)))
        ≤ (N : ℝ) * 2 := mul_le_mul_of_nonneg_left h_prod_le (by positivity)
      _ = 2 * (N : ℝ) := by ring
  exact h_sum1.trans (h_sum2.trans h_final)

private lemma mem_Iio_succ_iff_Icc_recip2 {c : ℝ} {N n : ℕ} :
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

private lemma partialDensity_lt_eq_card_div_recip2 (c : ℝ) (N : ℕ) :
    partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)).card : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  rw [partialDensity_univ_eq]
  have hset : {k : ℕ | (φ k : ℝ) < c * k} ∩ Set.Iio (N + 1) =
      (((Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k) : Finset ℕ) : Set ℕ) := by
    ext n
    simpa [Finset.mem_coe] using (mem_Iio_succ_iff_Icc_recip2 (c := c) (N := N) (n := n))
  rw [hset, Set.ncard_coe_finset]

/-- **Sharp Linear Upper Bound `f(c) ≤ 2 * c`** for all `c ∈ [0, 1]`. -/
theorem dist_le_two_mul {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    f c ≤ 2 * c := by
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · rw [dist_zero hf]; norm_num
  have h_lim : Tendsto (fun N : ℕ =>
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1))
      atTop (𝓝 (f c)) :=
    (hf c hc).comp (Filter.tendsto_add_atTop_nat 1)
  have h_bound : ∀ N : ℕ,
      partialDensity {k : ℕ | (φ k : ℝ) < c * k} Set.univ (N + 1) ≤ 2 * c := by
    intro N
    rw [partialDensity_lt_eq_card_div_recip2]
    set A : Finset ℕ := (Finset.Icc 1 N).filter (fun k => (φ k : ℝ) < c * k)
    have h_card_mul : (A.card : ℝ) / c ≤ ∑ n ∈ A, (n : ℝ) / (φ n : ℝ) := by
      have h_le : ∑ _n ∈ A, (1 / c) ≤ ∑ n ∈ A, (n : ℝ) / (φ n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [A, Finset.mem_filter, Finset.mem_Icc] at hn
        have hn_pos : 0 < n := hn.1.1
        have hphi_pos : (0 : ℝ) < (φ n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn_pos
        rw [one_div, le_div_iff₀ hphi_pos, inv_mul_le_iff₀ hc_pos]
        linarith [hn.2]
      calc (A.card : ℝ) / c
          = (A.card : ℝ) * (1 / c) := by ring
        _ = ∑ _n ∈ A, (1 / c) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ A, (n : ℝ) / (φ n : ℝ) := h_le
    have h_sum_sub : ∑ n ∈ A, (n : ℝ) / (φ n : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ) / (φ n : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n _ _
      positivity
    have h_ub := sum_div_totient_le_two N
    have h_A_le : (A.card : ℝ) ≤ 2 * c * (N : ℝ) := by
      have h1 : (A.card : ℝ) / c ≤ 2 * (N : ℝ) :=
        h_card_mul.trans (h_sum_sub.trans h_ub)
      have h2 := (div_le_iff₀ hc_pos).mp h1
      linarith
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    calc (A.card : ℝ) / ((N + 1 : ℕ) : ℝ)
        ≤ (2 * c * (N : ℝ)) / ((N + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h_A_le (le_of_lt hN1_pos)
      _ = ((N : ℝ) / ((N : ℝ) + 1)) * (2 * c) := by push_cast; ring
      _ ≤ 1 * (2 * c) := by
          apply mul_le_mul_of_nonneg_right
          · rw [div_le_one (by positivity)]; linarith
          · positivity
      _ = 2 * c := one_mul _
  exact le_of_tendsto h_lim (Eventually.of_forall h_bound)

end Erdos50.TotientReciprocalSharpenV2
