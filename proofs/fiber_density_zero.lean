import proofs.strict_mono_and_atoms

/-!
# Erdős Problem #50: Zero Density of All Exact Totient Fibers & `<` vs `≤` Equivalence

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`):
1. `prime_not_dvd_totient_of_lt`: If every prime factor of `m ≥ 1` is `< p` (with `p` prime),
   then `¬ p ∣ φ m`.
2. `largest_prime_le_denom_of_totient_eq`: If `1 ≤ n`, `1 ≤ b`, and `(φ n : ℝ) / n = a / b`,
   then every prime factor `q` of `n` satisfies `q ≤ b` (so `n` is `b`-smooth).
3. `totient_fiber_hasDensity_zero`: For EVERY `x : ℝ`, the exact totient fiber
   `{n : ℕ | 1 ≤ n ∧ (φ n : ℝ) / n = x}` has natural density `0`.
4. `dist_le_iff_lt`: For ANY `f` satisfying `IsDistributionOfPhiRatio f` and any `c ∈ Set.Icc 0 1`,
   the non-strict set `{n : ℕ | (φ n : ℝ) ≤ c * n}` also has natural density `f c`.
-/

namespace Erdos50.FiberDensityZero

open Filter Set Finset Topology Erdos50 Erdos50.StrictMonoAndAtoms
open scoped Nat

/-! ## 1. Elementary Prime-Factor Bound on Exact Totient Fibers -/

/-- If `m ≥ 1` and every prime factor of `m` is strictly less than a prime `p`, then `p ∤ φ m`. -/
lemma prime_not_dvd_totient_of_lt {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hlt : ∀ q ∈ m.primeFactors, q < p) : ¬ p ∣ φ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simpa using hp.not_dvd_one
    · have hm2 : 2 ≤ m := by omega
      set q := m.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hq_mem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, hm.ne'⟩
      have hq_lt_p : q < p := hlt q hq_mem
      set k := m.factorization q
      have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hq_prime hm.ne' hq_dvd
      have hqk_dvd : q ^ k ∣ m := Nat.ordProj_dvd m q
      set r := m / q ^ k
      have hm_eq : q ^ k * r = m := Nat.mul_div_cancel' hqk_dvd
      have hr_pos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with hr0 | hrp
        · rw [hr0, mul_zero] at hm_eq; omega
        · exact hrp
      have hq_not_dvd_r : ¬ q ∣ r := Nat.not_dvd_ordCompl hq_prime hm.ne'
      have hcop : Nat.Coprime (q ^ k) r :=
        (hq_prime.coprime_iff_not_dvd.mpr hq_not_dvd_r).pow_left k
      have hphi_eq : φ m = q ^ (k - 1) * (q - 1) * φ r := by
        rw [← hm_eq, Nat.totient_mul hcop, Nat.totient_prime_pow hq_prime hk_pos]
      rw [hphi_eq]
      have hnot_qk : ¬ p ∣ q ^ (k - 1) := by
        intro h
        have hqp : p ∣ q := hp.dvd_of_dvd_pow h
        have : p ≤ q := Nat.le_of_dvd hq_prime.pos hqp
        omega
      have hnot_q1 : ¬ p ∣ (q - 1) := by
        intro h
        have hq1_pos : 0 < q - 1 := by have := hq_prime.two_le; omega
        have : p ≤ q - 1 := Nat.le_of_dvd hq1_pos h
        omega
      have hr_lt_m : r < m := by
        have hqk_ge2 : 2 ≤ q ^ k := by
          calc 2 ≤ q := hq_prime.two_le
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ k := Nat.pow_le_pow_right hq_prime.pos hk_pos
        calc r = 1 * r := (one_mul r).symm
          _ < q ^ k * r := Nat.mul_lt_mul_of_pos_right (by omega) hr_pos
          _ = m := hm_eq
      have hr_dvd_m : r ∣ m := ⟨q ^ k, by linarith [hm_eq]⟩
      have hr_lt : ∀ s ∈ r.primeFactors, s < p := fun s hs =>
        hlt s (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hs, dvd_trans (Nat.dvd_of_mem_primeFactors hs) hr_dvd_m, hm.ne'⟩)
      have hnot_phir : ¬ p ∣ φ r := ih r hr_lt_m hr_pos hr_lt
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with h12 | h3
      · rcases hp.dvd_mul.mp h12 with h1 | h2
        · exact hnot_qk h1
        · exact hnot_q1 h2
      · exact hnot_phir h3

/-- If `1 ≤ n`, `1 ≤ b`, and `(φ n : ℝ) / n = a / b`, then every prime factor `q` of `n`
satisfies `q ≤ b` (so `n` is `b`-smooth). -/
theorem largest_prime_le_denom_of_totient_eq {n a b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (heq : (φ n : ℝ) / (n : ℝ) = (a : ℝ) / (b : ℝ)) :
    ∀ q ∈ n.primeFactors, q ≤ b := by
  by_contra hnot
  push_neg at hnot
  obtain ⟨q0, hq0_mem, hq0_gt⟩ := hnot
  have hne : n.primeFactors.Nonempty := ⟨q0, hq0_mem⟩
  set p := n.primeFactors.max' hne
  have hp_mem : p ∈ n.primeFactors := Finset.max'_mem _ hne
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd_n : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hq0_le_p : q0 ≤ p := Finset.le_max' _ q0 hq0_mem
  have hp_gt_b : b < p := lt_of_lt_of_le hq0_gt hq0_le_p
  set k := n.factorization p
  have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp_prime (by omega) hp_dvd_n
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  set r := n / p ^ k
  have hn_eq : p ^ k * r = n := Nat.mul_div_cancel' hpk_dvd
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrp
    · rw [hr0, mul_zero] at hn_eq; omega
    · exact hrp
  have hp_not_dvd_r : ¬ p ∣ r := Nat.not_dvd_ordCompl hp_prime (by omega)
  have hcop : Nat.Coprime (p ^ k) r :=
    (hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_r).pow_left k
  have hphi_eq : φ n = p ^ (k - 1) * (p - 1) * φ r := by
    rw [← hn_eq, Nat.totient_mul hcop, Nat.totient_prime_pow hp_prime hk_pos]
  have hnat_eq : b * φ n = a * n := by
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hR : (b : ℝ) * (φ n : ℝ) = (a : ℝ) * (n : ℝ) := by
      field_simp [hnR, hbR] at heq
      linarith
    exact_mod_cast hR
  have hpk_dvd_lhs : p ^ k ∣ b * φ n := by
    rw [hnat_eq]
    exact dvd_mul_of_dvd_right hpk_dvd a
  have hpk_split : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hpk1_pos : 0 < p ^ (k - 1) := pow_pos hp_prime.pos (k - 1)
  have hp_dvd_mul : p ∣ b * ((p - 1) * φ r) := by
    rw [hpk_split, hphi_eq] at hpk_dvd_lhs
    have hmul_eq : b * (p ^ (k - 1) * (p - 1) * φ r) = p ^ (k - 1) * (b * ((p - 1) * φ r)) := by ring
    rw [hmul_eq] at hpk_dvd_lhs
    exact (Nat.mul_dvd_mul_iff_left hpk1_pos).mp hpk_dvd_lhs
  have hr_dvd_n : r ∣ n := ⟨p ^ k, by linarith [hn_eq]⟩
  have hr_lt : ∀ s ∈ r.primeFactors, s < p := fun s hs => by
    have hs_mem : s ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hs, dvd_trans (Nat.dvd_of_mem_primeFactors hs) hr_dvd_n, by omega⟩
    have hs_le : s ≤ p := Finset.le_max' _ s hs_mem
    have hs_ne : s ≠ p := by
      intro hsp; subst hsp
      exact hp_not_dvd_r (Nat.dvd_of_mem_primeFactors hs)
    omega
  have hnot_phir : ¬ p ∣ φ r := prime_not_dvd_totient_of_lt hp_prime hr_pos hr_lt
  have hnot_p1 : ¬ p ∣ (p - 1) := by
    intro h
    have hp1_pos : 0 < p - 1 := by have := hp_prime.two_le; omega
    have : p ≤ p - 1 := Nat.le_of_dvd hp1_pos h
    omega
  have hp_dvd_b : p ∣ b := by
    rcases hp_prime.dvd_mul.mp hp_dvd_mul with hb_dvd | hrest
    · exact hb_dvd
    · rcases hp_prime.dvd_mul.mp hrest with h1 | h2
      · exact absurd h1 hnot_p1
      · exact absurd h2 hnot_phir
  have hp_le_b : p ≤ b := Nat.le_of_dvd hb hp_dvd_b
  omega

/-! ## 2. Zero Density of Every Exact Totient Fiber -/

private lemma hasDensity_zero_of_subset {A B : Set ℕ} (hsub : A ⊆ B) (hB : HasDensity B 0) :
    HasDensity A 0 := by
  rw [HasDensity] at hB ⊢
  refine squeeze_zero' (Eventually.of_forall fun b => partialDensity_nonneg A b) ?_ hB
  refine Eventually.of_forall fun b => ?_
  rw [partialDensity_univ_eq, partialDensity_univ_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg b)
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left (Set.Iio b) hsub)
    ((Set.finite_Iio b).subset Set.inter_subset_right)

/-- **Zero Density of Every Exact Totient Fiber**: For every `x : ℝ`,
`{n : ℕ | 1 ≤ n ∧ (φ n : ℝ) / n = x}` has natural density `0`. -/
theorem totient_fiber_hasDensity_zero (x : ℝ) :
    HasDensity {n : ℕ | 1 ≤ n ∧ (φ n : ℝ) / (n : ℝ) = x} 0 := by
  by_cases hrat : ∃ a b : ℕ, 1 ≤ b ∧ x = (a : ℝ) / (b : ℝ)
  · rcases hrat with ⟨a, b, hb, rfl⟩
    set S : Finset ℕ := (Finset.Icc 1 b).filter Nat.Prime
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    refine hasDensity_zero_of_subset ?_ (smooth_numbers_hasDensity_zero S hS_prime)
    intro n ⟨hn, heq⟩
    refine ⟨hn, fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · exact (Nat.prime_of_mem_primeFactors hq).one_le
    · exact largest_prime_le_denom_of_totient_eq hn hb heq q hq
    · exact Nat.prime_of_mem_primeFactors hq
  · have hempty : {n : ℕ | 1 ≤ n ∧ (φ n : ℝ) / (n : ℝ) = x} = ∅ := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hn heq
      exact hrat ⟨φ n, n, hn, heq.symm⟩
    rw [hempty, HasDensity]
    have hzero : (fun b : ℕ => partialDensity (∅ : Set ℕ) Set.univ b) = fun _ => 0 := by
      ext b
      rw [partialDensity_univ_eq, Set.empty_inter, Set.ncard_empty, Nat.cast_zero, zero_div]
    rw [hzero]
    exact tendsto_const_nhds

/-! ## 3. Equivalence of Strict `<` and Non-Strict `≤` in `IsDistributionOfPhiRatio` -/

/-- For ANY `f` satisfying `IsDistributionOfPhiRatio f` and any `c ∈ [0, 1]`, the non-strict set
`{n : ℕ | (φ n : ℝ) ≤ c * n}` has the exact same natural density `f c`. -/
theorem dist_le_iff_lt {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    HasDensity {n : ℕ | (φ n : ℝ) ≤ c * (n : ℝ)} (f c) := by
  set S_lt : Set ℕ := {n : ℕ | (φ n : ℝ) < c * (n : ℝ)}
  set S_eq : Set ℕ := {n : ℕ | 1 ≤ n ∧ (φ n : ℝ) / (n : ℝ) = c}
  set S_le : Set ℕ := {n : ℕ | (φ n : ℝ) ≤ c * (n : ℝ)}
  have hlt_dens : HasDensity S_lt (f c) := hf c hc
  have heq_dens : HasDensity S_eq 0 := totient_fiber_hasDensity_zero c
  have hsub_lt : S_lt ⊆ S_le := fun _ hn => le_of_lt (Set.mem_setOf_eq.mp hn)
  have hsub_union : S_le ⊆ S_lt ∪ S_eq ∪ {0} := by
    intro n hn
    by_cases hn0 : n = 0
    · right; exact hn0
    · left
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      rcases lt_or_eq_of_le (Set.mem_setOf_eq.mp hn) with hlt | heq
      · left; exact hlt
      · right; exact ⟨hn1, (div_eq_iff hn_pos.ne').mpr heq⟩
  have h_lower : ∀ b : ℕ, partialDensity S_lt Set.univ b ≤ partialDensity S_le Set.univ b := fun b => by
    rw [partialDensity_univ_eq, partialDensity_univ_eq]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg b)
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left (Set.Iio b) hsub_lt)
      ((Set.finite_Iio b).subset Set.inter_subset_right)
  have h_upper : ∀ b : ℕ, 1 ≤ b →
      partialDensity S_le Set.univ b ≤
        partialDensity S_lt Set.univ b + partialDensity S_eq Set.univ b + 1 / (b : ℝ) := by
    intro b hb
    rw [partialDensity_univ_eq, partialDensity_univ_eq, partialDensity_univ_eq]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hcard_le : (S_le ∩ Set.Iio b).ncard ≤
        (S_lt ∩ Set.Iio b).ncard + (S_eq ∩ Set.Iio b).ncard + 1 := by
      have hfin_lt : (S_lt ∩ Set.Iio b).Finite := (Set.finite_Iio b).subset Set.inter_subset_right
      have hfin_eq : (S_eq ∩ Set.Iio b).Finite := (Set.finite_Iio b).subset Set.inter_subset_right
      have hfin_zero : (({0} : Set ℕ) ∩ Set.Iio b).Finite := Set.finite_singleton 0 |>.inter_of_left _
      have hsub_b : S_le ∩ Set.Iio b ⊆
          (S_lt ∩ Set.Iio b) ∪ (S_eq ∩ Set.Iio b) ∪ (({0} : Set ℕ) ∩ Set.Iio b) := by
        intro n ⟨hn_le, hn_b⟩
        rcases hsub_union hn_le with (h1 | h2) | h3
        · left; left; exact ⟨h1, hn_b⟩
        · left; right; exact ⟨h2, hn_b⟩
        · right; exact ⟨h3, hn_b⟩
      have hc1 : (S_le ∩ Set.Iio b).ncard ≤
          ((S_lt ∩ Set.Iio b) ∪ (S_eq ∩ Set.Iio b) ∪ (({0} : Set ℕ) ∩ Set.Iio b)).ncard :=
        Set.ncard_le_ncard hsub_b ((hfin_lt.union hfin_eq).union hfin_zero)
      have hc2 : ((S_lt ∩ Set.Iio b) ∪ (S_eq ∩ Set.Iio b) ∪ (({0} : Set ℕ) ∩ Set.Iio b)).ncard ≤
          ((S_lt ∩ Set.Iio b) ∪ (S_eq ∩ Set.Iio b)).ncard + (({0} : Set ℕ) ∩ Set.Iio b).ncard :=
        Set.ncard_union_le _ _
      have hc3 : ((S_lt ∩ Set.Iio b) ∪ (S_eq ∩ Set.Iio b)).ncard ≤
          (S_lt ∩ Set.Iio b).ncard + (S_eq ∩ Set.Iio b).ncard :=
        Set.ncard_union_le _ _
      have hc4 : (({0} : Set ℕ) ∩ Set.Iio b).ncard ≤ 1 := by
        calc (({0} : Set ℕ) ∩ Set.Iio b).ncard ≤ ({0} : Set ℕ).ncard :=
              Set.ncard_le_ncard Set.inter_subset_left (Set.finite_singleton 0)
          _ = 1 := Set.ncard_singleton 0
      omega
    have hcardR : ((S_le ∩ Set.Iio b).ncard : ℝ) ≤
        ((S_lt ∩ Set.Iio b).ncard : ℝ) + ((S_eq ∩ Set.Iio b).ncard : ℝ) + 1 := by
      exact_mod_cast hcard_le
    calc ((S_le ∩ Set.Iio b).ncard : ℝ) / (b : ℝ)
        ≤ (((S_lt ∩ Set.Iio b).ncard : ℝ) + ((S_eq ∩ Set.Iio b).ncard : ℝ) + 1) / (b : ℝ) :=
          div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg b)
      _ = ((S_lt ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) +
          ((S_eq ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) + 1 / (b : ℝ) := by ring
  have hinv_tendsto : Tendsto (fun b : ℕ => 1 / (b : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum_tendsto : Tendsto (fun b : ℕ =>
      partialDensity S_lt Set.univ b + partialDensity S_eq Set.univ b + 1 / (b : ℝ))
      atTop (𝓝 (f c)) := by
    have := (hlt_dens.add heq_dens).add hinv_tendsto
    simpa only [add_zero] using this
  rw [HasDensity]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlt_dens hsum_tendsto
    (Eventually.of_forall h_lower) (eventually_ge_atTop 1 |>.mono fun b hb => h_upper b hb)

end Erdos50.FiberDensityZero
