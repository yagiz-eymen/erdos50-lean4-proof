import proofs.totient_nondiff
import Mathlib.Topology.MetricSpace.Basic

/-!
# Erdős Problem #50: Uncountable Dense `G_δ` (Comeager) Non-Differentiability

Extends `proofs.totient_nondiff` (which proved non-differentiability on the countable dense set
`{φ(m) / m : m ≥ 1}`) to an **uncountable dense `G_δ` (comeager / residual) subset** of `(0, 1)`,
with 0 `sorry`, 0 `admit`, 0 `axiom`, and 0 `native_decide`.

## Main Unconditional Results
For ANY distribution function `f : ℝ → ℝ` satisfying `IsDistributionOfPhiRatio f`:
1. `totient_values_dense_Ioo`: For every `0 < a < b < 1` and every `N : ℕ`, there exists `m ≥ N`
   such that `a < (φ m : ℝ) / m < b`.
2. `erdos_50_not_deriv_of_well_approx`: For EVERY `x ∈ (0, 1)` admitting infinitely many `m ≥ 1`
   with `0 < (φ m : ℝ) / m - x ≤ 1 / m ^ 3`, `f` has **NO finite derivative** at `x`:
   `¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x`.
3. `erdos_50_comeager_not_deriv`: There exists a countable family of open sets `U : ℕ → Set ℝ`,
   each intersecting every nonempty open subinterval `(a, b) ⊆ (0, 1)`, such that at EVERY point
   `x ∈ Set.Ioo 0 1 ∩ ⋂ N, U N`, `f` has **no finite derivative** (and in particular no positive
   derivative).
-/

namespace Erdos50.Comeager

open Filter Set Finset Topology Erdos50
open scoped Nat

/-! ## 1. Elementary Harmonic & Euler-Product Bound (Density of `φ(m) / m`) -/

/-- Harmonic series lower bound: `1 + k / 2 ≤ ∑_{n=1}^{2^k} 1 / n`. -/
private lemma harmonic_sum_ge (k : ℕ) :
    1 + (k : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ k), (1 : ℝ) / (n : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (2 ^ (k + 1)) =
        Finset.Icc 1 (2 ^ k) ∪ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ k)) (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [Finset.mem_Icc] at hn1 hn2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (n : ℝ) := by
      have hterm : ∀ n ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)),
          (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
        intro n hn
        have hn' := Finset.mem_Icc.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hle : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hn'.2
        exact one_div_le_one_div_of_le hn_pos hle
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at hsum
      have hcard : 2 ^ (k + 1) + 1 - (2 ^ k + 1) = 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      rw [hcard] at hsum
      have hval : ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) = 1 / 2 := by
        push_cast
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        rw [pow_succ]
        field_simp
      linarith
    push_cast
    linarith

/-- Finite geometric series bound: `∑_{k=0}^X (1 / p)^k ≤ 1 / (1 - 1 / p)` for `p ≥ 2`. -/
private lemma geom_sum_inv_prime_le {p : ℕ} (hp : 2 ≤ p) (X : ℕ) :
    ∑ k ∈ Finset.range (X + 1), ((1 : ℝ) / (p : ℝ)) ^ k ≤ 1 / (1 - 1 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h1p_pos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  rw [le_div_iff₀ h1p_pos]
  have hid : (∑ k ∈ Finset.range (X + 1), ((1 : ℝ) / (p : ℝ)) ^ k) * (1 - 1 / (p : ℝ)) =
      1 - ((1 : ℝ) / (p : ℝ)) ^ (X + 1) := by
    induction X with
    | zero => simp
    | succ X ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  rw [hid]
  have hnn : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (X + 1) := by positivity
  linarith

/-- Euler-product upper bound on the harmonic sum over `S`-smooth integers in `[1, X]`. -/
private lemma smooth_harmonic_le_euler_prod (X : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ S), (1 : ℝ) / (n : ℝ) ≤
      ∏ p ∈ S, (1 / (1 - 1 / (p : ℝ))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ ∅) ⊆ {1} := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn'.1).1
      rw [Finset.mem_singleton]
      by_contra hne1
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne1
      have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
      exact Finset.notMem_empty p (hn'.2 hmem)
    have h1 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ ∅), (1 : ℝ) / (n : ℝ) ≤
        ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
    simpa using h1
  | @insert p s hp_not ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    set F_ins := (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ insert p s)
    set F_s := (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ s)
    -- Map `n ∈ F_ins` injectively to `(k, m) = (n.factorization p, n / p^k) ∈ range (X+1) ×ˢ F_s`.
    let g : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ (n.factorization p))
    have hg_inj : Set.InjOn g (F_ins : Set ℕ) := by
      intro a _ b _ hab
      dsimp only [g] at hab
      have h1 : a.factorization p = b.factorization p := congrArg Prod.fst hab
      have h2 : a / p ^ (a.factorization p) = b / p ^ (b.factorization p) := congrArg Prod.snd hab
      rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd a p),
          ← Nat.mul_div_cancel' (Nat.ordProj_dvd b p), h2, h1]
    have hg_sub : F_ins.image g ⊆ (Finset.range (X + 1)) ×ˢ F_s := by
      intro pair hpair
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hpair
      have hn' := Finset.mem_filter.mp hn
      have hnI := Finset.mem_Icc.mp hn'.1
      dsimp only [g]
      set k := n.factorization p
      set m := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hpk_pos : 0 < p ^ k := pow_pos hp_prime.pos k
      have hm_eq : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hm_dvd : m ∣ n := ⟨p ^ k, by linarith⟩
      have hm_pos : 0 < m := by
        have hn1 : 1 ≤ n := hnI.1
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, mul_zero] at hm_eq
        omega
      have hk_le : k ≤ X := by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_prime.two_le k
        have h3 : p ^ k ≤ n := Nat.le_of_dvd (by omega) hpk_dvd
        omega
      have hp_not_m : ¬ p ∣ m := by
        intro hpm
        have hsucc : p ^ (k + 1) ∣ n := by
          obtain ⟨t, ht⟩ := hpm
          refine ⟨t, ?_⟩
          rw [pow_succ, mul_assoc, ← ht]
          exact hm_eq.symm
        exact Nat.pow_succ_factorization_not_dvd (by omega : n ≠ 0) hp_prime hsucc
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨by omega, ⟨by omega, le_trans (Nat.le_of_dvd (by omega) hm_dvd) hnI.2⟩, ?_⟩
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqm := Nat.dvd_of_mem_primeFactors hq
      have hqn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans hqm hm_dvd, by omega⟩
      rcases Finset.mem_insert.mp (hn'.2 hqn) with rfl | hqs
      · exact absurd hqm hp_not_m
      · exact hqs
    have hsum_img : ∑ n ∈ F_ins, (1 : ℝ) / (n : ℝ) =
        ∑ pair ∈ F_ins.image g, ((1 : ℝ) / (p : ℝ)) ^ pair.1 * ((1 : ℝ) / (pair.2 : ℝ)) := by
      rw [Finset.sum_image hg_inj]
      refine Finset.sum_congr rfl fun n hn => ?_
      dsimp only [g]
      have hmul : p ^ (n.factorization p) * (n / p ^ (n.factorization p)) = n :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hmulR : ((p : ℝ) ^ (n.factorization p)) * ((n / p ^ (n.factorization p) : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hmul
      rw [← hmulR, one_div_pow]
      ring
    have hsum_le : ∑ pair ∈ F_ins.image g, ((1 : ℝ) / (p : ℝ)) ^ pair.1 * ((1 : ℝ) / (pair.2 : ℝ)) ≤
        ∑ pair ∈ (Finset.range (X + 1)) ×ˢ F_s, ((1 : ℝ) / (p : ℝ)) ^ pair.1 * ((1 : ℝ) / (pair.2 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hg_sub (fun _ _ _ => by positivity)
    have hsum_prod :
        ∑ pair ∈ (Finset.range (X + 1)) ×ˢ F_s, ((1 : ℝ) / (p : ℝ)) ^ pair.1 * ((1 : ℝ) / (pair.2 : ℝ)) =
        (∑ k ∈ Finset.range (X + 1), ((1 : ℝ) / (p : ℝ)) ^ k) * (∑ m ∈ F_s, (1 : ℝ) / (m : ℝ)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
    have hgeom := geom_sum_inv_prime_le hp_prime.two_le X
    have hih := ih hs_prime
    have h1p_pos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hprod_nn : 0 ≤ ∏ q ∈ s, (1 / (1 - 1 / (q : ℝ))) :=
      Finset.prod_nonneg fun q hq => by
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hs_prime q hq).two_le
        have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
        have : 0 < 1 - 1 / (q : ℝ) := by linarith
        positivity
    rw [Finset.prod_insert hp_not]
    calc ∑ n ∈ F_ins, (1 : ℝ) / (n : ℝ)
        ≤ (∑ k ∈ Finset.range (X + 1), ((1 : ℝ) / (p : ℝ)) ^ k) * (∑ m ∈ F_s, (1 : ℝ) / (m : ℝ)) := by
          linarith [hsum_img, hsum_le, hsum_prod]
      _ ≤ (1 / (1 - 1 / (p : ℝ))) * ∏ q ∈ s, (1 / (1 - 1 / (q : ℝ))) :=
          mul_le_mul hgeom hih (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

/-- For any threshold `P0` and `ε > 0`, the tail prime product `∏_{p ∈ (P0, X]} (1 - 1/p)`
becomes strictly smaller than `ε` for sufficiently large `X`. -/
private lemma exists_tail_prime_prod_lt (P0 : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℕ, P0 ≤ X ∧
      ∏ p ∈ (Finset.Icc (P0 + 1) X).filter Nat.Prime, (1 - 1 / (p : ℝ)) < ε := by
  set P_lo := (Finset.Icc 1 P0).filter Nat.Prime
  have hPlo_pos : 0 < ∏ p ∈ P_lo, (1 - 1 / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  -- Choose `k` large enough that `2^k ≥ P0` and `1 / (1 + k / 2) < ε * ∏_{p ≤ P0} (1 - 1/p)`.
  set c := ε * ∏ p ∈ P_lo, (1 - 1 / (p : ℝ))
  have hc_pos : 0 < c := mul_pos hε hPlo_pos
  set k : ℕ := max P0 (2 * Nat.ceil (1 / c) + 2)
  refine ⟨2 ^ k, ?_, ?_⟩
  · have h1 : P0 ≤ k := le_max_left _ _
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  · set X := 2 ^ k
    set P_all := (Finset.Icc 1 X).filter Nat.Prime
    set P_hi := (Finset.Icc (P0 + 1) X).filter Nat.Prime
    have hX_ge_P0 : P0 ≤ X := by
      have : P0 ≤ k := le_max_left _ _
      have : k < 2 ^ k := Nat.lt_two_pow_self
      omega
    have hsplit : P_all = P_lo ∪ P_hi := by
      ext p
      simp only [P_all, P_lo, P_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases h : p ≤ P0
        · exact Or.inl ⟨⟨h1, h⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hdisj : Disjoint P_lo P_hi := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [P_lo, P_hi, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
      omega
    have hprod_split : ∏ p ∈ P_all, (1 - 1 / (p : ℝ)) =
        (∏ p ∈ P_lo, (1 - 1 / (p : ℝ))) * (∏ p ∈ P_hi, (1 - 1 / (p : ℝ))) := by
      rw [hsplit, Finset.prod_union hdisj]
    -- Every `n ∈ Icc 1 X` has `n.primeFactors ⊆ P_all`.
    have hall_smooth : (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ P_all) = Finset.Icc 1 X := by
      rw [Finset.filter_eq_self]
      intro n hn p hp
      have hqp := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      have hnI := Finset.mem_Icc.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_le, le_trans (Nat.le_of_dvd (by omega) hpn) hnI.2⟩, hqp⟩
    have heuler := smooth_harmonic_le_euler_prod X P_all (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [hall_smooth] at heuler
    have hharm := harmonic_sum_ge k
    have hinv_ge : 1 + (k : ℝ) / 2 ≤ ∏ p ∈ P_all, (1 / (1 - 1 / (p : ℝ))) := le_trans hharm heuler
    have hPall_pos : 0 < ∏ p ∈ P_all, (1 - 1 / (p : ℝ)) := by
      refine Finset.prod_pos fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hprod_inv : ∏ p ∈ P_all, (1 / (1 - 1 / (p : ℝ))) = (∏ p ∈ P_all, (1 - 1 / (p : ℝ)))⁻¹ := by
      simp [one_div, Finset.prod_inv_distrib]
    rw [hprod_inv] at hinv_ge
    have hPall_le : ∏ p ∈ P_all, (1 - 1 / (p : ℝ)) ≤ 1 / (1 + (k : ℝ) / 2) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hinv_ge (le_of_lt hPall_pos)
      rw [mul_inv_cancel₀ (ne_of_gt hPall_pos)] at this
      linarith
    have hsmall : 1 / (1 + (k : ℝ) / 2) < c := by
      have hk_ge : 2 * Nat.ceil (1 / c) + 2 ≤ k := le_max_right _ _
      have hkR : (2 : ℝ) * (Nat.ceil (1 / c) : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk_ge
      have hceil : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
      have h1 : 1 / c < 1 + (k : ℝ) / 2 := by linarith
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hc_pos] at h1
      linarith
    have hlt : (∏ p ∈ P_lo, (1 - 1 / (p : ℝ))) * (∏ p ∈ P_hi, (1 - 1 / (p : ℝ))) <
        ε * (∏ p ∈ P_lo, (1 - 1 / (p : ℝ))) := by
      linarith [hprod_split, hPall_le, hsmall]
    nlinarith

/-- Helper: `φ(∏ p ∈ S, p) / (∏ p ∈ S, p) = ∏ p ∈ S, (1 - 1 / p)` for any finite set of primes. -/
private lemma prod_primes_totient_ratio' (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (φ (∏ p ∈ S, p) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS p hp).pos
  have hne : ((∏ p ∈ S, p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hR := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (∏ p ∈ S, p))
  rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR
  rw [hR, mul_div_cancel_left₀ _ hne]
  have hpf : (∏ p ∈ S, p).primeFactors = S := by
    ext q
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hdvd, _⟩
      have hdvd_mem : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) → q ∣ ∏ p ∈ T, p → q ∈ T := by
        intro T
        classical
        induction T using Finset.induction_on with
        | empty =>
          intro _ h1
          simp only [Finset.prod_empty] at h1
          exact absurd h1 hq.not_dvd_one
        | @insert p t hp ih =>
          intro hT hd
          rw [Finset.prod_insert hp] at hd
          rcases hq.dvd_mul.mp hd with hqp | hqt
          · have hpp := hT p (Finset.mem_insert_self p t)
            rcases hpp.eq_one_or_self_of_dvd q hqp with h1 | rfl
            · exact absurd h1 hq.ne_one
            · exact Finset.mem_insert_self q t
          · exact Finset.mem_insert_of_mem (ih (fun r hr => hT r (Finset.mem_insert_of_mem hr)) hqt)
      exact hdvd_mem S hS hdvd
    · intro hqS
      exact ⟨hS q hqS, Finset.dvd_prod_of_mem _ hqS, hpos.ne'⟩
  rw [hpf]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
  push_cast
  field_simp

/-- **Density of Totient Values (with arbitrarily large `m`)**:
For every `0 < a < b < 1` and every `N : ℕ`, there exists `m ≥ N` with `a < φ(m) / m < b`. -/
theorem totient_values_dense_Ioo {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ a < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) < b := by
  -- Pick `P0` large enough that `1 - 1 / p > a / b` for all `p > P0`.
  set P0 : ℕ := Nat.ceil (b / (b - a)) + 1
  have hP0_bound : ∀ p : ℕ, P0 < p → a / b < 1 - 1 / (p : ℝ) := by
    intro p hp
    have hb_pos : 0 < b := lt_trans ha hab
    have hba_pos : 0 < b - a := by linarith
    have hp_ge : b / (b - a) < (p : ℝ) := by
      have h1 : b / (b - a) ≤ (Nat.ceil (b / (b - a)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (b / (b - a)) : ℝ) + 1 < (p : ℝ) := by
        have : P0 < p := hp
        have : (P0 : ℝ) < (p : ℝ) := by exact_mod_cast this
        dsimp [P0] at this; push_cast at this; linarith
      linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith [div_pos hb_pos hba_pos]
    have hinv : 1 / (p : ℝ) < (b - a) / b := by
      rw [div_lt_div_iff₀ hp_pos hb_pos, one_mul]
      rw [div_lt_iff₀ hba_pos] at hp_ge
      linarith
    have : a / b = 1 - (b - a) / b := by field_simp; ring
    linarith
  obtain ⟨X, hP0X, hX_lt⟩ := exists_tail_prime_prod_lt P0 (lt_trans ha hab)
  -- Take the minimal `K` such that `∏_{p ∈ (P0, K] prime} (1 - 1/p) < b`.
  classical
  let prop : ℕ → Prop := fun K =>
    ∏ p ∈ (Finset.Icc (P0 + 1) K).filter Nat.Prime, (1 - 1 / (p : ℝ)) < b
  have hex : ∃ K, prop K := ⟨X, hX_lt⟩
  let K : ℕ := Nat.find hex
  have hK_lt : ∏ p ∈ (Finset.Icc (P0 + 1) K).filter Nat.Prime, (1 - 1 / (p : ℝ)) < b :=
    Nat.find_spec hex
  have hK_gt_P0 : P0 < K := by
    by_contra hle
    have hempty : (Finset.Icc (P0 + 1) K).filter Nat.Prime = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      rw [Finset.mem_Icc] at hp
      omega
    rw [hempty, Finset.prod_empty] at hK_lt
    linarith
  have hK1_ge : b ≤ ∏ p ∈ (Finset.Icc (P0 + 1) (K - 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
    have hnot := Nat.find_min hex (by omega : K - 1 < K)
    exact le_of_not_gt hnot
  have hK_prime : K.Prime := by
    by_contra hnotp
    have heq : (Finset.Icc (P0 + 1) K).filter Nat.Prime =
        (Finset.Icc (P0 + 1) (K - 1)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        refine ⟨⟨h1, ?_⟩, hp⟩
        have : p ≠ K := fun h => hnotp (h ▸ hp)
        omega
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨⟨h1, by omega⟩, hp⟩
    rw [heq] at hK_lt
    linarith
  have hK_split : (Finset.Icc (P0 + 1) K).filter Nat.Prime =
      insert K ((Finset.Icc (P0 + 1) (K - 1)).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨h1, by omega⟩, hp⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨by omega, le_rfl⟩, hK_prime⟩
      · exact ⟨⟨h1, by omega⟩, hp⟩
  have hK_not_in : K ∉ (Finset.Icc (P0 + 1) (K - 1)).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hK_gt_a : a < ∏ p ∈ (Finset.Icc (P0 + 1) K).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
    rw [hK_split, Finset.prod_insert hK_not_in]
    have hfac := hP0_bound K hK_gt_P0
    have hfac_pos : 0 < 1 - 1 / (K : ℝ) := lt_trans (div_pos ha (lt_trans ha hab)) hfac
    have h1 : (a / b) * b < (1 - 1 / (K : ℝ)) *
        ∏ p ∈ (Finset.Icc (P0 + 1) (K - 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
      have hstep1 : (a / b) * b < (1 - 1 / (K : ℝ)) * b :=
        mul_lt_mul_of_pos_right hfac (lt_trans ha hab)
      have hstep2 : (1 - 1 / (K : ℝ)) * b ≤
          (1 - 1 / (K : ℝ)) * ∏ p ∈ (Finset.Icc (P0 + 1) (K - 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hK1_ge (le_of_lt hfac_pos)
      linarith
    have hab_eq : (a / b) * b = a := div_mul_cancel₀ a (ne_of_gt (lt_trans ha hab))
    linarith
  -- Let `m0 = ∏_{p ∈ (P0, K] prime} p`, then scale by `K^N` so `m = K^N * m0 ≥ N` with same `φ(m)/m`.
  set S := (Finset.Icc (P0 + 1) K).filter Nat.Prime
  set m0 := ∏ p ∈ S, p
  have hK_mem_S : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hK_prime⟩
  have hm0_pos : 0 < m0 := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hratio0 : (φ m0 : ℝ) / (m0 : ℝ) = ∏ p ∈ S, (1 - 1 / (p : ℝ)) :=
    prod_primes_totient_ratio' S (fun p hp => (Finset.mem_filter.mp hp).2)
  set m := K ^ N * m0
  have hm_ge_N : N ≤ m := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h2 : 2 ^ N ≤ K ^ N := Nat.pow_le_pow_left hK_prime.two_le N
    have h3 : K ^ N ≤ K ^ N * m0 := Nat.le_mul_of_pos_right _ hm0_pos
    omega
  have hratio_eq : (φ m : ℝ) / (m : ℝ) = (φ m0 : ℝ) / (m0 : ℝ) := by
    have hm_pos : 0 < m := mul_pos (pow_pos hK_prime.pos N) hm0_pos
    have hpf_eq : m.primeFactors = m0.primeFactors := by
      ext q
      rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hqm, _⟩
        refine ⟨hq, ?_, hm0_pos.ne'⟩
        rcases hq.dvd_mul.mp hqm with hqK | hqm0
        · have hqK' : q ∣ K := hq.dvd_of_dvd_pow hqK
          rcases hK_prime.eq_one_or_self_of_dvd q hqK' with h1 | rfl
          · exact absurd h1 hq.ne_one
          · exact Finset.dvd_prod_of_mem _ hK_mem_S
        · exact hqm0
      · rintro ⟨hq, hqm0, _⟩
        exact ⟨hq, dvd_mul_of_dvd_right hqm0 _, hm_pos.ne'⟩
    have hR1 := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors m)
    have hR0 := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors m0)
    rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR1 hR0
    rw [hR1, hR0, mul_div_cancel_left₀ _ (by exact_mod_cast hm_pos.ne'),
        mul_div_cancel_left₀ _ (by exact_mod_cast hm0_pos.ne'), hpf_eq]
  exact ⟨m, hm_ge_N, by rw [hratio_eq, hratio0]; exact hK_gt_a, by rw [hratio_eq, hratio0]; exact hK_lt⟩

/-! ## 2. Non-Differentiability at Well-Approximable Points & Comeager Set -/

/-- **Well-Approximable Non-Differentiability Theorem**:
For ANY distribution function `f` of `φ(n)/n` and ANY `x ∈ (0, 1)` admitting infinitely many
integers `m ≥ 1` with `0 < φ(m) / m - x ≤ 1 / m ^ 3`, `f` has **no finite derivative** at `x`. -/
theorem erdos_50_not_deriv_of_well_approx {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (happrox : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 0 < (φ m : ℝ) / (m : ℝ) - x ∧
      (φ m : ℝ) / (m : ℝ) - x ≤ 1 / ((m : ℝ) ^ 3)) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x := by
  rintro ⟨y, hy⟩
  have hy_slope : Tendsto (slope f x) (𝓝[Set.Icc 0 1 \ {x}] x) (𝓝 y) := by
    rwa [← hasDerivWithinAt_iff_tendsto_slope]
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hy_slope 1 one_pos
  set B : ℝ := max 1 (y + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left 1 (y + 1))
  have hB_ge : y + 1 ≤ B := le_max_right 1 (y + 1)
  -- Pick threshold `N` large enough for both geometry (`δ < min η (min (x/2) (1-x))`) and `m ≥ (24 * B)^2`.
  set r : ℝ := min η (min (x / 2) (1 - x))
  have hr_pos : 0 < r := lt_min hη_pos (lt_min (by linarith) (by linarith))
  set N : ℕ := max 2 (max (Nat.ceil (1 / r) + 1) (Nat.ceil ((24 * B) ^ 2) + 1))
  obtain ⟨m, hmN, hδ_pos, hδ_le⟩ := happrox N
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hmN
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set xm : ℝ := (φ m : ℝ) / (m : ℝ)
  set δ : ℝ := xm - x
  have hδ_pos' : 0 < δ := hδ_pos
  have hδ_le' : δ ≤ 1 / ((m : ℝ) ^ 3) := hδ_le
  have hxm_le1 : xm ≤ 1 := by
    dsimp [xm]
    rw [div_le_one hm_pos]
    exact_mod_cast Nat.totient_le m
  have hδ_lt_r : δ < r := by
    have hm_gt : 1 / r < (m : ℝ) := by
      have h1 : 1 / r ≤ (Nat.ceil (1 / r) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (1 / r) + 1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmN
      have h2R : (Nat.ceil (1 / r) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2
      linarith
    have hm_le_cube : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have hcube : (m : ℝ) ^ 3 = (m : ℝ) * (m : ℝ) ^ 2 := by ring
      nlinarith
    have hinv : 1 / ((m : ℝ) ^ 3) < r := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hr_pos] at hm_gt
      nlinarith
    linarith [hδ_le']
  have hδ_lt_η : δ < η := lt_of_lt_of_le hδ_lt_r (min_le_left _ _)
  have hδ_lt_x2 : δ < x / 2 := lt_of_lt_of_le hδ_lt_r (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_lt_1x : δ < 1 - x := lt_of_lt_of_le hδ_lt_r (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Upper bound `f (x + δ) - f (x - δ) < 2 * B * δ` from `hη`.
  have hplus : f (x + δ) - f x < B * δ := by
    have hmem : x + δ ∈ Set.Icc (0 : ℝ) 1 \ {x} :=
      ⟨⟨by linarith, by linarith⟩, by simp only [Set.mem_singleton_iff]; linarith⟩
    have hdist : dist (x + δ) x < η := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]; exact hδ_lt_η
    have hlt1 := hη hmem hdist
    rw [Real.dist_eq, slope_def_field, add_sub_cancel_left] at hlt1
    have hlt2 : (f (x + δ) - f x) / δ < B := by linarith [(abs_lt.mp hlt1).2]
    rwa [div_lt_iff₀ hδ_pos] at hlt2
  have hminus : f x - f (x - δ) < B * δ := by
    have hmem : x - δ ∈ Set.Icc (0 : ℝ) 1 \ {x} :=
      ⟨⟨by linarith, by linarith⟩, by simp only [Set.mem_singleton_iff]; linarith⟩
    have hdist : dist (x - δ) x < η := by
      rw [Real.dist_eq, show x - δ - x = -δ by ring, abs_neg, abs_of_pos hδ_pos]; exact hδ_lt_η
    have hlt1 := hη hmem hdist
    rw [Real.dist_eq, slope_def_field, show x - δ - x = -δ by ring] at hlt1
    have heq : (f (x - δ) - f x) / (-δ) = (f x - f (x - δ)) / δ := by field_simp; ring
    rw [heq] at hlt1
    have hlt2 : (f x - f (x - δ)) / δ < B := by linarith [(abs_lt.mp hlt1).2]
    rwa [div_lt_iff₀ hδ_pos] at hlt2
  have hdiff_upper : f xm - f (xm - 2 * δ) < 2 * B * δ := by
    have h1 : xm = x + δ := by dsimp [δ]; ring
    have h2 : xm - 2 * δ = x - δ := by dsimp [δ]; ring
    rw [h2, h1]
    linarith
  -- Lower bound `f xm - f (xm - 2 * δ) ≥ 1 / (4 * m * √(2 * M + 1))` from `dist_left_increment_ge_at_totient`.
  have hinc := dist_left_increment_ge_at_totient hf (by omega : 1 ≤ m)
    (by linarith : 0 < 2 * δ) (by dsimp [δ]; linarith : 2 * δ < xm)
  set M : ℕ := max m (Nat.ceil (2 * xm / (2 * δ)) + 1)
  have hδ_lt_1 : δ < 1 := by linarith
  have h1_lt_inv : 1 < 1 / δ := by rw [lt_div_iff₀ hδ_pos']; linarith
  have hM_le : (M : ℝ) ≤ 3 / δ := by
    have hm_le_inv : (m : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos']
      have h1 : (m : ℝ) * δ ≤ (m : ℝ) * (1 / ((m : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left hδ_le' (le_of_lt hm_pos)
      have h2 : (m : ℝ) * (1 / ((m : ℝ) ^ 3)) ≤ 1 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        have hsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        have hcube : (m : ℝ) ^ 3 = (m : ℝ) * (m : ℝ) ^ 2 := by ring
        rw [mul_one_div, div_le_one (by positivity)]
        nlinarith
      linarith
    have hceil_lt : (Nat.ceil (2 * xm / (2 * δ)) : ℝ) < 1 / δ + 1 := by
      have hratio_le : 2 * xm / (2 * δ) ≤ 1 / δ := by
        rw [div_le_div_iff₀ (by positivity) hδ_pos']
        nlinarith
      have hclt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * xm / (2 * δ))
      linarith
    have hM_R : (M : ℝ) = max (m : ℝ) ((Nat.ceil (2 * xm / (2 * δ)) : ℝ) + 1) := by
      dsimp [M]; push_cast; rfl
    rw [hM_R]
    have h3 : 3 / δ = 1 / δ + 2 * (1 / δ) := by ring
    refine max_le (by linarith [div_pos one_pos hδ_pos']) ?_
    linarith
  have hsqrt_le : Real.sqrt (2 * (M : ℝ) + 1) ≤ 3 / Real.sqrt δ := by
    have h1 : 2 * (M : ℝ) + 1 ≤ 9 / δ := by
      have h9 : 9 / δ = 6 / δ + 3 * (1 / δ) := by ring
      have h6 : 2 * (3 / δ) = 6 / δ := by ring
      linarith
    calc Real.sqrt (2 * (M : ℝ) + 1)
        ≤ Real.sqrt (9 / δ) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 9 / Real.sqrt δ := Real.sqrt_div (by norm_num) _
      _ = 3 / Real.sqrt δ := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrtδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos'
  have hlb : Real.sqrt δ / (12 * (m : ℝ)) ≤ 1 / (4 * (m : ℝ) * Real.sqrt (2 * (M : ℝ) + 1)) := by
    have hsq_pos : 0 < Real.sqrt (2 * (M : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 4 * (m : ℝ) * Real.sqrt δ)
    have hrhs : 4 * (m : ℝ) * Real.sqrt δ * (3 / Real.sqrt δ) = 12 * (m : ℝ) := by field_simp; ring
    linarith
  have hchain : Real.sqrt δ / (12 * (m : ℝ)) < 2 * B * δ := by
    dsimp [M] at hlb
    linarith
  -- Deduce `1 < 24 * B * m * √δ`, square it, and contradict `δ ≤ 1 / m^3` and `m > (24 * B)^2`.
  have hstep1 : Real.sqrt δ < 24 * B * (m : ℝ) * δ := by
    rw [div_lt_iff₀ (by positivity)] at hchain
    linarith
  have hstep2 : 1 < 24 * B * (m : ℝ) * Real.sqrt δ := by
    have h1 : 1 * Real.sqrt δ < (24 * B * (m : ℝ) * Real.sqrt δ) * Real.sqrt δ := by
      have hrhs : (24 * B * (m : ℝ) * Real.sqrt δ) * Real.sqrt δ = 24 * B * (m : ℝ) * δ := by
        calc (24 * B * (m : ℝ) * Real.sqrt δ) * Real.sqrt δ
            = 24 * B * (m : ℝ) * (Real.sqrt δ * Real.sqrt δ) := by ring
          _ = 24 * B * (m : ℝ) * δ := by rw [Real.mul_self_sqrt (le_of_lt hδ_pos')]
      calc 1 * Real.sqrt δ = Real.sqrt δ := one_mul _
        _ < 24 * B * (m : ℝ) * δ := hstep1
        _ = (24 * B * (m : ℝ) * Real.sqrt δ) * Real.sqrt δ := hrhs.symm
    exact lt_of_mul_lt_mul_right h1 (le_of_lt hsqrtδ_pos)
  have hsq : 1 < (24 * B) ^ 2 * (m : ℝ) ^ 2 * δ := by
    have h1 := mul_self_lt_mul_self zero_le_one hstep2
    have h2 : (24 * B * (m : ℝ) * Real.sqrt δ) * (24 * B * (m : ℝ) * Real.sqrt δ) =
        (24 * B) ^ 2 * (m : ℝ) ^ 2 * δ := by
      have : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt (le_of_lt hδ_pos')
      calc (24 * B * (m : ℝ) * Real.sqrt δ) * (24 * B * (m : ℝ) * Real.sqrt δ)
          = (24 * B) ^ 2 * (m : ℝ) ^ 2 * (Real.sqrt δ * Real.sqrt δ) := by ring
        _ = (24 * B) ^ 2 * (m : ℝ) ^ 2 * δ := by rw [this]
    linarith
  have hcontr : (m : ℝ) < (24 * B) ^ 2 := by
    have h1 : (24 * B) ^ 2 * (m : ℝ) ^ 2 * δ ≤ (24 * B) ^ 2 * (m : ℝ) ^ 2 * (1 / ((m : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_left hδ_le' (by positivity)
    have h2 : (24 * B) ^ 2 * (m : ℝ) ^ 2 * (1 / ((m : ℝ) ^ 3)) = (24 * B) ^ 2 / (m : ℝ) := by
      field_simp
    have h3 : 1 < (24 * B) ^ 2 / (m : ℝ) := by linarith
    rwa [lt_div_iff₀ hm_pos, one_mul] at h3
  have hm_ge_B : (24 * B) ^ 2 < (m : ℝ) := by
    have h1 : (24 * B) ^ 2 ≤ (Nat.ceil ((24 * B) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil ((24 * B) ^ 2) + 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmN
    have h2R : (Nat.ceil ((24 * B) ^ 2) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2
    linarith
  linarith

/-- **Comeager (`G_δ`) Non-Differentiability Theorem for Erdős Problem #50**:
For ANY distribution function `f` of `φ(n)/n`, there is a countable family of open sets
`U : ℕ → Set ℝ`, each intersecting every nonempty open subinterval `(a, b) ⊆ (0, 1)`,
such that `f` has **NO finite derivative** at any point of `(0, 1) ∩ ⋂ N, U N`. -/
theorem erdos_50_comeager_not_deriv {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    ∃ U : ℕ → Set ℝ,
      (∀ N, IsOpen (U N)) ∧
      (∀ N, ∀ a b : ℝ, 0 < a → a < b → b < 1 → (Set.Ioo a b ∩ U N).Nonempty) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1 ∩ ⋂ N, U N,
        ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x) := by
  let U : ℕ → Set ℝ := fun N =>
    ⋃ (m : ℕ) (_ : N ≤ m), Set.Ioo ((φ m : ℝ) / (m : ℝ) - 1 / ((m : ℝ) ^ 3)) ((φ m : ℝ) / (m : ℝ))
  refine ⟨U, ?_, ?_, ?_⟩
  · intro N
    exact isOpen_iUnion fun m => isOpen_iUnion fun _ => isOpen_Ioo
  · intro N a b ha hab hb
    obtain ⟨m, hmN, hma, hmb⟩ := totient_values_dense_Ioo ha hab hb (max N 1)
    have hm1 : 1 ≤ m := le_trans (le_max_right N 1) hmN
    have hmN' : N ≤ m := le_trans (le_max_left N 1) hmN
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    set xm := (φ m : ℝ) / (m : ℝ)
    set lo := max a (xm - 1 / ((m : ℝ) ^ 3))
    have hinv_pos : (0 : ℝ) < 1 / ((m : ℝ) ^ 3) := by positivity
    have hlo_lt : lo < xm := max_lt hma (by linarith)
    have hlo_ge_a : a ≤ lo := le_max_left _ _
    have hlo_ge_xm : xm - 1 / ((m : ℝ) ^ 3) ≤ lo := le_max_right _ _
    refine ⟨(lo + xm) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp only [U]
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hmN', ⟨by linarith, by linarith⟩⟩⟩
  · intro x hx
    have hx_Ioo := hx.1
    have hx_inter := hx.2
    refine erdos_50_not_deriv_of_well_approx hf hx_Ioo.1 hx_Ioo.2 fun N => ?_
    have hxN : x ∈ U N := Set.mem_iInter.mp hx_inter N
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hxN
    obtain ⟨hmN, hxIoo⟩ := Set.mem_iUnion.mp hm
    exact ⟨m, hmN, by linarith [hxIoo.2], by linarith [hxIoo.1]⟩

end Erdos50.Comeager
