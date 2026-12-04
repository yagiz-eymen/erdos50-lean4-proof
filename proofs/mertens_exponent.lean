import proofs.strict_mono_and_atoms
import Mathlib.Data.Nat.Choose.Sum

/-!
# Erdős Problem #50: Elementary Chebyshev-Mertens Lower Bound & Exponent-1 Non-Differentiability

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`):
1. `primorial_le_four_pow`: Erdős's 1932 elementary bound `∏_{p ≤ n prime} p ≤ 4 ^ n`.
2. `sum_inv_prime_dyadic_le`: Dyadic prime reciprocal bound `∑_{2^j < p ≤ 2^(j+1)} 1 / p ≤ 4 / j`.
3. `primorial_totient_mertens_lb`: Elementary Mertens-type lower bound
   `Real.exp (-6) / (2 * (Nat.log 2 M + 1) ^ 6) ≤ φ(primorialUpTo M) / primorialUpTo M`
   (exponentially sharper than `1 / (2 * √(2*M + 1))`).
4. `dist_left_increment_mertens_lb`: Logarithmic left-increment lower bound
   `Real.exp (-6) / (4 * m * (Nat.log 2 M + 1) ^ 6) ≤ f x - f (x - h)`.
5. `erdos_50_not_deriv_mertens_exponent`: Drops the non-differentiability approximation exponent
   from `m^2` all the way down to **exponent 1** (`m * (log_2 m + 2)^8`):
   for EVERY `x ∈ (0, 1)` admitting infinitely many `m ≥ 1` with
   `0 < φ(m) / m - x ≤ 1 / (m * (Nat.log 2 m + 2) ^ 8)`, `f` has **NO finite derivative** at `x`.
-/

namespace Erdos50.MertensExponent

open Filter Set Finset Topology Erdos50 Erdos50.Comeager Erdos50.StrictMonoAndAtoms
open scoped Nat

/-! ## 1. Erdős (1932) Elementary Primorial Bound `∏_{p ≤ n} p ≤ 4 ^ n` -/

private lemma nat_coprime_prod_right' {p : ℕ} {s : Finset ℕ}
    (h : ∀ q ∈ s, Nat.Coprime p q) : Nat.Coprime p (∏ q ∈ s, q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self q s)).mul_right
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

private lemma prod_primes_dvd' {S : Finset ℕ} {n : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hpp := hS p (Finset.mem_insert_self p s)
    have hpd := hdvd p (Finset.mem_insert_self p s)
    have hsd := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
                   (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      nat_coprime_prod_right' fun q hq =>
        (Nat.coprime_primes hpp (hS q (Finset.mem_insert_of_mem hq))).mpr (fun h => hp (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd hpd hsd

private lemma choose_two_mul_add_one_le (k : ℕ) : Nat.choose (2 * k + 1) k ≤ 4 ^ k := by
  have hsymm : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    have h1 := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    have h2 : 2 * k + 1 - k = k + 1 := by omega
    rwa [h2] at h1
  have hsum : ∑ i ∈ Finset.range (2 * k + 2), Nat.choose (2 * k + 1) i = 2 ^ (2 * k + 1) :=
    Nat.sum_range_choose (2 * k + 1)
  have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have hle := Finset.sum_le_sum_of_subset hsub
    (f := fun i => Nat.choose (2 * k + 1) i)
  have hpair : ∑ i ∈ ({k, k + 1} : Finset ℕ), Nat.choose (2 * k + 1) i =
      2 * Nat.choose (2 * k + 1) k := by
    rw [Finset.sum_pair (by omega : k ≠ k + 1), hsymm]
    omega
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, mul_comm, show (2 : ℕ) ^ (2 * k) = (2 ^ 2) ^ k by rw [← pow_mul]]
    norm_num
  omega

private lemma prime_not_dvd_factorial {p n : ℕ} (hp : p.Prime) (h : n < p) : ¬ p ∣ n ! := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have : p ≤ n + 1 := Nat.le_of_dvd (by omega) h1
      omega
    · exact ih (by omega) h2

/-- **Erdős (1932) Elementary Primorial Bound**: `primorialUpTo n ≤ 4 ^ n` for all `n : ℕ`. -/
theorem primorial_le_four_pow (n : ℕ) : primorialUpTo n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n ≤ 2
    · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> decide
    · by_cases heven : n % 2 = 0
      · -- Even `n ≥ 4` is composite, so `primorialUpTo n = primorialUpTo (n - 1) ≤ 4^(n-1) ≤ 4^n`.
        have hnotp : ¬ n.Prime := by
          intro hp
          rcases hp.eq_two_or_odd with rfl | hodd <;> omega
        have heq : primorialUpTo n = primorialUpTo (n - 1) := by
          unfold primorialUpTo
          congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2'⟩, hp⟩
            have hne : p ≠ n := fun h => hnotp (h ▸ hp)
            exact ⟨⟨h1, by omega⟩, hp⟩
          · rintro ⟨⟨h1, h2'⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [heq]
        calc primorialUpTo (n - 1)
            ≤ 4 ^ (n - 1) := ih (n - 1) (by omega)
          _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      · -- Odd `n = 2 * k + 1` (`k ≥ 1`): split at `k + 1`.
        set k := n / 2
        have hn_eq : n = 2 * k + 1 := by omega
        have hk1 : 1 ≤ k := by omega
        rw [hn_eq]
        unfold primorialUpTo
        set P_all := (Finset.Icc 1 (2 * k + 1)).filter Nat.Prime
        set P_lo := (Finset.Icc 1 (k + 1)).filter Nat.Prime
        set P_hi := (Finset.Icc (k + 2) (2 * k + 1)).filter Nat.Prime
        have hsplit : P_all = P_lo ∪ P_hi := by
          ext p
          simp only [P_all, P_lo, P_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2'⟩, hp⟩
            by_cases h : p ≤ k + 1
            · exact Or.inl ⟨⟨h1, h⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, h2'⟩, hp⟩
          · rintro (⟨⟨h1, h2'⟩, hp⟩ | ⟨⟨h1, h2'⟩, hp⟩)
            · exact ⟨⟨h1, by omega⟩, hp⟩
            · exact ⟨⟨by omega, h2'⟩, hp⟩
        have hdisj : Disjoint P_lo P_hi := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [P_lo, P_hi, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
          omega
        rw [hsplit, Finset.prod_union hdisj]
        have hlo : ∏ p ∈ P_lo, p ≤ 4 ^ (k + 1) := ih (k + 1) (by omega)
        have hhi_dvd : (∏ p ∈ P_hi, p) ∣ Nat.choose (2 * k + 1) k := by
          refine prod_primes_dvd' (fun p hp => (Finset.mem_filter.mp hp).2) fun p hp => ?_
          have hp' := Finset.mem_filter.mp hp
          have hpI := Finset.mem_Icc.mp hp'.1
          have hpp : p.Prime := hp'.2
          have hfact := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
          have hsub : 2 * k + 1 - k = k + 1 := by omega
          rw [hsub] at hfact
          have hp_dvd_top : p ∣ (2 * k + 1) ! := Nat.dvd_factorial hpp.pos hpI.2
          rw [← hfact] at hp_dvd_top
          have hp_not_k : ¬ p ∣ k ! := prime_not_dvd_factorial hpp (by omega)
          have hp_not_k1 : ¬ p ∣ (k + 1) ! := prime_not_dvd_factorial hpp (by omega)
          rcases hpp.dvd_mul.mp hp_dvd_top with h1 | h2
          · rcases hpp.dvd_mul.mp h1 with hc | hk'
            · exact hc
            · exact absurd hk' hp_not_k
          · exact absurd h2 hp_not_k1
        have hchoose_pos : 0 < Nat.choose (2 * k + 1) k :=
          Nat.choose_pos (by omega)
        have hhi : ∏ p ∈ P_hi, p ≤ 4 ^ k :=
          le_trans (Nat.le_of_dvd hchoose_pos hhi_dvd) (choose_two_mul_add_one_le k)
        calc (∏ p ∈ P_lo, p) * (∏ p ∈ P_hi, p)
            ≤ 4 ^ (k + 1) * 4 ^ k := Nat.mul_le_mul hlo hhi
          _ = 4 ^ (2 * k + 1) := by rw [← pow_add]; congr 1; omega

/-! ## 2. Dyadic Prime-Reciprocal Bound & Mertens-Type Lower Bound -/

/-- Dyadic prime-reciprocal bound: `∑_{2^j < p ≤ 2^(j+1)} 1 / p ≤ 4 / j` for `j ≥ 1`. -/
private lemma sum_inv_prime_dyadic_le {j : ℕ} (hj : 1 ≤ j) :
    ∑ p ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      4 / (j : ℝ) := by
  set B := (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ j * ((j : ℝ) * Real.log 2) := by positivity
  have hterm : ∀ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / ((2 : ℝ) ^ j * ((j : ℝ) * Real.log 2)) := by
    intro p hp
    have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have hp_gt : (2 : ℝ) ^ j < (p : ℝ) := by
      have : 2 ^ j < p := by omega
      exact_mod_cast this
    have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans (by positivity) hp_gt
    have hlog_ge : (j : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
      have h1 : Real.log ((2 : ℝ) ^ j) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by positivity) (le_of_lt hp_gt)
      rwa [Real.log_pow] at h1
    rw [div_le_div_iff₀ hp_pos hden_pos, one_mul, mul_comm (Real.log (p : ℝ)) (p : ℝ)]
    exact mul_le_mul (le_of_lt hp_gt) hlog_ge (by positivity) (le_of_lt hp_pos)
  have hsum1 := Finset.sum_le_sum hterm
  have hsum_div : ∑ p ∈ B, Real.log (p : ℝ) / ((2 : ℝ) ^ j * ((j : ℝ) * Real.log 2)) =
      (∑ p ∈ B, Real.log (p : ℝ)) / ((2 : ℝ) ^ j * ((j : ℝ) * Real.log 2)) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hsum_div] at hsum1
  have hB_sub : B ⊆ (Finset.Icc 1 (2 ^ (j + 1))).filter Nat.Prime := fun p hp => by
    have hp' := Finset.mem_filter.mp hp
    have hpI := Finset.mem_Icc.mp hp'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpI.2⟩, hp'.2⟩
  have hsum_log : ∑ p ∈ B, Real.log (p : ℝ) ≤ (2 : ℝ) ^ (j + 1) * Real.log 4 := by
    have h1 : ∑ p ∈ B, Real.log (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
    have h2 : ∑ p ∈ (Finset.Icc 1 (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) =
        Real.log (primorialUpTo (2 ^ (j + 1)) : ℝ) := by
      unfold primorialUpTo
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
    have h3 : Real.log (primorialUpTo (2 ^ (j + 1)) : ℝ) ≤ Real.log ((4 : ℝ) ^ (2 ^ (j + 1))) := by
      have hprim_pos : (0 : ℝ) < (primorialUpTo (2 ^ (j + 1)) : ℝ) := by
        have : 0 < primorialUpTo (2 ^ (j + 1)) := by
          unfold primorialUpTo
          exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
        exact_mod_cast this
      have hle : (primorialUpTo (2 ^ (j + 1)) : ℝ) ≤ (4 : ℝ) ^ (2 ^ (j + 1)) := by
        exact_mod_cast primorial_le_four_pow (2 ^ (j + 1))
      exact Real.log_le_log hprim_pos hle
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hdiv := div_le_div_of_nonneg_right hsum_log (le_of_lt hden_pos)
  have hrhs : (2 : ℝ) ^ (j + 1) * Real.log 4 / ((2 : ℝ) ^ j * ((j : ℝ) * Real.log 2)) = 4 / (j : ℝ) := by
    rw [pow_succ, hlog4]
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
    ring
  linarith

/-- Harmonic upper bound: `∑_{j=1}^L 1 / j ≤ 1 + Real.log L` for `L ≥ 1`. -/
private lemma harmonic_sum_le_one_add_log {L : ℕ} (hL : 1 ≤ L) :
    ∑ j ∈ Finset.Icc (1 : ℕ) L, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (L : ℝ) := by
  induction L with
  | zero => omega
  | succ L ih =>
    rcases eq_or_lt_of_le (Nat.zero_le L) with rfl | hL_pos
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1)]
      have hih := ih (by omega)
      have hstep : (1 : ℝ) / ((L + 1 : ℕ) : ℝ) ≤ Real.log ((L + 1 : ℕ) : ℝ) - Real.log (L : ℝ) := by
        have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
        have hL1_posR : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
        have hexp : 1 - 1 / ((L + 1 : ℕ) : ℝ) ≤ Real.exp (-1 / ((L + 1 : ℕ) : ℝ)) := by
          have h1 := Real.add_one_le_exp (-1 / ((L + 1 : ℕ) : ℝ))
          have h2 : 1 - 1 / ((L + 1 : ℕ) : ℝ) = -1 / ((L + 1 : ℕ) : ℝ) + 1 := by ring
          linarith
        have hfrac : 1 - 1 / ((L + 1 : ℕ) : ℝ) = (L : ℝ) / ((L + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        rw [hfrac] at hexp
        have hlog := Real.log_le_log (div_pos hL_posR hL1_posR) hexp
        rw [Real.log_div (ne_of_gt hL_posR) (ne_of_gt hL1_posR), Real.log_exp] at hlog
        have hneg : -1 / ((L + 1 : ℕ) : ℝ) = -(1 / ((L + 1 : ℕ) : ℝ)) := by ring
        linarith
      linarith

/-- Prime reciprocal sum up to `M`: `∑_{3 ≤ p ≤ M} 1 / p ≤ 4 + 4 * log (Nat.log 2 M + 1)`. -/
private lemma sum_inv_prime_le_log_log (M : ℕ) :
    ∑ p ∈ (Finset.Icc 3 M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      4 + 4 * Real.log ((Nat.log 2 M + 1 : ℕ) : ℝ) := by
  set L := Nat.log 2 M + 1
  let blk : ℕ → Finset ℕ := fun j => (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime
  have hsub : (Finset.Icc 3 M).filter Nat.Prime ⊆ (Finset.Icc 1 L).biUnion blk := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpI := Finset.mem_Icc.mp hp'.1
    set j := Nat.log 2 (p - 1)
    have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ p - 1)
    have hjL : j ≤ L := by
      have : Nat.log 2 (p - 1) ≤ Nat.log 2 M := Nat.log_mono_right (by omega)
      omega
    have hlo : 2 ^ j + 1 ≤ p := by
      have : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
      omega
    have hhi : p ≤ 2 ^ (j + 1) := by
      have : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjL⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hp'.2⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 L : Set ℕ) blk := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  calc ∑ p ∈ (Finset.Icc 3 M).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (Finset.Icc 1 L).biUnion blk, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Finset.Icc 1 L, ∑ p ∈ blk j, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ j ∈ Finset.Icc 1 L, (4 / (j : ℝ)) :=
        Finset.sum_le_sum fun j hj => sum_inv_prime_dyadic_le (Finset.mem_Icc.mp hj).1
    _ = 4 * ∑ j ∈ Finset.Icc (1 : ℕ) L, (1 : ℝ) / (j : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 4 * (1 + Real.log (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log (by omega : 1 ≤ L)) (by norm_num)
    _ = 4 + 4 * Real.log (L : ℝ) := by ring

/-- **Elementary Mertens-Type Lower Bound**:
`exp(-6) / (2 * (Nat.log 2 M + 1) ^ 6) ≤ φ(primorialUpTo M) / primorialUpTo M`. -/
theorem primorial_totient_mertens_lb (M : ℕ) :
    Real.exp (-6) / (2 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6) ≤
      (φ (primorialUpTo M) : ℝ) / (primorialUpTo M : ℝ) := by
  have hW_pos : 0 < primorialUpTo M := by
    unfold primorialUpTo
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hratio : (φ (primorialUpTo M) : ℝ) / (primorialUpTo M : ℝ) =
      ∏ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
    have hR := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (primorialUpTo M))
    rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR
    rw [hR, mul_div_cancel_left₀ _ (by exact_mod_cast hW_pos.ne')]
    have hpf : (primorialUpTo M).primeFactors = (Finset.Icc 1 M).filter Nat.Prime := by
      unfold primorialUpTo
      ext q
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hdvd, _⟩
        have hdvd_mem : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) → q ∣ ∏ p ∈ T, p → q ∈ T := by
          intro T; classical
          induction T using Finset.induction_on with
          | empty => intro _ h1; simp at h1; exact absurd h1 hq.ne_one
          | @insert p t hp ih =>
            intro hT hd; rw [Finset.prod_insert hp] at hd
            rcases hq.dvd_mul.mp hd with hqp | hqt
            · rcases (hT p (Finset.mem_insert_self p t)).eq_one_or_self_of_dvd q hqp with h1 | rfl
              · exact absurd h1 hq.ne_one
              · exact Finset.mem_insert_self q t
            · exact Finset.mem_insert_of_mem (ih (fun r hr => hT r (Finset.mem_insert_of_mem hr)) hqt)
        exact hdvd_mem _ (fun p hp => (Finset.mem_filter.mp hp).2) hdvd
      · intro hqS
        exact ⟨(Finset.mem_filter.mp hqS).2, Finset.dvd_prod_of_mem _ hqS, hW_pos.ne'⟩
    rw [hpf]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
    push_cast; field_simp
  rw [hratio]
  set P := (Finset.Icc 1 M).filter Nat.Prime
  set P3 := (Finset.Icc 3 M).filter Nat.Prime
  -- Bound `∏_{p ∈ P} (1 - 1/p) ≥ (1/2) * ∏_{p ∈ P3} (1 - 1/p)`.
  have hP_ge : (1 / 2 : ℝ) * ∏ p ∈ P3, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    have hP3_nn : 0 ≤ ∏ p ∈ P3, (1 - 1 / (p : ℝ)) := Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    by_cases hM2 : 2 ≤ M
    · have hP_eq : P = insert 2 P3 := by
        ext p
        simp only [P, P3, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          rcases eq_or_lt_of_le hp.two_le with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨by omega, hM2⟩, by decide⟩
          · exact ⟨⟨by omega, h2⟩, hp⟩
      have h2_not : 2 ∉ P3 := by simp [P3]
      rw [hP_eq, Finset.prod_insert h2_not]
      have hhalf : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      rw [hhalf]
    · have hP_empty : P = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hp_prime
        have := Finset.mem_Icc.mp hp
        have := hp_prime.two_le
        omega
      have hP3_empty : P3 = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp
        have := Finset.mem_Icc.mp hp
        omega
      rw [hP_empty, hP3_empty, Finset.prod_empty]
      norm_num
  -- For every `p ∈ P3`, `exp(-3 / (2 * p)) ≤ 1 - 1 / p`.
  have hexp_le : Real.exp (-(3 / 2 : ℝ) * ∑ p ∈ P3, (1 : ℝ) / (p : ℝ)) ≤ ∏ p ∈ P3, (1 - 1 / (p : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => le_of_lt (Real.exp_pos _)) fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set t := (1 : ℝ) / (p : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have ht3 : t ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp3
    have h1t_pos : 0 < 1 - t := by linarith
    have hexp1 : 1 + (3 / 2 : ℝ) * t ≤ Real.exp ((3 / 2 : ℝ) * t) := by
      linarith [Real.add_one_le_exp ((3 / 2 : ℝ) * t)]
    have hprod1 : 1 ≤ (1 - t) * (1 + (3 / 2 : ℝ) * t) := by nlinarith
    have hprod2 : 1 ≤ (1 - t) * Real.exp ((3 / 2 : ℝ) * t) :=
      le_trans hprod1 (mul_le_mul_of_nonneg_left hexp1 (le_of_lt h1t_pos))
    have hneg : -(3 / 2 : ℝ) * t = -((3 / 2 : ℝ) * t) := by ring
    rw [hneg, Real.exp_neg]
    have hmul := mul_le_mul_of_nonneg_right hprod2 (le_of_lt (inv_pos.mpr (Real.exp_pos ((3 / 2 : ℝ) * t))))
    rw [one_mul, mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.exp_pos _)), mul_one] at hmul
    exact hmul
  -- Combine with `sum_inv_prime_le_log_log M`.
  have hsum := sum_inv_prime_le_log_log M
  set L : ℝ := ((Nat.log 2 M + 1 : ℕ) : ℝ)
  have hL_pos : 0 < L := by positivity
  have harg : -6 - 6 * Real.log L ≤ -(3 / 2 : ℝ) * ∑ p ∈ P3, (1 : ℝ) / (p : ℝ) := by linarith
  have hexp_eval : Real.exp (-6 - 6 * Real.log L) = Real.exp (-6) / L ^ 6 := by
    rw [sub_eq_add_neg, Real.exp_add, div_eq_mul_inv]
    congr 1
    rw [Real.exp_neg]
    congr 1
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hL_pos]
  have hbound : Real.exp (-6) / L ^ 6 ≤ ∏ p ∈ P3, (1 - 1 / (p : ℝ)) := by
    rw [← hexp_eval]
    exact le_trans (Real.exp_le_exp.mpr harg) hexp_le
  have hdiv2 : Real.exp (-6) / (2 * L ^ 6) = (1 / 2 : ℝ) * (Real.exp (-6) / L ^ 6) := by ring
  linarith [mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-! ## 3. Logarithmic Left-Increment Bound & Exponent-1 Non-Differentiability -/

/-- Logarithmic left-increment lower bound at any totient value `x = φ(m) / m`. -/
theorem dist_left_increment_mertens_lb {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh0 : 0 < h) (hhx : h < (φ m : ℝ) / (m : ℝ)) :
    let x : ℝ := (φ m : ℝ) / (m : ℝ)
    let M : ℕ := max m (Nat.ceil (2 * x / h) + 1)
    Real.exp (-6) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6) ≤ f x - f (x - h) := by
  intro x M
  have hmain := dist_left_increment_ge_primorial hf hm hh0 hhx
  dsimp only at hmain
  set W : ℕ := primorialUpTo M
  have hprim := primorial_totient_mertens_lb M
  have hdiv2m : (Real.exp (-6) / (2 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) / (2 * (m : ℝ)) ≤
      ((φ W : ℝ) / (W : ℝ)) / (2 * (m : ℝ)) :=
    div_le_div_of_nonneg_right hprim (by positivity)
  have hl : (Real.exp (-6) / (2 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) / (2 * (m : ℝ)) =
      Real.exp (-6) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6) := by ring
  have hr : ((φ W : ℝ) / (W : ℝ)) / (2 * (m : ℝ)) = (φ W : ℝ) / (2 * (m : ℝ) * (W : ℝ)) := by ring
  linarith

/-- **Exponent-1 Non-Differentiability Theorem for Erdős Problem #50**:
For ANY distribution function `f` of `φ(n)/n` and ANY `x ∈ (0, 1)` admitting infinitely many
integers `m ≥ 1` with `0 < φ(m) / m - x ≤ 1 / (m * (Nat.log 2 m + 2) ^ 8)`, `f` has
**NO finite derivative** at `x` (`¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x`). -/
theorem erdos_50_not_deriv_mertens_exponent {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (happrox : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 0 < (φ m : ℝ) / (m : ℝ) - x ∧
      (φ m : ℝ) / (m : ℝ) - x ≤ 1 / ((m : ℝ) * ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 8)) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x := by
  -- Case split: either `δ ≤ 1 / m^3` infinitely often (already handled by `erdos_50_not_deriv_of_well_approx`),
  -- or `1 / m^3 < δ` for all sufficiently large `m`, so `M ≤ 3 / δ < 3 * m^3` and `log_2 M = O(log_2 m)`.
  by_cases hcube : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 0 < (φ m : ℝ) / (m : ℝ) - x ∧
      (φ m : ℝ) / (m : ℝ) - x ≤ 1 / ((m : ℝ) ^ 3)
  · exact erdos_50_not_deriv_of_well_approx hf hx0 hx1 hcube
  · push Not at hcube
    obtain ⟨N0, hN0⟩ := hcube
    rintro ⟨y, hy⟩
    have hy_slope : Tendsto (slope f x) (𝓝[Set.Icc 0 1 \ {x}] x) (𝓝 y) := by
      rwa [← hasDerivWithinAt_iff_tendsto_slope]
    obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hy_slope 1 one_pos
    set B : ℝ := max 1 (y + 1)
    have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left 1 (y + 1))
    have hB_ge : y + 1 ≤ B := le_max_right 1 (y + 1)
    set r : ℝ := min η (min (x / 2) (1 - x))
    have hr_pos : 0 < r := lt_min hη_pos (lt_min (by linarith) (by linarith))
    set C0 : ℕ := Nat.ceil (Real.sqrt (8 * B * (5 ^ 6 : ℝ) * Real.exp 6)) + 1
    set N : ℕ := max (max N0 2) (max (Nat.ceil (1 / r) + 1) (2 ^ C0))
    obtain ⟨m, hmN, hδ_pos, hδ_le⟩ := happrox N
    have hmN0 : N0 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmN
    have hm2 : 2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmN
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    set xm : ℝ := (φ m : ℝ) / (m : ℝ)
    set δ : ℝ := xm - x
    have hδ_pos' : 0 < δ := hδ_pos
    have hδ_le' : δ ≤ 1 / ((m : ℝ) * ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 8) := hδ_le
    have hδ_gt_cube : 1 / ((m : ℝ) ^ 3) < δ := hN0 m hmN0 hδ_pos'
    have hxm_le1 : xm ≤ 1 := by
      dsimp [xm]
      rw [div_le_one hm_pos]
      exact_mod_cast Nat.totient_le m
    have hδ_lt_r : δ < r := by
      have hm_gt : 1 / r < (m : ℝ) := by
        have h1 : 1 / r ≤ (Nat.ceil (1 / r) : ℝ) := Nat.le_ceil _
        have h2 : Nat.ceil (1 / r) + 1 ≤ m :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmN
        have h2R : (Nat.ceil (1 / r) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2
        linarith
      have hlog_ge1 : (1 : ℝ) ≤ ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 8 := by
        have : (1 : ℝ) ≤ ((Nat.log 2 m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 m + 2)
        exact one_le_pow₀ this
      have h1 : 1 / ((m : ℝ) * ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 8) ≤ 1 / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hm_pos, one_mul, one_mul]
        nlinarith
      have h2 : 1 / (m : ℝ) < r := by
        rw [div_lt_iff₀ hm_pos]
        rw [div_lt_iff₀ hr_pos] at hm_gt
        linarith
      linarith
    have hδ_lt_η : δ < η := lt_of_lt_of_le hδ_lt_r (min_le_left _ _)
    have hδ_lt_x2 : δ < x / 2 := lt_of_lt_of_le hδ_lt_r (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_lt_1x : δ < 1 - x := lt_of_lt_of_le hδ_lt_r (le_trans (min_le_right _ _) (min_le_right _ _))
    -- Upper bound `f xm - f (xm - 2 * δ) < 2 * B * δ`.
    have hplus : f (x + δ) - f x < B * δ := by
      have hmem : x + δ ∈ Set.Icc (0 : ℝ) 1 \ {x} :=
        ⟨⟨by linarith, by linarith⟩, by simp only [Set.mem_singleton_iff]; linarith⟩
      have hdist : dist (x + δ) x < η := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos']; exact hδ_lt_η
      have hlt1 := hη hmem hdist
      rw [Real.dist_eq, slope_def_field, add_sub_cancel_left] at hlt1
      have hlt2 : (f (x + δ) - f x) / δ < B := by linarith [(abs_lt.mp hlt1).2]
      rwa [div_lt_iff₀ hδ_pos'] at hlt2
    have hminus : f x - f (x - δ) < B * δ := by
      have hmem : x - δ ∈ Set.Icc (0 : ℝ) 1 \ {x} :=
        ⟨⟨by linarith, by linarith⟩, by simp only [Set.mem_singleton_iff]; linarith⟩
      have hdist : dist (x - δ) x < η := by
        rw [Real.dist_eq, show x - δ - x = -δ by ring, abs_neg, abs_of_pos hδ_pos']; exact hδ_lt_η
      have hlt1 := hη hmem hdist
      rw [Real.dist_eq, slope_def_field, show x - δ - x = -δ by ring] at hlt1
      have heq : (f (x - δ) - f x) / (-δ) = (f x - f (x - δ)) / δ := by field_simp; ring
      rw [heq] at hlt1
      have hlt2 : (f x - f (x - δ)) / δ < B := by linarith [(abs_lt.mp hlt1).2]
      rwa [div_lt_iff₀ hδ_pos'] at hlt2
    have hdiff_upper : f xm - f (xm - 2 * δ) < 2 * B * δ := by
      have h1 : xm = x + δ := by dsimp [δ]; ring
      have h2 : xm - 2 * δ = x - δ := by dsimp [δ]; ring
      rw [h2, h1]; linarith
    -- Mertens lower bound from `dist_left_increment_mertens_lb`.
    have hinc := dist_left_increment_mertens_lb hf (by omega : 1 ≤ m)
      (by linarith : 0 < 2 * δ) (by dsimp [δ]; linarith : 2 * δ < xm)
    dsimp only at hinc
    set M : ℕ := max m (Nat.ceil (2 * xm / (2 * δ)) + 1)
    -- Bound `M ≤ 3 * m^3` using `1 / m^3 < δ`.
    have hM_le_nat : M ≤ 3 * m ^ 3 := by
      have hinv_lt : 1 / δ < (m : ℝ) ^ 3 := by
        rw [div_lt_iff₀ hδ_pos']
        rw [div_lt_iff₀ (by positivity)] at hδ_gt_cube
        linarith
      have hratio_le : 2 * xm / (2 * δ) ≤ 1 / δ := by
        rw [div_le_div_iff₀ (by positivity) hδ_pos']
        nlinarith
      have hceil_le : Nat.ceil (2 * xm / (2 * δ)) ≤ m ^ 3 :=
        Nat.ceil_le.mpr (by push_cast; linarith)
      have hm_le_cube : m ≤ 3 * m ^ 3 := by
        have h1 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
        omega
      have h1_le_m3 : 1 ≤ m ^ 3 := by
        have : 1 ≤ m := by omega
        exact Nat.one_le_pow 3 m (by omega)
      dsimp [M]
      exact max_le hm_le_cube (by omega)
    -- Bound `Nat.log 2 M + 1 ≤ 5 * (Nat.log 2 m + 2)`.
    have hlogM_le : Nat.log 2 M + 1 ≤ 5 * (Nat.log 2 m + 2) := by
      have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
      have hM_lt : M < 2 ^ (3 * (Nat.log 2 m + 1) + 2) := by
        have hcube_lt : m ^ 3 < (2 ^ (Nat.log 2 m + 1)) ^ 3 := Nat.pow_lt_pow_left hm_lt (by norm_num)
        have hpow_eq : (2 ^ (Nat.log 2 m + 1)) ^ 3 * 4 = 2 ^ (3 * (Nat.log 2 m + 1) + 2) := by
          rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, mul_comm (Nat.log 2 m + 1) 3]
        nlinarith
      have hlog_lt : Nat.log 2 M < 3 * (Nat.log 2 m + 1) + 2 :=
        Nat.log_lt_of_lt_pow (by omega) hM_lt
      omega
    -- Combine lower and upper bounds: `exp(-6) < 8 * B * m * δ * (Nat.log 2 M + 1)^6`.
    have hchain : Real.exp (-6) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6) < 2 * B * δ := by
      change Real.exp (-6) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6) ≤ f xm - f (xm - 2 * δ) at hinc
      linarith
    have hmul_chain : Real.exp (-6) < 8 * B * (m : ℝ) * δ * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 := by
      rw [div_lt_iff₀ (by positivity)] at hchain
      linarith
    set L : ℝ := ((Nat.log 2 m + 2 : ℕ) : ℝ)
    have hL_pos : 0 < L := by positivity
    have hlogM_R : ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 ≤ (5 : ℝ) ^ 6 * L ^ 6 := by
      have h1 : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 5 * L := by
        have : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ ((5 * (Nat.log 2 m + 2) : ℕ) : ℝ) := by exact_mod_cast hlogM_le
        dsimp only [L]
        push_cast at this ⊢; exact this
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 6
      rwa [mul_pow] at h2
    have hprod_le : (m : ℝ) * δ * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 ≤ (5 : ℝ) ^ 6 / L ^ 2 := by
      have h1 : (m : ℝ) * δ ≤ 1 / L ^ 8 := by
        have := mul_le_mul_of_nonneg_left hδ_le' (le_of_lt hm_pos)
        have hrhs : (m : ℝ) * (1 / ((m : ℝ) * L ^ 8)) = 1 / L ^ 8 := by field_simp
        linarith
      have h2 : (m : ℝ) * δ * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 ≤ (1 / L ^ 8) * ((5 : ℝ) ^ 6 * L ^ 6) :=
        mul_le_mul h1 hlogM_R (by positivity) (by positivity)
      have h3 : (1 / L ^ 8) * ((5 : ℝ) ^ 6 * L ^ 6) = (5 : ℝ) ^ 6 / L ^ 2 := by field_simp
      linarith
    have hcontr : L ^ 2 < 8 * B * (5 : ℝ) ^ 6 * Real.exp 6 := by
      have h1 : Real.exp (-6) < 8 * B * ((5 : ℝ) ^ 6 / L ^ 2) := by
        have := mul_le_mul_of_nonneg_left hprod_le (by positivity : 0 ≤ 8 * B)
        linarith
      have h2 : Real.exp (-6) * L ^ 2 < 8 * B * (5 : ℝ) ^ 6 := by
        have h1' : Real.exp (-6) < (8 * B * (5 : ℝ) ^ 6) / L ^ 2 := by
          have : 8 * B * ((5 : ℝ) ^ 6 / L ^ 2) = (8 * B * (5 : ℝ) ^ 6) / L ^ 2 := by ring
          linarith
        rwa [lt_div_iff₀ (by positivity)] at h1'
      have h3 := mul_lt_mul_of_pos_right h2 (Real.exp_pos 6)
      have hlhs : Real.exp (-6) * L ^ 2 * Real.exp 6 = L ^ 2 := by
        rw [mul_comm (Real.exp (-6)) (L ^ 2), mul_assoc, ← Real.exp_add]
        norm_num
      linarith
    -- Contradict `m ≥ 2 ^ C0`, which gives `L > C0 > √(8 * B * 5^6 * exp 6)`.
    have hL_gt : Real.sqrt (8 * B * (5 : ℝ) ^ 6 * Real.exp 6) < L := by
      have hm_ge_pow : 2 ^ C0 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmN
      have hlog_ge : C0 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) hm_ge_pow
      have hC0_gt : Real.sqrt (8 * B * (5 : ℝ) ^ 6 * Real.exp 6) < (C0 : ℝ) := by
        have h1 : Real.sqrt (8 * B * (5 : ℝ) ^ 6 * Real.exp 6) ≤
            (Nat.ceil (Real.sqrt (8 * B * (5 : ℝ) ^ 6 * Real.exp 6)) : ℝ) := Nat.le_ceil _
        dsimp [C0]; push_cast; linarith
      have hC0_le_L : (C0 : ℝ) ≤ L := by
        dsimp only [L]
        exact_mod_cast (by omega : C0 ≤ Nat.log 2 m + 2)
      linarith
    have hL_sq_gt : 8 * B * (5 : ℝ) ^ 6 * Real.exp 6 < L ^ 2 := by
      have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hL_gt
      rw [Real.mul_self_sqrt (by positivity)] at hsq
      nlinarith
    linarith

end Erdos50.MertensExponent
