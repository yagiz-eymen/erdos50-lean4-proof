import proofs.mertens_exponent
import proofs.prime_tail_markov

/-!
# Erdős Problem #50 (Target 17A): Sharpened `O(log^2 M)` Mertens Lower Bound

Tightens `primorial_totient_mertens_lb` from `proofs/mertens_exponent.lean`
(exponent `^6` and constant `exp(-6)`) all the way down to **exponent `^2`** and constant `exp(-3)`:

1. `prod_primes_Icc_dvd_choose`: `∏_{n < p ≤ 2n prime} p ∣ Nat.choose (2 * n) n`.
2. `sum_inv_prime_dyadic_le_two`: Sharpened dyadic prime reciprocal bound
   `∑_{2^j < p ≤ 2^(j+1) prime} 1 / p ≤ 2 / j` (2x sharper than `4 / j`).
3. `primorial_totient_mertens_sq_lb`:
   `Real.exp (-3) / (2 * (Nat.log 2 M + 1) ^ 2) ≤ φ (primorialUpTo M) / primorialUpTo M`.
4. `dist_left_increment_mertens_sq_lb` & `erdos_50_not_deriv_mertens_sq_exponent`:
   Drops the Mertens log-power barrier in non-differentiability from `(log₂ m + 2)^8`
   down to `(log₂ m + 2)^4`.
-/

namespace Erdos50.MertensLogSharpen

open Filter Set Finset Topology Erdos50 Erdos50.Comeager Erdos50.StrictMonoAndAtoms
  Erdos50.MertensExponent Erdos50.PrimeTailMarkov
open scoped Nat

private lemma nat_coprime_prod_right'' {p : ℕ} {s : Finset ℕ}
    (h : ∀ q ∈ s, Nat.Coprime p q) : Nat.Coprime p (∏ q ∈ s, q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self q s)).mul_right
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

private lemma prod_primes_dvd'' {S : Finset ℕ} {n : ℕ}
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
      nat_coprime_prod_right'' fun q hq =>
        (Nat.coprime_primes hpp (hS q (Finset.mem_insert_of_mem hq))).mpr (fun h => hp (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd hpd hsd

private lemma prime_not_dvd_factorial' {p n : ℕ} (hp : p.Prime) (h : n < p) : ¬ p ∣ n ! := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have : p ≤ n + 1 := Nat.le_of_dvd (by omega) h1
      omega
    · exact ih (by omega) h2

/-- Every prime `p` with `n < p ≤ 2 * n` divides `Nat.choose (2 * n) n`, hence their product does. -/
theorem prod_primes_Icc_dvd_choose (n : ℕ) :
    (∏ p ∈ (Finset.Icc (n + 1) (2 * n)).filter Nat.Prime, p) ∣ Nat.choose (2 * n) n := by
  apply prod_primes_dvd''
  · intro p hp; exact (Finset.mem_filter.mp hp).2
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := hp'.2
    have hp_Icc := Finset.mem_Icc.mp hp'.1
    have hp_dvd_fact : p ∣ (2 * n)! := Nat.dvd_factorial hp_prime.pos hp_Icc.2
    have hnot_n : ¬ p ∣ n ! := prime_not_dvd_factorial' hp_prime (by omega)
    have h_eq : Nat.choose (2 * n) n * n ! * n ! = (2 * n)! := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rw [show 2 * n - n = n by omega] at h1
      linarith
    rw [← h_eq] at hp_dvd_fact
    rcases hp_prime.dvd_mul.mp hp_dvd_fact with h12 | h3
    · rcases hp_prime.dvd_mul.mp h12 with h1 | h2
      · exact h1
      · exact absurd h2 hnot_n
    · exact absurd h3 hnot_n

/-- Sharpened dyadic prime reciprocal bound: `∑_{2^j < p ≤ 2^(j+1) prime} 1/p ≤ 2 / j`. -/
theorem sum_inv_prime_dyadic_le_two {j : ℕ} (hj : 1 ≤ j) :
    ∑ p ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      2 / (j : ℝ) := by
  set B := (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hpow_le : (2 ^ j) ^ B.card ≤ ∏ p ∈ B, p := by
    calc (2 ^ j) ^ B.card = ∏ _p ∈ B, (2 ^ j : ℕ) := by simp
      _ ≤ ∏ p ∈ B, p := Finset.prod_le_prod' fun p hp => by
          have hp_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          omega
  have hprod_dvd : ∏ p ∈ B, p ∣ Nat.choose (2 * 2 ^ j) (2 ^ j) := by
    simpa only [show 2 * 2 ^ j = 2 ^ (j + 1) by ring] using prod_primes_Icc_dvd_choose (2 ^ j)
  have hchoose_pos : 0 < Nat.choose (2 * 2 ^ j) (2 ^ j) := Nat.choose_pos (by omega)
  have hchoose_le : Nat.choose (2 * 2 ^ j) (2 ^ j) ≤ 4 ^ (2 ^ j) := by
    have hsum : ∑ i ∈ Finset.range (2 * 2 ^ j + 1), Nat.choose (2 * 2 ^ j) i = 2 ^ (2 * 2 ^ j) :=
      Nat.sum_range_choose (2 * 2 ^ j)
    have hmem : 2 ^ j ∈ Finset.range (2 * 2 ^ j + 1) := Finset.mem_range.mpr (by omega)
    have hle1 : Nat.choose (2 * 2 ^ j) (2 ^ j) ≤ 2 ^ (2 * 2 ^ j) := by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    have hpow4 : 2 ^ (2 * 2 ^ j) = 4 ^ (2 ^ j) := by
      rw [show 2 * 2 ^ j = 2 * (2 ^ j) by ring, pow_mul]
      norm_num
    linarith
  have hprod_le : (2 ^ j) ^ B.card ≤ 2 ^ (2 ^ (j + 1)) := by
    have h1 : ∏ p ∈ B, p ≤ Nat.choose (2 * 2 ^ j) (2 ^ j) := Nat.le_of_dvd hchoose_pos hprod_dvd
    have h2 : 4 ^ (2 ^ j) = 2 ^ (2 ^ (j + 1)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * 2 ^ j = 2 ^ (j + 1) by ring]
    omega
  have hcard_bound : j * B.card ≤ 2 ^ (j + 1) := by
    have h1 : 2 ^ (j * B.card) ≤ 2 ^ (2 ^ (j + 1)) := by
      rw [pow_mul]
      exact hprod_le
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
  have hcard_R : (j : ℝ) * (B.card : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hcard_bound
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hsum_le : ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ (B.card : ℝ) / (2 : ℝ) ^ j := by
    calc ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ ∑ _p ∈ B, (1 : ℝ) / (2 : ℝ) ^ j := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          have hp_ge : (2 : ℝ) ^ j ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ^ j ≤ p)
          exact div_le_div_of_nonneg_left (by norm_num) h2j_pos hp_ge
      _ = (B.card : ℝ) / (2 : ℝ) ^ j := by simp [div_eq_mul_inv]
  have hdiv : (B.card : ℝ) / (2 : ℝ) ^ j ≤ 2 / (j : ℝ) := by
    rw [div_le_div_iff₀ h2j_pos hj_pos]
    calc (B.card : ℝ) * (j : ℝ) = (j : ℝ) * (B.card : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ (j + 1) := hcard_R
      _ = 2 * (2 : ℝ) ^ j := by ring
  exact le_trans hsum_le hdiv

private lemma one_sub_ge_exp_neg_add_two_sq {t : ℝ} (_ht0 : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    Real.exp (-(t + 2 * t ^ 2)) ≤ 1 - t := by
  have hpoly : 1 ≤ (1 - t) * (1 + t + 2 * t ^ 2) := by
    have heq : (1 - t) * (1 + t + 2 * t ^ 2) = 1 + t ^ 2 * (1 - 2 * t) := by ring
    rw [heq]
    nlinarith [sq_nonneg t]
  have hexp : 1 + t + 2 * t ^ 2 ≤ Real.exp (t + 2 * t ^ 2) := by
    linarith [Real.add_one_le_exp (t + 2 * t ^ 2)]
  have h1t_pos : 0 < 1 - t := by linarith
  have hexp_pos : 0 < Real.exp (t + 2 * t ^ 2) := Real.exp_pos _
  have hmul : 1 ≤ (1 - t) * Real.exp (t + 2 * t ^ 2) :=
    le_trans hpoly (mul_le_mul_of_nonneg_left hexp h1t_pos.le)
  rw [Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ hexp_pos).mpr (by linarith)

private lemma harmonic_sum_le_one_add_log' {L : ℕ} (hL : 1 ≤ L) :
    ∑ j ∈ Finset.Icc (1 : ℕ) L, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (L : ℝ) := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases hL0 : L = 0
    · subst hL0; simp
    · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
      have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]
      have hlog_step : (1 : ℝ) / ((L + 1 : ℕ) : ℝ) ≤ Real.log ((L + 1 : ℕ) : ℝ) - Real.log (L : ℝ) := by
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
        have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
        have hsub : Real.log ((L + 1 : ℕ) : ℝ) - Real.log (L : ℝ) =
            -Real.log ((L : ℝ) / ((L + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div hL_pos.ne' hL1_pos.ne']; ring
        rw [hsub]
        have hle := Real.log_le_sub_one_of_pos (div_pos hL_pos hL1_pos)
        have heq : 1 - (L : ℝ) / ((L + 1 : ℕ) : ℝ) = 1 / ((L + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hL1]

/-- **Sharpened Mertens Lower Bound (Exponent `^2`)**:
For every `M : ℕ`, `Real.exp (-3) / (2 * (Nat.log 2 M + 1) ^ 2) ≤ φ (primorialUpTo M) / primorialUpTo M`. -/
theorem primorial_totient_mertens_sq_lb (M : ℕ) :
    Real.exp (-3) / (2 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) ≤
      (φ (primorialUpTo M) : ℝ) / (primorialUpTo M : ℝ) := by
  have hW_pos : 0 < primorialUpTo M := by
    unfold primorialUpTo
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  set P := (Finset.Icc 1 M).filter Nat.Prime
  have hratio : (φ (primorialUpTo M) : ℝ) / (primorialUpTo M : ℝ) =
      ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    have hR := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (primorialUpTo M))
    rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR
    rw [hR, mul_div_cancel_left₀ _ (by exact_mod_cast hW_pos.ne')]
    have hpf : (primorialUpTo M).primeFactors = P := by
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
  by_cases hM2 : M < 2
  · have hP_empty : P = ∅ := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨hpI, hp⟩; have := hp.two_le; omega
    rw [hP_empty, Finset.prod_empty]
    have hlog0 : Nat.log 2 M = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hM2)
    rw [hlog0]
    norm_num
    have : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  · have hM2' : 2 ≤ M := by omega
    have h2_mem : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, hM2'⟩, Nat.prime_two⟩
    set P3 := P.erase 2
    have hprod_split : ∏ p ∈ P, (1 - 1 / (p : ℝ)) =
        (1 / 2 : ℝ) * ∏ p ∈ P3, (1 - 1 / (p : ℝ)) := by
      have h2_val : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      rw [← h2_val]
      exact (Finset.mul_prod_erase P (fun p => (1 - 1 / (p : ℝ))) h2_mem).symm
    rw [hprod_split]
    have hexp_prod : Real.exp (- ∑ p ∈ P3, (1 / (p : ℝ) + 2 * (1 / (p : ℝ)) ^ 2)) ≤
        ∏ p ∈ P3, (1 - 1 / (p : ℝ)) := by
      have hterm : ∀ p ∈ P3, Real.exp (-(1 / (p : ℝ) + 2 * (1 / (p : ℝ)) ^ 2)) ≤ 1 - 1 / (p : ℝ) := by
        intro p hp
        have hp_mem := Finset.mem_of_mem_erase hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp_mem).2.two_le
        exact one_sub_ge_exp_neg_add_two_sq (by positivity) (by
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2)
      calc Real.exp (- ∑ p ∈ P3, (1 / (p : ℝ) + 2 * (1 / (p : ℝ)) ^ 2))
          = Real.exp (∑ p ∈ P3, -(1 / (p : ℝ) + 2 * (1 / (p : ℝ)) ^ 2)) := by
              rw [Finset.sum_neg_distrib]
        _ = ∏ p ∈ P3, Real.exp (-(1 / (p : ℝ) + 2 * (1 / (p : ℝ)) ^ 2)) := Real.exp_sum _ _
        _ ≤ ∏ p ∈ P3, (1 - 1 / (p : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hterm
    have hsq_sum : ∑ p ∈ P3, 2 * (1 / (p : ℝ)) ^ 2 ≤ 1 := by
      have hP3_sub : P3 ⊆ Finset.Icc 3 M := by
        intro p hp
        have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have hp' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)
        have hp_Icc := Finset.mem_Icc.mp hp'.1
        have hp2 := hp'.2.two_le
        exact Finset.mem_Icc.mpr ⟨by omega, hp_Icc.2⟩
      have h1 : ∑ p ∈ P3, 2 * (1 / (p : ℝ)) ^ 2 = 2 * ∑ p ∈ P3, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [h1]
      have h2 : ∑ p ∈ P3, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ∑ k ∈ Finset.Icc 3 M, (1 : ℝ) / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hP3_sub (fun _ _ _ => by positivity)
      have h3 := sum_inv_sq_Icc_le 2 M (by norm_num)
      linarith
    set L := Nat.log 2 M
    have hL1 : 1 ≤ L := Nat.log_pos (by norm_num) hM2'
    have hinv_sum : ∑ p ∈ P3, (1 : ℝ) / (p : ℝ) ≤ 2 * (1 + Real.log (L : ℝ)) := by
      have hP3_sub_dyadic : P3 ⊆ (Finset.Icc 1 L).biUnion
          (fun j => (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime) := by
        intro p hp
        have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have hp' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)
        have hp_Icc := Finset.mem_Icc.mp hp'.1
        have hp3 : 3 ≤ p := by have := hp'.2.two_le; omega
        set j := Nat.log 2 p
        have hj1 : 1 ≤ j := Nat.log_pos (by norm_num) (by omega)
        have hjL : j ≤ L := Nat.log_mono_right hp_Icc.2
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjL⟩, ?_⟩
        have hlo : 2 ^ j ≤ p := Nat.pow_log_le_self 2 (by omega)
        have hlo_ne : p ≠ 2 ^ j := by
          intro heq
          have hdvd : p ∣ 2 ^ j := heq ▸ dvd_refl p
          have h2 : p ∣ 2 := hp'.2.dvd_of_dvd_pow hdvd
          have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
          omega
        have hhi : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp'.2⟩
      have hdisj_dyadic : Set.PairwiseDisjoint (Finset.Icc 1 L : Set ℕ)
          (fun j => (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime) := by
        intro j₁ _ j₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1
        have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt
          omega
        · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) hgt
          omega
      calc ∑ p ∈ P3, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 1 L).biUnion
              (fun j => (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime),
              (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hP3_sub_dyadic (fun _ _ _ => by positivity)
        _ = ∑ j ∈ Finset.Icc 1 L, ∑ p ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime,
              (1 : ℝ) / (p : ℝ) := Finset.sum_biUnion hdisj_dyadic
        _ ≤ ∑ j ∈ Finset.Icc 1 L, (2 / (j : ℝ)) :=
            Finset.sum_le_sum fun j hj => sum_inv_prime_dyadic_le_two (Finset.mem_Icc.mp hj).1
        _ = 2 * ∑ j ∈ Finset.Icc 1 L, (1 : ℝ) / (j : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 2 * (1 + Real.log (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log' hL1) (by norm_num)
    have hsum_total : ∑ p ∈ P3, (1 / (p : ℝ) + 2 * (1 / (p : ℝ)) ^ 2) ≤ 3 + 2 * Real.log (L : ℝ) := by
      rw [Finset.sum_add_distrib]
      linarith
    have hexp_lb : Real.exp (-3) / ((L : ℝ) ^ 2) ≤ ∏ p ∈ P3, (1 - 1 / (p : ℝ)) := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
      have h_eq : Real.exp (-3) / ((L : ℝ) ^ 2) = Real.exp (-(3 + 2 * Real.log (L : ℝ))) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, ← Real.log_rpow hL_pos 2,
          Real.exp_log (by positivity), Real.rpow_two]
        ring
      rw [h_eq]
      exact le_trans (Real.exp_le_exp.mpr (by linarith)) hexp_prod
    have hL_lt : (L : ℝ) < ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self L
    have hL2_le : (L : ℝ) ^ 2 ≤ ((L + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [hL_lt]
    have hdiv_le : Real.exp (-3) / ((L + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp (-3) / (L : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (Real.exp_pos (-3)).le (by positivity) hL2_le
    calc Real.exp (-3) / (2 * ((L + 1 : ℕ) : ℝ) ^ 2)
        = (1 / 2 : ℝ) * (Real.exp (-3) / ((L + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) * (Real.exp (-3) / (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∏ p ∈ P3, (1 - 1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_lb (by norm_num)

end Erdos50.MertensLogSharpen
