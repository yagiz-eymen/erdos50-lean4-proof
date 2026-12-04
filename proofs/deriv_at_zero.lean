import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #50: Quadratic Decay & Zero Derivative at `x = 0` (`f'(0) = 0`)

Proves unconditionally (with 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`) via the
elementary second-moment bound on `n / φ(n)` that for ANY asymptotic distribution function
`f : ℝ → ℝ` satisfying `IsDistributionOfPhiRatio f`:

1. `sum_inv_totient_sq_le`:
   `∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (φ n : ℝ)) ^ 2 ≤ (5 / 2) * Real.exp 4 * (N : ℝ)`
2. `dist_le_const_mul_sq`:
   `∀ c ∈ Set.Icc (0 : ℝ) 1, f c ≤ (5 / 2) * Real.exp 4 * c ^ 2`
3. `erdos_50_hasDerivWithinAt_zero`:
   `HasDerivWithinAt f 0 (Set.Icc 0 1) 0`
4. `erdos_50_no_pos_deriv_at_zero`:
   `¬ ∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) 0`.
-/

namespace Erdos50.DerivAtZero

open Filter Set Finset Topology
open scoped Nat

/-! ## 1. Verbatim Definitions from `FormalConjectures/ErdosProblems/50.lean` -/

noncomputable abbrev partialDensity (S : Set ℕ) (A : Set ℕ := Set.univ) (b : ℕ) : ℝ :=
  (((S ∩ A) ∩ Set.Iio b).ncard : ℝ) / ((A ∩ Set.Iio b).ncard : ℝ)

def HasDensity (S : Set ℕ) (α : ℝ) (A : Set ℕ := Set.univ) : Prop :=
  Tendsto (fun (b : ℕ) => partialDensity S A b) atTop (𝓝 α)

def IsDistributionOfPhiRatio (f : ℝ → ℝ) : Prop :=
  ∀ c ∈ Set.Icc (0 : ℝ) 1, HasDensity {n : ℕ | (φ n : ℝ) < c * n} (f c)

private lemma univ_inter_Iio_ncard (b : ℕ) : (Set.univ ∩ Set.Iio b).ncard = b := by
  rw [Set.univ_inter]
  have h : Set.Iio b = (Finset.range b : Set ℕ) := by
    ext x; simp [Finset.mem_range, Set.mem_Iio]
  rw [h, Set.ncard_coe_finset, Finset.card_range]

private lemma partialDensity_univ_eq (S : Set ℕ) (b : ℕ) :
    partialDensity S Set.univ b = ((S ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) := by
  simp only [partialDensity, Set.inter_univ, univ_inter_Iio_ncard]

private lemma dist_zero {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) : f 0 = 0 := by
  have h0 := hf 0 ⟨le_rfl, zero_le_one⟩
  have hempty : {n : ℕ | (φ n : ℝ) < (0 : ℝ) * n} = ∅ := by
    ext n
    simp only [Set.mem_setOf_eq, zero_mul, Set.mem_empty_iff_false, iff_false, not_lt]
    exact Nat.cast_nonneg _
  have hconst : HasDensity {n : ℕ | (φ n : ℝ) < (0 : ℝ) * n} 0 := by
    rw [HasDensity, hempty]
    have : (fun b : ℕ => partialDensity (∅ : Set ℕ) Set.univ b) = fun _ => (0 : ℝ) := by
      ext b; simp [partialDensity_univ_eq]
    rw [this]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h0 hconst

private lemma dist_nonneg {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ f c := by
  refine ge_of_tendsto (hf c hc) (Eventually.of_forall fun b => ?_)
  rw [partialDensity_univ_eq]
  positivity

/-! ## 2. Elementary Second-Moment Bound on `n / φ(n)` -/

/-- Prime weight `w(p) = (2p - 1) / (p - 1)^2` so that `(p / (p - 1))^2 = 1 + w(p)`. -/
noncomputable def primeWeight (p : ℕ) : ℝ :=
  (2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)

private lemma primeWeight_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ primeWeight p := by
  unfold primeWeight
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h1 : 0 ≤ 2 * (p : ℝ) - 1 := by linarith
  have h2 : 0 ≤ ((p : ℝ) - 1) ^ 2 := sq_nonneg _
  exact div_nonneg h1 h2

private lemma inv_totient_sq_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / (φ n : ℝ)) ^ 2 = ∏ p ∈ n.primeFactors, (1 + primeWeight p) := by
  have hφ_pos : (0 : ℝ) < (φ n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hratio : (φ n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (((p : ℝ) - 1) / (p : ℝ)) := by
    have hR := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
    rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR
    rw [hR, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    push_cast
    field_simp
  have hinv : (n : ℝ) / (φ n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have h1 : (n : ℝ) / (φ n : ℝ) = ((φ n : ℝ) / (n : ℝ))⁻¹ := (inv_div _ _).symm
    rw [h1, hratio, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => inv_div _ _
  rw [hinv, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold primeWeight
  field_simp
  ring

private lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  have hterm : ∀ j ∈ Finset.Icc (a + 1) b,
      (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) := by
    intro j hj
    have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
      have : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
      linarith
    rw [div_sub_div _ _ (ne_of_gt hj1_pos) (ne_of_gt hj_pos)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hle := Finset.sum_le_sum hterm
  have htele : ∀ n : ℕ, ∑ j ∈ Finset.Icc (a + 1) (a + n), (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) =
      1 / (a : ℝ) - 1 / ((a + n : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : Finset.Icc (a + 1) (a + (n + 1)) =
          insert (a + n + 1) (Finset.Icc (a + 1) (a + n)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : a + n + 1 ∉ Finset.Icc (a + 1) (a + n) := by simp
      rw [hsplit, Finset.sum_insert hnot, ih]
      push_cast; ring
  by_cases hba : b ≤ a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hbeq : b = a + (b - a) := by omega
    rw [hbeq]
    rw [hbeq] at hle
    rw [htele (b - a)] at hle
    have hnn : (0 : ℝ) ≤ 1 / ((a + (b - a) : ℕ) : ℝ) := by positivity
    linarith

private lemma one_le_prod_real {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ s, 1 ≤ f p) :
    1 ≤ ∏ p ∈ s, f p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := hf a (Finset.mem_insert_self a s)
    have hs1 := ih fun p hp => hf p (Finset.mem_insert_of_mem hp)
    nlinarith

/-- Euler product bound: `∏_{p ≤ N prime} (1 + w(p) / p) ≤ (5 / 2) * exp 4`. -/
private lemma euler_prod_le (N : ℕ) :
    ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 + primeWeight p / (p : ℝ)) ≤
      (5 / 2 : ℝ) * Real.exp 4 := by
  set P := (Finset.Icc 1 N).filter Nat.Prime
  set P3 := P.filter (fun p => 3 ≤ p)
  have hsub : P ⊆ insert 2 P3 := by
    intro p hp
    have hqp := (Finset.mem_filter.mp hp).2
    rcases eq_or_lt_of_le hqp.two_le with rfl | hgt
    · exact Finset.mem_insert_self 2 P3
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, by omega⟩)
  have hge1 : ∀ p ∈ insert 2 P3, 1 ≤ 1 + primeWeight p / (p : ℝ) := by
    intro p hp
    have hprime : p.Prime := by
      rcases Finset.mem_insert.mp hp with rfl | hp3
      · decide
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp3).1).2
    have hw := primeWeight_nonneg hprime
    have : 0 ≤ primeWeight p / (p : ℝ) := div_nonneg hw (Nat.cast_nonneg p)
    linarith
  have hle_ins : ∏ p ∈ P, (1 + primeWeight p / (p : ℝ)) ≤
      ∏ p ∈ insert 2 P3, (1 + primeWeight p / (p : ℝ)) := by
    rw [← Finset.prod_sdiff hsub]
    have h1 : 1 ≤ ∏ p ∈ (insert 2 P3) \ P, (1 + primeWeight p / (p : ℝ)) :=
      one_le_prod_real fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1
    have h2 : 0 ≤ ∏ p ∈ P, (1 + primeWeight p / (p : ℝ)) :=
      Finset.prod_nonneg fun p hp => le_trans zero_le_one (hge1 p (hsub hp))
    nlinarith
  have h2_not : 2 ∉ P3 := by simp [P3]
  rw [Finset.prod_insert h2_not] at hle_ins
  have hval2 : 1 + primeWeight 2 / (2 : ℝ) = 5 / 2 := by
    unfold primeWeight; norm_num
  -- Bound `∏_{p ∈ P3} (1 + w(p)/p) ≤ exp (∑_{p ∈ P3} w(p)/p) ≤ exp 4`.
  have hP3_exp : ∏ p ∈ P3, (1 + primeWeight p / (p : ℝ)) ≤
      Real.exp (∑ p ∈ P3, primeWeight p / (p : ℝ)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
    · have hprime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have := primeWeight_nonneg hprime
      have : 0 ≤ primeWeight p / (p : ℝ) := div_nonneg this (Nat.cast_nonneg p)
      linarith
    · rw [add_comm]
      exact Real.add_one_le_exp _
  have hsum_le4 : ∑ p ∈ P3, primeWeight p / (p : ℝ) ≤ 4 := by
    have hterm : ∀ p ∈ P3, primeWeight p / (p : ℝ) ≤ 4 * (1 / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
      intro p hp
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hcast]
      unfold primeWeight
      rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at h1
    let P3_img : Finset ℕ := P3.image (fun p : ℕ => p - 1)
    have himg : ∑ p ∈ P3, (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) =
        ∑ j ∈ P3_img, (1 : ℝ) / ((j : ℝ) ^ 2) := by
      symm
      refine Finset.sum_image fun a ha b hb hab => ?_
      have ha3 : 3 ≤ a := (Finset.mem_filter.mp ha).2
      have hb3 : 3 ≤ b := (Finset.mem_filter.mp hb).2
      omega
    have himg_sub : P3_img ⊆ Finset.Icc 2 N := by
      intro j hj
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2
      have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum1 : ∑ j ∈ P3_img, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 := by
      have h : ∑ j ∈ P3_img, (1 : ℝ) / ((j : ℝ) ^ 2) ≤
          ∑ j ∈ Finset.Icc 2 N, (1 : ℝ) / ((j : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun j _ _ => by positivity)
      have h2 := sum_inv_sq_Icc_le 1 N le_rfl
      simpa using le_trans h h2
    linarith
  have hP3_le : ∏ p ∈ P3, (1 + primeWeight p / (p : ℝ)) ≤ Real.exp 4 :=
    le_trans hP3_exp (Real.exp_le_exp.mpr hsum_le4)
  have h2_eq : (1 + primeWeight 2 / ((2 : ℕ) : ℝ)) = 5 / 2 := by
    push_cast; exact hval2
  rw [h2_eq] at hle_ins
  linarith [mul_le_mul_of_nonneg_left hP3_le (by norm_num : (0 : ℝ) ≤ 5 / 2)]

/-- Helper: `p` coprime to every element of `s` is coprime to `∏ q ∈ s, q`. -/
private lemma nat_coprime_prod_right {p : ℕ} {s : Finset ℕ}
    (h : ∀ q ∈ s, Nat.Coprime p q) : Nat.Coprime p (∏ q ∈ s, q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self q s)).mul_right
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

/-- Helper: product of distinct primes dividing `n` divides `n`. -/
private lemma prod_primes_dvd {S : Finset ℕ} {n : ℕ}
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
      nat_coprime_prod_right fun q hq =>
        (Nat.coprime_primes hpp (hS q (Finset.mem_insert_of_mem hq))).mpr (fun h => hp (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd hpd hsd

/-- **Second-Moment Bound**: `∑_{n=1}^N (n / φ(n))^2 ≤ (5/2) * exp(4) * N`. -/
theorem sum_inv_totient_sq_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (φ n : ℝ)) ^ 2 ≤ (5 / 2 : ℝ) * Real.exp 4 * (N : ℝ) := by
  classical
  set P := (Finset.Icc 1 N).filter Nat.Prime
  -- Expand each `(n / φ n)^2 = ∏_{p ∈ n.primeFactors} (1 + w(p)) = ∑_{T ⊆ n.primeFactors} ∏_{p ∈ T} w(p)`.
  have hexp : ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (φ n : ℝ)) ^ 2 ≤
      ∑ T ∈ P.powerset, (∏ p ∈ T, primeWeight p) *
        (((Finset.Icc 1 N).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) := by
    have h1 : ∀ n ∈ Finset.Icc 1 N,
        ((n : ℝ) / (φ n : ℝ)) ^ 2 =
          ∑ T ∈ P.powerset, if T ⊆ n.primeFactors then ∏ p ∈ T, primeWeight p else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hcomm : ∏ p ∈ n.primeFactors, (1 + primeWeight p) =
          ∏ p ∈ n.primeFactors, (primeWeight p + 1) :=
        Finset.prod_congr rfl fun _ _ => add_comm _ _
      rw [inv_totient_sq_eq_prod hn1, hcomm, Finset.prod_add]
      have hpf_sub : n.primeFactors ⊆ P := fun p hp => by
        have hqp := Nat.prime_of_mem_primeFactors hp
        have hpn := Nat.dvd_of_mem_primeFactors hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_le, le_trans (Nat.le_of_dvd (by omega) hpn) hnN⟩, hqp⟩
      rw [← Finset.sum_filter]
      have hfilt : P.powerset.filter (fun T => T ⊆ n.primeFactors) = n.primeFactors.powerset := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨subset_trans h hpf_sub, h⟩⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun T _ => by simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_le_sum fun T hT => ?_
    have hTP : T ⊆ P := Finset.mem_powerset.mp hT
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hTP hp)).2
    have hT_nn : 0 ≤ ∏ p ∈ T, primeWeight p := Finset.prod_nonneg fun p hp => primeWeight_nonneg (hT_prime p hp)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hT_nn
    have hsub_dvd : (Finset.Icc 1 N).filter (fun n => T ⊆ n.primeFactors) ⊆
        (Finset.Icc 1 N).filter (fun n => (∏ p ∈ T, p) ∣ n) := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨hn'.1, prod_primes_dvd hT_prime fun p hp => ?_⟩
      exact Nat.dvd_of_mem_primeFactors (hn'.2 hp)
    exact_mod_cast Finset.card_le_card hsub_dvd
  -- For each `T ⊆ P`, `|{n ∈ [1, N] : (∏ p ∈ T, p) ∣ n}| ≤ N / (∏ p ∈ T, p)`.
  have hcard_dvd : ∀ T ∈ P.powerset,
      (((Finset.Icc 1 N).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) ≤
        (N : ℝ) / (∏ p ∈ T, (p : ℝ)) := by
    intro T hT
    have hTP := Finset.mem_powerset.mp hT
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hTP hp)).2
    set d := ∏ p ∈ T, p
    have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hT_prime p hp).pos
    have hcard : ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card ≤ N / d := by
      have hinj : Set.InjOn (fun n => n / d) ((Finset.Icc 1 N).filter (fun n => d ∣ n) : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, hab]
      have hsub : ((Finset.Icc 1 N).filter (fun n => d ∣ n)).image (fun n => n / d) ⊆ Finset.Icc 1 (N / d) := by
        intro j hj
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
        have hn' := Finset.mem_filter.mp hn
        have hnI := Finset.mem_Icc.mp hn'.1
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn'.2) hd_pos,
          Nat.div_le_div_right hnI.2⟩
      calc ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card
          = (((Finset.Icc 1 N).filter (fun n => d ∣ n)).image (fun n => n / d)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (N / d)).card := Finset.card_le_card hsub
        _ = N / d := by simp [Nat.card_Icc]
    have hR : (((Finset.Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      have : (N / d) * d ≤ N := Nat.div_mul_le_self N d
      have : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      exact (le_div_iff₀ (by exact_mod_cast hd_pos)).mpr this
    have hcast : (d : ℝ) = ∏ p ∈ T, (p : ℝ) := Nat.cast_prod _ _
    rw [← hcast]
    linarith
  have hsum2 : ∑ T ∈ P.powerset, (∏ p ∈ T, primeWeight p) *
        (((Finset.Icc 1 N).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) ≤
      (∏ p ∈ P, (1 + primeWeight p / (p : ℝ))) * (N : ℝ) := by
    have hle : ∑ T ∈ P.powerset, (∏ p ∈ T, primeWeight p) *
          (((Finset.Icc 1 N).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) ≤
        ∑ T ∈ P.powerset, (∏ p ∈ T, (primeWeight p / (p : ℝ))) * (N : ℝ) := by
      refine Finset.sum_le_sum fun T hT => ?_
      have hTP := Finset.mem_powerset.mp hT
      have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hTP hp)).2
      have hT_nn : 0 ≤ ∏ p ∈ T, primeWeight p := Finset.prod_nonneg fun p hp => primeWeight_nonneg (hT_prime p hp)
      have h1 := mul_le_mul_of_nonneg_left (hcard_dvd T hT) hT_nn
      rw [Finset.prod_div_distrib]
      have h2 : (∏ p ∈ T, primeWeight p) * ((N : ℝ) / ∏ p ∈ T, (p : ℝ)) =
          ((∏ p ∈ T, primeWeight p) / ∏ p ∈ T, (p : ℝ)) * (N : ℝ) := by ring
      linarith
    rw [← Finset.sum_mul] at hle
    have hprod_eq : ∏ p ∈ P, (1 + primeWeight p / (p : ℝ)) =
        ∑ T ∈ P.powerset, ∏ p ∈ T, (primeWeight p / (p : ℝ)) := by
      have hcomm : ∏ p ∈ P, (1 + primeWeight p / (p : ℝ)) =
          ∏ p ∈ P, (primeWeight p / (p : ℝ) + 1) :=
        Finset.prod_congr rfl fun _ _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ => by simp
    rwa [← hprod_eq] at hle
  have heuler := euler_prod_le N
  have hmul := mul_le_mul_of_nonneg_right heuler (Nat.cast_nonneg N)
  linarith

/-! ## 3. Quadratic Decay `f(c) ≤ (5/2) * exp(4) * c^2` and `f'(0) = 0` -/

theorem dist_le_const_mul_sq {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    f c ≤ (5 / 2 : ℝ) * Real.exp 4 * c ^ 2 := by
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · rw [dist_zero hf]; positivity
  · refine le_of_tendsto (hf c hc) ?_
    filter_upwards [eventually_ge_atTop 2] with b hb
    rw [partialDensity_univ_eq]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    set S := {n : ℕ | (φ n : ℝ) < c * n}
    set F := (Finset.Icc 1 (b - 1)).filter (fun n => (φ n : ℝ) < c * n)
    have hcard_eq : (S ∩ Set.Iio b).ncard = F.card := by
      have hset : S ∩ Set.Iio b = (F : Set ℕ) := by
        ext n
        simp only [S, F, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iio, Finset.mem_coe,
          Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hlt, hnb⟩
          have hn1 : 1 ≤ n := by
            by_contra h0
            have : n = 0 := by omega
            subst this; simp at hlt
          exact ⟨⟨hn1, by omega⟩, hlt⟩
        · rintro ⟨⟨_, hnb⟩, hlt⟩
          exact ⟨hlt, by omega⟩
      rw [hset, Set.ncard_coe_finset]
    rw [hcard_eq]
    -- Every `n ∈ F` satisfies `1 / c^2 < (n / φ n)^2`.
    have hmarkov : (1 / c ^ 2) * (F.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 (b - 1), ((n : ℝ) / (φ n : ℝ)) ^ 2 := by
      calc (1 / c ^ 2) * (F.card : ℝ)
          = ∑ _n ∈ F, (1 / c ^ 2) := by simp [Finset.sum_const, mul_comm]
        _ ≤ ∑ n ∈ F, ((n : ℝ) / (φ n : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn' := Finset.mem_filter.mp hn
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn'.1).1
            have hφ_pos : (0 : ℝ) < (φ n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
            have h1 : 1 / c < (n : ℝ) / (φ n : ℝ) := by
              rw [div_lt_div_iff₀ hc_pos hφ_pos, one_mul]
              linarith [hn'.2]
            have hsq : (1 / c) ^ 2 ≤ ((n : ℝ) / (φ n : ℝ)) ^ 2 := by
              nlinarith [le_of_lt h1, show 0 ≤ 1 / c by positivity]
            simpa [one_div, inv_pow] using hsq
        _ ≤ ∑ n ∈ Finset.Icc 1 (b - 1), ((n : ℝ) / (φ n : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hsm := sum_inv_totient_sq_le (b - 1)
    have hb1_le : ((b - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Nat.sub_le b 1)
    have htot : (1 / c ^ 2) * (F.card : ℝ) ≤ (5 / 2 : ℝ) * Real.exp 4 * (b : ℝ) := by
      have : (5 / 2 : ℝ) * Real.exp 4 * ((b - 1 : ℕ) : ℝ) ≤ (5 / 2 : ℝ) * Real.exp 4 * (b : ℝ) :=
        mul_le_mul_of_nonneg_left hb1_le (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left htot (sq_nonneg c)
    have hlhs : c ^ 2 * ((1 / c ^ 2) * (F.card : ℝ)) = (F.card : ℝ) := by field_simp
    rw [div_le_iff₀ hb_pos]
    linarith

/-- **Zero Derivative at `0`**: Any asymptotic distribution function `f` of `φ(n)/n`
satisfies `HasDerivWithinAt f 0 (Set.Icc 0 1) 0`. -/
theorem erdos_50_hasDerivWithinAt_zero {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    HasDerivWithinAt f 0 (Set.Icc 0 1) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hzero : f 0 = 0 := dist_zero hf
  refine squeeze_zero_norm' (a := fun x : ℝ => (5 / 2 : ℝ) * Real.exp 4 * x) ?_ ?_
  · rw [eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun x hx => ?_
    have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := hx.1
    have hx_ne : x ≠ 0 := hx.2
    have hx_pos : 0 < x := lt_of_le_of_ne hx_Icc.1 hx_ne.symm
    rw [slope_def_field, hzero, sub_zero, sub_zero, Real.norm_eq_abs]
    have hnn : 0 ≤ f x / x := div_nonneg (dist_nonneg hf hx_Icc) (le_of_lt hx_pos)
    rw [abs_of_nonneg hnn, div_le_iff₀ hx_pos]
    have hq := dist_le_const_mul_sq hf hx_Icc
    nlinarith
  · have h1 : Tendsto (fun x : ℝ => (5 / 2 : ℝ) * Real.exp 4 * x) (𝓝[Set.Icc 0 1 \ {0}] 0) (𝓝 ((5 / 2 : ℝ) * Real.exp 4 * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1

/-- Corollary: `x = 0` cannot have a strictly positive derivative `f'(0) > 0`. -/
theorem erdos_50_no_pos_deriv_at_zero {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    ¬ ∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) 0 := by
  rintro ⟨y, hy_pos, hy⟩
  have h0 := erdos_50_hasDerivWithinAt_zero hf
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 ⟨le_rfl, zero_le_one⟩
  have heq : y = 0 := huniq.eq_deriv _ hy h0
  linarith

end Erdos50.DerivAtZero
