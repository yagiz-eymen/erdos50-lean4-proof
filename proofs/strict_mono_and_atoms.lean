import proofs.comeager_nondiff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Erdős Problem #50: Strict Monotonicity, Sharp `o(1/m²)` Criterion & Smooth-Fiber Atom Decay

Extends the verified Lean 4 proof suite for Erdős Problem #50 with three unconditional theorems
(0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`):

1. `dist_strictMono`: `StrictMonoOn f (Set.Icc 0 1)` — `f` is **strictly increasing** on `[0, 1]`
   (no flat intervals anywhere, unlike a Cantor staircase).
2. `erdos_50_not_deriv_of_liminf_zero`: Sharpens `comeager_nondiff.lean` from `O(1/m³)` to the
   optimal square-root criterion `liminf_{φ(m)/m > x} m² * (φ(m)/m - x) = 0`:
   for ANY `x ∈ (0, 1)` admitting for every `ε > 0` an integer `m ≥ 1` with
   `0 < φ(m)/m - x < ε / m²`, `f` has **NO finite derivative** at `x`.
3. `smooth_numbers_hasDensity_zero`: For ANY finite set of primes `S`, the `S`-smooth integers
   `{n ≥ 1 | n.primeFactors ⊆ S}` have **natural density 0** (`HasDensity ... 0`).
-/

namespace Erdos50.StrictMonoAndAtoms

open Filter Set Finset Topology Erdos50 Erdos50.Comeager
open scoped Nat

/-! ## 1. Strict Monotonicity of `f` on `[0, 1]` -/

/-- **Strict Monotonicity**: Any asymptotic distribution function `f` of `φ(n)/n` is
strictly increasing on `[0, 1]`. -/
theorem dist_strictMono {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    StrictMonoOn f (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  set a₁ : ℝ := (2 * a + b) / 3
  set b₁ : ℝ := (a + 2 * b) / 3
  have ha₁_pos : 0 < a₁ := by dsimp [a₁]; linarith [ha.1]
  have ha₁b₁ : a₁ < b₁ := by dsimp [a₁, b₁]; linarith
  have hb₁_lt1 : b₁ < 1 := by dsimp [b₁]; linarith [hb.2]
  obtain ⟨m, hm1, hma₁, hmb₁⟩ := totient_values_dense_Ioo ha₁_pos ha₁b₁ hb₁_lt1 1
  set xm : ℝ := (φ m : ℝ) / (m : ℝ)
  set h : ℝ := xm - a₁
  have hh0 : 0 < h := by dsimp [h]; linarith
  have hhx : h < xm := by dsimp [h]; linarith
  have hinc := dist_left_increment_ge_at_totient hf hm1 hh0 hhx
  dsimp only at hinc
  set M : ℕ := max m (Nat.ceil (2 * xm / h) + 1)
  have hM_pos : 0 < 1 / (4 * (m : ℝ) * Real.sqrt (2 * (M : ℝ) + 1)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsq_pos : 0 < Real.sqrt (2 * (M : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hsub_eq : xm - h = a₁ := by dsimp [h]; ring
  change 1 / (4 * (m : ℝ) * Real.sqrt (2 * (M : ℝ) + 1)) ≤ f xm - f (xm - h) at hinc
  rw [hsub_eq] at hinc
  have ha_le_a₁ : a ≤ a₁ := by dsimp [a₁]; linarith
  have hb₁_le_b : b₁ ≤ b := by dsimp [b₁]; linarith
  have hfa : f a ≤ f a₁ := dist_mono hf ha ⟨by linarith, by linarith⟩ ha_le_a₁
  have hfb : f xm ≤ f b := dist_mono hf ⟨by linarith, by linarith⟩ hb (by linarith)
  linarith

/-! ## 2. Sharp `o(1 / m²)` Non-Differentiability Criterion -/

/-- **Sharp `o(1/m²)` Non-Differentiability Criterion**:
For ANY `x ∈ (0, 1)` such that for every `ε > 0` there exists `m ≥ 1` with
`0 < φ(m)/m - x < ε / m²`, `f` has **no finite derivative** at `x`. -/
theorem erdos_50_not_deriv_of_liminf_zero {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hliminf : ∀ ε > 0, ∃ m : ℕ, 1 ≤ m ∧ 0 < (φ m : ℝ) / (m : ℝ) - x ∧
      (φ m : ℝ) / (m : ℝ) - x < ε / ((m : ℝ) ^ 2)) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x := by
  rintro ⟨y, hy⟩
  have hy_slope : Tendsto (slope f x) (𝓝[Set.Icc 0 1 \ {x}] x) (𝓝 y) := by
    rwa [← hasDerivWithinAt_iff_tendsto_slope]
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hy_slope 1 one_pos
  set B : ℝ := max 1 (y + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left 1 (y + 1))
  have hB_ge : y + 1 ≤ B := le_max_right 1 (y + 1)
  set r : ℝ := min η (min (x / 2) (1 - x))
  have hr_pos : 0 < r := lt_min hη_pos (lt_min (by linarith) (by linarith))
  set ε : ℝ := min r (1 / ((24 * B) ^ 2))
  have hε_pos : 0 < ε := lt_min hr_pos (by positivity)
  obtain ⟨m, hm1, hδ_pos, hδ_lt⟩ := hliminf ε hε_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  set xm : ℝ := (φ m : ℝ) / (m : ℝ)
  set δ : ℝ := xm - x
  have hδ_pos' : 0 < δ := hδ_pos
  have hδ_lt' : δ < ε / ((m : ℝ) ^ 2) := hδ_lt
  have hxm_le1 : xm ≤ 1 := by
    dsimp [xm]
    rw [div_le_one hm_pos]
    exact_mod_cast Nat.totient_le m
  have hδ_lt_r : δ < r := by
    have h1 : ε / ((m : ℝ) ^ 2) ≤ ε := div_le_self (le_of_lt hε_pos) (by nlinarith)
    have h2 : ε ≤ r := min_le_left _ _
    linarith
  have hδ_lt_η : δ < η := lt_of_lt_of_le hδ_lt_r (min_le_left _ _)
  have hδ_lt_x2 : δ < x / 2 := lt_of_lt_of_le hδ_lt_r (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_lt_1x : δ < 1 - x := lt_of_lt_of_le hδ_lt_r (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Upper bound `f xm - f (xm - 2 * δ) < 2 * B * δ` from `hη`.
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
    rw [h2, h1]
    linarith
  -- Lower bound from `dist_left_increment_ge_at_totient`.
  have hinc := dist_left_increment_ge_at_totient hf hm1
    (by linarith : 0 < 2 * δ) (by dsimp [δ]; linarith : 2 * δ < xm)
  set M : ℕ := max m (Nat.ceil (2 * xm / (2 * δ)) + 1)
  have hδ_lt_1 : δ < 1 := by linarith
  have h1_lt_inv : 1 < 1 / δ := by rw [lt_div_iff₀ hδ_pos']; linarith
  have hε_le_invB : ε ≤ 1 / ((24 * B) ^ 2) := min_le_right _ _
  have hm_sq_δ : (24 * B) ^ 2 * (m : ℝ) ^ 2 * δ < 1 := by
    have h1 : (m : ℝ) ^ 2 * δ < ε := by
      rw [lt_div_iff₀ (by positivity)] at hδ_lt'
      linarith
    have h2 : (m : ℝ) ^ 2 * δ < 1 / ((24 * B) ^ 2) := lt_of_lt_of_le h1 hε_le_invB
    rw [lt_div_iff₀ (by positivity)] at h2
    linarith
  have hM_le : (M : ℝ) ≤ 3 / δ := by
    have hm_le_inv : (m : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos']
      have hB_ge1 : (1 : ℝ) ≤ B := le_max_left 1 (y + 1)
      have hB1 : (1 : ℝ) ≤ (24 * B) ^ 2 := by nlinarith
      have h1 : (m : ℝ) * δ ≤ (m : ℝ) ^ 2 * δ :=
        mul_le_mul_of_nonneg_right (by nlinarith : (m : ℝ) ≤ (m : ℝ) ^ 2) (le_of_lt hδ_pos')
      have h2 : (m : ℝ) ^ 2 * δ ≤ (24 * B) ^ 2 * (m : ℝ) ^ 2 * δ := by
        have h := mul_le_mul_of_nonneg_right hB1 (by positivity : 0 ≤ (m : ℝ) ^ 2 * δ)
        rw [one_mul, ← mul_assoc] at h
        exact h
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
      calc (24 * B * (m : ℝ) * Real.sqrt δ) * (24 * B * (m : ℝ) * Real.sqrt δ)
          = (24 * B) ^ 2 * (m : ℝ) ^ 2 * (Real.sqrt δ * Real.sqrt δ) := by ring
        _ = (24 * B) ^ 2 * (m : ℝ) ^ 2 * δ := by rw [Real.mul_self_sqrt (le_of_lt hδ_pos')]
    linarith
  linarith

/-! ## 3. Zero Natural Density of Every Finite-Prime-Support Fiber (`S`-Smooth Numbers) -/

/-- Number of `S`-smooth integers in `[1, b]` is at most `(Nat.log 2 b + 1) ^ S.card`. -/
private lemma card_smooth_Icc_le (b : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((Finset.Icc 1 b).filter (fun n => n.primeFactors ⊆ S)).card ≤ (Nat.log 2 b + 1) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero]
    have hsub : (Finset.Icc 1 b).filter (fun n => n.primeFactors ⊆ ∅) ⊆ {1} := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn'.1).1
      rw [Finset.mem_singleton]
      by_contra hne1
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne1
      have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
      exact Finset.notMem_empty p (hn'.2 hmem)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | @insert p s hp_not ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    set F_ins := (Finset.Icc 1 b).filter (fun n => n.primeFactors ⊆ insert p s)
    set F_s := (Finset.Icc 1 b).filter (fun n => n.primeFactors ⊆ s)
    let g : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ (n.factorization p))
    have hg_inj : Set.InjOn g (F_ins : Set ℕ) := by
      intro a _ b' _ hab
      dsimp only [g] at hab
      have h1 : a.factorization p = b'.factorization p := congrArg Prod.fst hab
      have h2 : a / p ^ (a.factorization p) = b' / p ^ (b'.factorization p) := congrArg Prod.snd hab
      rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd a p),
          ← Nat.mul_div_cancel' (Nat.ordProj_dvd b' p), h2, h1]
    have hg_sub : F_ins.image g ⊆ (Finset.range (Nat.log 2 b + 1)) ×ˢ F_s := by
      intro pair hpair
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hpair
      have hn' := Finset.mem_filter.mp hn
      have hnI := Finset.mem_Icc.mp hn'.1
      have hn1 : 1 ≤ n := hnI.1
      dsimp only [g]
      set k := n.factorization p
      set m := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hm_eq : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hm_dvd : m ∣ n := ⟨p ^ k, by linarith⟩
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, mul_zero] at hm_eq
        omega
      have hk_le : k ≤ Nat.log 2 b := by
        have h2k : 2 ^ k ≤ b :=
          le_trans (Nat.pow_le_pow_left hp_prime.two_le k) (le_trans (Nat.le_of_dvd (by omega) hpk_dvd) hnI.2)
        exact Nat.le_log_of_pow_le (by norm_num) h2k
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
    rw [Finset.card_insert_of_notMem hp_not, pow_succ']
    calc F_ins.card
        = (F_ins.image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ ((Finset.range (Nat.log 2 b + 1)) ×ˢ F_s).card := Finset.card_le_card hg_sub
      _ = (Nat.log 2 b + 1) * F_s.card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ (Nat.log 2 b + 1) * (Nat.log 2 b + 1) ^ s.card := Nat.mul_le_mul_left _ (ih hs_prime)

/-- Polynomial-over-exponential decay: `((t + 1) ^ k : ℝ) / 2 ^ t → 0` as `t → ∞`. -/
private lemma tendsto_poly_div_two_pow (k : ℕ) :
    Tendsto (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ t) atTop (𝓝 0) := by
  set r : ℝ := Real.log (3 / 2) / ((k : ℝ) + 1)
  have hlog_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hr_pos : 0 < r := div_pos hlog_pos (by positivity)
  set C : ℝ := (Real.exp r / r) ^ k
  have hbound : ∀ t : ℕ, ((t + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ t ≤ C * (3 / 4 : ℝ) ^ t := by
    intro t
    have hstep : ((t + 1 : ℕ) : ℝ) ≤ (Real.exp r / r) * Real.exp (r * (t : ℝ)) := by
      have hexp : r * ((t + 1 : ℕ) : ℝ) ≤ Real.exp (r * ((t + 1 : ℕ) : ℝ)) := by
        linarith [Real.add_one_le_exp (r * ((t + 1 : ℕ) : ℝ))]
      have hsplit : Real.exp (r * ((t + 1 : ℕ) : ℝ)) = Real.exp r * Real.exp (r * (t : ℝ)) := by
        rw [← Real.exp_add]
        congr 1; push_cast; ring
      rw [hsplit] at hexp
      have hdiv : ((t + 1 : ℕ) : ℝ) ≤ (Real.exp r * Real.exp (r * (t : ℝ))) / r :=
        (le_div_iff₀ hr_pos).mpr (by linarith)
      have heq : (Real.exp r * Real.exp (r * (t : ℝ))) / r = (Real.exp r / r) * Real.exp (r * (t : ℝ)) := by ring
      linarith
    have hpow : ((t + 1 : ℕ) : ℝ) ^ k ≤ C * (Real.exp (r * (t : ℝ))) ^ k := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hstep k
      rw [mul_pow] at h1
      exact h1
    have hexp_le : (Real.exp (r * (t : ℝ))) ^ k ≤ (3 / 2 : ℝ) ^ t := by
      rw [← Real.exp_nat_mul]
      have hle : (k : ℝ) * (r * (t : ℝ)) ≤ (t : ℝ) * Real.log (3 / 2) := by
        have hk_le : (k : ℝ) * r ≤ Real.log (3 / 2) := by
          dsimp [r]
          rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) t]
      calc Real.exp ((k : ℝ) * (r * (t : ℝ)))
          ≤ Real.exp ((t : ℝ) * Real.log (3 / 2)) := Real.exp_le_exp.mpr hle
        _ = (Real.exp (Real.log (3 / 2))) ^ t := by rw [Real.exp_nat_mul]
        _ = (3 / 2 : ℝ) ^ t := by rw [Real.exp_log (by norm_num)]
    have hnum : ((t + 1 : ℕ) : ℝ) ^ k ≤ C * (3 / 2 : ℝ) ^ t :=
      le_trans hpow (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t)
    have hrhs : C * (3 / 2 : ℝ) ^ t / (2 : ℝ) ^ t = C * (3 / 4 : ℝ) ^ t := by
      rw [mul_div_assoc, ← div_pow]
      congr 2; norm_num
    linarith
  refine squeeze_zero (fun t => by positivity) hbound ?_
  have h34 : Tendsto (fun t : ℕ => (3 / 4 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using h34.const_mul C

/-- **Zero Density of `S`-Smooth Fibers**: For any finite set of primes `S`, the set of
positive integers supported on `S` has natural density `0`. -/
theorem smooth_numbers_hasDensity_zero (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    HasDensity {n : ℕ | 1 ≤ n ∧ n.primeFactors ⊆ S} 0 := by
  rw [HasDensity]
  set A : Set ℕ := {n : ℕ | 1 ≤ n ∧ n.primeFactors ⊆ S}
  have hlog_atTop : Tendsto (fun b : ℕ => Nat.log 2 b) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨2 ^ M, fun b hb => Nat.le_log_of_pow_le (by norm_num) hb⟩
  have hupper : Tendsto (fun b : ℕ => ((Nat.log 2 b + 1 : ℕ) : ℝ) ^ S.card / (2 : ℝ) ^ (Nat.log 2 b))
      atTop (𝓝 0) :=
    (tendsto_poly_div_two_pow S.card).comp hlog_atTop
  refine squeeze_zero' (Eventually.of_forall fun b => partialDensity_nonneg A b) ?_ hupper
  filter_upwards [eventually_ge_atTop 2] with b hb
  rw [partialDensity_univ_eq]
  have hset : A ∩ Set.Iio b = (((Finset.Icc 1 b).filter (fun n => n.primeFactors ⊆ S)) \ {b} : Finset ℕ) := by
    ext n
    simp only [A, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iio, Finset.mem_coe,
      Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hn1, hpf⟩, hnb⟩
      exact ⟨⟨⟨hn1, le_of_lt hnb⟩, hpf⟩, ne_of_lt hnb⟩
    · rintro ⟨⟨⟨hn1, hnb⟩, hpf⟩, hne⟩
      exact ⟨⟨hn1, hpf⟩, lt_of_le_of_ne hnb hne⟩
  have hcard : (A ∩ Set.Iio b).ncard ≤ (Nat.log 2 b + 1) ^ S.card := by
    rw [hset, Set.ncard_coe_finset]
    exact le_trans (Finset.card_le_card Finset.sdiff_subset) (card_smooth_Icc_le b S hS)
  have hcardR : ((A ∩ Set.Iio b).ncard : ℝ) ≤ ((Nat.log 2 b + 1 : ℕ) : ℝ) ^ S.card := by
    exact_mod_cast hcard
  have hpow_le_b : (2 : ℝ) ^ (Nat.log 2 b) ≤ (b : ℝ) := by
    have : 2 ^ Nat.log 2 b ≤ b := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast this
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 b) := by positivity
  calc ((A ∩ Set.Iio b).ncard : ℝ) / (b : ℝ)
      ≤ ((Nat.log 2 b + 1 : ℕ) : ℝ) ^ S.card / (b : ℝ) :=
        div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg b)
    _ ≤ ((Nat.log 2 b + 1 : ℕ) : ℝ) ^ S.card / (2 : ℝ) ^ (Nat.log 2 b) :=
        div_le_div_of_nonneg_left (by positivity) hpow_pos hpow_le_b

end Erdos50.StrictMonoAndAtoms
