import proofs.mertens_log_sharpen
import proofs.deriv_at_zero

/-!
# Erdős Problem #50 (Target 17B): Sharpened `O(1 / (m * log^3 m))` Reduction

Uses `primorial_totient_mertens_sq_lb` from `proofs/mertens_log_sharpen.lean` to sharpen
`mertens_exponent.lean` and `badly_approx_reduction.lean`:

1. `dist_left_increment_mertens_sq_lb`:
   `Real.exp (-3) / (4 * m * (Nat.log 2 M + 1) ^ 2) ≤ f x - f (x - h)`.
2. `erdos_50_not_deriv_mertens_sq_exponent`:
   Drops the right-approximation exponent barrier from `(Nat.log 2 m + 2) ^ 8` down to
   **`(Nat.log 2 m + 2) ^ 3`**:
   if `0 < φ(m)/m - x ≤ 1 / (m * (Nat.log 2 m + 2) ^ 3)` infinitely often, then `f` has
   **NO finite derivative** at `x`.
3. `IsReducedBadlyApproxSharp` & `counterexample_reduction_sharpened`:
   Strictly shrinks the residual counterexample set from `(log₂ m + 2)^8` to `(log₂ m + 2)^3`.
-/

namespace Erdos50.SharpenedApproxReduction

open Filter Set Finset Topology Erdos50 Erdos50.DerivAtZero Erdos50.Comeager
  Erdos50.StrictMonoAndAtoms Erdos50.MertensExponent Erdos50.MertensLogSharpen
open scoped Nat

/-- Sharpened logarithmic left-increment lower bound at any totient value `x = φ(m) / m`
(exponent `^2` instead of `^6`, constant `exp(-3)` instead of `exp(-6)`). -/
theorem dist_left_increment_mertens_sq_lb {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh0 : 0 < h) (hhx : h < (φ m : ℝ) / (m : ℝ)) :
    let x : ℝ := (φ m : ℝ) / (m : ℝ)
    let M : ℕ := max m (Nat.ceil (2 * x / h) + 1)
    Real.exp (-3) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) ≤ f x - f (x - h) := by
  intro x M
  have hmain := dist_left_increment_ge_primorial hf hm hh0 hhx
  dsimp only at hmain
  set W : ℕ := primorialUpTo M
  have hprim := primorial_totient_mertens_sq_lb M
  have hdiv2m : (Real.exp (-3) / (2 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2)) / (2 * (m : ℝ)) ≤
      ((φ W : ℝ) / (W : ℝ)) / (2 * (m : ℝ)) :=
    div_le_div_of_nonneg_right hprim (by positivity)
  have hl : (Real.exp (-3) / (2 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2)) / (2 * (m : ℝ)) =
      Real.exp (-3) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) := by ring
  have hr : ((φ W : ℝ) / (W : ℝ)) / (2 * (m : ℝ)) = (φ W : ℝ) / (2 * (m : ℝ) * (W : ℝ)) := by ring
  linarith

/-- **Sharpened Exponent-1 Non-Differentiability Theorem**:
Drops the logarithmic barrier from `(Nat.log 2 m + 2) ^ 8` down to **`(Nat.log 2 m + 2) ^ 3`**. -/
theorem erdos_50_not_deriv_mertens_sq_exponent {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (happrox : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 0 < (φ m : ℝ) / (m : ℝ) - x ∧
      (φ m : ℝ) / (m : ℝ) - x ≤ 1 / ((m : ℝ) * ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 3)) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x := by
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
    set C0 : ℕ := Nat.ceil (8 * B * (5 ^ 2 : ℝ) * Real.exp 3) + 1
    set N : ℕ := max (max N0 2) (max (Nat.ceil (1 / r) + 1) (2 ^ C0))
    obtain ⟨m, hmN, hδ_pos, hδ_le⟩ := happrox N
    have hmN0 : N0 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmN
    have hm2 : 2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmN
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    set xm : ℝ := (φ m : ℝ) / (m : ℝ)
    set δ : ℝ := xm - x
    have hδ_pos' : 0 < δ := hδ_pos
    have hδ_le' : δ ≤ 1 / ((m : ℝ) * ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 3) := hδ_le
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
      have hlog_ge1 : (1 : ℝ) ≤ ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 3 := by
        have : (1 : ℝ) ≤ ((Nat.log 2 m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 m + 2)
        exact one_le_pow₀ this
      have h1 : 1 / ((m : ℝ) * ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 3) ≤ 1 / (m : ℝ) := by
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
    have hinc := dist_left_increment_mertens_sq_lb hf (by omega : 1 ≤ m)
      (by linarith : 0 < 2 * δ) (by dsimp [δ]; linarith : 2 * δ < xm)
    dsimp only at hinc
    set M : ℕ := max m (Nat.ceil (2 * xm / (2 * δ)) + 1)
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
      have h1_le_m3 : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m (by omega)
      dsimp [M]
      exact max_le hm_le_cube (by omega)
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
    have hchain : Real.exp (-3) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) < 2 * B * δ := by
      change Real.exp (-3) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) ≤ f xm - f (xm - 2 * δ) at hinc
      linarith
    have hmul_chain : Real.exp (-3) < 8 * B * (m : ℝ) * δ * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 := by
      rw [div_lt_iff₀ (by positivity)] at hchain
      linarith
    set L : ℝ := ((Nat.log 2 m + 2 : ℕ) : ℝ)
    have hL_pos : 0 < L := by positivity
    have hlogM_R : ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 ≤ (5 : ℝ) ^ 2 * L ^ 2 := by
      have h1 : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 5 * L := by
        have : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ ((5 * (Nat.log 2 m + 2) : ℕ) : ℝ) := by exact_mod_cast hlogM_le
        dsimp only [L]
        push_cast at this ⊢; exact this
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      rwa [mul_pow] at h2
    have hprod_le : (m : ℝ) * δ * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 ≤ (5 : ℝ) ^ 2 / L := by
      have h1 : (m : ℝ) * δ ≤ 1 / L ^ 3 := by
        have := mul_le_mul_of_nonneg_left hδ_le' (le_of_lt hm_pos)
        have hrhs : (m : ℝ) * (1 / ((m : ℝ) * L ^ 3)) = 1 / L ^ 3 := by field_simp
        linarith
      have h2 : (m : ℝ) * δ * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 ≤ (1 / L ^ 3) * ((5 : ℝ) ^ 2 * L ^ 2) :=
        mul_le_mul h1 hlogM_R (by positivity) (by positivity)
      have h3 : (1 / L ^ 3) * ((5 : ℝ) ^ 2 * L ^ 2) = (5 : ℝ) ^ 2 / L := by field_simp
      linarith
    have hcontr : L < 8 * B * (5 : ℝ) ^ 2 * Real.exp 3 := by
      have h1 : Real.exp (-3) < 8 * B * ((5 : ℝ) ^ 2 / L) := by
        have := mul_le_mul_of_nonneg_left hprod_le (by positivity : 0 ≤ 8 * B)
        linarith
      have h2 : Real.exp (-3) * L < 8 * B * (5 : ℝ) ^ 2 := by
        have h1' : Real.exp (-3) < (8 * B * (5 : ℝ) ^ 2) / L := by
          calc Real.exp (-3) < 8 * B * ((5 : ℝ) ^ 2 / L) := h1
            _ = (8 * B * (5 : ℝ) ^ 2) / L := by ring
        exact (lt_div_iff₀ hL_pos).mp h1'
      have hexp_pos : 0 < Real.exp 3 := Real.exp_pos 3
      calc L = Real.exp 3 * (Real.exp (-3) * L) := by
              rw [← mul_assoc, ← Real.exp_add]; simp
        _ < Real.exp 3 * (8 * B * (5 : ℝ) ^ 2) := mul_lt_mul_of_pos_left h2 hexp_pos
        _ = 8 * B * (5 : ℝ) ^ 2 * Real.exp 3 := by ring
    have hC0_le : (C0 : ℝ) ≤ L := by
      have h2C : 2 ^ C0 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmN
      have hlog_ge : C0 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) h2C
      have : (C0 : ℝ) ≤ ((Nat.log 2 m : ℕ) : ℝ) := by exact_mod_cast hlog_ge
      dsimp only [L]
      push_cast; linarith
    have hC0_gt : 8 * B * (5 : ℝ) ^ 2 * Real.exp 3 < (C0 : ℝ) := by
      have h1 : 8 * B * (5 : ℝ) ^ 2 * Real.exp 3 ≤ (Nat.ceil (8 * B * (5 : ℝ) ^ 2 * Real.exp 3) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (8 * B * (5 : ℝ) ^ 2 * Real.exp 3) : ℝ) + 1 = (C0 : ℝ) := by
        dsimp [C0]; push_cast; ring
      linarith
    linarith

/-- Strictly sharpened residual set (shrinking the exponent from `^8` to `^3`). -/
def IsReducedBadlyApproxSharp (x : ℝ) : Prop :=
  x ∈ Set.Ioo (0 : ℝ) 1 ∧
  (∀ m : ℕ, 1 ≤ m → x ≠ (φ m : ℝ) / (m : ℝ)) ∧
  (∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    (φ m : ℝ) / (m : ℝ) ≤ x ∨
      1 / ((m : ℝ) * ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 3) < (φ m : ℝ) / (m : ℝ) - x)

/-- **Sharpened Counterexample Reduction**:
Every hypothetical counterexample `(x, y)` with `y > 0` lies in `IsReducedBadlyApproxSharp x`. -/
theorem counterexample_reduction_sharpened {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy_pos : 0 < y)
    (hy : HasDerivWithinAt f y (Set.Icc 0 1) x) :
    IsReducedBadlyApproxSharp x := by
  have hx_ne0 : x ≠ 0 := fun h0 => erdos_50_no_pos_deriv_at_zero hf ⟨y, hy_pos, h0 ▸ hy⟩
  have hx_ne1 : x ≠ 1 := fun h1 => erdos_50_not_deriv_at_one hf ⟨y, h1 ▸ hy⟩
  have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx.1 hx_ne0.symm, lt_of_le_of_ne hx.2 hx_ne1⟩
  have hx_not_tot : ∀ m : ℕ, 1 ≤ m → x ≠ (φ m : ℝ) / (m : ℝ) := fun m hm hxm =>
    erdos_50_not_deriv_at_totient_values hf hm ⟨y, hxm ▸ hy⟩
  have hx_bad : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (φ m : ℝ) / (m : ℝ) ≤ x ∨
        1 / ((m : ℝ) * ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 3) < (φ m : ℝ) / (m : ℝ) - x := by
    by_contra hnot
    push Not at hnot
    have happrox : ∀ m₀ : ℕ, ∃ m ≥ m₀,
        0 < (φ m : ℝ) / (m : ℝ) - x ∧
        (φ m : ℝ) / (m : ℝ) - x ≤ 1 / ((m : ℝ) * ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 3) := by
      intro m₀
      obtain ⟨m, hm, hgt, hle⟩ := hnot m₀
      exact ⟨m, hm, sub_pos.mpr hgt, hle⟩
    exact erdos_50_not_deriv_mertens_sq_exponent hf hx_Ioo.1 hx_Ioo.2 happrox ⟨y, hy⟩
  exact ⟨hx_Ioo, hx_not_tot, hx_bad⟩

end Erdos50.SharpenedApproxReduction
