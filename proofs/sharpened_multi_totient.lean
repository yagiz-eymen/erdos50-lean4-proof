import proofs.mertens_log_sharpen
import proofs.multi_totient_lower_bound
import proofs.sharpened_approx_reduction

/-!
# Erdős Problem #50 (Target 18A): Sharpened `(log₂ M)^2` Multi-Totient Bridge

Upgrades `multi_totient_lower_bound.lean` and `erdos_50_conditional_bridge.lean` from
exponent `^6` (`exp(-6)`) down to **exponent `^2`** (`exp(-3)`) using
`primorial_totient_mertens_sq_lb`:

1. `dist_left_increment_multi_totient_mertens_sq`:
   `(∑ m ∈ T, 1 / m) * (exp(-3) / (4 * (Nat.log 2 M + 1)^2)) ≤ f x - f (x - h)`.
2. `dist_right_increment_multi_totient_mertens_sq`:
   `(∑ m ∈ T, 1 / m) * (exp(-3) / (4 * (Nat.log 2 M + 1)^2)) ≤ f (x + h) - f x`.
3. `TwoSidedCollectiveMassSqHypothesis` & `erdos_50_conditional_full_closure_sharpened`:
   Closes Erdős #50 modulo the strictly weaker `(log₂ M + 1)^2` collective-mass hypothesis
   on the strictly smaller residual set `IsReducedBadlyApproxSharp` (`^3` barrier).
-/

namespace Erdos50.SharpenedMultiTotient

open Filter Set Finset Topology Erdos50 Erdos50.MertensExponent Erdos50.MultiTotient
  Erdos50.MertensLogSharpen Erdos50.SharpenedApproxReduction
open scoped Nat

/-- **Sharpened Multi-Totient Mertens Lower Bound (Left Interval, Exponent `^2`)**:
`(∑ m ∈ T, 1 / m) * (exp(-3) / (4 * (Nat.log 2 M + 1)^2)) ≤ f x - f (x - h)`. -/
theorem dist_left_increment_multi_totient_mertens_sq {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x h : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hh0 : 0 < h) (hhx : h < x)
    {M : ℕ} (hM2 : 2 ≤ M) (hM_ratio : 4 * x / h ≤ (M : ℝ))
    (T : Finset ℕ)
    (hT_pos : ∀ m ∈ T, 1 ≤ m)
    (hT_smooth : ∀ m ∈ T, ∀ p ∈ m.primeFactors, p ≤ M)
    (hT_band : ∀ m ∈ T, x - h / 2 < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) ≤ x) :
    (∑ m ∈ T, (1 : ℝ) / (m : ℝ)) * (Real.exp (-3) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2)) ≤
      f x - f (x - h) := by
  have h1 := dist_left_increment_multi_totient_primorial hf hx0 hx1 hh0 hhx hM2 hM_ratio
    T hT_pos hT_smooth hT_band
  have hmert := primorial_totient_mertens_sq_lb M
  have hsum_nn : 0 ≤ ∑ m ∈ T, (1 : ℝ) / (m : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hdiv2 : Real.exp (-3) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) ≤
      (φ (primorialUpTo M) : ℝ) / (2 * (primorialUpTo M : ℝ)) := by
    have h := div_le_div_of_nonneg_right hmert (by norm_num : (0 : ℝ) ≤ 2)
    have hl : (Real.exp (-3) / (2 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2)) / 2 =
        Real.exp (-3) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) := by ring
    have hr : ((φ (primorialUpTo M) : ℝ) / (primorialUpTo M : ℝ)) / 2 =
        (φ (primorialUpTo M) : ℝ) / (2 * (primorialUpTo M : ℝ)) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv2 hsum_nn
  linarith

/-- **Sharpened Multi-Totient Mertens Lower Bound (Right Interval, Exponent `^2`)**:
`(∑ m ∈ T, 1 / m) * (exp(-3) / (4 * (Nat.log 2 M + 1)^2)) ≤ f (x + h) - f x`. -/
theorem dist_right_increment_multi_totient_mertens_sq {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x h : ℝ} (hx0 : 0 < x) (hh0 : 0 < h) (hxh1 : x + h ≤ 1)
    {M : ℕ} (hM2 : 2 ≤ M) (hM_ratio : 4 * (x + h) / h ≤ (M : ℝ))
    (T : Finset ℕ)
    (hT_pos : ∀ m ∈ T, 1 ≤ m)
    (hT_smooth : ∀ m ∈ T, ∀ p ∈ m.primeFactors, p ≤ M)
    (hT_band : ∀ m ∈ T, x + h / 2 < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) ≤ x + h) :
    (∑ m ∈ T, (1 : ℝ) / (m : ℝ)) * (Real.exp (-3) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2)) ≤
      f (x + h) - f x := by
  have h1 := dist_left_increment_multi_totient_mertens_sq hf (x := x + h) (h := h)
    (by linarith) hxh1 hh0 (by linarith) hM2 hM_ratio T hT_pos hT_smooth
    (fun m hm => ⟨by linarith [(hT_band m hm).1], (hT_band m hm).2⟩)
  simpa only [add_sub_cancel_right] using h1

/-- Sharpened two-sided collective-mass hypothesis (exponent `^2` instead of `^6`). -/
def TwoSidedCollectiveMassSqHypothesis (x : ℝ) : Prop :=
  ∀ C > 0, ∀ η > 0, ∃ (h : ℝ) (M : ℕ) (T : Finset ℕ),
    0 < h ∧ h < η ∧ h < x ∧ x + h ≤ 1 ∧ 2 ≤ M ∧ 4 * (x + h) / h ≤ (M : ℝ) ∧
    (∀ m ∈ T, 1 ≤ m) ∧
    (∀ m ∈ T, ∀ p ∈ m.primeFactors, p ≤ M) ∧
    ((∀ m ∈ T, x - h / 2 < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) ≤ x) ∨
     (∀ m ∈ T, x + h / 2 < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) ≤ x + h)) ∧
    C * h * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 < ∑ m ∈ T, (1 : ℝ) / (m : ℝ)

/-- **Sharpened Conditional Full Closure of Erdős Problem #50**:
Modulo `TwoSidedCollectiveMassSqHypothesis` (exponent `^2`) on `IsReducedBadlyApproxSharp`
(`^3` barrier), `f` has **NO positive derivative anywhere on `[0, 1]`**. -/
theorem erdos_50_conditional_full_closure_sharpened {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    (hgap : ∀ x : ℝ, IsReducedBadlyApproxSharp x → TwoSidedCollectiveMassSqHypothesis x) :
    ¬ ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y : ℝ, 0 < y ∧ HasDerivWithinAt f y (Set.Icc 0 1) x := by
  rintro ⟨x, hx_Icc, y, hy_pos, hy⟩
  have hred := counterexample_reduction_sharpened hf hx_Icc hy_pos hy
  have hmass := hgap x hred
  have hy_slope : Tendsto (slope f x) (𝓝[Set.Icc 0 1 \ {x}] x) (𝓝 y) := by
    rwa [← hasDerivWithinAt_iff_tendsto_slope]
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hy_slope 1 one_pos
  set B : ℝ := max 1 (y + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left 1 (y + 1))
  have hB_ge : y + 1 ≤ B := le_max_right 1 (y + 1)
  set C : ℝ := 4 * B * Real.exp 3
  obtain ⟨h, M, T, hh0, hhη, hhx, hxh1, hM2, hM_ratio, hT_pos, hT_smooth, hT_band, hW_gt⟩ :=
    hmass C (by positivity) η hη_pos
  have hcoeff_pos : 0 < Real.exp (-3) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) := by positivity
  have h_prod_gt : B * h <
      (∑ m ∈ T, (1 : ℝ) / (m : ℝ)) * (Real.exp (-3) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2)) := by
    have h1 := mul_lt_mul_of_pos_right hW_gt hcoeff_pos
    have h2 : C * h * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 *
        (Real.exp (-3) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2)) = B * h := by
      dsimp [C]
      have hlog_ne : (((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
      rw [Real.exp_neg]
      field_simp
      ring
    linarith
  rcases hT_band with hL_band | hR_band
  · have hM_ratioL : 4 * x / h ≤ (M : ℝ) := by
      have : 4 * x / h ≤ 4 * (x + h) / h := div_le_div_of_nonneg_right (by linarith) hh0.le
      linarith
    have h_lb := dist_left_increment_multi_totient_mertens_sq hf hred.1.1 (le_of_lt hred.1.2)
      hh0 hhx hM2 hM_ratioL T hT_pos hT_smooth hL_band
    have hmem : x - h ∈ Set.Icc (0 : ℝ) 1 \ {x} := ⟨⟨by linarith, by linarith⟩, by simp [hh0.ne']⟩
    have hdist : dist (x - h) x < η := by
      rw [Real.dist_eq, show x - h - x = -h by ring, abs_neg, abs_of_pos hh0]; exact hhη
    have hslope := hη hmem hdist
    rw [Real.dist_eq, slope_def_field, show x - h - x = -h by ring] at hslope
    have heq : (f (x - h) - f x) / (-h) = (f x - f (x - h)) / h := by field_simp; ring
    rw [heq] at hslope
    have hlt : (f x - f (x - h)) / h < B := by linarith [(abs_lt.mp hslope).2]
    have hdiff_lt : f x - f (x - h) < B * h := (div_lt_iff₀ hh0).mp hlt
    linarith
  · have h_lb := dist_right_increment_multi_totient_mertens_sq hf hred.1.1 hh0 hxh1
      hM2 hM_ratio T hT_pos hT_smooth hR_band
    have hmem : x + h ∈ Set.Icc (0 : ℝ) 1 \ {x} := ⟨⟨by linarith, hxh1⟩, by simp [hh0.ne']⟩
    have hdist : dist (x + h) x < η := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh0]; exact hhη
    have hslope := hη hmem hdist
    rw [Real.dist_eq, slope_def_field, add_sub_cancel_left] at hslope
    have hlt : (f (x + h) - f x) / h < B := by linarith [(abs_lt.mp hslope).2]
    have hdiff_lt : f (x + h) - f x < B * h := (div_lt_iff₀ hh0).mp hlt
    linarith

end Erdos50.SharpenedMultiTotient
