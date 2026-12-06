import proofs.multi_totient_lower_bound

/-!
# Erdős Problem #50 (Piece 3): Right-Increment & Symmetric Two-Sided Multi-Totient Barrier

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`):
1. `dist_right_increment_multi_totient_mertens`: For ANY `0 ≤ x`, `0 < h` with `x + h ≤ 1`,
   `M ≥ 2` with `4 * (x + h) / h ≤ M`, and ANY finite set `T` of positive `M`-smooth integers
   with totient ratios in `(x + h / 2, x + h]`:
   `(∑ m ∈ T, 1 / m) * (exp (-6) / (4 * (Nat.log 2 M + 1)^6)) ≤ f (x + h) - f x`.
2. `dist_symmetric_increment_multi_totient_mertens`: Two-sided symmetric lower bound on
   `f (x + h) - f (x - h)` combining left-band `(x - h/2, x]` and right-band `(x + h/2, x + h]`.
3. `right_harmonic_mass_le_of_hasDerivWithinAt`: Necessary right-band harmonic-mass upper bound
   at any differentiable point `x ∈ [0, 1)`.
-/

namespace Erdos50.RightIncrementBarrier

open Filter Set Finset Topology Erdos50 Erdos50.MertensExponent Erdos50.MultiTotient
open scoped Nat

/-- **Right-Interval Multi-Totient Mertens Lower Bound**:
For `0 ≤ x`, `0 < h`, `x + h ≤ 1`, `M ≥ 2` with `4 * (x + h) / h ≤ M`, and `T` of positive
`M`-smooth integers with `φ(m)/m ∈ (x + h/2, x + h]`:
`(∑ m ∈ T, 1 / m) * (exp (-6) / (4 * (Nat.log 2 M + 1)^6)) ≤ f (x + h) - f x`. -/
theorem dist_right_increment_multi_totient_mertens {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x h : ℝ} (hx0 : 0 < x) (hh0 : 0 < h) (hxh1 : x + h ≤ 1)
    {M : ℕ} (hM2 : 2 ≤ M) (hM_ratio : 4 * (x + h) / h ≤ (M : ℝ))
    (T : Finset ℕ)
    (hT_pos : ∀ m ∈ T, 1 ≤ m)
    (hT_smooth : ∀ m ∈ T, ∀ p ∈ m.primeFactors, p ≤ M)
    (hT_band : ∀ m ∈ T, x + h / 2 < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) ≤ x + h) :
    (∑ m ∈ T, (1 : ℝ) / (m : ℝ)) * (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) ≤
      f (x + h) - f x := by
  have h1 := dist_left_increment_multi_totient_mertens hf (x := x + h) (h := h)
    (by linarith) hxh1 hh0 (by linarith) hM2 hM_ratio T hT_pos hT_smooth
    (fun m hm => by
      have hb := hT_band m hm
      exact ⟨by linarith, hb.2⟩)
  simpa only [add_sub_cancel_right] using h1

/-- **Two-Sided Symmetric Multi-Totient Lower Bound**:
Combines `T_L` in `(x - h/2, x]` and `T_R` in `(x + h/2, x + h]` to bound `f (x + h) - f (x - h)`. -/
theorem dist_symmetric_increment_multi_totient_mertens {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x h : ℝ} (hh0 : 0 < h) (hhx : h < x) (hxh1 : x + h ≤ 1)
    {M : ℕ} (hM2 : 2 ≤ M) (hM_ratio : 4 * (x + h) / h ≤ (M : ℝ))
    (T_L T_R : Finset ℕ)
    (hTL_pos : ∀ m ∈ T_L, 1 ≤ m) (hTR_pos : ∀ m ∈ T_R, 1 ≤ m)
    (hTL_smooth : ∀ m ∈ T_L, ∀ p ∈ m.primeFactors, p ≤ M)
    (hTR_smooth : ∀ m ∈ T_R, ∀ p ∈ m.primeFactors, p ≤ M)
    (hTL_band : ∀ m ∈ T_L, x - h / 2 < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) ≤ x)
    (hTR_band : ∀ m ∈ T_R, x + h / 2 < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) ≤ x + h) :
    ((∑ m ∈ T_L, (1 : ℝ) / (m : ℝ)) + (∑ m ∈ T_R, (1 : ℝ) / (m : ℝ))) *
        (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) ≤
      f (x + h) - f (x - h) := by
  have hL_ratio : 4 * x / h ≤ (M : ℝ) := by
    have : 4 * x / h ≤ 4 * (x + h) / h := div_le_div_of_nonneg_right (by linarith) hh0.le
    linarith
  have hL := dist_left_increment_multi_totient_mertens hf (by linarith) (by linarith) hh0 hhx hM2
    hL_ratio T_L hTL_pos hTL_smooth hTL_band
  have hR := dist_right_increment_multi_totient_mertens hf (by linarith) hh0 hxh1 hM2
    hM_ratio T_R hTR_pos hTR_smooth hTR_band
  linarith [show ((∑ m ∈ T_L, (1 : ℝ) / (m : ℝ)) + (∑ m ∈ T_R, (1 : ℝ) / (m : ℝ))) *
      (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) =
    (∑ m ∈ T_L, (1 : ℝ) / (m : ℝ)) * (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) +
    (∑ m ∈ T_R, (1 : ℝ) / (m : ℝ)) * (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) by ring]

/-- **Necessary Right-Band Harmonic-Mass Upper Bound at Differentiable Points**:
If `HasDerivWithinAt f y (Set.Icc 0 1) x` with `0 ≤ x < 1`, then for sufficiently small `h > 0`
and `M ≥ 2` with `4 * (x + h) / h ≤ M`, any `M`-smooth `T` in `(x + h/2, x + h]` has
`∑ m ∈ T, 1 / m ≤ 4 * max 1 (y + 1) * Real.exp 6 * h * (Nat.log 2 M + 1)^6`. -/
theorem right_harmonic_mass_le_of_hasDerivWithinAt {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy : HasDerivWithinAt f y (Set.Icc 0 1) x) :
    ∃ η > 0, ∀ (h : ℝ) (M : ℕ) (T : Finset ℕ),
      0 < h → h < η → x + h ≤ 1 → 2 ≤ M → 4 * (x + h) / h ≤ (M : ℝ) →
      (∀ m ∈ T, 1 ≤ m) →
      (∀ m ∈ T, ∀ p ∈ m.primeFactors, p ≤ M) →
      (∀ m ∈ T, x + h / 2 < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) ≤ x + h) →
      ∑ m ∈ T, (1 : ℝ) / (m : ℝ) ≤
        4 * max 1 (y + 1) * Real.exp 6 * h * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 := by
  have hy_slope : Tendsto (slope f x) (𝓝[Set.Icc 0 1 \ {x}] x) (𝓝 y) := by
    rwa [← hasDerivWithinAt_iff_tendsto_slope]
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hy_slope 1 one_pos
  refine ⟨η, hη_pos, fun h M T hh0 hhη hxh1 hM2 hM_ratio hT_pos hT_smooth hT_band => ?_⟩
  have hxh_mem : x + h ∈ Set.Icc (0 : ℝ) 1 \ {x} := ⟨⟨by linarith, hxh1⟩, by simp [hh0.ne']⟩
  have hxh_dist : dist (x + h) x < η := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh0]
    exact hhη
  have hslope_dist := hη hxh_mem hxh_dist
  rw [Real.dist_eq] at hslope_dist
  have hslope_lt : slope f x (x + h) < y + 1 := by linarith [(abs_lt.mp hslope_dist).2]
  have hslope_eq : slope f x (x + h) = (f (x + h) - f x) / h := by
    rw [slope_def_field, add_sub_cancel_left]
  rw [hslope_eq] at hslope_lt
  have hdiff_lt : f (x + h) - f x < max 1 (y + 1) * h := by
    have h1 : f (x + h) - f x < (y + 1) * h := (div_lt_iff₀ hh0).mp hslope_lt
    have h2 : (y + 1) * h ≤ max 1 (y + 1) * h := mul_le_mul_of_nonneg_right (le_max_right 1 (y + 1)) hh0.le
    linarith
  have h_lb := dist_right_increment_multi_totient_mertens hf hx0 hh0 hxh1 hM2 hM_ratio
    T hT_pos hT_smooth hT_band
  have h_prod_lt : (∑ m ∈ T, (1 : ℝ) / (m : ℝ)) *
      (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) < max 1 (y + 1) * h :=
    lt_of_le_of_lt h_lb hdiff_lt
  have hden_pos : (0 : ℝ) < 4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 := by positivity
  have hcoeff_pos : (0 : ℝ) < Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6) :=
    div_pos (Real.exp_pos (-6)) hden_pos
  have hdiv : ∑ m ∈ T, (1 : ℝ) / (m : ℝ) <
      (max 1 (y + 1) * h) / (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) :=
    (lt_div_iff₀ hcoeff_pos).mpr h_prod_lt
  have hinv_eq : (max 1 (y + 1) * h) / (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) =
      4 * max 1 (y + 1) * Real.exp 6 * h * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 := by
    rw [Real.exp_neg]
    field_simp
  linarith

end Erdos50.RightIncrementBarrier
