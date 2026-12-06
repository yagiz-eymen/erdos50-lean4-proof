import proofs.multi_totient_lower_bound

/-!
# Erdős Problem #50 (Piece 1): Dyadic-Scale Harmonic Mass Necessary Condition

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`) the quantitative
contrapositive of `multi_totient_lower_bound.lean`:
If `f` has a finite derivative `y` at `x ∈ (0, 1]`, then for all sufficiently small `h > 0`
and all `M ≥ 2` with `4 * x / h ≤ M`, every finite set `T` of `M`-smooth integers with
totient ratios in `(x - h/2, x]` satisfies the tight upper bound:
`∑ m ∈ T, 1 / m ≤ 4 * max 1 (y + 1) * Real.exp 6 * h * (Nat.log 2 M + 1) ^ 6`.
-/

namespace Erdos50.DyadicCovering

open Filter Set Finset Topology Erdos50 Erdos50.MertensExponent Erdos50.MultiTotient
open scoped Nat

/-- **Necessary Harmonic-Mass Upper Bound at Differentiable Points**:
Any `x ∈ (0, 1]` where `HasDerivWithinAt f y (Set.Icc 0 1) x` holds admits `η > 0` such that
at every scale `0 < h < min η x` and cutoff `M ≥ 2` with `4 * x / h ≤ M`, the collective
harmonic weight of any `M`-smooth set `T` in `(x - h/2, x]` is `O(h * (log₂ M + 1)^6)`. -/
theorem harmonic_mass_le_of_hasDerivWithinAt {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy : HasDerivWithinAt f y (Set.Icc 0 1) x) :
    ∃ η > 0, ∀ (h : ℝ) (M : ℕ) (T : Finset ℕ),
      0 < h → h < η → h < x → 2 ≤ M → 4 * x / h ≤ (M : ℝ) →
      (∀ m ∈ T, 1 ≤ m) →
      (∀ m ∈ T, ∀ p ∈ m.primeFactors, p ≤ M) →
      (∀ m ∈ T, x - h / 2 < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) ≤ x) →
      ∑ m ∈ T, (1 : ℝ) / (m : ℝ) ≤
        4 * max 1 (y + 1) * Real.exp 6 * h * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 := by
  have hy_slope : Tendsto (slope f x) (𝓝[Set.Icc 0 1 \ {x}] x) (𝓝 y) := by
    rwa [← hasDerivWithinAt_iff_tendsto_slope]
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hy_slope 1 one_pos
  refine ⟨η, hη_pos, fun h M T hh0 hhη hhx hM2 hM_ratio hT_pos hT_smooth hT_band => ?_⟩
  have hxh_mem : x - h ∈ Set.Icc (0 : ℝ) 1 \ {x} := ⟨⟨by linarith, by linarith⟩, by simp [hh0.ne']⟩
  have hxh_dist : dist (x - h) x < η := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith
  have hslope_dist := hη hxh_mem hxh_dist
  rw [Real.dist_eq] at hslope_dist
  have hslope_lt : slope f x (x - h) < y + 1 := (abs_lt.mp hslope_dist).2
  have hslope_eq : slope f x (x - h) = (f x - f (x - h)) / h := by
    rw [slope_def_field]
    have hx_sub : (x - h) - x = -h := by ring
    rw [hx_sub, neg_div, div_neg]
    ring
  rw [hslope_eq] at hslope_lt
  have hdiff_lt : f x - f (x - h) < max 1 (y + 1) * h := by
    have h1 : f x - f (x - h) < (y + 1) * h := (div_lt_iff₀ hh0).mp hslope_lt
    have h2 : (y + 1) * h ≤ max 1 (y + 1) * h := mul_le_mul_of_nonneg_right (le_max_right 1 (y + 1)) hh0.le
    linarith
  have h_lb := dist_left_increment_multi_totient_mertens hf hx0 hx1 hh0 hhx hM2 hM_ratio
    T hT_pos hT_smooth hT_band
  have h_prod_lt : (∑ m ∈ T, (1 : ℝ) / (m : ℝ)) *
      (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) < max 1 (y + 1) * h :=
    lt_of_le_of_lt h_lb hdiff_lt
  have hden_pos : (0 : ℝ) < 4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 := by positivity
  have hexp_pos : (0 : ℝ) < Real.exp (-6) := Real.exp_pos (-6)
  have hcoeff_pos : (0 : ℝ) < Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6) :=
    div_pos hexp_pos hden_pos
  have hdiv : ∑ m ∈ T, (1 : ℝ) / (m : ℝ) <
      (max 1 (y + 1) * h) / (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) :=
    (lt_div_iff₀ hcoeff_pos).mpr h_prod_lt
  have hinv_eq : (max 1 (y + 1) * h) / (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) =
      4 * max 1 (y + 1) * Real.exp 6 * h * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 := by
    rw [Real.exp_neg]
    field_simp
    ring
  linarith

end Erdos50.DyadicCovering
