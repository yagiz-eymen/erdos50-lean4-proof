import proofs.dyadic_covering_criterion
import proofs.badly_approx_reduction
import proofs.right_increment_barrier
import proofs.smooth_totient_counting
import proofs.master_bridge

/-!
# Erdős Problem #50 (Piece 5): Conditional Full Closure & Exact Open-Gap Isolation

Unifies Pieces 1–4 (`dyadic_covering_criterion`, `badly_approx_reduction`,
`right_increment_barrier`, `smooth_totient_counting`) with `master_bridge` to prove:

1. `IsReducedBadlyApprox x`: The exact residual set of points `x ∈ (0, 1)` not yet excluded
   unconditionally (not `0`, not `1`, not any `φ(m)/m`, and not `1 / (m * (log₂ m + 2)^8)`-
   right-approximable).
2. `TwoSidedCollectiveMassHypothesis x`: Either the left band `(x - h/2, x]` or the right band
   `(x + h/2, x + h]` captures `M`-smooth harmonic mass beating `C * h * (log₂ M + 1)^6`.
3. `erdos_50_conditional_full_closure`: **Conditional on `TwoSidedCollectiveMassHypothesis` for
   all `x` satisfying `IsReducedBadlyApprox x`**, the full Erdős Problem #50 holds:
   `¬ ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y : ℝ, 0 < y ∧ HasDerivWithinAt f y (Set.Icc 0 1) x`.

All 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`.
-/

namespace Erdos50.ConditionalBridge

open Filter Set Finset Topology Erdos50 Erdos50.DyadicCovering Erdos50.BadlyApproxReduction
  Erdos50.RightIncrementBarrier Erdos50.SmoothTotientCounting
open scoped Nat

/-- The exact residual set of points `x ∈ [0, 1]` not yet excluded unconditionally by
`deriv_at_zero.lean`, `totient_nondiff.lean`, and `mertens_exponent.lean`. -/
def IsReducedBadlyApprox (x : ℝ) : Prop :=
  x ∈ Set.Ioo (0 : ℝ) 1 ∧
  (∀ m : ℕ, 1 ≤ m → x ≠ (φ m : ℝ) / (m : ℝ)) ∧
  (∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    (φ m : ℝ) / (m : ℝ) ≤ x ∨
      1 / ((m : ℝ) * ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 8) < (φ m : ℝ) / (m : ℝ) - x)

/-- Two-sided multi-totient collective mass hypothesis at `x ∈ (0, 1)`:
for every `C > 0` and `η > 0`, there exist a scale `h ∈ (0, η)`, cutoff `M ≥ 2`, and a finite
set `T` of positive `M`-smooth integers in either `(x - h/2, x]` or `(x + h/2, x + h]` whose
harmonic weight exceeds `C * h * (Nat.log 2 M + 1)^6`. -/
def TwoSidedCollectiveMassHypothesis (x : ℝ) : Prop :=
  ∀ C > 0, ∀ η > 0, ∃ (h : ℝ) (M : ℕ) (T : Finset ℕ),
    0 < h ∧ h < η ∧ h < x ∧ x + h ≤ 1 ∧ 2 ≤ M ∧ 4 * (x + h) / h ≤ (M : ℝ) ∧
    (∀ m ∈ T, 1 ≤ m) ∧
    (∀ m ∈ T, ∀ p ∈ m.primeFactors, p ≤ M) ∧
    ((∀ m ∈ T, x - h / 2 < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) ≤ x) ∨
     (∀ m ∈ T, x + h / 2 < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) ≤ x + h)) ∧
    C * h * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 < ∑ m ∈ T, (1 : ℝ) / (m : ℝ)

/-- **Conditional Full Closure of Erdős Problem #50**:
If every residual badly-approximable point `x` satisfies `TwoSidedCollectiveMassHypothesis x`,
then `f` has **NO positive derivative anywhere on `[0, 1]`**:
`¬ ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y : ℝ, 0 < y ∧ HasDerivWithinAt f y (Set.Icc 0 1) x`. -/
theorem erdos_50_conditional_full_closure {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    (hgap : ∀ x : ℝ, IsReducedBadlyApprox x → TwoSidedCollectiveMassHypothesis x) :
    ¬ ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y : ℝ, 0 < y ∧ HasDerivWithinAt f y (Set.Icc 0 1) x := by
  rintro ⟨x, hx_Icc, y, hy_pos, hy⟩
  have hred := counterexample_reduction hf hx_Icc hy_pos hy
  have hx_bad : IsReducedBadlyApprox x := hred
  have hmass := hgap x hx_bad
  obtain ⟨ηL, hηL_pos, hηL⟩ :=
    harmonic_mass_le_of_hasDerivWithinAt hf hred.1.1 (le_of_lt hred.1.2) hy
  obtain ⟨ηR, hηR_pos, hηR⟩ :=
    right_harmonic_mass_le_of_hasDerivWithinAt hf (le_of_lt hred.1.1) hred.1.2 hy
  set η : ℝ := min ηL ηR
  have hη_pos : 0 < η := lt_min hηL_pos hηR_pos
  set B : ℝ := max 1 (y + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left 1 (y + 1))
  set C : ℝ := 4 * B * Real.exp 6
  obtain ⟨h, M, T, hh0, hhη, hhx, hxh1, hM2, hM_ratio, hT_pos, hT_smooth, hT_band, hW_gt⟩ :=
    hmass C (by positivity) η hη_pos
  have hhL : h < ηL := lt_of_lt_of_le hhη (min_le_left ηL ηR)
  have hhR : h < ηR := lt_of_lt_of_le hhη (min_le_right ηL ηR)
  rcases hT_band with hL_band | hR_band
  · have hM_ratioL : 4 * x / h ≤ (M : ℝ) := by
      have : 4 * x / h ≤ 4 * (x + h) / h := div_le_div_of_nonneg_right (by linarith) hh0.le
      linarith
    have h_ub := hηL h M T hh0 hhL hhx hM2 hM_ratioL hT_pos hT_smooth hL_band
    linarith
  · have h_ub := hηR h M T hh0 hhR hxh1 hM2 hM_ratio hT_pos hT_smooth hR_band
    linarith

end Erdos50.ConditionalBridge
