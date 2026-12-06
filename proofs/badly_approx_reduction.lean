import proofs.deriv_at_zero
import proofs.mertens_exponent

/-!
# Erdős Problem #50 (Piece 2): Reduction of Any Counterexample to Badly-Approximable Points

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`) that any
hypothetical counterexample `(x, y)` with `x ∈ [0, 1]`, `y > 0`, and
`HasDerivWithinAt f y (Set.Icc 0 1) x` must satisfy:
1. `x ∈ Set.Ioo 0 1` (neither `0` nor `1`);
2. `∀ m ≥ 1, x ≠ (φ m : ℝ) / m` (not any totient ratio);
3. `∃ m₀ : ℕ, ∀ m ≥ m₀, (φ m : ℝ) / m ≤ x ∨ 1 / (m * (Nat.log 2 m + 2)^8) < (φ m : ℝ) / m - x`
   (cannot be right-approximated at rate `1 / (m * (log₂ m + 2)^8)` infinitely often).
-/

namespace Erdos50.BadlyApproxReduction

open Filter Set Finset Topology Erdos50 Erdos50.DerivAtZero Erdos50.MertensExponent
open scoped Nat

/-- **Counterexample Reduction Theorem**:
Every hypothetical positive-derivative point `x ∈ [0, 1]` for `f` lies in `(0, 1)`, avoids all
totient values `φ(m)/m`, and cannot be right-approximated by `φ(m)/m` within
`1 / (m * (Nat.log 2 m + 2)^8)` infinitely often. -/
theorem counterexample_reduction {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy_pos : 0 < y)
    (hy : HasDerivWithinAt f y (Set.Icc 0 1) x) :
    x ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ m : ℕ, 1 ≤ m → x ≠ (φ m : ℝ) / (m : ℝ)) ∧
    (∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (φ m : ℝ) / (m : ℝ) ≤ x ∨
        1 / ((m : ℝ) * ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 8) < (φ m : ℝ) / (m : ℝ) - x) := by
  have hx_ne0 : x ≠ 0 := by
    intro h0
    subst h0
    exact erdos_50_no_pos_deriv_at_zero hf ⟨y, hy_pos, hy⟩
  have hx_ne1 : x ≠ 1 := by
    intro h1
    subst h1
    exact erdos_50_not_deriv_at_one hf ⟨y, hy⟩
  have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx.1 hx_ne0.symm, lt_of_le_of_ne hx.2 hx_ne1⟩
  have hx_not_tot : ∀ m : ℕ, 1 ≤ m → x ≠ (φ m : ℝ) / (m : ℝ) := by
    intro m hm hxm
    rw [hxm] at hy
    exact erdos_50_not_deriv_at_totient_values hf hm ⟨y, hy⟩
  have hx_bad : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (φ m : ℝ) / (m : ℝ) ≤ x ∨
        1 / ((m : ℝ) * ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 8) < (φ m : ℝ) / (m : ℝ) - x := by
    by_contra hnot
    push_neg at hnot
    have happrox : ∀ m₀ : ℕ, ∃ m ≥ m₀,
        0 < (φ m : ℝ) / (m : ℝ) - x ∧
        (φ m : ℝ) / (m : ℝ) - x ≤ 1 / ((m : ℝ) * ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 8) := by
      intro m₀
      obtain ⟨m, hm, hgt, hle⟩ := hnot m₀
      exact ⟨m, hm, sub_pos.mpr hgt, hle⟩
    exact erdos_50_not_deriv_mertens_exponent hf hx_Ioo.1 hx_Ioo.2 happrox ⟨y, hy⟩
  exact ⟨hx_Ioo, hx_not_tot, hx_bad⟩

end Erdos50.BadlyApproxReduction
