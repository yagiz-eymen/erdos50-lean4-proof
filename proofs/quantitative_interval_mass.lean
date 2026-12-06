import proofs.sharpened_approx_reduction
import proofs.comeager_nondiff

/-!
# Erdős Problem #50 (Target 22A): Quantitative Positive Mass on Every Open Interval

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`):
`interval_mass_explicit_lb`: For EVERY `0 ≤ a < b ≤ 1`, there exist `m ≥ 1` with
`φ(m)/m ∈ (a, b)` and `M` such that
`Real.exp (-3) / (4 * m * (Nat.log 2 M + 1)^2) ≤ f b - f a`.
-/

namespace Erdos50.QuantitativeIntervalMass

open Filter Set Finset Topology Erdos50 Erdos50.Comeager Erdos50.MertensExponent
  Erdos50.SharpenedApproxReduction
open scoped Nat

/-- **Quantitative Explicit Interval Mass Lower Bound**:
For every `0 ≤ a < b ≤ 1`, there exists `m ≥ 1` with `φ(m)/m ∈ (a, b)` giving an explicit
positive lower bound on `f b - f a`. -/
theorem interval_mass_explicit_lb {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ m : ℕ, 1 ≤ m ∧ a < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) < b ∧
      let x : ℝ := (φ m : ℝ) / (m : ℝ)
      let a' : ℝ := max a ((a + b) / 4)
      let M : ℕ := max m (Nat.ceil (2 * x / (x - a')) + 1)
      Real.exp (-3) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) ≤ f b - f a := by
  set b' : ℝ := (a + b) / 2
  set a' : ℝ := max a ((a + b) / 4)
  have hb'_lt : b' < 1 := by dsimp [b']; linarith
  have hab' : a < b' := by dsimp [b']; linarith
  have ha'_pos : 0 < a' := lt_of_lt_of_le (by linarith) (le_max_right a ((a + b) / 4))
  have ha'_lt : a' < b' := max_lt hab' (by dsimp [b']; linarith)
  obtain ⟨m, hm1, hma', hmb'⟩ := totient_values_dense_Ioo ha'_pos ha'_lt hb'_lt 1
  have hma : a < (φ m : ℝ) / (m : ℝ) := lt_of_le_of_lt (le_max_left a ((a + b) / 4)) hma'
  have hmb : (φ m : ℝ) / (m : ℝ) < b := lt_trans hmb' (by dsimp [b']; linarith)
  refine ⟨m, hm1, hma, hmb, ?_⟩
  intro x a'' M
  have ha''_eq : a'' = a' := rfl
  have hx_lt_b : x < b := hmb
  have hh0 : 0 < x - a' := sub_pos.mpr hma'
  have hhx : x - a' < x := by linarith
  have hinc := dist_left_increment_mertens_sq_lb hf hm1 hh0 hhx
  dsimp only at hinc
  rw [show x - (x - a') = a' by ring] at hinc
  have ha_le_a' : a ≤ a' := le_max_left a ((a + b) / 4)
  have ha'_le1 : a' ≤ 1 := by linarith
  have hfa : f a ≤ f a' := (dist_mono hf) ⟨ha, by linarith⟩ ⟨by linarith, ha'_le1⟩ ha_le_a'
  have hfb : f x ≤ f b := (dist_mono hf) ⟨by linarith, by linarith⟩ ⟨by linarith, hb⟩ (le_of_lt hx_lt_b)
  rw [ha''_eq]
  linarith

end Erdos50.QuantitativeIntervalMass
