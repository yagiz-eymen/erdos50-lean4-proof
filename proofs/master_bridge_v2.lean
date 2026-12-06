import proofs.master_bridge
import proofs.sharpened_multi_totient
import proofs.sharpened_boundary_tail
import proofs.smooth_totient_counting

/-!
# Erdős Problem #50 — Master Verification Bridge v2 (Sharpened `^2` / `^3` Suite)

Unifies all 20 unconditional Lean 4 proof modules + the sharpened conditional closure
for **Erdős Problem #50** (`IsDistributionOfPhiRatio f`) with
0 `sorry`, 0 `admit`, 0 `axiom`, and 0 `native_decide`.
-/

namespace Erdos50.MasterBridgeV2

open Filter Set Finset Topology
open Erdos50 Erdos50.DerivAtZero Erdos50.Comeager Erdos50.StrictMonoAndAtoms
  Erdos50.MertensExponent Erdos50.BoundaryContinuity Erdos50.MultiTotient Erdos50.AllMoments
  Erdos50.FiberDensityZero Erdos50.PrimeTailMarkov Erdos50.MasterBridge
  Erdos50.MertensLogSharpen Erdos50.SharpenedApproxReduction Erdos50.SharpenedMultiTotient
  Erdos50.SharpenedBoundaryTail Erdos50.SmoothTotientCounting
open scoped Nat

/-- **Master Summary Theorem v2 for Erdős Problem #50**:
Combines `erdos_50_master_summary` with all sharpened `^2` / `^3` theorems:
1. All baseline structural, flatness, continuity, density, and comeager results (`erdos_50_master_summary`);
2. Sharpened `O(log^2 M)` Mertens primorial lower bound (`primorial_totient_mertens_sq_lb`);
3. Sharpened `O(1 / log^2(1/h))` lower tail at `x = 1` (`dist_one_sub_ge_inv_log_sq`);
4. Sharpened `O(1 / (m * log^3 m))` right-approximation non-differentiability (`erdos_50_not_deriv_mertens_sq_exponent`);
5. Logarithmic growth of `M`-smooth harmonic sum (`sum_inv_squarefree_smooth_ge`);
6. Sharpened conditional full closure (`erdos_50_conditional_full_closure_sharpened`). -/
theorem erdos_50_master_v2_summary {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    ((f 0 = 0 ∧ f 1 = 1) ∧
      StrictMonoOn f (Set.Icc 0 1) ∧
      (ContinuousWithinAt f (Set.Icc 0 1) 0 ∧ ContinuousWithinAt f (Set.Icc 0 1) 1) ∧
      (HasDerivWithinAt f 0 (Set.Icc 0 1) 0 ∧
        ∀ k : ℕ, Tendsto (fun c : ℝ => f c / c ^ k) (𝓝[Set.Icc 0 1 \ {0}] 0) (𝓝 0)) ∧
      ((∀ M : ℕ, 1 ≤ M → 1 - f (1 - 1 / ((M + 1 : ℕ) : ℝ)) ≤ 1 / (1 + (Nat.log 2 M : ℝ) / 2)) ∧
        (∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
          Real.exp (-3) / (4 * ((33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 2) ≤ 1 - f (1 - h))) ∧
      (∀ c ∈ Set.Icc (0 : ℝ) 1, HasDensity {n : ℕ | (φ n : ℝ) ≤ c * (n : ℝ)} (f c)) ∧
      ((∀ m : ℕ, 1 ≤ m → ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) ((φ m : ℝ) / (m : ℝ))) ∧
        (¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) 1) ∧
        (∀ x : ℝ, 0 < x → x < 1 →
          (∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 0 < (φ m : ℝ) / (m : ℝ) - x ∧
            (φ m : ℝ) / (m : ℝ) - x ≤ 1 / ((m : ℝ) * ((Nat.log 2 m + 2 : ℕ) : ℝ) ^ 3)) →
          ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x))) ∧
    ((∀ M : ℕ, 1 ≤ M → ∃ S : Finset ℕ,
      (∀ m ∈ S, 1 ≤ m) ∧ (∀ m ∈ S, ∀ p ∈ m.primeFactors, p ≤ M) ∧
      (1 + (Nat.log 2 M : ℝ) / 2) / 4 ≤ ∑ m ∈ S, (1 : ℝ) / (m : ℝ)) ∧
     ((∀ x : ℝ, IsReducedBadlyApproxSharp x → TwoSidedCollectiveMassSqHypothesis x) →
      ¬ ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y : ℝ, 0 < y ∧ HasDerivWithinAt f y (Set.Icc 0 1) x)) := by
  have hm := erdos_50_master_summary hf
  refine ⟨⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1,
    ⟨hm.2.2.2.2.1.1, fun h hh1 hh2 => dist_one_sub_ge_inv_log_sq hf hh1 hh2⟩,
    hm.2.2.2.2.2.1,
    ⟨hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1,
      fun x hx0 hx1 happrox => erdos_50_not_deriv_mertens_sq_exponent hf hx0 hx1 happrox⟩⟩,
    ⟨fun M hM => sum_inv_squarefree_smooth_ge hM,
      fun hgap => erdos_50_conditional_full_closure_sharpened hf hgap⟩⟩

end Erdos50.MasterBridgeV2
