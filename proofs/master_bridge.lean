import proofs.deriv_at_zero
import proofs.totient_nondiff
import proofs.comeager_nondiff
import proofs.strict_mono_and_atoms
import proofs.mertens_exponent
import proofs.boundary_continuity
import proofs.multi_totient_lower_bound
import proofs.all_moments_flat_zero
import proofs.fiber_density_zero
import proofs.prime_tail_markov

/-!
# Erdős Problem #50 — Master Verification Bridge

Unifies all 10 unconditional Lean 4 proof modules for **Erdős Problem #50**
(`IsDistributionOfPhiRatio f`) into a single coherent interface with
0 `sorry`, 0 `admit`, 0 `axiom`, and 0 `native_decide`.
-/

namespace Erdos50.MasterBridge

open Filter Set Finset Topology
open Erdos50 Erdos50.DerivAtZero Erdos50.Comeager Erdos50.StrictMonoAndAtoms Erdos50.MertensExponent
  Erdos50.BoundaryContinuity Erdos50.MultiTotient Erdos50.AllMoments
  Erdos50.FiberDensityZero Erdos50.PrimeTailMarkov
open scoped Nat

/-- **Master Summary Theorem for Erdős Problem #50**:
For ANY function `f : ℝ → ℝ` satisfying `IsDistributionOfPhiRatio f`:
1. `f 0 = 0` and `f 1 = 1`;
2. `StrictMonoOn f (Set.Icc 0 1)`;
3. `ContinuousWithinAt f (Set.Icc 0 1) 0` and `ContinuousWithinAt f (Set.Icc 0 1) 1`;
4. Infinite flatness at `0`: `HasDerivWithinAt f 0 (Set.Icc 0 1) 0` and
   `∀ k : ℕ, Tendsto (fun c : ℝ => f c / c ^ k) (𝓝[>] 0) (𝓝 0)`;
5. Two-sided logarithmic tail at `1`:
   - upper bound: `1 - f (1 - 1 / ((M + 1 : ℕ) : ℝ)) ≤ 1 / (1 + (Nat.log 2 M : ℝ) / 2)` (`M ≥ 1`),
   - lower bound: `Real.exp (-6) / (4 * ((78 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 6) ≤ 1 - f (1 - h)` (`0 < h ≤ 1 / 2`);
6. Non-strict `≤` equivalence: `∀ c ∈ Set.Icc (0 : ℝ) 1, HasDensity {n : ℕ | (φ n : ℝ) ≤ c * n} (f c)`;
7. Non-differentiability at every totient value `φ(m)/m` (`m ≥ 1`), at `1`, and on a comeager
   (dense `G_δ`) subset of `Set.Ioo 0 1`. -/
theorem erdos_50_master_summary {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    (f 0 = 0 ∧ f 1 = 1) ∧
    StrictMonoOn f (Set.Icc 0 1) ∧
    (ContinuousWithinAt f (Set.Icc 0 1) 0 ∧ ContinuousWithinAt f (Set.Icc 0 1) 1) ∧
    (HasDerivWithinAt f 0 (Set.Icc 0 1) 0 ∧
      ∀ k : ℕ, Tendsto (fun c : ℝ => f c / c ^ k) (𝓝[Set.Icc 0 1 \ {0}] 0) (𝓝 0)) ∧
    ((∀ M : ℕ, 1 ≤ M → 1 - f (1 - 1 / ((M + 1 : ℕ) : ℝ)) ≤ 1 / (1 + (Nat.log 2 M : ℝ) / 2)) ∧
      (∀ h : ℝ, 0 < h → h ≤ 1 / 2 →
        Real.exp (-6) / (4 * ((78 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 6) ≤ 1 - f (1 - h))) ∧
    (∀ c ∈ Set.Icc (0 : ℝ) 1, HasDensity {n : ℕ | (φ n : ℝ) ≤ c * (n : ℝ)} (f c)) ∧
    ((∀ m : ℕ, 1 ≤ m → ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) ((φ m : ℝ) / (m : ℝ))) ∧
      (¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) 1) ∧
      (∃ U : ℕ → Set ℝ, (∀ N, IsOpen (U N)) ∧
        (∀ N, ∀ a b : ℝ, 0 < a → a < b → b < 1 → (Set.Ioo a b ∩ U N).Nonempty) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1 ∩ ⋂ N, U N,
          ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x))) := by
  refine ⟨⟨dist_zero hf, dist_one hf⟩, dist_strictMono hf,
    ⟨dist_continuousWithinAt_zero hf, dist_continuousWithinAt_one hf⟩,
    ⟨erdos_50_hasDerivWithinAt_zero hf, fun k => dist_superpoly_decay_at_zero hf k⟩,
    ⟨fun M hM => dist_one_sub_le_inv_log hf hM, fun h hh1 hh2 => dist_one_sub_ge_inv_log_pow hf hh1 hh2⟩,
    fun c hc => dist_le_iff_lt hf hc,
    ⟨fun m hm => erdos_50_not_deriv_at_totient_values hf hm,
      erdos_50_not_deriv_at_one hf,
      erdos_50_comeager_not_deriv hf⟩⟩

end Erdos50.MasterBridge
