import proofs.master_bridge_v5
import proofs.totient_reciprocal_fifth_sharpen
import proofs.not_holder_at_one
import proofs.not_holder_at_totient

/-!
# Erdős Problem #50 — Master Verification Bridge v6 (Full 53-Module Suite)

Unifies the entire 53-module Lean 4 proof suite for **Erdős Problem #50**
(`IsDistributionOfPhiRatio f`), combining `master_bridge_v5` with:
1. Sharp `k = 5` reciprocal mean `≤ 196 * N` (`> 10^{13}×` tighter than `32 * exp 32 * N`)
   and `f(c) ≤ 196 * c^5` (giving `f(1/10) ≤ 0.00196`);
2. Non-`α`-Hölder continuity at `x = 1` (`not_holder_at_one`) AND nowhere locally
   `α`-Hölder continuity on every open subinterval `(a, b) ⊆ [0, 1]` (`no_holder_on_any_interval`)
   for every `α > 0`.
-/

namespace Erdos50.MasterBridgeV6

open Filter Set Finset Topology
open Erdos50 Erdos50.MasterBridgeV5 Erdos50.TotientReciprocalFifthSharpen
  Erdos50.NotHolderAtOne Erdos50.NotHolderAtTotient Erdos50.TotientChebyshevEnvelope
open scoped Nat

/-- **Master Summary Theorem v6 for Erdős Problem #50**:
Combines `erdos_50_master_v5_summary` with the sharp `k = 5` reciprocal moment
(`196 * N`, `f(c) ≤ 196 * c^5`, `f(1/10) ≤ 196/100000`), `not_holder_at_one`,
and `no_holder_on_any_interval`. -/
theorem erdos_50_master_v6_summary {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    (∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) / (φ n : ℝ)) ^ 5 ≤ 196 * (N : ℝ)) ∧
    (∀ c : ℝ, c ∈ Set.Icc (0 : ℝ) 1 → f c ≤ 196 * c ^ 5) ∧
    (∀ α : ℝ, 0 < α → ∀ C : ℝ,
      ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 2 ∧ C * h ^ α < f 1 - f (1 - h)) ∧
    (∀ a b α : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < α → ∀ C : ℝ,
      ∃ u v : ℝ, a < u ∧ u < v ∧ v < b ∧ C * (v - u) ^ α < f v - f u) ∧
    (f (1 / 10) ≤ 196 / 100000 ∧
      ((1 / 30 : ℝ) ≤ f (1 / 2) ∧ f (1 / 2) ≤ (19 / 20 : ℝ)) ∧
      (5107 / 10935 : ℝ) ≤ f (9 / 10)) := by
  refine ⟨fun N => sum_div_totient_fifth_le_196 N,
    fun _ hc => dist_le_196_mul_fifth hf hc,
    fun _ hα C => not_holder_at_one hf hα C,
    fun _ _ _ ha hab hb hα C => no_holder_on_any_interval hf ha hab hb hα C,
    ?_⟩
  refine ⟨?_, (dist_concrete_table hf).2⟩
  have h5 := dist_le_196_mul_fifth hf (c := 1 / 10) (by norm_num)
  norm_num at h5
  exact h5

end Erdos50.MasterBridgeV6
