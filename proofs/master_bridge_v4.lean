import proofs.master_bridge_v3
import proofs.dist_double_exp_lower_bound

/-!
# Erdős Problem #50 — Master Verification Bridge v4 (Full 38-Module Suite)

Unifies the entire 38-module Lean 4 proof suite for **Erdős Problem #50**
(`IsDistributionOfPhiRatio f`), combining `master_bridge_v3` with:
1. Sharpened `[21/40, 768/1225]` (`[0.525, 0.6269]`) mean-value sandwich around `6/π²`;
2. Two-sided Markov density sandwich `1 - 768/(1225*c) ≤ f c ≤ 19/(40*(1-c))`;
3. Universal doubly-exponential lower bound `1 / 4^(2^⌈2/c⌉) ≤ f c` for `c ∈ (0, 1]`;
4. Concrete bracket `1/30 ≤ f(1/2) ≤ 19/20`.
-/

namespace Erdos50.MasterBridgeV4

open Filter Set Finset Topology
open Erdos50 Erdos50.MasterBridgeV3 Erdos50.TotientMarkovDensityV4
  Erdos50.DistDoubleExpLowerBound
open scoped Nat

/-- **Master Summary Theorem v4 for Erdős Problem #50**:
Combines `erdos_50_master_v3_summary` with the `[21/40, 768/1225]` mean-value sandwich,
two-sided Markov density bounds, doubly-exponential lower bound on `f(c)`, and the
explicit bracket at `c = 1/2`. -/
theorem erdos_50_master_v4_summary {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    ((∀ m : ℕ, 1 ≤ m → ∀ C : ℝ, 0 < C →
        ∃ h : ℝ, 0 < h ∧ h < (φ m : ℝ) / (m : ℝ) ∧
          C < (f ((φ m : ℝ) / (m : ℝ)) - f ((φ m : ℝ) / (m : ℝ) - h)) / h) ∧
      (∀ C : ℝ, 0 < C → ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 2 ∧ C < (f 1 - f (1 - h)) / h)) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∀ K : NNReal, ¬ LipschitzOnWith K f (Set.Ioo a b)) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ m : ℕ, 1 ≤ m ∧ a < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) < b ∧
        let x : ℝ := (φ m : ℝ) / (m : ℝ)
        let a' : ℝ := max a ((a + b) / 4)
        let M : ℕ := max m (Nat.ceil (2 * x / (x - a')) + 1)
        Real.exp (-3) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) ≤ f b - f a) ∧
    (∀ n : ℕ, 1 ≤ n →
      Real.exp (-3) / (4 * ((Nat.log 2 (2 * Nat.log 2 n + 2) + 1 : ℕ) : ℝ) ^ 2) ≤
        (φ n : ℝ) / (n : ℝ)) ∧
    (∀ c : ℝ, 0 < c → ∀ K : ℕ, 1 ≤ K →
      (K : ℝ) ^ 2 ≤ Real.exp (-3) / (4 * c) → ∀ n : ℕ, 1 ≤ n →
        (φ n : ℝ) < c * (n : ℝ) → 2 ^ (K - 1) ≤ 2 * Nat.log 2 n + 2) ∧
    (∀ N : ℕ,
      (21 / 40 : ℝ) * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ∧
        ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ≤ (768 / 1225 : ℝ) * (N : ℝ) + 2) ∧
    (∀ c : ℝ, c ∈ Set.Ioo (0 : ℝ) 1 →
      1 - 768 / (1225 * c) ≤ f c ∧ f c ≤ 19 / (40 * (1 - c))) ∧
    (∀ c : ℝ, c ∈ Set.Ioc (0 : ℝ) 1 →
      1 / (4 : ℝ) ^ (2 ^ Nat.ceil (2 / c)) ≤ f c) ∧
    ((1 / 30 : ℝ) ≤ f (1 / 2) ∧ f (1 / 2) ≤ (19 / 20 : ℝ)) := by
  have hv3 := erdos_50_master_v3_summary hf
  exact ⟨hv3.1, hv3.2.1, hv3.2.2.1, hv3.2.2.2.1, hv3.2.2.2.2,
    fun N => sum_totient_div_sandwich_v3 N,
    fun _ hc => dist_markov_sandwich_v4 hf hc,
    fun _ hc => dist_ge_double_exp_inv hf hc,
    dist_half_explicit_bracket hf⟩

end Erdos50.MasterBridgeV4
