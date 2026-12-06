import proofs.master_bridge_v2
import proofs.quantitative_dini_blowup
import proofs.quantitative_interval_mass
import proofs.no_lipschitz_anywhere
import proofs.totient_double_log_decay

/-!
# Erdős Problem #50 — Master Verification Bridge v3 (Full 26-Module Suite)

Unifies all 26 Lean 4 proof modules for **Erdős Problem #50** (`IsDistributionOfPhiRatio f`),
combining `master_bridge_v2`, quantitative `+∞` left-Dini blow-up, explicit interval mass,
nowhere-locally-Lipschitz property, double-logarithmic totient lower bound, and doubly-exponential
threshold for `φ(n)/n < c`, with 0 `sorry`, 0 `admit`, 0 `axiom`, and 0 `native_decide`.
-/

namespace Erdos50.MasterBridgeV3

open Filter Set Finset Topology
open Erdos50 Erdos50.MasterBridgeV2 Erdos50.QuantitativeDiniBlowup
  Erdos50.QuantitativeIntervalMass Erdos50.NoLipschitzAnywhere
  Erdos50.TotientDoubleLogLB Erdos50.TotientDoubleLogDecay
open scoped Nat

/-- **Master Summary Theorem v3 for Erdős Problem #50**:
Combines `erdos_50_master_v2_summary` with:
1. Quantitative `+∞` left-Dini derivative at every `φ(m)/m` and at `x = 1`;
2. Nowhere locally Lipschitz (`no_lipschitz_on_any_interval`);
3. Explicit positive mass on every open interval (`interval_mass_explicit_lb`);
4. Universal double-logarithmic lower bound `totient_div_ge_double_log` and doubly-exponential
   threshold `min_n_of_totient_lt_double_exp`. -/
theorem erdos_50_master_v3_summary {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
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
        (φ n : ℝ) < c * (n : ℝ) → 2 ^ (K - 1) ≤ 2 * Nat.log 2 n + 2) := by
  refine ⟨⟨fun _ hm _ hC => left_dini_blowup_at_totient hf hm hC,
    fun _ hC => left_dini_blowup_at_one hf hC⟩,
    fun _ _ ha hab hb K => not_lipschitzOnWith_any_interval hf ha hab hb K,
    fun _ _ ha hab hb => interval_mass_explicit_lb hf ha hab hb,
    fun _ hn => totient_div_ge_double_log hn,
    fun _ hc _ hK hKc _ hn hlt => min_n_of_totient_lt_double_exp hc hK hKc hn hlt⟩

end Erdos50.MasterBridgeV3
