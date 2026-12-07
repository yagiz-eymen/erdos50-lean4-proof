import proofs.master_bridge_v4
import proofs.totient_chebyshev_envelope
import proofs.totient_reciprocal_fourth_sharpen

/-!
# Erdős Problem #50 — Master Verification Bridge v5 (Full 48-Module Suite)

Unifies the entire 48-module Lean 4 proof suite for **Erdős Problem #50**
(`IsDistributionOfPhiRatio f`), combining `master_bridge_v4` with:
1. Second-moment (`[441/1600, 319/675]`) and third-moment (`[9261/64000, 1457/3750]`)
   mean-value sandwiches;
2. Quadratic tail moment (`≤ 1141/2700 * N + 2`) and empirical variance (`≤ 8509/43200 * N + 2`);
3. Chebyshev concentration around `21/40` (`dist_le_chebyshev_mean`) and 4-regime
   lower/upper envelopes (`dist_global_lower_envelope`, `dist_global_upper_envelope`);
4. Sharp `k = 1, 2, 3, 4` reciprocal moment bounds (`7/3 * N`, `7 * N`, `24 * N`, `129 * N`)
   and `f(c) ≤ 129 * c^4` (giving `f(1/10) ≤ 0.0129`).
-/

namespace Erdos50.MasterBridgeV5

open Filter Set Finset Topology
open Erdos50 Erdos50.MasterBridgeV4 Erdos50.TotientMeanSquareSharpen
  Erdos50.TotientTailVarianceBounds Erdos50.TotientThirdMomentBounds
  Erdos50.TotientReciprocalSharpen Erdos50.TotientReciprocalSqSharpen
  Erdos50.TotientReciprocalCubeSharpen Erdos50.TotientReciprocalFourthSharpen
  Erdos50.TotientChebyshevEnvelope
open scoped Nat

/-- **Master Summary Theorem v5 for Erdős Problem #50**:
Unifies `erdos_50_master_v4_summary` with all 2nd/3rd moment bounds, empirical variance,
Chebyshev concentration, 4-regime envelopes, and `k = 1..4` sharpened reciprocal bounds. -/
theorem erdos_50_master_v5_summary {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    (∀ N : ℕ,
      (21 / 40 : ℝ) * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ∧
        ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ≤ (768 / 1225 : ℝ) * (N : ℝ) + 2) ∧
    (∀ N : ℕ,
      (441 / 1600 : ℝ) * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 2 ∧
        ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 2 ≤ (319 / 675 : ℝ) * (N : ℝ) + 2) ∧
    (∀ N : ℕ,
      (9261 / 64000 : ℝ) * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 3 ∧
        ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ)) ^ 3 ≤ (1457 / 3750 : ℝ) * (N : ℝ) + 3) ∧
    (∀ N : ℕ,
      ∑ n ∈ Finset.Icc 1 N, ((φ n : ℝ) / (n : ℝ) - 21 / 40) ^ 2 ≤
        (8509 / 43200 : ℝ) * (N : ℝ) + 2) ∧
    (∀ c : ℝ, 0 ≤ c → c < 21 / 40 → f c ≤ 8509 / (43200 * (21 / 40 - c) ^ 2)) ∧
    (∀ c : ℝ, c ∈ Set.Ioc (0 : ℝ) 1 →
      max (1 / (4 : ℝ) ^ (2 ^ Nat.ceil (2 / c)))
        (max (1 - 768 / (1225 * c))
          (max (1 - 319 / (675 * c ^ 2)) (1 - 1457 / (3750 * c ^ 3)))) ≤ f c) ∧
    (∀ c : ℝ, c ∈ Set.Ico (0 : ℝ) 1 →
      f c ≤ min ((7 / 3 : ℝ) * c)
        (min (7 * c ^ 2)
          (min (19 / (40 * (1 - c))) (1141 / (2700 * (1 - c) ^ 2))))) ∧
    (∀ c : ℝ, c ∈ Set.Icc (0 : ℝ) 1 →
      f c ≤ (7 / 3 : ℝ) * c ∧ f c ≤ 7 * c ^ 2 ∧ f c ≤ 24 * c ^ 3 ∧ f c ≤ 129 * c ^ 4) ∧
    (f (1 / 10) ≤ 129 / 10000 ∧
      ((1 / 30 : ℝ) ≤ f (1 / 2) ∧ f (1 / 2) ≤ (19 / 20 : ℝ)) ∧
      (5107 / 10935 : ℝ) ≤ f (9 / 10)) := by
  have hv4 := erdos_50_master_v4_summary hf
  refine ⟨hv4.2.2.2.2.2.1,
    fun N => sum_totient_div_sq_sandwich N,
    fun N => sum_totient_div_cube_sandwich N,
    fun N => sum_totient_div_variance_le N,
    fun _ hc0 hclt => dist_le_chebyshev_mean hf hc0 hclt,
    fun _ hc => dist_global_lower_envelope hf hc,
    fun _ hc => dist_global_upper_envelope hf hc,
    fun _ hc => ⟨dist_le_seven_thirds_mul hf hc, dist_le_seven_mul_sq hf hc,
      dist_le_24_mul_cube hf hc, dist_le_129_mul_fourth hf hc⟩,
    ?_⟩
  refine ⟨?_, (dist_concrete_table hf).2⟩
  have h4 := dist_le_129_mul_fourth hf (c := 1 / 10) (by norm_num)
  norm_num at h4
  exact h4

end Erdos50.MasterBridgeV5
