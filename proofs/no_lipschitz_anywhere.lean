import proofs.quantitative_dini_blowup
import proofs.comeager_nondiff

/-!
# Erdős Problem #50 (Target 23A): Nowhere Locally Lipschitz on `[0, 1]`

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`):
1. `no_lipschitz_on_any_interval`: For EVERY non-empty open subinterval `(a, b) ⊆ [0, 1]`
   and EVERY `L : ℝ`, there exist `u, v ∈ Set.Ioo a b` with `u < v` and
   `L * (v - u) < f v - f u`.
2. `not_lipschitzOnWith_any_interval`: `f` is NOT `LipschitzOnWith K f (Set.Ioo a b)` for
   ANY `K : NNReal` and ANY `0 ≤ a < b ≤ 1`.
-/

namespace Erdos50.NoLipschitzAnywhere

open Filter Set Finset Topology Erdos50 Erdos50.Comeager
  Erdos50.QuantitativeDiniBlowup
open scoped Nat

/-- **Nowhere Locally Lipschitz**:
On every open interval `(a, b) ⊆ [0, 1]` and for every slope `L : ℝ`, `f` attains a secant
slope strictly exceeding `L`: `∃ u v ∈ Set.Ioo a b, u < v ∧ L * (v - u) < f v - f u`. -/
theorem no_lipschitz_on_any_interval {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (L : ℝ) :
    ∃ u v : ℝ, a < u ∧ u < v ∧ v < b ∧ L * (v - u) < f v - f u := by
  set b' : ℝ := (a + b) / 2
  set a' : ℝ := max a (b' / 2)
  have hb'_lt : b' < 1 := by dsimp [b']; linarith
  have hab' : a < b' := by dsimp [b']; linarith
  have ha'_pos : 0 < a' := lt_of_lt_of_le (by dsimp [b']; linarith) (le_max_right a (b' / 2))
  have ha'_lt : a' < b' := max_lt hab' (by dsimp [b']; linarith)
  obtain ⟨m, hm1, hma', hmb'⟩ := totient_values_dense_Ioo ha'_pos ha'_lt hb'_lt 1
  set x : ℝ := (φ m : ℝ) / (m : ℝ)
  have hma : a < x := lt_of_le_of_lt (le_max_left a (b' / 2)) hma'
  have hmb : x < b := lt_trans hmb' (by dsimp [b']; linarith)
  have hxa_pos : 0 < x - a := sub_pos.mpr hma
  set C : ℝ := max (max L 1) (1 / (x - a)) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨h, hh_pos, hh_lt_x, h_quot⟩ := left_dini_blowup_at_totient hf hm1 hC_pos
  have hfx_le1 : f x ≤ 1 := (dist_mem_Icc hf ⟨by linarith, by linarith⟩).2
  have hfxh_nn : 0 ≤ f (x - h) := (dist_mem_Icc hf ⟨by linarith, by linarith⟩).1
  have hCh_lt1 : C * h < 1 := by
    have h1 : C * h < f x - f (x - h) := (lt_div_iff₀ hh_pos).mp h_quot
    linarith
  have h_xa : h < x - a := by
    have hC_ge : 1 / (x - a) < C := by
      have : 1 / (x - a) ≤ max (max L 1) (1 / (x - a)) := le_max_right _ _
      linarith
    have h1 : (1 / (x - a)) * h < 1 := by
      have : (1 / (x - a)) * h ≤ C * h := mul_le_mul_of_nonneg_right hC_ge.le hh_pos.le
      linarith
    rw [one_div, inv_mul_lt_iff₀ hxa_pos] at h1
    linarith
  refine ⟨x - h, x, by linarith, by linarith, hmb, ?_⟩
  have hsub : x - (x - h) = h := by ring
  rw [hsub]
  have hL_lt_C : L < C := by
    have : L ≤ max (max L 1) (1 / (x - a)) := le_trans (le_max_left L 1) (le_max_left _ _)
    linarith
  have h1 : L * h < C * h := mul_lt_mul_of_pos_right hL_lt_C hh_pos
  have h2 : C * h < f x - f (x - h) := (lt_div_iff₀ hh_pos).mp h_quot
  linarith

/-- `f` is NOT `LipschitzOnWith K f (Set.Ioo a b)` for any `K : NNReal` and any `0 ≤ a < b ≤ 1`. -/
theorem not_lipschitzOnWith_any_interval {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (K : NNReal) :
    ¬ LipschitzOnWith K f (Set.Ioo a b) := by
  intro hLip
  obtain ⟨u, v, hau, huv, hvb, hgt⟩ := no_lipschitz_on_any_interval hf ha hab hb (K : ℝ)
  have hv_mem : v ∈ Set.Ioo a b := ⟨lt_trans hau huv, hvb⟩
  have hu_mem : u ∈ Set.Ioo a b := ⟨hau, lt_trans huv hvb⟩
  have hbound := hLip.dist_le_mul v hv_mem u hu_mem
  rw [Real.dist_eq, Real.dist_eq] at hbound
  have hfv_ge : 0 ≤ f v - f u := by
    have : f u ≤ f v := (dist_mono hf) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (le_of_lt huv)
    linarith
  have hvu_pos : 0 ≤ v - u := by linarith
  rw [abs_of_nonneg hfv_ge, abs_of_nonneg hvu_pos] at hbound
  linarith

end Erdos50.NoLipschitzAnywhere
