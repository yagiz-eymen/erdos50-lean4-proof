import proofs.no_lipschitz_anywhere
import proofs.sharpened_approx_reduction
import proofs.not_holder_at_one

/-!
# Erdős Problem #50: Nowhere Locally `α`-Hölder Continuous for Any `α > 0`

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`):
1. `not_holder_at_totient_value`: At every totient ratio `x = φ(m)/m` (`m ≥ 1`), for every
   `α > 0`, `C : ℝ`, and `δ > 0`, there exists `h ∈ (0, min δ x)` such that
   `C * h ^ α < f x - f (x - h)`.
2. `no_holder_on_any_interval`: For every open subinterval `(a, b) ⊆ [0, 1]`, every `α > 0`,
   and every `C : ℝ`, `∃ u v : ℝ, a < u ∧ u < v ∧ v < b ∧ C * (v - u) ^ α < f v - f u`.
-/

namespace Erdos50.NotHolderAtTotient

open Filter Set Finset Topology Erdos50 Erdos50.Comeager
  Erdos50.SharpenedApproxReduction
open scoped Nat

private lemma cube_le_two_pow' {j : ℕ} (hj : 10 ≤ j) : j ^ 3 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h_step : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      have hk2 : 100 ≤ k ^ 2 := by nlinarith
      nlinarith
    calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := h_step
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

private lemma Nat_log_two_le_of_lt_two_pow' {M N : ℕ} (hM : M < 2 ^ N) :
    Nat.log 2 M ≤ N := by
  by_contra h_gt
  push_neg at h_gt
  have h1 : 2 ^ (Nat.log 2 M) ≤ M := by
    by_cases h0 : M = 0
    · subst h0; simp at h_gt
    · exact Nat.pow_log_le_self 2 h0
  have h2 : 2 ^ N ≤ 2 ^ (Nat.log 2 M) :=
    Nat.pow_le_pow_right (by decide) (le_of_lt h_gt)
  omega

/-- **Not `α`-Hölder Continuous at Any Totient Ratio `φ(m)/m`**:
For every `m ≥ 1`, `α > 0`, `C : ℝ`, and `δ > 0`, there exists `h ∈ (0, δ)`
with `h < φ(m)/m` and `C * h ^ α < f (φ(m)/m) - f (φ(m)/m - h)`. -/
theorem not_holder_at_totient_value {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) (C δ : ℝ) (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h < δ ∧ h < (φ m : ℝ) / (m : ℝ) ∧
      C * h ^ α < f ((φ m : ℝ) / (m : ℝ)) - f ((φ m : ℝ) / (m : ℝ) - h) := by
  set x : ℝ := (φ m : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hphi_pos : (0 : ℝ) < (φ m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hx_pos : 0 < x := div_pos hphi_pos hm_pos
  have hx_le1 : x ≤ 1 := by
    rw [div_le_one hm_pos]
    exact_mod_cast Nat.totient_le m
  set δ' : ℝ := min δ x
  have hδ' : 0 < δ' := lt_min hδ hx_pos
  set q : ℕ := Nat.ceil (1 / α)
  have hq_pos : 0 < q := Nat.ceil_pos.mpr (by positivity)
  have hq_ne : q ≠ 0 := Nat.ne_of_gt hq_pos
  have hq_le : (1 : ℝ) / (q : ℝ) ≤ α := by
    have hq_ceil : 1 / α ≤ (q : ℝ) := Nat.le_ceil (1 / α)
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hα).mp hq_ceil
    linarith
  set Cpos : ℝ := max C 1
  have hCpos : 0 < Cpos := by positivity
  have hexp_pos : 0 < Real.exp (-3 : ℝ) := Real.exp_pos _
  set K0 : ℕ := Nat.ceil (2 / δ') + 1
  set B : ℝ := 4 * Cpos * (m : ℝ) * (((q + m + 5 : ℕ) : ℝ) ^ 2) / Real.exp (-3 : ℝ)
  set j : ℕ := max 10 (max K0 (Nat.ceil B + 1))
  have hj10 : 10 ≤ j := le_max_left _ _
  have hjK0 : K0 ≤ j := le_trans (le_max_left _ _) (le_max_right _ _)
  have hjB : Nat.ceil B + 1 ≤ j := le_trans (le_max_right _ _) (le_max_right _ _)
  set h : ℝ := 1 / (2 : ℝ) ^ (q * j)
  have hh_pos : 0 < h := by positivity
  have hh_le1 : h ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.one_le_two_pow (n := q * j)
  have hh_lt_δ' : h < δ' := by
    have hj_cube : j ≤ j ^ 3 := by
      have hj1 : 1 ≤ j := by omega
      calc j = j * 1 * 1 := by ring
        _ ≤ j * j * j := by nlinarith
        _ = j ^ 3 := by ring
    have h_qj : j ≤ 2 ^ (q * j) :=
      le_trans (le_trans hj_cube (cube_le_two_pow' hj10))
        (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left j hq_pos))
    have hK0_lt : 2 / δ' < (j : ℝ) := by
      have h1 : 2 / δ' ≤ (Nat.ceil (2 / δ') : ℝ) := Nat.le_ceil _
      have h2 : (K0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjK0
      dsimp [K0] at h2; push_cast at h2; linarith
    have h1_lt : 1 / δ' < (2 : ℝ) ^ (q * j) := by
      have h2j : (j : ℝ) ≤ (2 : ℝ) ^ (q * j) := by exact_mod_cast h_qj
      have h12 : 1 / δ' < 2 / δ' := by
        rw [div_lt_div_iff_of_pos_right hδ']; norm_num
      linarith
    have h_inv := one_div_lt_one_div_of_lt (by positivity) h1_lt
    dsimp [h]
    simpa [one_div_one_div] using h_inv
  have hh_lt_δ : h < δ := lt_of_lt_of_le hh_lt_δ' (min_le_left δ x)
  have hh_lt_x : h < x := lt_of_lt_of_le hh_lt_δ' (min_le_right δ x)
  have h_lb := dist_left_increment_mertens_sq_lb hf hm hh_pos hh_lt_x
  set M : ℕ := max m (Nat.ceil (2 * x / h) + 1)
  have hM_lt : M < 2 ^ (q * j + m + 4) := by
    have h_ceil : Nat.ceil (2 * x / h) ≤ 2 ^ (q * j + 1) := by
      apply Nat.ceil_le.mpr
      have h2x_le : 2 * x / h ≤ 2 * (2 : ℝ) ^ (q * j) := by
        have h_eq : 2 * x / h = 2 * x * (2 : ℝ) ^ (q * j) := by
          dsimp [h]; rw [div_div_eq_mul_div, div_one]
        rw [h_eq]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (q * j) by positivity]
      have h_pow_eq : ((2 ^ (q * j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (q * j) := by
        push_cast; rw [pow_succ]; ring
      linarith
    have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
    have h1 : m < 2 ^ (q * j + m + 4) :=
      lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : Nat.ceil (2 * x / h) + 1 < 2 ^ (q * j + m + 4) := by
      set P2 : ℕ := 2 ^ (q * j + 1)
      have h_le1 : Nat.ceil (2 * x / h) + 1 ≤ P2 + 1 := by omega
      have h_gt1 : 1 < P2 := by
        have : 1 ≤ q * j := Nat.mul_pos hq_pos (by omega)
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ P2 := Nat.pow_le_pow_right (by decide) (by omega)
      have h_pow : 2 ^ (q * j + 2) = P2 * 2 := by
        rw [show q * j + 2 = (q * j + 1) + 1 by omega, pow_succ]
      have h_lt2 : P2 + 1 < 2 ^ (q * j + 2) := by rw [h_pow]; omega
      exact lt_of_le_of_lt h_le1
        (lt_of_lt_of_le h_lt2 (Nat.pow_le_pow_right (by decide) (by omega)))
    exact max_lt h1 h2
  have hlog_le : Nat.log 2 M + 1 ≤ q * j + m + 5 := by
    have := Nat_log_two_le_of_lt_two_pow' hM_lt
    omega
  have hlog_mul : (Nat.log 2 M + 1 : ℕ) ≤ (q + m + 5) * j := by
    have hj1 : 1 ≤ j := by omega
    nlinarith
  have h_rpow : h ^ α ≤ 1 / (2 : ℝ) ^ j := by
    have h_exp : h ^ α ≤ h ^ ((q : ℝ)⁻¹) :=
      Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le1 (by simpa [one_div] using hq_le)
    have h_eq : h = (1 / (2 : ℝ) ^ j) ^ q := by
      dsimp [h]
      rw [div_pow, one_pow, ← pow_mul, mul_comm j q]
    have h_inv : ((1 / (2 : ℝ) ^ j) ^ q : ℝ) ^ ((q : ℝ)⁻¹) = 1 / (2 : ℝ) ^ j :=
      Real.pow_rpow_inv_natCast (by positivity) hq_ne
    calc h ^ α ≤ h ^ ((q : ℝ)⁻¹) := h_exp
      _ = ((1 / (2 : ℝ) ^ j) ^ q : ℝ) ^ ((q : ℝ)⁻¹) := by rw [← h_eq]
      _ = 1 / (2 : ℝ) ^ j := h_inv
  have h_two_pow : (j : ℝ) ^ 3 ≤ (2 : ℝ) ^ j := by
    exact_mod_cast cube_le_two_pow' hj10
  have h_B_lt : B < (j : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : ((Nat.ceil B + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjB
    push_cast at h2; linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hC_le : C * h ^ α ≤ Cpos * (1 / (j : ℝ) ^ 3) := by
    calc C * h ^ α ≤ Cpos * h ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg (le_of_lt hh_pos) α)
      _ ≤ Cpos * (1 / (2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left h_rpow (le_of_lt hCpos)
      _ ≤ Cpos * (1 / (j : ℝ) ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hCpos)
          exact one_div_le_one_div_of_le (by positivity) h_two_pow
  have hlog_pos : (0 : ℝ) < ((Nat.log 2 M + 1 : ℕ) : ℝ) := by positivity
  have hlog_R : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ ((q + m + 5 : ℕ) : ℝ) * (j : ℝ) := by
    exact_mod_cast hlog_mul
  have h_rhs_ge :
      Real.exp (-3 : ℝ) / (4 * (m : ℝ) * (((q + m + 5 : ℕ) : ℝ) * (j : ℝ)) ^ 2) ≤
        Real.exp (-3 : ℝ) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_left (le_of_lt hexp_pos) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (le_of_lt hlog_pos) hlog_R 2
  have h_strict : Cpos * (1 / (j : ℝ) ^ 3) <
      Real.exp (-3 : ℝ) / (4 * (m : ℝ) * (((q + m + 5 : ℕ) : ℝ) * (j : ℝ)) ^ 2) := by
    have h_mul_lt : Cpos * (4 * (m : ℝ) * ((q + m + 5 : ℕ) : ℝ) ^ 2) <
        Real.exp (-3 : ℝ) * (j : ℝ) := by
      have := (div_lt_iff₀ hexp_pos).mp h_B_lt
      have h_eq : B * Real.exp (-3 : ℝ) =
          4 * Cpos * (m : ℝ) * ((q + m + 5 : ℕ) : ℝ) ^ 2 := by
        dsimp [B]; field_simp
      linarith
    have h_mul_j2 : Cpos * (4 * (m : ℝ) * (((q + m + 5 : ℕ) : ℝ) * (j : ℝ)) ^ 2) <
        Real.exp (-3 : ℝ) * (j : ℝ) ^ 3 := by
      calc Cpos * (4 * (m : ℝ) * (((q + m + 5 : ℕ) : ℝ) * (j : ℝ)) ^ 2)
          = (Cpos * (4 * (m : ℝ) * ((q + m + 5 : ℕ) : ℝ) ^ 2)) * (j : ℝ) ^ 2 := by ring
        _ < (Real.exp (-3 : ℝ) * (j : ℝ)) * (j : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_right h_mul_lt (sq_pos_of_pos hj_pos)
        _ = Real.exp (-3 : ℝ) * (j : ℝ) ^ 3 := by ring
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h_lb' : Real.exp (-3 : ℝ) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) ≤
      f x - f (x - h) := h_lb
  exact ⟨h, hh_pos, hh_lt_δ, hh_lt_x,
    lt_of_le_of_lt hC_le (lt_of_lt_of_le h_strict (h_rhs_ge.trans h_lb'))⟩

/-- **Nowhere Locally `α`-Hölder Continuous on Any Subinterval `(a, b) ⊆ [0, 1]`**:
For every `0 ≤ a < b ≤ 1`, every `α > 0`, and every `C : ℝ`,
`∃ u v : ℝ, a < u ∧ u < v ∧ v < b ∧ C * (v - u) ^ α < f v - f u`. -/
theorem no_holder_on_any_interval {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {a b α : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hα : 0 < α) (C : ℝ) :
    ∃ u v : ℝ, a < u ∧ u < v ∧ v < b ∧ C * (v - u) ^ α < f v - f u := by
  set b' : ℝ := (a + b) / 2
  set a' : ℝ := max a (b' / 2)
  have hb'_pos : 0 < b' := by dsimp [b']; linarith
  have hb'_lt : b' < 1 := by dsimp [b']; linarith
  have ha'_pos : 0 < a' := lt_of_lt_of_le (by linarith) (le_max_right a (b' / 2))
  have ha'b' : a' < b' := by
    dsimp [a', b']
    exact max_lt (by linarith) (by linarith)
  obtain ⟨m, hm, hax', hxb'⟩ := totient_values_dense_Ioo ha'_pos ha'b' hb'_lt 1
  set x : ℝ := (φ m : ℝ) / (m : ℝ)
  have hax : a < x := lt_of_le_of_lt (le_max_left a (b' / 2)) hax'
  have hxb : x < b := lt_trans hxb' (by dsimp [b']; linarith)
  obtain ⟨h, hh0, hh_lt, _, hgt⟩ :=
    not_holder_at_totient_value hf hm hα C (x - a) (sub_pos.mpr hax)
  refine ⟨x - h, x, by linarith, by linarith, hxb, ?_⟩
  have h_sub : x - (x - h) = h := by ring
  rw [h_sub]
  exact hgt

end Erdos50.NotHolderAtTotient
