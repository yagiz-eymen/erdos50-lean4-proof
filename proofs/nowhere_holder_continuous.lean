import proofs.no_lipschitz_anywhere
import proofs.sharpened_approx_reduction
import proofs.sharpened_boundary_tail

/-!
# Erdős Problem #50 (Target 51A): Nowhere Locally `α`-Hölder Continuous for Any `α > 0`

Strengthens `no_lipschitz_anywhere.lean` (`α = 1`) to **arbitrary Hölder exponents `α > 0`**
using the sharpened Mertens-type lower bounds `dist_left_increment_mertens_sq_lb`
(`sharpened_approx_reduction.lean`) and `dist_one_sub_ge_inv_log_sq` (`sharpened_boundary_tail.lean`):

1. `no_holder_on_any_interval`: For every open subinterval `(a, b) ⊆ [0, 1]`, every `α > 0`,
   and every constant `C : ℝ`, there exist `a < u < v < b` such that `C * (v - u) ^ α < f v - f u`.
2. `not_holder_at_one`: For every `α > 0` and every `C : ℝ`, there exists `h ∈ (0, 1/2]`
   such that `C * h ^ α < f 1 - f (1 - h)`.
-/

namespace Erdos50.NowhereHolderContinuous

open Filter Set Finset Topology Erdos50 Erdos50.Comeager
  Erdos50.SharpenedApproxReduction Erdos50.SharpenedBoundaryTail
open scoped Nat

private lemma cube_le_two_pow {j : ℕ} (hj : 10 ≤ j) : j ^ 3 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h_step : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      have hk2 : 100 ≤ k ^ 2 := by nlinarith
      nlinarith
    calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := h_step
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

private lemma Nat_log_two_le_of_lt_two_pow {M N : ℕ} (hM : M < 2 ^ N) :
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

/-- **Nowhere Locally `α`-Hölder Continuous**:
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
    exact max_lt hab (by linarith)
  obtain ⟨m, hm, hax', hxb'⟩ := totient_values_dense_Ioo ha'_pos ha'b' hb'_lt 1
  have hax : a < (φ m : ℝ) / (m : ℝ) := lt_of_le_of_lt (le_max_left a (b' / 2)) hax'
  have hxb : (φ m : ℝ) / (m : ℝ) < b := lt_trans hxb' (by dsimp [b']; linarith)
  set x : ℝ := (φ m : ℝ) / (m : ℝ)
  have hxa : 0 < x - a := sub_pos.mpr hax
  have hx_le1 : x ≤ 1 := by linarith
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
  set K0 : ℕ := Nat.ceil (2 / (x - a)) + 1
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
  have hh_lt_xa : h < x - a := by
    have h_qj : j ≤ 2 ^ (q * j) := by
      have h1 : j ≤ 2 ^ j := le_trans (by
        calc j ≤ j ^ 3 := Nat.le_self_pow (by decide) j) (cube_le_two_pow hj10)
      exact le_trans h1 (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left j hq_pos))
    have hK0_lt : 2 / (x - a) < (j : ℝ) := by
      have h1 : 2 / (x - a) ≤ (Nat.ceil (2 / (x - a)) : ℝ) := Nat.le_ceil _
      have h2 : (K0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjK0
      dsimp [K0] at h2; push_cast at h2; linarith
    have h2j_gt : 2 / (x - a) < (2 : ℝ) ^ (q * j) :=
      lt_of_lt_of_le hK0_lt (by exact_mod_cast h_qj)
    have h1j_gt : 1 / (x - a) < (2 : ℝ) ^ (q * j) := by linarith
    exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hxa).mp h1j_gt |>.trans_eq (by ring))
  have hh_lt_x : h < x := by linarith
  have h_lb := dist_left_increment_mertens_sq_lb hf hm hh_pos hh_lt_x
  set M : ℕ := max m (Nat.ceil (2 * x / h) + 1)
  have hM_lt : M < 2 ^ (q * j + m + 4) := by
    have h_ceil : Nat.ceil (2 * x / h) + 1 ≤ 2 ^ (q * j + 2) + 1 := by
      have h2x_le : 2 * x / h ≤ 2 * (2 : ℝ) ^ (q * j) := by
        have : 2 * x / h = 2 * x * (2 : ℝ) ^ (q * j) := by dsimp [h]; ring
        rw [this]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (q * j) by positivity]
      have h_nat : Nat.ceil (2 * x / h) ≤ 2 ^ (q * j + 2) := by
        apply Nat.ceil_le.mpr
        have : (2 : ℝ) * (2 : ℝ) ^ (q * j) ≤ ((2 ^ (q * j + 2) : ℕ) : ℝ) := by
          push_cast; rw [pow_add]; norm_num; positivity
        linarith
      omega
    have hm_lt : m < 2 ^ (m + 1) := by
      calc m < m + 1 := Nat.lt_succ_self m
        _ ≤ 2 ^ (m + 1) := by
          induction (m + 1) with
          | zero => omega
          | succ t ih =>
            rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht
            · norm_num
            · rw [pow_succ]; omega
    have h1 : m < 2 ^ (q * j + m + 4) :=
      lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : Nat.ceil (2 * x / h) + 1 < 2 ^ (q * j + m + 4) := by
      have h_pow : 2 ^ (q * j + 2) + 1 < 2 ^ (q * j + 3) := by
        rw [pow_succ]; have : 1 < 2 ^ (q * j + 2) := by
          have : 1 ≤ q * j := Nat.mul_pos hq_pos (by omega)
          calc 1 < 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (q * j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact lt_of_lt_of_le (lt_of_le_of_lt h_ceil h_pow)
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact max_lt h1 h2
  have hlog_le : Nat.log 2 M + 1 ≤ q * j + m + 5 := by
    have := Nat_log_two_le_of_lt_two_pow hM_lt
    omega
  have hlog_mul : (Nat.log 2 M + 1 : ℕ) ≤ (q + m + 5) * j := by
    have h_le : q * j + m + 5 ≤ (q + m + 5) * j := by
      have hj1 : 1 ≤ j := by omega
      nlinarith
    exact le_trans hlog_le h_le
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
    exact_mod_cast cube_le_two_pow hj10
  have h_B_lt : B < (j : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : ((Nat.ceil B + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjB
    push_cast at h2; linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have h_main_ineq : C * h ^ α <
      Real.exp (-3 : ℝ) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) := by
    have hC_le : C * h ^ α ≤ Cpos * (1 / (j : ℝ) ^ 3) := by
      calc C * h ^ α ≤ Cpos * h ^ α :=
            mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg (le_of_lt hh_pos) α)
        _ ≤ Cpos * (1 / (2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left h_rpow (le_of_lt hCpos)
        _ ≤ Cpos * (1 / (j : ℝ) ^ 3) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hCpos)
            exact one_div_le_one_div_of_le (by positivity) h_two_pow
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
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
        dsimp [B] at this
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
    exact lt_of_le_of_lt hC_le (lt_of_lt_of_le h_strict h_rhs_ge)
  refine ⟨x - h, x, by linarith, by linarith, hxb, ?_⟩
  have h_sub : x - (x - h) = h := by ring
  rw [h_sub]
  exact lt_of_lt_of_le h_main_ineq h_lb

/-- **Not `α`-Hölder Continuous at `x = 1`**:
For every `α > 0` and every `C : ℝ`, there exists `h ∈ (0, 1/2]`
such that `C * h ^ α < f 1 - f (1 - h)`. -/
theorem not_holder_at_one {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 2 ∧ C * h ^ α < f 1 - f (1 - h) := by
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
  set B : ℝ := 4 * Cpos * (((37 + 2 * q : ℕ) : ℝ) ^ 2) / Real.exp (-3 : ℝ)
  set j : ℕ := max 10 (Nat.ceil B + 1)
  have hj10 : 10 ≤ j := le_max_left _ _
  have hjB : Nat.ceil B + 1 ≤ j := le_max_right _ _
  set h : ℝ := 1 / (2 : ℝ) ^ (q * j)
  have hh_pos : 0 < h := by positivity
  have hqj_ge1 : 1 ≤ q * j := Nat.mul_pos hq_pos (by omega)
  have hh_le_half : h ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (q * j) := by
      exact_mod_cast (calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (q * j) := Nat.pow_le_pow_right (by decide) hqj_ge1)
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hh_le1 : h ≤ 1 := by linarith
  have h_lb_raw := dist_one_sub_ge_inv_log_sq hf hh_pos hh_le_half
  have h_lb : Real.exp (-3 : ℝ) / (4 * ((33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 2) ≤
      f 1 - f (1 - h) := by
    rw [dist_one hf]; exact h_lb_raw
  have h_ceil_eq : Nat.ceil (1 / h) + 2 = 2 ^ (q * j) + 2 := by
    have h1h : 1 / h = ((2 ^ (q * j) : ℕ) : ℝ) := by
      dsimp [h]; rw [one_div_one_div]; norm_cast
    rw [h1h, Nat.ceil_natCast]
  have h_lt_pow : Nat.ceil (1 / h) + 2 < 2 ^ (q * j + 2) := by
    rw [h_ceil_eq, pow_add]
    have : 4 ≤ 2 ^ (q * j) := by
      have : 2 ≤ q * j := by nlinarith
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (q * j) := Nat.pow_le_pow_right (by decide) this
    omega
  have hlog_le : Nat.log 2 (Nat.ceil (1 / h) + 2) ≤ q * j + 2 :=
    Nat_log_two_le_of_lt_two_pow h_lt_pow
  have hden_le : 33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) ≤ (37 + 2 * q) * j := by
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
    exact_mod_cast cube_le_two_pow hj10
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
  have hden_pos : (0 : ℝ) < ((33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) := by
    positivity
  have hden_R : ((33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ≤
      ((37 + 2 * q : ℕ) : ℝ) * (j : ℝ) := by
    exact_mod_cast hden_le
  have h_rhs_ge :
      Real.exp (-3 : ℝ) / (4 * (((37 + 2 * q : ℕ) : ℝ) * (j : ℝ)) ^ 2) ≤
        Real.exp (-3 : ℝ) / (4 * ((33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_left (le_of_lt hexp_pos) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (le_of_lt hden_pos) hden_R 2
  have h_strict : Cpos * (1 / (j : ℝ) ^ 3) <
      Real.exp (-3 : ℝ) / (4 * (((37 + 2 * q : ℕ) : ℝ) * (j : ℝ)) ^ 2) := by
    have h_mul_lt : Cpos * (4 * ((37 + 2 * q : ℕ) : ℝ) ^ 2) <
        Real.exp (-3 : ℝ) * (j : ℝ) := by
      have := (div_lt_iff₀ hexp_pos).mp h_B_lt
      have h_eq : B * Real.exp (-3 : ℝ) =
          4 * Cpos * ((37 + 2 * q : ℕ) : ℝ) ^ 2 := by
        dsimp [B]; field_simp
      linarith
    have h_mul_j2 : Cpos * (4 * (((37 + 2 * q : ℕ) : ℝ) * (j : ℝ)) ^ 2) <
        Real.exp (-3 : ℝ) * (j : ℝ) ^ 3 := by
      calc Cpos * (4 * (((37 + 2 * q : ℕ) : ℝ) * (j : ℝ)) ^ 2)
          = (Cpos * (4 * ((37 + 2 * q : ℕ) : ℝ) ^ 2)) * (j : ℝ) ^ 2 := by ring
        _ < (Real.exp (-3 : ℝ) * (j : ℝ)) * (j : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_right h_mul_lt (sq_pos_of_pos hj_pos)
        _ = Real.exp (-3 : ℝ) * (j : ℝ) ^ 3 := by ring
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact ⟨h, hh_pos, hh_le_half, lt_of_le_of_lt hC_le (lt_of_lt_of_le h_strict (h_rhs_ge.trans h_lb))⟩

end Erdos50.NowhereHolderContinuous
