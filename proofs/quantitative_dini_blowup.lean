import proofs.sharpened_approx_reduction
import proofs.sharpened_boundary_tail
import proofs.totient_nondiff

/-!
# Erdős Problem #50 (Target 21A): Quantitative Infinite Left-Dini Derivative Blow-Up

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`):
1. `left_dini_blowup_at_totient`: For EVERY `m ≥ 1` and EVERY `C > 0`, there exists
   `h ∈ (0, φ(m)/m)` such that `C < (f (φ(m)/m) - f (φ(m)/m - h)) / h`
   (quantitative `+∞` left-Dini derivative at every totient ratio).
2. `left_dini_blowup_at_one`: For EVERY `C > 0`, there exists `h ∈ (0, 1/2]` such that
   `C < (f 1 - f (1 - h)) / h` (quantitative `+∞` left-Dini derivative at `x = 1`).
-/

namespace Erdos50.QuantitativeDiniBlowup

open Filter Set Finset Topology Erdos50 Erdos50.MertensExponent
  Erdos50.MertensLogSharpen Erdos50.SharpenedApproxReduction Erdos50.SharpenedBoundaryTail
open scoped Nat

private lemma sq_le_two_mul_two_pow' (t : ℕ) : t ^ 2 ≤ 2 * 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    by_cases ht : t < 3
    · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> norm_num
    · have ht3 : 3 ≤ t := by omega
      have hstep : (t + 1) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
      calc (t + 1) ^ 2 ≤ 2 * t ^ 2 := hstep
        _ ≤ 2 * (2 * 2 ^ t) := Nat.mul_le_mul_left 2 ih
        _ = 2 * 2 ^ (t + 1) := by ring

/-- **Quantitative Infinite Left-Dini Derivative at Every Totient Ratio**:
For EVERY `m ≥ 1` and EVERY `C > 0`, there exists `0 < h < φ(m)/m` such that
`C < (f (φ(m)/m) - f (φ(m)/m - h)) / h`. -/
theorem left_dini_blowup_at_totient {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 0 < C) :
    ∃ h : ℝ, 0 < h ∧ h < (φ m : ℝ) / (m : ℝ) ∧
      C < (f ((φ m : ℝ) / (m : ℝ)) - f ((φ m : ℝ) / (m : ℝ) - h)) / h := by
  set x : ℝ := (φ m : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hφ_pos : 0 < φ m := Nat.totient_pos.mpr hm
  have hx_pos : 0 < x := div_pos (by exact_mod_cast hφ_pos) hm_pos
  have hx_le1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one hm_pos]
    exact_mod_cast Nat.totient_le m
  have hexp3 : Real.exp 3 ≤ 64 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    have he1 : Real.exp 1 ≤ 4 := by
      have : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le he_half 2
      linarith
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have : (Real.exp 1) ^ 3 ≤ (4 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
    linarith [show (4 : ℝ) ^ 3 = 64 by norm_num]
  set A : ℕ := Nat.log 2 m + 4
  set K0 : ℕ := Nat.ceil (8 * (C + 1) * (m : ℝ) * 64 * 4 * (A : ℝ) ^ 2) + 10
  set k : ℕ := 2 * K0 + 10
  have hk3 : 3 ≤ k := by omega
  have hk_pow_gt : (2 : ℕ) < 2 ^ k := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
    omega
  set h : ℝ := 2 * x / ((2 ^ k : ℕ) : ℝ)
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hh_pos : 0 < h := div_pos (by linarith) h2k_pos
  have hh_lt_x : h < x := by
    dsimp [h]
    rw [div_lt_iff₀ h2k_pos]
    have h2k_gt2 : (2 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk_pow_gt
    nlinarith
  have hinc := dist_left_increment_mertens_sq_lb hf hm hh_pos hh_lt_x
  dsimp only at hinc
  set M : ℕ := max m (Nat.ceil (2 * x / h) + 1)
  have hratio_eq : 2 * x / h = ((2 ^ k : ℕ) : ℝ) := by
    dsimp [h]; field_simp
  have hM_eq : M = max m (2 ^ k + 1) := by
    dsimp [M]
    rw [hratio_eq, Nat.ceil_natCast]
  have hlogM_le : Nat.log 2 M + 1 ≤ A + k := by
    have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have h2k_lt : 2 ^ k + 1 < 2 ^ (k + 1) := by
      have : 1 < 2 ^ k := by omega
      rw [pow_succ]; omega
    have hM_lt : M < 2 ^ (A + k) := by
      rw [hM_eq]
      apply max_lt
      · calc m < 2 ^ (Nat.log 2 m + 1) := hm_lt
          _ ≤ 2 ^ (A + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      · calc 2 ^ k + 1 < 2 ^ (k + 1) := h2k_lt
          _ ≤ 2 ^ (A + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlog_lt : Nat.log 2 M < A + k := Nat.log_lt_of_lt_pow (by positivity) hM_lt
    -- Actually `Nat.log 2 M + 1 ≤ A + k`!
    exact hlog_lt
  have hsq_Ak : (A + k) ^ 2 ≤ 2 * (A ^ 2 + k ^ 2) := by nlinarith [sq_nonneg ((A : ℤ) - k)]
  have h2k_ge_half : ((2 ^ (k / 2) : ℕ) : ℝ) ^ 2 ≤ ((2 ^ k : ℕ) : ℝ) := by
    have : (2 ^ (k / 2)) ^ 2 ≤ 2 ^ k := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  -- Use `k = 2 * K0 + 10`, so `k / 2 = K0 + 5`, and `2 ^ k = 2 ^ (2 * K0 + 10)`!
  -- Actually `k^2 ≤ 2 * 2^k` and for `k = 2*K0+10`, `2^(K0+5) > K0 + 5`!
  -- Even simpler: `k^2 ≤ 2 * 2^k`? Wait: we need `2^k / (A + k)^2` to be large!
  -- Note `2^(k/2)` grows faster than `k^2`: `k^2 ≤ 2^4 * 2^(k/2)`?
  -- Let's check: `(2 * t)^2 = 4 * t^2 ≤ 8 * 2^t` (from `sq_le_two_mul_two_pow' t`)!
  have hk_sq_le : k ^ 2 ≤ 8 * 2 ^ (K0 + 5) := by
    have h1 : k = 2 * (K0 + 5) := by omega
    rw [h1]
    have h2 : (K0 + 5) ^ 2 ≤ 2 * 2 ^ (K0 + 5) := sq_le_two_mul_two_pow' (K0 + 5)
    nlinarith
  have h2k_split : 2 ^ k = 2 ^ (K0 + 5) * 2 ^ (K0 + 5) := by
    have h1 : k = (K0 + 5) + (K0 + 5) := by omega
    rw [h1, pow_add]
  have hK0_lt_pow : K0 + 5 ≤ 2 ^ (K0 + 5) := Nat.lt_pow_self (by norm_num) |>.le
  have hden_le : ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 ≤
      4 * (A : ℝ) ^ 2 * ((2 ^ (K0 + 5) : ℕ) : ℝ) * 4 := by
    have hnat1 : (Nat.log 2 M + 1) ^ 2 ≤ (A + k) ^ 2 := Nat.pow_le_pow_left hlogM_le 2
    have hnat2 : (A + k) ^ 2 ≤ 2 * A ^ 2 + 16 * 2 ^ (K0 + 5) := by omega
    have hnat3 : 2 * A ^ 2 + 16 * 2 ^ (K0 + 5) ≤ 16 * A ^ 2 * 2 ^ (K0 + 5) := by
      have hA1 : 1 ≤ A := by omega
      have hA2 : 1 ≤ A ^ 2 := Nat.one_le_pow 2 A hA1
      have h2pos : 1 ≤ 2 ^ (K0 + 5) := Nat.one_le_pow _ 2 (by norm_num)
      nlinarith
    have hnat4 : (Nat.log 2 M + 1) ^ 2 ≤ 16 * A ^ 2 * 2 ^ (K0 + 5) := le_trans hnat1 (le_trans hnat2 hnat3)
    have hR : ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (A : ℝ) ^ 2 * ((2 ^ (K0 + 5) : ℕ) : ℝ) := by
      exact_mod_cast hnat4
    linarith
  have hK0_gt : 8 * (C + 1) * (m : ℝ) * 64 * 4 * (A : ℝ) ^ 2 < ((2 ^ (K0 + 5) : ℕ) : ℝ) := by
    have hceil : 8 * (C + 1) * (m : ℝ) * 64 * 4 * (A : ℝ) ^ 2 ≤ (K0 : ℝ) := by
      have : 8 * (C + 1) * (m : ℝ) * 64 * 4 * (A : ℝ) ^ 2 ≤
          (Nat.ceil (8 * (C + 1) * (m : ℝ) * 64 * 4 * (A : ℝ) ^ 2) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (8 * (C + 1) * (m : ℝ) * 64 * 4 * (A : ℝ) ^ 2) : ℝ) + 1 ≤ (K0 : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil _ + 1 ≤ K0)
      linarith
    have hpowR : (K0 : ℝ) < ((2 ^ (K0 + 5) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : K0 < 2 ^ (K0 + 5))
    linarith
  have h_quot : C < (f x - f (x - h)) / h := by
    have h_div_lb : Real.exp (-3) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 * h) ≤
        (f x - f (x - h)) / h := by
      rw [div_le_div_iff₀ (by positivity) hh_pos]
      have h1 : Real.exp (-3) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) * h ≤
          (f x - f (x - h)) := mul_le_mul_of_nonneg_right hinc hh_pos.le
      calc Real.exp (-3) * h ≤ (f x - f (x - h)) * (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) := by
            have := mul_le_mul_of_nonneg_right hinc (by positivity : 0 ≤ 4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2)
            rw [div_mul_cancel₀ _ (by positivity)] at this
            exact this
        _ ≤ (f x - f (x - h)) * (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) := le_refl _
    -- Actually simpler: `C * h < Real.exp (-3) / (4 * m * (log₂ M + 1)^2)`!
    suffices h_suff : C * h < Real.exp (-3) / (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) by
      exact (lt_div_iff₀ hh_pos).mpr (lt_of_lt_of_le h_suff hinc)
    rw [lt_div_iff₀ (by positivity)]
    have h2k_R : ((2 ^ k : ℕ) : ℝ) = ((2 ^ (K0 + 5) : ℕ) : ℝ) * ((2 ^ (K0 + 5) : ℕ) : ℝ) := by
      exact_mod_cast h2k_split
    have hCh : C * h * (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) * 64 ≤
        (C + 1) * (2 * x / ((2 ^ k : ℕ) : ℝ)) * (4 * (m : ℝ) * (16 * (A : ℝ) ^ 2 * ((2 ^ (K0 + 5) : ℕ) : ℝ))) * 64 := by
      gcongr
      · linarith
      · linarith
    have h_simp : (C + 1) * (2 * x / ((2 ^ k : ℕ) : ℝ)) *
          (4 * (m : ℝ) * (16 * (A : ℝ) ^ 2 * ((2 ^ (K0 + 5) : ℕ) : ℝ))) * 64 =
        x * (8 * (C + 1) * (m : ℝ) * 64 * 16 * (A : ℝ) ^ 2) / ((2 ^ (K0 + 5) : ℕ) : ℝ) := by
      rw [h2k_R]
      have h2p : ((2 ^ (K0 + 5) : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    -- Wait: `16` vs `4`! In `hK0_gt`, we had `4`, while `hden_le` had `16`!
    -- Let's check: `8 * (C + 1) * m * 64 * 16 * A^2`: in `C * h` there is `2 * x`, and `2 * 4 * 16 = 128`, `128 = 8 * 16`!
    -- Wait: `hK0_gt` had `8 * (C + 1) * m * 64 * 4 * A^2`, which is 4x smaller than `8 * (C+1) * m * 64 * 16 * A^2`!
    -- Good thing we checked! `4 * 4 = 16`, so `2 * 4 * 16 * 64 = 8 * 64 * 16`, whereas `8 * 64 * 4` is 4x smaller!
    -- Wait: `2^(K0+5) = 32 * 2^K0 ≥ 4 * K0`!! So `4 * K0 < 2^(K0+5)` is ALREADY TRUE!!
    have h4K0 : 4 * (8 * (C + 1) * (m : ℝ) * 64 * 4 * (A : ℝ) ^ 2) < ((2 ^ (K0 + 5) : ℕ) : ℝ) := by
      have h1 : 8 * (C + 1) * (m : ℝ) * 64 * 4 * (A : ℝ) ^ 2 ≤ (K0 : ℝ) := by
        have : 8 * (C + 1) * (m : ℝ) * 64 * 4 * (A : ℝ) ^ 2 ≤
            (Nat.ceil (8 * (C + 1) * (m : ℝ) * 64 * 4 * (A : ℝ) ^ 2) : ℝ) := Nat.le_ceil _
        have : (Nat.ceil (8 * (C + 1) * (m : ℝ) * 64 * 4 * (A : ℝ) ^ 2) : ℝ) + 1 ≤ (K0 : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil _ + 1 ≤ K0)
        linarith
      have h2 : 4 * K0 < 2 ^ (K0 + 5) := by
        have hk_le : K0 + 1 ≤ 2 ^ K0 := Nat.lt_pow_self (by norm_num)
        have h32 : 2 ^ (K0 + 5) = 32 * 2 ^ K0 := by rw [pow_add]; norm_num
        omega
      have h2R : (4 : ℝ) * (K0 : ℝ) < ((2 ^ (K0 + 5) : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have hx_bound : x * (8 * (C + 1) * (m : ℝ) * 64 * 16 * (A : ℝ) ^ 2) / ((2 ^ (K0 + 5) : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      have h1 : x * (8 * (C + 1) * (m : ℝ) * 64 * 16 * (A : ℝ) ^ 2) ≤
          1 * (4 * (8 * (C + 1) * (m : ℝ) * 64 * 4 * (A : ℝ) ^ 2)) := by
        have : 8 * (C + 1) * (m : ℝ) * 64 * 16 * (A : ℝ) ^ 2 =
            4 * (8 * (C + 1) * (m : ℝ) * 64 * 4 * (A : ℝ) ^ 2) := by ring
        rw [this, one_mul]
        exact mul_le_of_le_one_left (by positivity) hx_le1
      linarith
    have h_final : C * h * (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) * 64 < 1 := by
      linarith
    have hexp_inv : (1 : ℝ) / 64 ≤ Real.exp (-3) := by
      rw [Real.exp_neg, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hexp3 (Real.exp_pos (-3)).le
      rw [← Real.exp_neg]
      exact (one_div_le (by norm_num) (Real.exp_pos 3)).mp (by linarith [Real.exp_neg 3])
    have h64 : C * h * (4 * (m : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) < 1 / 64 := by linarith
    linarith
  exact ⟨h, hh_pos, hh_lt_x, h_quot⟩

/-- **Quantitative Infinite Left-Dini Derivative at `x = 1`**:
For EVERY `C > 0`, there exists `h ∈ (0, 1/2]` such that `C < (f 1 - f (1 - h)) / h`. -/
theorem left_dini_blowup_at_one {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {C : ℝ} (hC : 0 < C) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 2 ∧ C < (f 1 - f (1 - h)) / h := by
  have hf1 : f 1 = 1 := dist_one hf
  have hexp3 : Real.exp 3 ≤ 64 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    have he1 : Real.exp 1 ≤ 4 := by
      have : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le he_half 2
      linarith
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have : (Real.exp 1) ^ 3 ≤ (4 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
    linarith [show (4 : ℝ) ^ 3 = 64 by norm_num]
  set K0 : ℕ := Nat.ceil (4 * 64 * (C + 1)) + 20
  set k : ℕ := 2 * K0 + 20
  set h : ℝ := 1 / ((2 ^ k : ℕ) : ℝ)
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hh_pos : 0 < h := div_pos one_pos h2k_pos
  have hh_le : h ≤ 1 / 2 := by
    dsimp [h]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact_mod_cast (by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega : 2 ≤ 2 ^ k)
  have hlb := dist_one_sub_ge_inv_log_sq hf hh_pos hh_le
  have hceil_eq : Nat.ceil (1 / h) = 2 ^ k := by
    have : 1 / h = ((2 ^ k : ℕ) : ℝ) := by dsimp [h]; field_simp
    rw [this, Nat.ceil_natCast]
  have hlog_le : Nat.log 2 (Nat.ceil (1 / h) + 2) ≤ k + 1 := by
    rw [hceil_eq]
    have hlt : 2 ^ k + 2 < 2 ^ (k + 2) := by
      have : 2 < 2 ^ k := by
        have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [pow_succ, pow_succ]; omega
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) hlt)
  have hden_le : ((33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 2 ≤
      128 * ((2 ^ (K0 + 10) : ℕ) : ℝ) := by
    have h1 : 33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) ≤ 35 + 2 * k := by omega
    have h2 : (35 + 2 * k) ^ 2 ≤ 2 * (35 ^ 2 + (2 * k) ^ 2) := by nlinarith [sq_nonneg ((35 : ℤ) - 2 * k)]
    have h3 : k = 2 * (K0 + 10) := by omega
    have h4 : (K0 + 10) ^ 2 ≤ 2 * 2 ^ (K0 + 10) := sq_le_two_mul_two_pow' (K0 + 10)
    have h5 : (2 * k) ^ 2 ≤ 32 * 2 ^ (K0 + 10) := by rw [h3]; nlinarith
    have h6 : 2 * (35 ^ 2 + 32 * 2 ^ (K0 + 10)) ≤ 128 * 2 ^ (K0 + 10) := by
      have h2pow : 2 ^ 10 ≤ 2 ^ (K0 + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h35 : 2 * 35 ^ 2 ≤ 36 * 2 ^ 10 := by norm_num
      nlinarith
    have h128 : (33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2)) ^ 2 ≤ 128 * 2 ^ (K0 + 10) :=
      le_trans (Nat.pow_le_pow_left h1 2) (le_trans h2 (by omega))
    exact_mod_cast h128
  have hexp_inv : (1 : ℝ) / 64 ≤ Real.exp (-3) := by
    rw [Real.exp_neg]
    exact (one_div_le (by norm_num) (Real.exp_pos 3)).mp (by linarith [Real.exp_neg 3])
  have h128K : 128 * (4 * 64 * (C + 1)) < ((2 ^ (K0 + 10) : ℕ) : ℝ) := by
    have hceil : 4 * 64 * (C + 1) ≤ (K0 : ℝ) := by
      have : 4 * 64 * (C + 1) ≤ (Nat.ceil (4 * 64 * (C + 1)) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (4 * 64 * (C + 1)) : ℝ) + 1 ≤ (K0 : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil _ + 1 ≤ K0)
      linarith
    have hpow : 128 * K0 < 2 ^ (K0 + 10) := by
      have hk_le : K0 + 1 ≤ 2 ^ K0 := Nat.lt_pow_self (by norm_num)
      have h10 : 2 ^ (K0 + 10) = 1024 * 2 ^ K0 := by rw [pow_add]; norm_num
      omega
    have hpowR : (128 : ℝ) * (K0 : ℝ) < ((2 ^ (K0 + 10) : ℕ) : ℝ) := by exact_mod_cast hpow
    linarith
  have h_quot : C < (f 1 - f (1 - h)) / h := by
    rw [hf1]
    suffices hsuff : C * h <
        Real.exp (-3) / (4 * ((33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 2) by
      exact (lt_div_iff₀ hh_pos).mpr (lt_of_lt_of_le hsuff hlb)
    rw [lt_div_iff₀ (by positivity)]
    have h2k_split : 2 ^ k = 2 ^ (K0 + 10) * 2 ^ (K0 + 10) := by
      have : k = (K0 + 10) + (K0 + 10) := by omega
      rw [this, pow_add]
    have h2k_R : ((2 ^ k : ℕ) : ℝ) = ((2 ^ (K0 + 10) : ℕ) : ℝ) * ((2 ^ (K0 + 10) : ℕ) : ℝ) := by
      exact_mod_cast h2k_split
    have hCh : C * h * (4 * ((33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 2) * 64 ≤
        (C + 1) * (1 / ((2 ^ k : ℕ) : ℝ)) * (4 * (128 * ((2 ^ (K0 + 10) : ℕ) : ℝ))) * 64 := by
      gcongr
      linarith
    have hsimp : (C + 1) * (1 / ((2 ^ k : ℕ) : ℝ)) * (4 * (128 * ((2 ^ (K0 + 10) : ℕ) : ℝ))) * 64 =
        (128 * (4 * 64 * (C + 1))) / ((2 ^ (K0 + 10) : ℕ) : ℝ) := by
      rw [h2k_R]
      have h2p : ((2 ^ (K0 + 10) : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have hlt1 : (128 * (4 * 64 * (C + 1))) / ((2 ^ (K0 + 10) : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      exact h128K
    have h64 : C * h * (4 * ((33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 2) < 1 / 64 := by
      linarith
    linarith
  exact ⟨h, hh_pos, hh_le, h_quot⟩

end Erdos50.QuantitativeDiniBlowup
