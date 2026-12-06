import proofs.prime_tail_markov
import proofs.mertens_log_sharpen

/-!
# Erdős Problem #50 (Target 19A): Sharpened `O(1 / log^2(1/h))` Tail Lower Bound at `x = 1`

Upgrades `prime_tail_markov.lean` using `primorial_totient_mertens_sq_lb` from
`proofs/mertens_log_sharpen.lean`, tightening the logarithmic tail lower bound at `x = 1`
from exponent `^6` (`exp(-6)`) down to **exponent `^2`** (`exp(-3)`):

1. `dist_one_sub_ge_mertens_sq_of_large`:
   If `4 * Real.exp 3 * (Nat.log 2 M + 1)^2 ≤ M * h`, then
   `Real.exp (-3) / (4 * (Nat.log 2 M + 1)^2) ≤ 1 - f (1 - h)`.
2. `dist_one_sub_ge_inv_log_sq`: For EVERY `0 < h ≤ 1 / 2`,
   `Real.exp (-3) / (4 * (33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2))^2) ≤ 1 - f (1 - h)`.
-/

namespace Erdos50.SharpenedBoundaryTail

open Filter Set Finset Topology Erdos50 Erdos50.Comeager Erdos50.StrictMonoAndAtoms
  Erdos50.MertensExponent Erdos50.BoundaryContinuity Erdos50.PrimeTailMarkov
  Erdos50.MertensLogSharpen
open scoped Nat

private lemma card_coprime_Icc_ge'' (K W : ℕ) (hW : 0 < W) :
    (K / W) * φ W ≤ ((Finset.Icc 1 K).filter (fun k => Nat.Coprime k W)).card := by
  set q := K / W
  let blk : ℕ → Finset ℕ := fun b =>
    ((Finset.range W).filter (fun r => Nat.Coprime r W)).image
      (fun r => b * W + (if r = 0 then W else r))
  have hsub : (Finset.range q).biUnion blk ⊆ (Finset.Icc 1 K).filter (fun k => Nat.Coprime k W) := by
    intro k hk
    rw [Finset.mem_biUnion] at hk
    rcases hk with ⟨b, hb, hk_blk⟩
    rw [Finset.mem_image] at hk_blk
    rcases hk_blk with ⟨r, hr, rfl⟩
    have hb_lt : b < q := Finset.mem_range.mp hb
    have hr_lt : r < W := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hr_cop : Nat.Coprime r W := (Finset.mem_filter.mp hr).2
    have hval_ge1 : 1 ≤ b * W + (if r = 0 then W else r) := by split_ifs <;> omega
    have hval_leK : b * W + (if r = 0 then W else r) ≤ K := by
      have h1 : (b + 1) * W ≤ q * W := Nat.mul_le_mul_right W hb_lt
      have h2 : q * W ≤ K := Nat.div_mul_le_self K W
      have h3 : (if r = 0 then W else r) ≤ W := by split_ifs <;> omega
      linarith
    have hcop_val : Nat.Coprime (b * W + (if r = 0 then W else r)) W := by
      split_ifs with hr0
      · subst hr0
        rw [show b * W + W = (b + 1) * W by ring]
        simp only [Nat.coprime_mul_iff_left, Nat.coprime_self] at *
        have hW1 : W = 1 := Nat.coprime_zero_left W |>.mp hr_cop
        subst hW1; simp
      · rw [add_comm, mul_comm b W, Nat.coprime_add_mul_left_left]
        exact hr_cop
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hval_ge1, hval_leK⟩, hcop_val⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range q : Set ℕ) blk := by
    intro b₁ _ b₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rcases Finset.mem_image.mp hk₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hk₂ with ⟨r₂, hr₂, heq⟩
    have hr₁_lt : r₁ < W := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have hr₂_lt : r₂ < W := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hlo1 : b₁ * W < b₁ * W + (if r₁ = 0 then W else r₁) := by split_ifs <;> omega
    have hhi1 : b₁ * W + (if r₁ = 0 then W else r₁) ≤ (b₁ + 1) * W := by
      rw [Nat.add_mul, one_mul]; split_ifs <;> omega
    have hlo2 : b₂ * W < b₂ * W + (if r₂ = 0 then W else r₂) := by split_ifs <;> omega
    have hhi2 : b₂ * W + (if r₂ = 0 then W else r₂) ≤ (b₂ + 1) * W := by
      rw [Nat.add_mul, one_mul]; split_ifs <;> omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (b₁ + 1) * W ≤ b₂ * W := Nat.mul_le_mul_right W hlt
      rw [Nat.add_mul, one_mul] at this
      linarith
    · have : (b₂ + 1) * W ≤ b₁ * W := Nat.mul_le_mul_right W hgt
      rw [Nat.add_mul, one_mul] at this
      linarith
  have hcard_blk : ∀ b, (blk b).card = φ W := by
    intro b
    rw [Finset.card_image_of_injOn]
    · rw [Nat.totient_eq_card_coprime]
      congr 1; ext r; simp [Nat.coprime_comm]
    · intro r₁ hr₁ r₂ hr₂ heq
      have hr₁_lt : r₁ < W := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have hr₂_lt : r₂ < W := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      dsimp only at heq
      split_ifs at heq with h1 h2 <;> omega
  calc q * φ W
      = ∑ _b ∈ Finset.range q, φ W := by simp [Finset.sum_const]
    _ = ∑ b ∈ Finset.range q, (blk b).card := Finset.sum_congr rfl (fun b _ => (hcard_blk b).symm)
    _ = ((Finset.range q).biUnion blk).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.Icc 1 K).filter (fun k => Nat.Coprime k W)).card := Finset.card_le_card hsub

/-- **Sharpened Parametric Logarithmic Tail Lower Bound at `x = 1` (Exponent `^2`)**. -/
theorem dist_one_sub_ge_mertens_sq_of_large {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {M : ℕ} (hM : 2 ≤ M) {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1)
    (hcond : 4 * Real.exp 3 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) * h) :
    Real.exp (-3) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) ≤ 1 - f (1 - h) := by
  set W := primorialUpTo M
  have hW_pos : 0 < W := by
    unfold W primorialUpTo
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have h1h_mem : 1 - h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hdens : HasDensity {n : ℕ | (φ n : ℝ) < (1 - h) * (n : ℝ)} (f (1 - h)) := hf (1 - h) h1h_mem
  set S_lt : Set ℕ := {n : ℕ | (φ n : ℝ) < (1 - h) * (n : ℝ)}
  set L : ℝ := Real.exp (-3) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2)
  have hmertens : 2 * L ≤ (φ W : ℝ) / (W : ℝ) := by
    have hlb := primorial_totient_mertens_sq_lb M
    have hL_eq : 2 * L = Real.exp (-3) / (2 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp [L]; ring
    rw [hL_eq]
    exact hlb
  have hMh_inv : 1 / ((M : ℝ) * h) ≤ L := by
    have hlog_pos : (0 : ℝ) < ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hexp_pos : (0 : ℝ) < Real.exp 3 := Real.exp_pos 3
    have hexp_neg : Real.exp (-3) = (Real.exp 3)⁻¹ := Real.exp_neg 3
    rw [div_le_iff₀ (by positivity)]
    calc 1 = Real.exp (-3) * Real.exp 3 := by rw [hexp_neg, inv_mul_cancel₀ hexp_pos.ne']
      _ ≤ (Real.exp (-3) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2)) * ((M : ℝ) * h) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith [Real.exp_pos (-3)]
  have h_event : ∀ b : ℕ, 2 ≤ b →
      ((b - 1) / W : ℕ) * (φ W : ℝ) / (b : ℝ) - 1 / ((M : ℝ) * h) ≤
        1 - partialDensity S_lt Set.univ b := by
    intro b hb
    set N := b - 1
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    set C := (Finset.Icc 1 N).filter (fun n => Nat.Coprime n W)
    set C_lt := C.filter (fun n => (φ n : ℝ) < (1 - h) * (n : ℝ))
    set C_ge := C.filter (fun n => ¬ (φ n : ℝ) < (1 - h) * (n : ℝ))
    have hC_ge_sub : (C_ge : Set ℕ) ⊆ (Set.univ \ S_lt) ∩ Set.Iio b := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn'.1).1
      exact ⟨⟨Set.mem_univ n, hn'.2⟩, by rw [Set.mem_Iio]; omega⟩
    have hcard_ge : (C_ge.card : ℝ) ≤ (b : ℝ) * (1 - partialDensity S_lt Set.univ b) := by
      rw [partialDensity_univ_eq]
      have hsub_lt : S_lt ∩ Set.Iio b ⊆ (Finset.range b : Set ℕ) := fun n hn => by
        rw [Finset.mem_coe, Finset.mem_range]; exact hn.2
      have hdisj_b : Disjoint (S_lt ∩ Set.Iio b) (C_ge : Set ℕ) := by
        rw [Set.disjoint_left]
        intro n hn1 hn2
        exact (Finset.mem_filter.mp hn2).2 hn1.1
      have hunion_sub : (S_lt ∩ Set.Iio b) ∪ (C_ge : Set ℕ) ⊆ (Finset.range b : Set ℕ) := by
        intro n hn
        rcases hn with h1 | h2
        · exact hsub_lt h1
        · rw [Finset.mem_coe, Finset.mem_range]
          exact (hC_ge_sub h2).2
      have hfin1 : (S_lt ∩ Set.Iio b).Finite := (Set.finite_Iio b).subset Set.inter_subset_right
      have hfin2 : (C_ge : Set ℕ).Finite := Finset.finite_toSet C_ge
      have hcard_union : (S_lt ∩ Set.Iio b).ncard + C_ge.card ≤ b := by
        have h1 := Set.ncard_union_eq hdisj_b hfin1 hfin2
        have h2 := Set.ncard_le_ncard hunion_sub (Finset.finite_toSet (Finset.range b))
        rw [Set.ncard_coe_finset, Finset.card_range] at h2
        rw [Set.ncard_coe_finset] at h1
        omega
      have hcard_unionR : ((S_lt ∩ Set.Iio b).ncard : ℝ) + (C_ge.card : ℝ) ≤ (b : ℝ) := by
        exact_mod_cast hcard_union
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hb_pos.ne']
      linarith
    have hC_lt_markov : (C_lt.card : ℝ) ≤ (N : ℝ) / ((M : ℝ) * h) := by
      have hsum_ge : h * (C_lt.card : ℝ) ≤ ∑ n ∈ C, (1 - (φ n : ℝ) / (n : ℝ)) := by
        have h1 : h * (C_lt.card : ℝ) = ∑ _n ∈ C_lt, h := by
          simp [Finset.sum_const, mul_comm]
        rw [h1]
        have h2 : ∑ _n ∈ C_lt, h ≤ ∑ n ∈ C_lt, (1 - (φ n : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn' := Finset.mem_filter.mp hn
          have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn'.1).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hlt : (φ n : ℝ) / (n : ℝ) < 1 - h := (div_lt_iff₀ hn_pos).mpr hn'.2
          linarith
        have h3 : ∑ n ∈ C_lt, (1 - (φ n : ℝ) / (n : ℝ)) ≤
            ∑ n ∈ C, (1 - (φ n : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => ?_
          have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hphi_le : (φ n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.totient_le n
          have : (φ n : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hphi_le
          linarith
        exact le_trans h2 h3
      have hmarkov := sum_one_sub_coprime_totient_le (M := M) (N := N) (by omega)
      have h4 : h * (C_lt.card : ℝ) ≤ (N : ℝ) / (M : ℝ) := le_trans hsum_ge hmarkov
      rw [le_div_iff₀ (by positivity)]
      calc (C_lt.card : ℝ) * ((M : ℝ) * h) = (M : ℝ) * (h * (C_lt.card : ℝ)) := by ring
        _ ≤ (M : ℝ) * ((N : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (N : ℝ) := mul_div_cancel₀ _ (by positivity)
    have hC_split : C.card = C_lt.card + C_ge.card :=
      (Finset.card_filter_add_card_filter_not (s := C) (p := fun n => (φ n : ℝ) < (1 - h) * (n : ℝ))).symm
    have hC_lb : ((N / W : ℕ) : ℝ) * (φ W : ℝ) ≤ (C.card : ℝ) := by
      exact_mod_cast card_coprime_Icc_ge'' N W hW_pos
    have hN_le_b : (N : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : N ≤ b)
    have hC_lt_b : (C_lt.card : ℝ) / (b : ℝ) ≤ 1 / ((M : ℝ) * h) := by
      rw [div_le_iff₀ hb_pos]
      calc (C_lt.card : ℝ) ≤ (N : ℝ) / ((M : ℝ) * h) := hC_lt_markov
        _ ≤ (b : ℝ) / ((M : ℝ) * h) := div_le_div_of_nonneg_right hN_le_b (by positivity)
        _ = (1 / ((M : ℝ) * h)) * (b : ℝ) := by ring
    have hC_splitR : (C.card : ℝ) = (C_lt.card : ℝ) + (C_ge.card : ℝ) := by exact_mod_cast hC_split
    have hdiv_ge : (C_ge.card : ℝ) / (b : ℝ) ≤ 1 - partialDensity S_lt Set.univ b :=
      (div_le_iff₀ hb_pos).mpr (by linarith [hcard_ge])
    calc ((N / W : ℕ) : ℝ) * (φ W : ℝ) / (b : ℝ) - 1 / ((M : ℝ) * h)
        ≤ (C.card : ℝ) / (b : ℝ) - (C_lt.card : ℝ) / (b : ℝ) := by gcongr
      _ = (C_ge.card : ℝ) / (b : ℝ) := by rw [hC_splitR]; ring
      _ ≤ 1 - partialDensity S_lt Set.univ b := hdiv_ge
  have hlim_lhs : Tendsto (fun b : ℕ => ((b - 1) / W : ℕ) * (φ W : ℝ) / (b : ℝ) - 1 / ((M : ℝ) * h))
      atTop (𝓝 ((φ W : ℝ) / (W : ℝ) - 1 / ((M : ℝ) * h))) := by
    have hq_tend : Tendsto (fun b : ℕ => (((b - 1) / W : ℕ) : ℝ) / (b : ℝ)) atTop (𝓝 (1 / (W : ℝ))) := by
      have h_lo : ∀ b : ℕ, 1 ≤ b → ((b : ℝ) - (W : ℝ) - 1) / ((W : ℝ) * (b : ℝ)) ≤
          (((b - 1) / W : ℕ) : ℝ) / (b : ℝ) := fun b hb => by
        have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
        have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
        have hdiv_nat : (b - 1) < ((b - 1) / W + 1) * W := by
          have := Nat.lt_div_mul_add hW_pos (a := b - 1)
          linarith [Nat.add_mul ((b - 1) / W) 1 W]
        have hdivR : (b : ℝ) - 1 < ((((b - 1) / W : ℕ) : ℝ) + 1) * (W : ℝ) := by
          have : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb, Nat.cast_one]
          rw [← this]
          exact_mod_cast hdiv_nat
        rw [div_le_div_iff₀ (by positivity) hb_pos]
        nlinarith
      have h_hi : ∀ b : ℕ, 1 ≤ b → (((b - 1) / W : ℕ) : ℝ) / (b : ℝ) ≤ 1 / (W : ℝ) := fun b hb => by
        have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
        have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
        have h1 : ((b - 1) / W) * W ≤ b := le_trans (Nat.div_mul_le_self (b - 1) W) (by omega)
        have h1R : (((b - 1) / W : ℕ) : ℝ) * (W : ℝ) ≤ (b : ℝ) := by exact_mod_cast h1
        rw [div_le_div_iff₀ hb_pos hW_posR]
        nlinarith
      have htend_lo : Tendsto (fun b : ℕ => ((b : ℝ) - (W : ℝ) - 1) / ((W : ℝ) * (b : ℝ)))
          atTop (𝓝 (1 / (W : ℝ))) := by
        have heq : ∀ b : ℕ, 1 ≤ b →
            ((b : ℝ) - (W : ℝ) - 1) / ((W : ℝ) * (b : ℝ)) =
              1 / (W : ℝ) - ((W : ℝ) + 1) / ((W : ℝ) * (b : ℝ)) := fun b hb => by
          have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
          have hW_ne : (W : ℝ) ≠ 0 := by exact_mod_cast hW_pos.ne'
          field_simp; ring
        have htend0 : Tendsto (fun b : ℕ => ((W : ℝ) + 1) / ((W : ℝ) * (b : ℝ))) atTop (𝓝 0) := by
          have hmul : Tendsto (fun b : ℕ => (W : ℝ) * (b : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.const_mul_atTop (by exact_mod_cast hW_pos)
          exact tendsto_const_nhds.div_atTop hmul
        refine Tendsto.congr' (eventually_ge_atTop 1 |>.mono fun b hb => (heq b hb).symm) ?_
        simpa only [sub_zero] using tendsto_const_nhds.sub htend0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds
        (eventually_ge_atTop 1 |>.mono h_lo) (eventually_ge_atTop 1 |>.mono h_hi)
    have hmul := hq_tend.mul_const (φ W : ℝ)
    have heq_fn : (fun b : ℕ => (((b - 1) / W : ℕ) : ℝ) / (b : ℝ) * (φ W : ℝ) - 1 / ((M : ℝ) * h)) =
        (fun b : ℕ => ((b - 1) / W : ℕ) * (φ W : ℝ) / (b : ℝ) - 1 / ((M : ℝ) * h)) := by
      ext b; ring
    rw [← heq_fn]
    have hlim_eq : (1 / (W : ℝ)) * (φ W : ℝ) - 1 / ((M : ℝ) * h) =
        (φ W : ℝ) / (W : ℝ) - 1 / ((M : ℝ) * h) := by ring
    rw [← hlim_eq]
    exact hmul.sub_const _
  have hlim_rhs : Tendsto (fun b : ℕ => 1 - partialDensity S_lt Set.univ b) atTop (𝓝 (1 - f (1 - h))) :=
    tendsto_const_nhds.sub hdens
  have hle_lim : (φ W : ℝ) / (W : ℝ) - 1 / ((M : ℝ) * h) ≤ 1 - f (1 - h) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (eventually_ge_atTop 2 |>.mono h_event)
  linarith

private lemma sq_le_two_mul_two_pow (t : ℕ) : t ^ 2 ≤ 2 * 2 ^ t := by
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

private lemma nat_cast_two_pow' (n : ℕ) : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by
  push_cast; rfl

/-- **Sharpened Logarithmic Tail Lower Bound at `x = 1` (Exponent `^2`)**:
For EVERY `0 < h ≤ 1 / 2`,
`Real.exp (-3) / (4 * (33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2))^2) ≤ 1 - f (1 - h)`. -/
theorem dist_one_sub_ge_inv_log_sq {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1 / 2) :
    Real.exp (-3) / (4 * ((33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 2) ≤
      1 - f (1 - h) := by
  set K : ℕ := Nat.ceil (1 / h) + 2
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = 2 ^ 30 * K ^ 2 := ⟨2 ^ 30 * K ^ 2, rfl⟩
  have hK2 : 2 ≤ K := by omega
  have hK2_pos : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K (by omega)
  have hM2 : 2 ≤ M := by
    rw [hM_def]
    have hC2 : 2 ≤ 2 ^ 30 := by norm_num
    exact le_trans hC2 (Nat.le_mul_of_pos_right (2 ^ 30) hK2_pos)
  have hlogM : Nat.log 2 M ≤ 32 + 2 * Nat.log 2 K := by
    have hK_lt : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
    have hM_lt : M < 2 ^ ((32 + 2 * Nat.log 2 K) + 1) := by
      have hKsq : K ^ 2 < (2 ^ (Nat.log 2 K + 1)) ^ 2 := Nat.pow_lt_pow_left hK_lt (by omega)
      calc M = 2 ^ 30 * K ^ 2 := hM_def
        _ < 2 ^ 30 * (2 ^ (Nat.log 2 K + 1)) ^ 2 := Nat.mul_lt_mul_of_pos_left hKsq (by positivity)
        _ = 2 ^ (32 + 2 * Nat.log 2 K) := by ring
        _ < 2 ^ ((32 + 2 * Nat.log 2 K) + 1) := by
            rw [pow_succ]; exact lt_mul_of_one_lt_right (by positivity) (by norm_num)
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) hM_lt)
  have hlogM1 : Nat.log 2 M + 1 ≤ 33 + 2 * Nat.log 2 K := by omega
  have hpow2_bound : (Nat.log 2 M + 1) ^ 2 ≤ 2 ^ 12 * K := by
    have h1 : (Nat.log 2 M + 1) ^ 2 ≤ (33 + 2 * Nat.log 2 K) ^ 2 :=
      Nat.pow_le_pow_left hlogM1 2
    have hsum_sq : ∀ a b : ℕ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by nlinarith [sq_nonneg (a - b : ℤ)]
    have h2 : (33 + 2 * Nat.log 2 K) ^ 2 ≤ 2 * (33 ^ 2 + (2 * Nat.log 2 K) ^ 2) :=
      hsum_sq 33 (2 * Nat.log 2 K)
    have h3 : (2 * Nat.log 2 K) ^ 2 = 4 * (Nat.log 2 K) ^ 2 := by ring
    have h4 : (Nat.log 2 K) ^ 2 ≤ 2 * 2 ^ (Nat.log 2 K) := sq_le_two_mul_two_pow _
    have h5 : 2 ^ (Nat.log 2 K) ≤ K := Nat.pow_log_le_self 2 (by omega)
    have h6 : 2 * (33 ^ 2 + 4 * (2 * K)) ≤ 2 ^ 12 * K := by
      have h33 : 2 * 33 ^ 2 ≤ 2 ^ 11 * 2 := by norm_num
      have h12 : 2 ^ 12 = 4096 := by norm_num
      have h11 : 2 ^ 11 = 2048 := by norm_num
      omega
    calc (Nat.log 2 M + 1) ^ 2 ≤ (33 + 2 * Nat.log 2 K) ^ 2 := h1
      _ ≤ 2 * (33 ^ 2 + (2 * Nat.log 2 K) ^ 2) := h2
      _ = 2 * (33 ^ 2 + 4 * (Nat.log 2 K) ^ 2) := by rw [h3]
      _ ≤ 2 * (33 ^ 2 + 4 * (2 * K)) := by
          have : (Nat.log 2 K) ^ 2 ≤ 2 * K := le_trans h4 (Nat.mul_le_mul_left 2 h5)
          gcongr
      _ ≤ 2 ^ 12 * K := h6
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
  have hKh : (1 : ℝ) ≤ (K : ℝ) * h := by
    have hceil : 1 / h ≤ (Nat.ceil (1 / h) : ℝ) := Nat.le_ceil (1 / h)
    have hleK : (Nat.ceil (1 / h) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / h) ≤ K)
    exact (div_le_iff₀ hh_pos).mp (le_trans hceil hleK)
  have hcond : 4 * Real.exp 3 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) * h := by
    have hpow2R : ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ 12 * (K : ℝ) := by exact_mod_cast hpow2_bound
    have hM_eq : (M : ℝ) = (2 : ℝ) ^ 30 * (K : ℝ) ^ 2 := by
      rw [hM_def, Nat.cast_mul, nat_cast_two_pow', Nat.cast_pow]
    have hcoef : (4 : ℝ) * 64 * (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 30 := by norm_num
    calc 4 * Real.exp 3 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2
        ≤ 4 * 64 * ((2 : ℝ) ^ 12 * (K : ℝ)) := by gcongr
      _ = (4 * 64 * (2 : ℝ) ^ 12) * (K : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ 30 * (K : ℝ) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ (2 : ℝ) ^ 30 * (K : ℝ) * ((K : ℝ) * h) := le_mul_of_one_le_right (by positivity) hKh
      _ = (M : ℝ) * h := by rw [hM_eq]; ring
  have hbase := dist_one_sub_ge_mertens_sq_of_large hf hM2 hh_pos (by linarith) hcond
  have hden_le : ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 ≤
      ((33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_le_pow_left hlogM1 2
  have hden_pos : (0 : ℝ) < 4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hfrac : Real.exp (-3) / (4 * ((33 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 2) ≤
      Real.exp (-3) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_left (Real.exp_pos (-3)).le hden_pos
    gcongr
  exact le_trans hfrac hbase

end Erdos50.SharpenedBoundaryTail
