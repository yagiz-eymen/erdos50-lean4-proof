import proofs.boundary_continuity
import proofs.multi_totient_lower_bound

/-!
# Erdős Problem #50: Markov Prime-Tail Bound & Two-Sided Logarithmic Asymptotic at `x = 1`

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`):
1. `one_sub_totient_div_le_sum`: For every `r ≥ 1`,
   `1 - (φ r : ℝ) / r ≤ ∑ p ∈ r.primeFactors, 1 / (p : ℝ)`.
2. `sum_inv_sq_Icc_le`: Telescoping bound
   `∑ k ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (M : ℝ)` for `1 ≤ M`.
3. `sum_one_sub_coprime_totient_le`: Markov prime-tail bound over `W_M`-coprime integers:
   `∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n (primorialUpTo M)), (1 - (φ n : ℝ) / n) ≤ N / M`.
4. `dist_one_sub_ge_mertens_of_large`: For `M ≥ 2` and `h > 0` with
   `4 * Real.exp 6 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 ≤ (M : ℝ) * h` and `h ≤ 1`:
   `Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6) ≤ 1 - f (1 - h)`.
5. `dist_one_sub_ge_inv_log_pow`: Explicit two-sided logarithmic tail lower bound at `x = 1`
   for EVERY `0 < h ≤ 1 / 2`:
   `Real.exp (-6) / (4 * ((65 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 6) ≤ 1 - f (1 - h)`,
   complementing the upper bound `dist_one_sub_le_inv_log` in `proofs/boundary_continuity.lean`.
-/

namespace Erdos50.PrimeTailMarkov

open Filter Set Finset Topology Erdos50 Erdos50.Comeager Erdos50.StrictMonoAndAtoms
  Erdos50.MertensExponent Erdos50.BoundaryContinuity
open scoped Nat

/-! ## 1. Prime-Reciprocal Tail Bound & Telescoping Sum -/

private lemma totient_div_eq_prod_primeFactors {k : ℕ} (hk : 0 < k) :
    (φ k : ℝ) / (k : ℝ) = ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hR := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors k)
  rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR
  rw [hR, mul_div_cancel_left₀ _ hk_ne]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  push_cast; field_simp

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := h1 x (Finset.mem_insert_self x s)
    have hih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
                   (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

/-- For every `r ≥ 1`, `1 - φ(r)/r ≤ ∑_{p ∣ r prime} 1/p`. -/
theorem one_sub_totient_div_le_sum {r : ℕ} (hr : 1 ≤ r) :
    1 - (φ r : ℝ) / (r : ℝ) ≤ ∑ p ∈ r.primeFactors, 1 / (p : ℝ) := by
  rw [totient_div_eq_prod_primeFactors hr]
  have h0 : ∀ p ∈ r.primeFactors, (0 : ℝ) ≤ 1 / (p : ℝ) := fun p _ => by positivity
  have h1 : ∀ p ∈ r.primeFactors, 1 / (p : ℝ) ≤ 1 := fun p hp => by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    exact div_le_one_of_le₀ hp1 (by positivity)
  linarith [one_sub_sum_le_prod_one_sub r.primeFactors (fun p => 1 / (p : ℝ)) h0 h1]

/-- Elementary telescoping bound: `∑_{k = M + 1}^N 1 / k^2 ≤ 1 / M` for `M ≥ 1`. -/
theorem sum_inv_sq_Icc_le (M N : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  have hterm : ∀ k ∈ Finset.Icc (M + 1) N,
      (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hk_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hk_eq]
    have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    rw [le_sub_iff_add_le, div_add_div _ _ (by positivity) hk_pos.ne',
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum_le : ∑ k ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Icc (M + 1) N, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
    Finset.sum_le_sum hterm
  refine le_trans hsum_le ?_
  by_cases hMN : N < M + 1
  · have hemp : Finset.Icc (M + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hle : M + 1 ≤ N := by omega
    have hIco : Finset.Icc (M + 1) N = Finset.Ico (M + 1) (N + 1) := rfl
    rw [hIco]
    have htel : ∀ a b : ℕ, a ≤ b →
        ∑ k ∈ Finset.Ico a b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
          if a = b then 0 else 1 / ((a - 1 : ℕ) : ℝ) - 1 / ((b - 1 : ℕ) : ℝ) := by
      intro a b hab
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; simp
      | succ b ih =>
        by_cases heq : a = b + 1
        · subst heq; simp
        · have hab' : a ≤ b := by omega
          rw [Finset.sum_Ico_succ_top hab', ih hab']
          by_cases heq' : a = b
          · subst heq'; simp [heq]
          · simp only [heq', ↓reduceIte, heq, Nat.add_sub_cancel]
            ring
    rw [htel (M + 1) (N + 1) (by omega)]
    have hne : M + 1 ≠ N + 1 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    have hN_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

/-! ## 2. Markov Prime-Tail Bound on `W_M`-Coprime Integers -/

/-- Markov prime-tail bound: among all `n ∈ [1, N]` coprime to `primorialUpTo M`,
`∑ (1 - φ(n)/n) ≤ N / M`. -/
theorem sum_one_sub_coprime_totient_le {M N : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n (primorialUpTo M)),
      (1 - (φ n : ℝ) / (n : ℝ)) ≤ (N : ℝ) / (M : ℝ) := by
  set S := (Finset.Icc 1 N).filter (fun n => Nat.Coprime n (primorialUpTo M))
  have hle1 : ∑ n ∈ S, (1 - (φ n : ℝ) / (n : ℝ)) ≤
      ∑ n ∈ S, ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    exact one_sub_totient_div_le_sum hn1
  set P := (Finset.Icc (M + 1) N).filter Nat.Prime
  have hsub_pf : ∀ n ∈ S, n.primeFactors ⊆ P := fun n hn p hp => by
    have hn_mem := Finset.mem_filter.mp hn
    have hn_Icc := Finset.mem_Icc.mp hn_mem.1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp_le_N : p ≤ N := le_trans (Nat.le_of_dvd (by omega) hp_dvd) hn_Icc.2
    have hp_gt_M : M < p := by
      by_contra hleM
      have hpW : p ∣ primorialUpTo M :=
        Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, by omega⟩, hp_prime⟩)
      have hpgcd : p ∣ Nat.gcd n (primorialUpTo M) := Nat.dvd_gcd hp_dvd hpW
      rw [hn_mem.2.gcd_eq_one] at hpgcd
      exact hp_prime.not_dvd_one hpgcd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le_N⟩, hp_prime⟩
  have hle2 : ∑ n ∈ S, ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) ≤
      ∑ n ∈ S, ∑ p ∈ P, (if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) := by
    refine Finset.sum_le_sum fun n hn => ?_
    rw [← Finset.sum_filter]
    have hsub' : n.primeFactors ⊆ P.filter (fun p => p ∣ n) := fun p hp =>
      Finset.mem_filter.mpr ⟨hsub_pf n hn hp, Nat.dvd_of_mem_primeFactors hp⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => by positivity)
  have hswap : ∑ n ∈ S, ∑ p ∈ P, (if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) =
      ∑ p ∈ P, ∑ n ∈ S, (if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) := Finset.sum_comm
  have hle3 : ∑ p ∈ P, ∑ n ∈ S, (if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) ≤
      ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard_dvd : (S.filter (fun n => p ∣ n)).card ≤ N / p := by
      have hsub_mult : S.filter (fun n => p ∣ n) ⊆
          (Finset.Icc 1 (N / p)).image (fun k => p * k) := by
        intro n hn
        have hnS := (Finset.mem_filter.mp hn).1
        have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hn).2
        refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0
          have hk_eq : k = 0 := by omega
          rw [hk_eq, mul_zero] at hn_Icc
          omega
        · exact Nat.le_div_iff_mul_le hp_prime.pos |>.mpr (by linarith [hn_Icc.2])
      exact le_trans (Finset.card_le_card hsub_mult) (le_trans Finset.card_image_le (by simp))
    have hcardR : ((S.filter (fun n => p ∣ n)).card : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
      have h1 : ((S.filter (fun n => p ∣ n)).card : ℝ) ≤ ((N / p : ℕ) : ℝ) := by exact_mod_cast hcard_dvd
      have h2 : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        exact_mod_cast Nat.div_mul_le_self N p
      exact le_trans h1 h2
    calc ((S.filter (fun n => p ∣ n)).card : ℝ) * ((1 : ℝ) / (p : ℝ))
        ≤ ((N : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (N : ℝ) / (p : ℝ) ^ 2 := by ring
  have hle4 : ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ 2 ≤ (N : ℝ) / (M : ℝ) := by
    have hfactor : ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ 2 =
        (N : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hfactor]
    have hsub_P : P ⊆ Finset.Icc (M + 1) N := Finset.filter_subset _ _
    have hsum_P : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_P (fun _ _ _ => by positivity)
    calc (N : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ (N : ℝ) * ∑ k ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_P (Nat.cast_nonneg N)
      _ ≤ (N : ℝ) * (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le M N hM) (Nat.cast_nonneg N)
      _ = (N : ℝ) / (M : ℝ) := by ring
  linarith

/-! ## 3. Quantitative Logarithmic Tail Lower Bound at `x = 1` -/

private lemma card_coprime_Icc_ge' (K W : ℕ) (hW : 0 < W) :
    (K / W) * φ W ≤ ((Finset.Icc 1 K).filter (fun k => Nat.Coprime k W)).card := by
  set q := K / W
  let blk : ℕ → Finset ℕ := fun b =>
    ((Finset.range W).filter (fun r => Nat.Coprime r W)).image (fun r => b * W + (if r = 0 then W else r))
  have hsub : (Finset.range q).biUnion blk ⊆ (Finset.Icc 1 K).filter (fun k => Nat.Coprime k W) := by
    intro k hk
    rw [Finset.mem_biUnion] at hk
    rcases hk with ⟨b, hb, hk_blk⟩
    rw [Finset.mem_image] at hk_blk
    rcases hk_blk with ⟨r, hr, rfl⟩
    have hb_lt : b < q := Finset.mem_range.mp hb
    have hr_lt : r < W := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hr_cop : Nat.Coprime r W := (Finset.mem_filter.mp hr).2
    have hval_ge1 : 1 ≤ b * W + (if r = 0 then W else r) := by
      split_ifs <;> omega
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
    have hhi1 : b₁ * W + (if r₁ = 0 then W else r₁) ≤ (b₁ + 1) * W := by split_ifs <;> omega
    have hlo2 : b₂ * W < b₂ * W + (if r₂ = 0 then W else r₂) := by split_ifs <;> omega
    have hhi2 : b₂ * W + (if r₂ = 0 then W else r₂) ≤ (b₂ + 1) * W := by split_ifs <;> omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (b₁ + 1) * W ≤ b₂ * W := Nat.mul_le_mul_right W hlt
      omega
    · have : (b₂ + 1) * W ≤ b₁ * W := Nat.mul_le_mul_right W hgt
      omega
  have hcard_blk : ∀ b, (blk b).card = φ W := by
    intro b
    rw [Finset.card_image_of_injOn]
    · rw [Nat.totient_eq_card_coprime]
      congr 1; ext r; simp [Nat.coprime_comm]
    · intro r₁ hr₁ r₂ hr₂ heq
      have hr₁_lt : r₁ < W := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have hr₂_lt : r₂ < W := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      dsimp only at heq
      split_ifs at heq with h1 h2
      · omega
      · exfalso; have : W = r₂ := by omega; omega
      · exfalso; have : r₁ = W := by omega; omega
      · omega
  calc q * φ W
      = ∑ _b ∈ Finset.range q, φ W := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ b ∈ Finset.range q, (blk b).card := Finset.sum_congr rfl (fun b _ => (hcard_blk b).symm)
    _ = ((Finset.range q).biUnion blk).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.Icc 1 K).filter (fun k => Nat.Coprime k W)).card := Finset.card_le_card hsub

/-- **Parametric Logarithmic Tail Lower Bound at `x = 1`**:
For any `M ≥ 2` and `0 < h ≤ 1` satisfying `4 * exp(6) * (log₂ M + 1)^6 ≤ M * h`,
`exp(-6) / (4 * (log₂ M + 1)^6) ≤ 1 - f (1 - h)`. -/
theorem dist_one_sub_ge_mertens_of_large {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {M : ℕ} (hM : 2 ≤ M) {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1)
    (hcond : 4 * Real.exp 6 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 ≤ (M : ℝ) * h) :
    Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6) ≤ 1 - f (1 - h) := by
  set W := primorialUpTo M
  have hW_pos : 0 < W := by
    unfold W primorialUpTo
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have h1h_mem : 1 - h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hdens : HasDensity {n : ℕ | (φ n : ℝ) < (1 - h) * (n : ℝ)} (f (1 - h)) := hf (1 - h) h1h_mem
  set S_lt : Set ℕ := {n : ℕ | (φ n : ℝ) < (1 - h) * (n : ℝ)}
  set L : ℝ := Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)
  have hmertens : 2 * L ≤ (φ W : ℝ) / (W : ℝ) := by
    have hlb := primorial_totient_mertens_lb M
    have hL_eq : 2 * L = Real.exp (-6) / (2 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6) := by
      dsimp [L]; ring
    rw [hL_eq]
    exact hlb
  have hMh_inv : 1 / ((M : ℝ) * h) ≤ L := by
    have hlog_pos : (0 : ℝ) < ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 := by positivity
    have hexp_pos : (0 : ℝ) < Real.exp 6 := Real.exp_pos 6
    have hexp_neg : Real.exp (-6) = (Real.exp 6)⁻¹ := Real.exp_neg 6
    rw [div_le_iff₀ (by positivity)]
    calc 1 = Real.exp (-6) * Real.exp 6 := by rw [hexp_neg, inv_mul_cancel₀ hexp_pos.ne']
      _ ≤ (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) * ((M : ℝ) * h) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith [Real.exp_pos (-6)]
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
      have hsum_ge : h * (C_lt.card : ℝ) ≤
          ∑ n ∈ C, (1 - (φ n : ℝ) / (n : ℝ)) := by
        have h1 : h * (C_lt.card : ℝ) = ∑ _n ∈ C_lt, h := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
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
    have hC_split : C.card = C_lt.card + C_ge.card := by
      have := Finset.card_filter_add_card_filter_not (s := C) (p := fun n => (φ n : ℝ) < (1 - h) * (n : ℝ))
      exact this.symm
    have hC_lb : ((N / W : ℕ) : ℝ) * (φ W : ℝ) ≤ (C.card : ℝ) := by
      exact_mod_cast card_coprime_Icc_ge' N W hW_pos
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
        ≤ (C.card : ℝ) / (b : ℝ) - (C_lt.card : ℝ) / (b : ℝ) := by
          gcongr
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

private lemma pow6_le_2048_mul_two_pow (t : ℕ) : t ^ 6 ≤ 2048 * 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    by_cases ht : t < 9
    · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · have ht9 : 9 ≤ t := by omega
      have h1 : 15 * t ^ 4 ≤ 2 * t ^ 5 := by
        have : 15 ≤ 2 * t := by omega
        calc 15 * t ^ 4 ≤ (2 * t) * t ^ 4 := Nat.mul_le_mul_right _ this
          _ = 2 * t ^ 5 := by ring
      have h2 : 20 * t ^ 3 ≤ t ^ 5 := by
        have : 20 ≤ t ^ 2 := by nlinarith
        calc 20 * t ^ 3 ≤ t ^ 2 * t ^ 3 := Nat.mul_le_mul_right _ this
          _ = t ^ 5 := by ring
      have h3 : 15 * t ^ 2 + 6 * t + 1 ≤ t ^ 5 := by
        have ha : 15 * t ^ 2 + 6 * t + 1 ≤ 20 * t ^ 2 := by nlinarith
        have hb : 20 ≤ t ^ 3 := by nlinarith
        have hc : 20 * t ^ 2 ≤ t ^ 5 := by
          calc 20 * t ^ 2 ≤ t ^ 3 * t ^ 2 := Nat.mul_le_mul_right _ hb
            _ = t ^ 5 := by ring
        omega
      have hstep : (t + 1) ^ 6 ≤ 2 * t ^ 6 := by
        have ht6 : 9 * t ^ 5 ≤ t ^ 6 := by
          calc 9 * t ^ 5 ≤ t * t ^ 5 := Nat.mul_le_mul_right _ ht9
            _ = t ^ 6 := by ring
        linarith [show (t + 1) ^ 6 = t ^ 6 + 6 * t ^ 5 + 15 * t ^ 4 + 20 * t ^ 3 + 15 * t ^ 2 + 6 * t + 1 by ring]
      calc (t + 1) ^ 6 ≤ 2 * t ^ 6 := hstep
        _ ≤ 2 * (2048 * 2 ^ t) := Nat.mul_le_mul_left 2 ih
        _ = 2048 * 2 ^ (t + 1) := by ring

/-- **Explicit Two-Sided Logarithmic Tail Lower Bound at `x = 1`**:
For EVERY `0 < h ≤ 1 / 2`,
`exp(-6) / (4 * (78 + 2 * log₂(⌈1/h⌉ + 2))^6) ≤ 1 - f (1 - h)`,
complementing `dist_one_sub_le_inv_log` in `proofs/boundary_continuity.lean`. -/
theorem dist_one_sub_ge_inv_log_pow {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1 / 2) :
    Real.exp (-6) / (4 * ((78 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 6) ≤
      1 - f (1 - h) := by
  set K : ℕ := Nat.ceil (1 / h) + 2
  set C75 : ℕ := 2 ^ 75
  set M : ℕ := C75 * K ^ 2
  have hK2 : 2 ≤ K := by omega
  have hC75_pos : 0 < C75 := by positivity
  have hK2_pos : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K (by omega)
  have hM2 : 2 ≤ M := by
    have hC2 : 2 ≤ C75 := by dsimp [C75]; norm_num
    exact le_trans hC2 (Nat.le_mul_of_pos_right C75 hK2_pos)
  have hlogM : Nat.log 2 M ≤ 77 + 2 * Nat.log 2 K := by
    have hK_lt : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
    have hM_lt : M < 2 ^ ((77 + 2 * Nat.log 2 K) + 1) := by
      have hKsq : K ^ 2 < (2 ^ (Nat.log 2 K + 1)) ^ 2 := Nat.pow_lt_pow_left hK_lt (by omega)
      calc M = 2 ^ 75 * K ^ 2 := rfl
        _ < 2 ^ 75 * (2 ^ (Nat.log 2 K + 1)) ^ 2 := Nat.mul_lt_mul_of_pos_left hKsq (by positivity)
        _ = 2 ^ (77 + 2 * Nat.log 2 K) := by ring
        _ < 2 ^ ((77 + 2 * Nat.log 2 K) + 1) := by
            rw [pow_succ]; exact lt_mul_of_one_lt_right (by positivity) (by norm_num)
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) hM_lt)
  have hlogM1 : Nat.log 2 M + 1 ≤ 78 + 2 * Nat.log 2 K := by omega
  have hpow6_bound : (Nat.log 2 M + 1) ^ 6 ≤ 2 ^ 60 * K := by
    have h1 : (Nat.log 2 M + 1) ^ 6 ≤ (78 + 2 * Nat.log 2 K) ^ 6 :=
      Nat.pow_le_pow_left hlogM1 6
    have hsum_pow6 : ∀ a b : ℕ, (a + b) ^ 6 ≤ 64 * (a ^ 6 + b ^ 6) := fun a b => by
      rcases le_total a b with hab | hba
      · have hle : a + b ≤ 2 * b := by omega
        calc (a + b) ^ 6 ≤ (2 * b) ^ 6 := Nat.pow_le_pow_left hle 6
          _ = 64 * b ^ 6 := by ring
          _ ≤ 64 * (a ^ 6 + b ^ 6) := by omega
      · have hle : a + b ≤ 2 * a := by omega
        calc (a + b) ^ 6 ≤ (2 * a) ^ 6 := Nat.pow_le_pow_left hle 6
          _ = 64 * a ^ 6 := by ring
          _ ≤ 64 * (a ^ 6 + b ^ 6) := by omega
    have h2 : (78 + 2 * Nat.log 2 K) ^ 6 ≤ 64 * (78 ^ 6 + (2 * Nat.log 2 K) ^ 6) :=
      hsum_pow6 78 (2 * Nat.log 2 K)
    have h3 : (2 * Nat.log 2 K) ^ 6 = 64 * (Nat.log 2 K) ^ 6 := by ring
    have h4 : (Nat.log 2 K) ^ 6 ≤ 2048 * 2 ^ (Nat.log 2 K) := pow6_le_2048_mul_two_pow _
    have h5 : 2 ^ (Nat.log 2 K) ≤ K := Nat.pow_log_le_self 2 (by omega)
    have h6 : 64 * (78 ^ 6 + 64 * (2048 * K)) ≤ 2 ^ 60 * K := by
      have h78 : 64 * 78 ^ 6 ≤ 2 ^ 59 * K := by
        have hnum : 64 * 78 ^ 6 ≤ 2 ^ 59 * 2 := by norm_num
        exact le_trans hnum (Nat.mul_le_mul_left _ hK2)
      have hlin : 64 * (64 * (2048 * K)) ≤ 2 ^ 59 * K := by
        have hnum : 64 * (64 * 2048) ≤ 2 ^ 59 := by norm_num
        calc 64 * (64 * (2048 * K)) = (64 * (64 * 2048)) * K := by ring
          _ ≤ 2 ^ 59 * K := Nat.mul_le_mul_right K hnum
      calc 64 * (78 ^ 6 + 64 * (2048 * K)) = 64 * 78 ^ 6 + 64 * (64 * (2048 * K)) := by ring
        _ ≤ 2 ^ 59 * K + 2 ^ 59 * K := Nat.add_le_add h78 hlin
        _ = 2 ^ 60 * K := by ring
    calc (Nat.log 2 M + 1) ^ 6 ≤ (78 + 2 * Nat.log 2 K) ^ 6 := h1
      _ ≤ 64 * (78 ^ 6 + (2 * Nat.log 2 K) ^ 6) := h2
      _ = 64 * (78 ^ 6 + 64 * (Nat.log 2 K) ^ 6) := by rw [h3]
      _ ≤ 64 * (78 ^ 6 + 64 * (2048 * K)) := by
          have : (Nat.log 2 K) ^ 6 ≤ 2048 * K := le_trans h4 (Nat.mul_le_mul_left 2048 h5)
          gcongr
      _ ≤ 2 ^ 60 * K := h6
  have hexp6 : Real.exp 6 ≤ 4096 := by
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
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    have : (Real.exp 1) ^ 6 ≤ (4 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 6
    linarith [show (4 : ℝ) ^ 6 = 4096 by norm_num]
  have hKh : (1 : ℝ) ≤ (K : ℝ) * h := by
    have hceil : 1 / h ≤ (Nat.ceil (1 / h) : ℝ) := Nat.le_ceil (1 / h)
    have hleK : (Nat.ceil (1 / h) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / h) ≤ K)
    have h1 : 1 / h ≤ (K : ℝ) := le_trans hceil hleK
    exact (div_le_iff₀ hh_pos).mp h1
  have hcond : 4 * Real.exp 6 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 ≤ (M : ℝ) * h := by
    have hpow6R : ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 ≤ (2 : ℝ) ^ 60 * (K : ℝ) := by exact_mod_cast hpow6_bound
    have hM_eq : (M : ℝ) = (C75 : ℝ) * (K : ℝ) ^ 2 := by push_cast [M]; ring
    have hC75_eq : (C75 : ℝ) = (2 : ℝ) ^ 75 := by push_cast [C75]; rfl
    have hcoef : (4 : ℝ) * 4096 * (2 : ℝ) ^ 60 ≤ (C75 : ℝ) := by
      rw [hC75_eq, show (4 : ℝ) * 4096 = (2 : ℝ) ^ 14 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc 4 * Real.exp 6 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6
        ≤ 4 * 4096 * ((2 : ℝ) ^ 60 * (K : ℝ)) := by gcongr
      _ = (4 * 4096 * (2 : ℝ) ^ 60) * (K : ℝ) := by ring
      _ ≤ (C75 : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ (C75 : ℝ) * (K : ℝ) * ((K : ℝ) * h) :=
          le_mul_of_one_le_right (by positivity) hKh
      _ = (M : ℝ) * h := by rw [hM_eq]; ring
  have hbase := dist_one_sub_ge_mertens_of_large hf hM2 hh_pos (by linarith) hcond
  have hden_le : ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 ≤
      ((78 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 6 := by
    exact_mod_cast Nat.pow_le_pow_left hlogM1 6
  have hden_pos : (0 : ℝ) < 4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 := by positivity
  have hfrac : Real.exp (-6) / (4 * ((78 + 2 * Nat.log 2 (Nat.ceil (1 / h) + 2) : ℕ) : ℝ) ^ 6) ≤
      Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6) := by
    apply div_le_div_of_nonneg_left (Real.exp_pos (-6)).le hden_pos
    gcongr
  exact le_trans hfrac hbase

end Erdos50.PrimeTailMarkov
