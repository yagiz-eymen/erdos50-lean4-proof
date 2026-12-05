import proofs.mertens_exponent

/-!
# Erdős Problem #50: Multi-Totient Collective Mass Lower Bound

Breaks past the single-totient approximation barrier by summing over an **arbitrary finite set**
`T : Finset ℕ` of `M`-smooth integers whose totient ratios lie in `(x - h/2, x]`, with
0 `sorry`, 0 `admit`, 0 `axiom`, and 0 `native_decide`.

## Main Unconditional Results
1. `smooth_coprime_mul_eq_iff`: Unique factorization separation between `M`-smooth integers `m`
   and integers `k` coprime to `primorialUpTo M`: `m₁ * k₁ = m₂ * k₂ → m₁ = m₂ ∧ k₁ = k₂`.
2. `dist_left_increment_multi_totient_primorial`: For ANY `x ∈ (0, 1]`, `0 < h < x`, `M ≥ 2`
   with `4 * x / h ≤ M`, and ANY finite set `T` of positive `M`-smooth integers with
   `∀ m ∈ T, x - h / 2 < φ(m) / m ∧ φ(m) / m ≤ x`:
   `(∑ m ∈ T, 1 / (m : ℝ)) * ((φ (primorialUpTo M) : ℝ) / (2 * (primorialUpTo M : ℝ))) ≤ f x - f (x - h)`.
3. `dist_left_increment_multi_totient_mertens`: Combining with `primorial_totient_mertens_lb`:
   `(∑ m ∈ T, 1 / (m : ℝ)) * (Real.exp (-6) / (4 * (Nat.log 2 M + 1) ^ 6)) ≤ f x - f (x - h)`.
4. `erdos_50_not_deriv_of_collective_mass`: Even at **badly-approximable irrationals** where no
   single `m` approximates `x` well, if the collective harmonic weight of `M`-smooth totients
   in `(x - h/2, x]` beats `h * (Nat.log 2 M + 1)^6`, `f` has **NO finite derivative** at `x`.
-/

namespace Erdos50.MultiTotient

open Filter Set Finset Topology Erdos50 Erdos50.MertensExponent
open scoped Nat

/-! ## 1. Unique Separation of `M`-Smooth Part and `W_M`-Coprime Part -/

private lemma coprime_of_smooth_coprime_primorial {M m k : ℕ} (hm : 1 ≤ m)
    (hsmooth : ∀ p ∈ m.primeFactors, p ≤ M) (hcop : Nat.Coprime k (primorialUpTo M)) :
    Nat.Coprime m k := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hpm : p ∣ m := dvd_trans hpdvd (Nat.gcd_dvd_left m k)
  have hpk : p ∣ k := dvd_trans hpdvd (Nat.gcd_dvd_right m k)
  have hp_le_M : p ≤ M := hsmooth p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
  have hpW : p ∣ primorialUpTo M :=
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hp_le_M⟩, hp⟩)
  have hpgcd : p ∣ Nat.gcd k (primorialUpTo M) := Nat.dvd_gcd hpk hpW
  rw [hcop.gcd_eq_one] at hpgcd
  exact hp.not_dvd_one hpgcd

/-- Unique factorization separation: if `m₁, m₂ ≥ 1` are `M`-smooth and `k₁, k₂` are coprime to
`primorialUpTo M`, then `m₁ * k₁ = m₂ * k₂` forces `m₁ = m₂` and `k₁ = k₂`. -/
theorem smooth_coprime_mul_eq_iff {M m₁ m₂ k₁ k₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hs₁ : ∀ p ∈ m₁.primeFactors, p ≤ M) (hs₂ : ∀ p ∈ m₂.primeFactors, p ≤ M)
    (hc₁ : Nat.Coprime k₁ (primorialUpTo M)) (hc₂ : Nat.Coprime k₂ (primorialUpTo M))
    (heq : m₁ * k₁ = m₂ * k₂) : m₁ = m₂ ∧ k₁ = k₂ := by
  have hcop12 : Nat.Coprime m₁ k₂ := coprime_of_smooth_coprime_primorial hm₁ hs₁ hc₂
  have hcop21 : Nat.Coprime m₂ k₁ := coprime_of_smooth_coprime_primorial hm₂ hs₂ hc₁
  have hdvd1 : m₁ ∣ m₂ := hcop12.dvd_of_dvd_mul_right ⟨k₁, heq.symm⟩
  have hdvd2 : m₂ ∣ m₁ := hcop21.dvd_of_dvd_mul_right ⟨k₂, heq⟩
  have hm_eq : m₁ = m₂ := Nat.dvd_antisymm hdvd1 hdvd2
  subst hm_eq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < m₁) heq⟩

/-! ## 2. Collective Multi-Totient Lower Bounds -/

private lemma totient_div_eq_prod_primeFactors' {k : ℕ} (hk : 0 < k) :
    (φ k : ℝ) / (k : ℝ) = ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hR := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors k)
  rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR
  rw [hR, mul_div_cancel_left₀ _ hk_ne]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  push_cast; field_simp

private lemma one_sub_sum_le_prod_one_sub' {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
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

/-- **Multi-Totient Collective Primorial Lower Bound**:
For ANY `x ∈ (0, 1]`, `0 < h < x`, `M ≥ 2` with `4 * x / h ≤ M`, and ANY finite set `T` of
positive `M`-smooth integers with `x - h/2 < φ(m)/m ≤ x`:
`(∑ m ∈ T, 1 / m) * (φ(W_M) / (2 * W_M)) ≤ f x - f (x - h)`. -/
theorem dist_left_increment_multi_totient_primorial {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x h : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hh0 : 0 < h) (hhx : h < x)
    {M : ℕ} (hM2 : 2 ≤ M) (hM_ratio : 4 * x / h ≤ (M : ℝ))
    (T : Finset ℕ)
    (hT_pos : ∀ m ∈ T, 1 ≤ m)
    (hT_smooth : ∀ m ∈ T, ∀ p ∈ m.primeFactors, p ≤ M)
    (hT_band : ∀ m ∈ T, x - h / 2 < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) ≤ x) :
    (∑ m ∈ T, (1 : ℝ) / (m : ℝ)) * ((φ (primorialUpTo M) : ℝ) / (2 * (primorialUpTo M : ℝ))) ≤
      f x - f (x - h) := by
  classical
  set W : ℕ := primorialUpTo M
  set A : Set ℕ := {n : ℕ | (φ n : ℝ) < x * n}
  set B : Set ℕ := {n : ℕ | (φ n : ℝ) < (x - h) * n}
  have hBA : B ⊆ A := fun n hn => by
    simp only [B, A, Set.mem_setOf_eq] at hn ⊢
    have : (x - h) * (n : ℝ) ≤ x * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    linarith
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx0, hx1⟩
  have hxh_mem : x - h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hdiff_tend : Tendsto (fun b : ℕ => partialDensity A Set.univ b - partialDensity B Set.univ b)
      atTop (𝓝 (f x - f (x - h))) := (hf x hx_mem).sub (hf (x - h) hxh_mem)
  set B0 : ℕ := (T.sup id) * (M * M + 4 * W + 16) + 1
  have hlow : ∀ᶠ b : ℕ in atTop,
      ∑ m ∈ T, ((φ W : ℝ) / (2 * (m : ℝ) * (W : ℝ)) -
        ((2 * (W : ℝ) + 2) / ((b : ℝ) / (m : ℝ) - 1) +
         (x / (h / 2)) * (((W : ℝ) + 2) / Real.sqrt ((b : ℝ) / (m : ℝ) - 1)))) ≤
      partialDensity A Set.univ b - partialDensity B Set.univ b := by
    filter_upwards [eventually_ge_atTop B0] with b hb
    -- For each `m ∈ T`, build `Good m` with threshold `h' = h / 2`.
    let Gm : ℕ → Finset ℕ := fun m => (Finset.Icc 2 ((b - 1) / m)).filter (fun k => Nat.Coprime k W)
    let Badm : ℕ → Finset ℕ := fun m =>
      (Gm m).filter (fun k => (h / 2) / x ≤ ∑ q ∈ k.primeFactors, (1 : ℝ) / (q : ℝ))
    let Goodm : ℕ → Finset ℕ := fun m => Gm m \ Badm m
    let blk : ℕ → Finset ℕ := fun m => (Goodm m).image (fun k => m * k)
    set FA : Finset ℕ := (Finset.range b).filter (fun n => n ∈ A)
    set FB : Finset ℕ := (Finset.range b).filter (fun n => n ∈ B)
    -- Every `blk m` (`m ∈ T`) is contained in `FA \ FB`.
    have hblk_sub : ∀ m ∈ T, blk m ⊆ FA \ FB := by
      intro m hm n hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      have hkG : k ∈ Gm m := (Finset.mem_sdiff.mp hk).1
      have hkNotBad : k ∉ Badm m := (Finset.mem_sdiff.mp hk).2
      have hkIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hkG).1
      have hkCopW : Nat.Coprime k W := (Finset.mem_filter.mp hkG).2
      have hm1 : 1 ≤ m := hT_pos m hm
      have hcop_mk : Nat.Coprime m k :=
        coprime_of_smooth_coprime_primorial hm1 (hT_smooth m hm) hkCopW
      have hmk_lt_b : m * k < b := by
        have : m * k ≤ m * ((b - 1) / m) := Nat.mul_le_mul_left m hkIcc.2
        have : m * ((b - 1) / m) ≤ b - 1 := Nat.mul_div_le (b - 1) m
        omega
      have hk_sum_lt : ∑ q ∈ k.primeFactors, (1 : ℝ) / (q : ℝ) < (h / 2) / x := by
        by_contra hge
        push Not at hge
        exact hkNotBad (Finset.mem_filter.mpr ⟨hkG, hge⟩)
      have hband := hT_band m hm
      have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hφm_posR : (0 : ℝ) < (φ m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨hmk_lt_b, ?_⟩, fun hmem => absurd hmem.2 ?_⟩
      · -- `m * k ∈ A`: `φ(m*k)/(m*k) = (φ m / m) * (φ k / k) < φ m / m ≤ x`.
        simp only [A, Set.mem_setOf_eq]
        rw [Nat.totient_mul hcop_mk]
        have hφk_lt : (φ k : ℝ) < (k : ℝ) := by exact_mod_cast Nat.totient_lt k (by omega)
        have hφm_le : (φ m : ℝ) ≤ x * (m : ℝ) := (div_le_iff₀ hm_posR).mp hband.2
        push_cast
        have h1 : (φ m : ℝ) * (φ k : ℝ) < (φ m : ℝ) * (k : ℝ) := mul_lt_mul_of_pos_left hφk_lt hφm_posR
        have h2 : (φ m : ℝ) * (k : ℝ) ≤ x * ((m : ℝ) * (k : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hφm_le (le_of_lt hk_posR)
          linarith
        linarith
      · -- `m * k ∉ B`: `(x - h) * (m * k) ≤ φ(m * k)`.
        simp only [B, Set.mem_setOf_eq, not_lt]
        rw [Nat.totient_mul hcop_mk]
        have hprod_ge : 1 - ∑ q ∈ k.primeFactors, (1 : ℝ) / (q : ℝ) ≤ (φ k : ℝ) / (k : ℝ) := by
          rw [totient_div_eq_prod_primeFactors' (by omega : 0 < k)]
          refine one_sub_sum_le_prod_one_sub' k.primeFactors (fun q => (1 : ℝ) / (q : ℝ))
            (fun q _ => by positivity) (fun q hq => ?_)
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le
          exact div_le_one_of_le₀ hq1 (by positivity)
        have hratio_k : 1 - (h / 2) / x < (φ k : ℝ) / (k : ℝ) := by linarith
        have hxm_pos : 0 < (φ m : ℝ) / (m : ℝ) := div_pos hφm_posR hm_posR
        have hxh2_nn : 0 ≤ x - h / 2 := by linarith
        have h1hx_nn : 0 ≤ 1 - (h / 2) / x := by
          have : (h / 2) / x ≤ 1 := by rw [div_le_one hx0]; linarith
          linarith
        have hmul_ratio : (x - h / 2) * (1 - (h / 2) / x) <
            ((φ m : ℝ) / (m : ℝ)) * ((φ k : ℝ) / (k : ℝ)) :=
          mul_lt_mul'' hband.1 hratio_k hxh2_nn h1hx_nn
        have hquad : x - h < (x - h / 2) * (1 - (h / 2) / x) := by
          have heq : (x - h / 2) * (1 - (h / 2) / x) - (x - h) = (h / 2) ^ 2 / x := by
            field_simp; ring
          have hpos : 0 < (h / 2) ^ 2 / x := by positivity
          linarith
        have hlt_ratio : x - h < ((φ m : ℝ) / (m : ℝ)) * ((φ k : ℝ) / (k : ℝ)) :=
          lt_trans hquad hmul_ratio
        have hmul_mk := mul_lt_mul_of_pos_right hlt_ratio (mul_pos hm_posR hk_posR)
        have hrhs : ((φ m : ℝ) / (m : ℝ)) * ((φ k : ℝ) / (k : ℝ)) * ((m : ℝ) * (k : ℝ)) =
            (φ m : ℝ) * (φ k : ℝ) := by field_simp
        push_cast
        linarith
    -- The blocks `blk m` (`m ∈ T`) are pairwise disjoint by `smooth_coprime_mul_eq_iff`.
    have hdisj : Set.PairwiseDisjoint (T : Set ℕ) blk := by
      intro m₁ hm₁ m₂ hm₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hn₁
      obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hn₂
      have hc₁ : Nat.Coprime k₁ W := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk₁).1).2
      have hc₂ : Nat.Coprime k₂ W := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk₂).1).2
      have hpair := smooth_coprime_mul_eq_iff (hT_pos m₁ hm₁) (hT_pos m₂ hm₂)
        (hT_smooth m₁ hm₁) (hT_smooth m₂ hm₂) hc₁ hc₂ heq.symm
      exact hne hpair.1
    -- Sum of `(Goodm m).card / b` is at most `partialDensity A b - partialDensity B b`.
    have hsum_card : (∑ m ∈ T, ((Goodm m).card : ℝ) / (b : ℝ)) ≤
        partialDensity A Set.univ b - partialDensity B Set.univ b := by
      have hsum_div : ∑ m ∈ T, ((Goodm m).card : ℝ) / (b : ℝ) =
          (∑ m ∈ T, ((Goodm m).card : ℝ)) / (b : ℝ) := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [partialDensity_univ_eq, partialDensity_univ_eq, ← sub_div, hsum_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg b)
      have hA_eq : (A ∩ Set.Iio b).ncard = FA.card := by
        have h : A ∩ Set.Iio b = (FA : Set ℕ) := by
          ext n; simp only [FA, Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe,
            Finset.mem_filter, Finset.mem_range]; tauto
        rw [h, Set.ncard_coe_finset]
      have hB_eq : (B ∩ Set.Iio b).ncard = FB.card := by
        have h : B ∩ Set.Iio b = (FB : Set ℕ) := by
          ext n; simp only [FB, Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe,
            Finset.mem_filter, Finset.mem_range]; tauto
        rw [h, Set.ncard_coe_finset]
      have hFB_sub : FB ⊆ FA := fun n hn => by
        have hn' := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨hn'.1, hBA hn'.2⟩
      have hnat_sum : ∑ m ∈ T, (Goodm m).card ≤ FA.card - FB.card := by
        have hblk_card : ∀ m ∈ T, (blk m).card = (Goodm m).card := by
          intro m hm
          have hm_pos : 0 < m := hT_pos m hm
          exact Finset.card_image_of_injOn fun a _ b' _ h => Nat.eq_of_mul_eq_mul_left hm_pos h
        calc ∑ m ∈ T, (Goodm m).card
            = ∑ m ∈ T, (blk m).card := Finset.sum_congr rfl fun m hm => (hblk_card m hm).symm
          _ = (T.biUnion blk).card := (Finset.card_biUnion hdisj).symm
          _ ≤ (FA \ FB).card := Finset.card_le_card (Finset.biUnion_subset.mpr hblk_sub)
          _ = FA.card - FB.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFB_sub]
      rw [hA_eq, hB_eq]
      have hle_AB : FB.card ≤ FA.card := Finset.card_le_card hFB_sub
      have hR : ((∑ m ∈ T, (Goodm m).card : ℕ) : ℝ) ≤ ((FA.card - FB.card : ℕ) : ℝ) := by
        exact_mod_cast hnat_sum
      rw [Nat.cast_sum, Nat.cast_sub hle_AB] at hR
      exact hR
    -- Apply `good_card_div_b_lower_bound` to each `m ∈ T` with `h' = h / 2`.
    have hsum_lb : ∑ m ∈ T, ((φ W : ℝ) / (2 * (m : ℝ) * (W : ℝ)) -
          ((2 * (W : ℝ) + 2) / ((b : ℝ) / (m : ℝ) - 1) +
           (x / (h / 2)) * (((W : ℝ) + 2) / Real.sqrt ((b : ℝ) / (m : ℝ) - 1)))) ≤
        ∑ m ∈ T, ((Goodm m).card : ℝ) / (b : ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm_le_sup : m ≤ T.sup id := Finset.le_sup (f := id) hm
      have hbm : m * (M * M + 4 * W + 16) + 1 ≤ b := by
        have : m * (M * M + 4 * W + 16) ≤ (T.sup id) * (M * M + 4 * W + 16) :=
          Nat.mul_le_mul_right _ hm_le_sup
        omega
      have hratio2 : 2 * x / (h / 2) ≤ (M : ℝ) := by
        have : 2 * x / (h / 2) = 4 * x / h := by ring
        linarith
      exact good_card_div_b_lower_bound (hT_pos m hm) hM2 hx0 (by linarith : 0 < h / 2) hratio2 hbm
    exact le_trans hsum_lb hsum_card
  -- Take `b → ∞` term by term over the finite set `T`.
  have hlhs_tend : Tendsto (fun b : ℕ =>
      ∑ m ∈ T, ((φ W : ℝ) / (2 * (m : ℝ) * (W : ℝ)) -
        ((2 * (W : ℝ) + 2) / ((b : ℝ) / (m : ℝ) - 1) +
         (x / (h / 2)) * (((W : ℝ) + 2) / Real.sqrt ((b : ℝ) / (m : ℝ) - 1)))))
      atTop (𝓝 (∑ m ∈ T, (φ W : ℝ) / (2 * (m : ℝ) * (W : ℝ)))) := by
    refine tendsto_finset_sum T fun m hm => ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := hT_pos m hm; omega : 0 < m)
    have hbm_atTop : Tendsto (fun b : ℕ => (b : ℝ) / (m : ℝ) - 1) atTop atTop :=
      Tendsto.atTop_add (Tendsto.atTop_div_const hm_pos tendsto_natCast_atTop_atTop) tendsto_const_nhds
    have herr1 : Tendsto (fun b : ℕ => (2 * (W : ℝ) + 2) / ((b : ℝ) / (m : ℝ) - 1)) atTop (𝓝 0) :=
      Tendsto.const_div_atTop hbm_atTop _
    have hsqrt_atTop : Tendsto (fun b : ℕ => Real.sqrt ((b : ℝ) / (m : ℝ) - 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hbm_atTop
    have herr2 : Tendsto (fun b : ℕ => (x / (h / 2)) * (((W : ℝ) + 2) / Real.sqrt ((b : ℝ) / (m : ℝ) - 1)))
        atTop (𝓝 0) := by
      have h0 := Tendsto.const_div_atTop hsqrt_atTop ((W : ℝ) + 2)
      simpa using h0.const_mul (x / (h / 2))
    simpa using tendsto_const_nhds.sub (herr1.add herr2)
  have hmain := le_of_tendsto_of_tendsto hlhs_tend hdiff_tend hlow
  have hfactor : (∑ m ∈ T, (1 : ℝ) / (m : ℝ)) * ((φ W : ℝ) / (2 * (W : ℝ))) =
      ∑ m ∈ T, (φ W : ℝ) / (2 * (m : ℝ) * (W : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  linarith

/-- **Multi-Totient Mertens Lower Bound**:
`(∑ m ∈ T, 1 / m) * (exp(-6) / (4 * (Nat.log 2 M + 1)^6)) ≤ f x - f (x - h)`. -/
theorem dist_left_increment_multi_totient_mertens {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x h : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hh0 : 0 < h) (hhx : h < x)
    {M : ℕ} (hM2 : 2 ≤ M) (hM_ratio : 4 * x / h ≤ (M : ℝ))
    (T : Finset ℕ)
    (hT_pos : ∀ m ∈ T, 1 ≤ m)
    (hT_smooth : ∀ m ∈ T, ∀ p ∈ m.primeFactors, p ≤ M)
    (hT_band : ∀ m ∈ T, x - h / 2 < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) ≤ x) :
    (∑ m ∈ T, (1 : ℝ) / (m : ℝ)) * (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) ≤
      f x - f (x - h) := by
  have h1 := dist_left_increment_multi_totient_primorial hf hx0 hx1 hh0 hhx hM2 hM_ratio T hT_pos hT_smooth hT_band
  have hmert := primorial_totient_mertens_lb M
  have hsum_nn : 0 ≤ ∑ m ∈ T, (1 : ℝ) / (m : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hdiv2 : Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6) ≤
      (φ (primorialUpTo M) : ℝ) / (2 * (primorialUpTo M : ℝ)) := by
    have h := div_le_div_of_nonneg_right hmert (by norm_num : (0 : ℝ) ≤ 2)
    have hl : (Real.exp (-6) / (2 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) / 2 =
        Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6) := by ring
    have hr : ((φ (primorialUpTo M) : ℝ) / (primorialUpTo M : ℝ)) / 2 =
        (φ (primorialUpTo M) : ℝ) / (2 * (primorialUpTo M : ℝ)) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv2 hsum_nn
  linarith

/-- **Collective-Mass Non-Differentiability Criterion**:
For ANY `x ∈ (0, 1]`, if for every `C > 0` and every `η > 0` there exist `h ∈ (0, min η x)`,
`M ≥ 2` with `4 * x / h ≤ M`, and a finite set `T` of `M`-smooth integers with totient ratios
in `(x - h/2, x]` whose collective harmonic weight satisfies
`C * h * (Nat.log 2 M + 1)^6 < ∑ m ∈ T, 1 / m`, then `f` has **NO finite derivative** at `x`. -/
theorem erdos_50_not_deriv_of_collective_mass {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hmass : ∀ C > 0, ∀ η > 0, ∃ (h : ℝ) (M : ℕ) (T : Finset ℕ),
      0 < h ∧ h < η ∧ h < x ∧ 2 ≤ M ∧ 4 * x / h ≤ (M : ℝ) ∧
      (∀ m ∈ T, 1 ≤ m) ∧
      (∀ m ∈ T, ∀ p ∈ m.primeFactors, p ≤ M) ∧
      (∀ m ∈ T, x - h / 2 < (φ m : ℝ) / (m : ℝ) ∧ (φ m : ℝ) / (m : ℝ) ≤ x) ∧
      C * h * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 < ∑ m ∈ T, (1 : ℝ) / (m : ℝ)) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) x := by
  rintro ⟨y, hy⟩
  have hy_slope : Tendsto (slope f x) (𝓝[Set.Icc 0 1 \ {x}] x) (𝓝 y) := by
    rwa [← hasDerivWithinAt_iff_tendsto_slope]
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hy_slope 1 one_pos
  set B : ℝ := max 1 (y + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left 1 (y + 1))
  have hB_ge : y + 1 ≤ B := le_max_right 1 (y + 1)
  set C : ℝ := 4 * B * Real.exp 6
  obtain ⟨h, M, T, hh0, hhη, hhx, hM2, hM_ratio, hT_pos, hT_smooth, hT_band, hW_gt⟩ :=
    hmass C (by positivity) η hη_pos
  -- Upper bound `f x - f (x - h) < B * h` from `hη`.
  have hupper : f x - f (x - h) < B * h := by
    have hmem : x - h ∈ Set.Icc (0 : ℝ) 1 \ {x} :=
      ⟨⟨by linarith, by linarith⟩, by simp only [Set.mem_singleton_iff]; linarith⟩
    have hdist : dist (x - h) x < η := by
      rw [Real.dist_eq, show x - h - x = -h by ring, abs_neg, abs_of_pos hh0]; exact hhη
    have hlt1 := hη hmem hdist
    rw [Real.dist_eq, slope_def_field, show x - h - x = -h by ring] at hlt1
    have heq : (f (x - h) - f x) / (-h) = (f x - f (x - h)) / h := by field_simp; ring
    rw [heq] at hlt1
    have hlt2 : (f x - f (x - h)) / h < B := by linarith [(abs_lt.mp hlt1).2]
    rwa [div_lt_iff₀ hh0] at hlt2
  -- Lower bound from `dist_left_increment_multi_totient_mertens`.
  have hlower := dist_left_increment_multi_totient_mertens hf hx0 hx1 hh0 hhx hM2 hM_ratio T
    hT_pos hT_smooth hT_band
  have hmul := mul_lt_mul_of_pos_right hW_gt
    (by positivity : 0 < Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6))
  have hlhs : C * h * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 *
      (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6)) = B * h := by
    dsimp [C]
    have hL_ne : ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 ≠ 0 := by positivity
    have hexp_eq : Real.exp 6 * Real.exp (-6) = 1 := by rw [← Real.exp_add]; norm_num
    calc 4 * B * Real.exp 6 * h * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 *
          (Real.exp (-6) / (4 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6))
        = B * h * (Real.exp 6 * Real.exp (-6)) *
          (((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6 / ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 6) := by ring
      _ = B * h * 1 * 1 := by rw [hexp_eq, div_self hL_ne]
      _ = B * h := by ring
  linarith

end Erdos50.MultiTotient
