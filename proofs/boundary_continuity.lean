import proofs.mertens_exponent
import proofs.deriv_at_zero

/-!
# Erdős Problem #50: Boundary Continuity at `0` & `1`, Logarithmic Tail Decay & Lower Mass Bounds

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`) the boundary
continuity and structural mass building blocks of Schoenberg's distribution function `f`:

1. `primorial_totient_upper_bound`: Dual to `primorial_totient_mertens_lb`,
   `(φ (primorialUpTo M) : ℝ) / (primorialUpTo M : ℝ) ≤ 1 / (1 + (Nat.log 2 M : ℝ) / 2)`.
2. `dist_ge_one_sub_primorial_ratio`: For all `M ≥ 1`,
   `1 - (φ (primorialUpTo M) : ℝ) / (primorialUpTo M : ℝ) ≤ f (1 - 1 / ((M + 1 : ℕ) : ℝ))`.
3. `dist_one_sub_le_inv_log`: Explicit logarithmic tail decay at `x = 1`,
   `1 - f (1 - 1 / ((M + 1 : ℕ) : ℝ)) ≤ 1 / (1 + (Nat.log 2 M : ℝ) / 2)`.
4. `dist_continuousWithinAt_one`: `ContinuousWithinAt f (Set.Icc 0 1) 1`.
5. `dist_continuousWithinAt_zero`: `ContinuousWithinAt f (Set.Icc 0 1) 0`.
6. `dist_ge_inv_of_totient`: For every `m ≥ 1`, `1 / (m : ℝ) ≤ f ((φ m : ℝ) / (m : ℝ))`.
-/

namespace Erdos50.BoundaryContinuity

open Filter Set Finset Topology Erdos50 Erdos50.Comeager Erdos50.StrictMonoAndAtoms
open scoped Nat

/-! ## 1. Upper Bound on Primorial Totient Ratio (Dual to Mertens Lower Bound) -/

/-- For every `M ≥ 1`, `φ(primorialUpTo M) / primorialUpTo M ≤ 1 / (1 + (Nat.log 2 M) / 2)`. -/
theorem primorial_totient_upper_bound {M : ℕ} (hM : 1 ≤ M) :
    (φ (primorialUpTo M) : ℝ) / (primorialUpTo M : ℝ) ≤
      1 / (1 + (Nat.log 2 M : ℝ) / 2) := by
  set k := Nat.log 2 M
  set X := 2 ^ k
  have hX_le_M : X ≤ M := Nat.pow_log_le_self 2 (by omega)
  set P_X := (Finset.Icc 1 X).filter Nat.Prime
  set P_M := (Finset.Icc 1 M).filter Nat.Prime
  have hPX_sub : P_X ⊆ P_M := fun p hp => by
    have hp' := Finset.mem_filter.mp hp
    have hpI := Finset.mem_Icc.mp hp'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpI.1, le_trans hpI.2 hX_le_M⟩, hp'.2⟩
  have hW_pos : 0 < primorialUpTo M := by
    unfold primorialUpTo
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hratio : (φ (primorialUpTo M) : ℝ) / (primorialUpTo M : ℝ) =
      ∏ p ∈ P_M, (1 - 1 / (p : ℝ)) := by
    have hR := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (primorialUpTo M))
    rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR
    rw [hR, mul_div_cancel_left₀ _ (by exact_mod_cast hW_pos.ne')]
    have hpf : (primorialUpTo M).primeFactors = P_M := by
      unfold primorialUpTo
      ext q
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hdvd, _⟩
        have hdvd_mem : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) → q ∣ ∏ p ∈ T, p → q ∈ T := by
          intro T; classical
          induction T using Finset.induction_on with
          | empty => intro _ h1; simp at h1; exact absurd h1 hq.ne_one
          | @insert p t hp ih =>
            intro hT hd; rw [Finset.prod_insert hp] at hd
            rcases hq.dvd_mul.mp hd with hqp | hqt
            · rcases (hT p (Finset.mem_insert_self p t)).eq_one_or_self_of_dvd q hqp with h1 | rfl
              · exact absurd h1 hq.ne_one
              · exact Finset.mem_insert_self q t
            · exact Finset.mem_insert_of_mem (ih (fun r hr => hT r (Finset.mem_insert_of_mem hr)) hqt)
        exact hdvd_mem _ (fun p hp => (Finset.mem_filter.mp hp).2) hdvd
      · intro hqS
        exact ⟨(Finset.mem_filter.mp hqS).2, Finset.dvd_prod_of_mem _ hqS, hW_pos.ne'⟩
    rw [hpf]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
    push_cast; field_simp
  rw [hratio]
  -- `∏_{p ∈ P_M} (1 - 1/p) ≤ ∏_{p ∈ P_X} (1 - 1/p)`.
  have hprod_le : ∏ p ∈ P_M, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ P_X, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_sdiff hPX_sub]
    have h1 : ∏ p ∈ P_M \ P_X, (1 - 1 / (p : ℝ)) ≤ 1 :=
      Finset.prod_le_one
        (fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith)
        (fun p _ => sub_le_self 1 (by positivity))
    have h2 : 0 ≤ ∏ p ∈ P_X, (1 - 1 / (p : ℝ)) := Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    nlinarith
  -- From `harmonic_sum_ge` and `smooth_harmonic_le_euler_prod`: `1 + k/2 ≤ (∏_{p ∈ P_X} (1 - 1/p))⁻¹`.
  have hall : (Finset.Icc 1 X).filter (fun n => n.primeFactors ⊆ P_X) = Finset.Icc 1 X := by
    rw [Finset.filter_eq_self]
    intro n hn p hp
    have hqp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hnI := Finset.mem_Icc.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_le, le_trans (Nat.le_of_dvd (by omega) hpn) hnI.2⟩, hqp⟩
  have heuler := smooth_harmonic_le_euler_prod X P_X (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [hall] at heuler
  have hharm := harmonic_sum_ge k
  have hinv_ge : 1 + (k : ℝ) / 2 ≤ (∏ p ∈ P_X, (1 - 1 / (p : ℝ)))⁻¹ := by
    have hprod_inv : ∏ p ∈ P_X, (1 / (1 - 1 / (p : ℝ))) = (∏ p ∈ P_X, (1 - 1 / (p : ℝ)))⁻¹ := by
      simp [one_div, Finset.prod_inv_distrib]
    linarith
  have hPX_pos : 0 < ∏ p ∈ P_X, (1 - 1 / (p : ℝ)) := Finset.prod_pos fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hPX_le : ∏ p ∈ P_X, (1 - 1 / (p : ℝ)) ≤ 1 / (1 + (k : ℝ) / 2) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hinv_ge (le_of_lt hPX_pos)
    rw [mul_inv_cancel₀ (ne_of_gt hPX_pos)] at this
    linarith
  exact le_trans hprod_le hPX_le

/-! ## 2. Logarithmic Tail Decay & Continuity at `x = 1` and `x = 0` -/

/-- For every `M ≥ 1`, `1 - φ(W_M) / W_M ≤ f (1 - 1 / (M + 1))`. -/
theorem dist_ge_one_sub_primorial_ratio {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {M : ℕ} (hM : 1 ≤ M) :
    1 - (φ (primorialUpTo M) : ℝ) / (primorialUpTo M : ℝ) ≤
      f (1 - 1 / ((M + 1 : ℕ) : ℝ)) := by
  set W := primorialUpTo M
  have hW_pos : 0 < W := by
    unfold W primorialUpTo
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  set c : ℝ := 1 - 1 / ((M + 1 : ℕ) : ℝ)
  have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := by
    have hM1 : (2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ M + 1)
    have hinv_le : 1 / ((M + 1 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM1
    have hinv_nn : 0 ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
    exact ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  -- Every `n ∈ [1, b - 1]` with `¬ Nat.Coprime n W` satisfies `φ n < c * n`.
  have hlow : ∀ᶠ b : ℕ in atTop,
      1 - (φ W : ℝ) / (W : ℝ) - ((φ W : ℝ) + 1) / (b : ℝ) ≤
        partialDensity {n : ℕ | (φ n : ℝ) < c * n} Set.univ b := by
    filter_upwards [eventually_ge_atTop 2] with b hb
    rw [partialDensity_univ_eq]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    set S_ncop := (Finset.Icc 1 (b - 1)).filter (fun n => ¬ Nat.Coprime n W)
    have hsub : (S_ncop : Set ℕ) ⊆ {n : ℕ | (φ n : ℝ) < c * n} ∩ Set.Iio b := by
      intro n hn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn1 : 1 ≤ n := hn.1.1
      have hnb : n ≤ b - 1 := hn.1.2
      refine ⟨?_, Set.mem_Iio.mpr (by omega)⟩
      simp only [Set.mem_setOf_eq]
      have hgcd_ne1 : Nat.gcd n W ≠ 1 := hn.2
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd_ne1
      have hpn : p ∣ n := dvd_trans hpdvd (Nat.gcd_dvd_left n W)
      have hpW : p ∣ W := dvd_trans hpdvd (Nat.gcd_dvd_right n W)
      have hp_le_M : p ≤ M := by
        have hdvd_mem : ∀ (T : Finset ℕ), (∀ q ∈ T, q.Prime) → p ∣ ∏ q ∈ T, q → p ∈ T := by
          intro T; classical
          induction T using Finset.induction_on with
          | empty => intro _ h1; simp at h1; exact absurd h1 hp.ne_one
          | @insert q t hq ih =>
            intro hT hd; rw [Finset.prod_insert hq] at hd
            rcases hp.dvd_mul.mp hd with hpq | hpt
            · rcases (hT q (Finset.mem_insert_self q t)).eq_one_or_self_of_dvd p hpq with h1 | rfl
              · exact absurd h1 hp.ne_one
              · exact Finset.mem_insert_self p t
            · exact Finset.mem_insert_of_mem (ih (fun r hr => hT r (Finset.mem_insert_of_mem hr)) hpt)
        have hmem := hdvd_mem ((Finset.Icc 1 M).filter Nat.Prime)
          (fun q hq => (Finset.mem_filter.mp hq).2) hpW
        exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
      -- Since `p ∣ n`, `φ(n) / n ≤ 1 - 1 / p ≤ 1 - 1 / M < 1 - 1 / (M + 1) = c`.
      have hφ_le : (φ n : ℝ) / (n : ℝ) ≤ 1 - 1 / (p : ℝ) := by
        have hR := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
        rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        rw [hR, mul_div_cancel_left₀ _ hn_ne]
        have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
        have hprod_eq : ∏ q ∈ n.primeFactors, ((1 - (q : ℚ)⁻¹ : ℚ) : ℝ) =
            ∏ q ∈ n.primeFactors, (1 - 1 / (q : ℝ)) := by
          refine Finset.prod_congr rfl fun q hq => ?_
          have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
          push_cast; field_simp
        rw [hprod_eq, ← Finset.mul_prod_erase _ _ hp_mem]
        have herase_le : ∏ q ∈ n.primeFactors.erase p, (1 - 1 / (q : ℝ)) ≤ 1 :=
          Finset.prod_le_one
            (fun q hq => by
              have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).two_le
              have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
              linarith)
            (fun q _ => sub_le_self 1 (by positivity))
        have h1p_nn : 0 ≤ 1 - 1 / (p : ℝ) := by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith
        nlinarith
      have hlt_c : 1 - 1 / (p : ℝ) < c := by
        dsimp [c]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have hp_lt : (p : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : p < M + 1)
        have : 1 / ((M + 1 : ℕ) : ℝ) < 1 / (p : ℝ) := one_div_lt_one_div_of_lt hp_pos hp_lt
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlt : (φ n : ℝ) / (n : ℝ) < c := lt_of_le_of_lt hφ_le hlt_c
      rwa [div_lt_iff₀ hn_pos] at hlt
    have hcard_le : S_ncop.card ≤ ({n : ℕ | (φ n : ℝ) < c * n} ∩ Set.Iio b).ncard := by
      have hfin : ({n : ℕ | (φ n : ℝ) < c * n} ∩ Set.Iio b).Finite :=
        (Set.finite_lt_nat b).subset Set.inter_subset_right
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub hfin
    -- `S_ncop.card = (b - 1) - coprime_card ≥ (b - 1) - ((b - 1) / W + 1) * φ W`.
    have hsplit_card : ((Finset.Icc 1 (b - 1)).filter (fun n => Nat.Coprime n W)).card + S_ncop.card =
        b - 1 := by
      have hdisj : Disjoint ((Finset.Icc 1 (b - 1)).filter (fun n => Nat.Coprime n W)) S_ncop := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : ((Finset.Icc 1 (b - 1)).filter (fun n => Nat.Coprime n W)) ∪ S_ncop =
          Finset.Icc 1 (b - 1) := by
        ext n
        simp only [S_ncop, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]
      omega
    have hcop_le := card_coprime_Icc_le (b - 1) W hW_pos
    have hS_ge : (b : ℝ) - 1 - ((b : ℝ) / (W : ℝ) + 1) * (φ W : ℝ) ≤ (S_ncop.card : ℝ) := by
      have h1 : (((b - 1) / W : ℕ) : ℝ) ≤ (b : ℝ) / (W : ℝ) := by
        have : ((b - 1) / W) * W ≤ b - 1 := Nat.div_mul_le_self (b - 1) W
        have hR : (((b - 1) / W : ℕ) : ℝ) * (W : ℝ) ≤ (b : ℝ) := by
          exact_mod_cast (by omega : ((b - 1) / W) * W ≤ b)
        exact (le_div_iff₀ hW_posR).mpr hR
      have h2 : (((Finset.Icc 1 (b - 1)).filter (fun n => Nat.Coprime n W)).card : ℝ) ≤
          ((b : ℝ) / (W : ℝ) + 1) * (φ W : ℝ) := by
        have hR : (((Finset.Icc 1 (b - 1)).filter (fun n => Nat.Coprime n W)).card : ℝ) ≤
            ((((b - 1) / W + 1) * φ W : ℕ) : ℝ) := by exact_mod_cast hcop_le
        push_cast at hR
        nlinarith [Nat.cast_nonneg (α := ℝ) (φ W)]
      have h3 : (((Finset.Icc 1 (b - 1)).filter (fun n => Nat.Coprime n W)).card : ℝ) + (S_ncop.card : ℝ) =
          (b : ℝ) - 1 := by
        have hR : ((((Finset.Icc 1 (b - 1)).filter (fun n => Nat.Coprime n W)).card + S_ncop.card : ℕ) : ℝ) =
            ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hsplit_card
        rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b)] at hR
        push_cast at hR; exact hR
      linarith
    have hcard_R : (S_ncop.card : ℝ) ≤ (({n : ℕ | (φ n : ℝ) < c * n} ∩ Set.Iio b).ncard : ℝ) := by
      exact_mod_cast hcard_le
    have hdiv := div_le_div_of_nonneg_right (le_trans hS_ge hcard_R) (le_of_lt hb_pos)
    have hlhs : ((b : ℝ) - 1 - ((b : ℝ) / (W : ℝ) + 1) * (φ W : ℝ)) / (b : ℝ) =
        1 - (φ W : ℝ) / (W : ℝ) - ((φ W : ℝ) + 1) / (b : ℝ) := by
      field_simp; ring
    linarith
  have htend_lhs : Tendsto (fun b : ℕ => 1 - (φ W : ℝ) / (W : ℝ) - ((φ W : ℝ) + 1) / (b : ℝ))
      atTop (𝓝 (1 - (φ W : ℝ) / (W : ℝ))) := by
    have h0 : Tendsto (fun b : ℕ => ((φ W : ℝ) + 1) / (b : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    simpa using tendsto_const_nhds.sub h0
  exact le_of_tendsto_of_tendsto htend_lhs (hf c hc_mem) hlow

/-- Quantitative logarithmic tail decay at `x = 1`:
`1 - f (1 - 1 / (M + 1)) ≤ 1 / (1 + (Nat.log 2 M) / 2)`. -/
theorem dist_one_sub_le_inv_log {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {M : ℕ} (hM : 1 ≤ M) :
    1 - f (1 - 1 / ((M + 1 : ℕ) : ℝ)) ≤ 1 / (1 + (Nat.log 2 M : ℝ) / 2) := by
  have h1 := dist_ge_one_sub_primorial_ratio hf hM
  have h2 := primorial_totient_upper_bound hM
  linarith

/-- **Boundary Continuity at `x = 1`**: `ContinuousWithinAt f (Set.Icc 0 1) 1`. -/
theorem dist_continuousWithinAt_one {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    ContinuousWithinAt f (Set.Icc (0 : ℝ) 1) 1 := by
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds, dist_one hf]
  intro ε hε
  -- Choose `M = 2 ^ k` with `1 / (1 + k / 2) < ε`, and set `δ = 1 / (M + 1)`.
  set k : ℕ := 2 * Nat.ceil (1 / ε) + 2
  set M : ℕ := 2 ^ k
  have hM1 : 1 ≤ M := Nat.one_le_pow k 2 (by norm_num)
  refine ⟨1 / ((M + 1 : ℕ) : ℝ), by positivity, fun c hc hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hc_le1 : c ≤ 1 := hc.2
  have hc_gt : 1 - 1 / ((M + 1 : ℕ) : ℝ) < c := by
    have h1 := (abs_lt.mp hdist).1
    linarith
  have hfc_le1 : f c ≤ 1 := (dist_mem_Icc hf hc).2
  have hM_mem : 1 - 1 / ((M + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    have hM2 : (2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ M + 1)
    have hinv : 1 / ((M + 1 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM2
    exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) by positivity]⟩
  have hfc_ge : f (1 - 1 / ((M + 1 : ℕ) : ℝ)) ≤ f c :=
    dist_mono hf hM_mem hc (le_of_lt hc_gt)
  have htail := dist_one_sub_le_inv_log hf hM1
  have hlogM : Nat.log 2 M = k := Nat.log_pow (by norm_num) k
  rw [hlogM] at htail
  have hsmall : 1 / (1 + (k : ℝ) / 2) < ε := by
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have hkR : (k : ℝ) = 2 * (Nat.ceil (1 / ε) : ℝ) + 2 := by dsimp [k]; push_cast; rfl
    have h1 : 1 / ε < 1 + (k : ℝ) / 2 := by linarith
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at h1
    linarith
  rw [abs_lt]
  constructor <;> linarith

/-- **Boundary Continuity at `x = 0`**: `ContinuousWithinAt f (Set.Icc 0 1) 0`. -/
theorem dist_continuousWithinAt_zero {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    ContinuousWithinAt f (Set.Icc (0 : ℝ) 1) 0 :=
  (Erdos50.DerivAtZero.erdos_50_hasDerivWithinAt_zero hf).continuousWithinAt

/-! ## 3. Lower Mass Bound at Every Totient Value `1 / m ≤ f (φ(m) / m)` -/

/-- **Totient Mass Lower Bound**: For every `m ≥ 1`, `1 / m ≤ f (φ(m) / m)`. -/
theorem dist_ge_inv_of_totient {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {m : ℕ} (hm : 1 ≤ m) :
    1 / (m : ℝ) ≤ f ((φ m : ℝ) / (m : ℝ)) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp [dist_one hf]
  · set x : ℝ := (φ m : ℝ) / (m : ℝ)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [x]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hm_pos]
      exact_mod_cast Nat.totient_le m
    -- Every multiple `n = m * k < b` (`k ≥ 1`) NOT in `S = m.primeFactors`-smooth has `φ(n)/n < x`.
    set S := m.primeFactors
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hsmooth := smooth_numbers_hasDensity_zero S hS_prime
    set Smooth : Set ℕ := {n : ℕ | 1 ≤ n ∧ n.primeFactors ⊆ S}
    set Target : Set ℕ := {n : ℕ | (φ n : ℝ) < x * n}
    have hlow : ∀ᶠ b : ℕ in atTop,
        1 / (m : ℝ) - 1 / (b : ℝ) - partialDensity Smooth Set.univ b ≤
          partialDensity Target Set.univ b := by
      filter_upwards [eventually_ge_atTop (m + 1)] with b hb
      rw [partialDensity_univ_eq, partialDensity_univ_eq]
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      set Mults : Finset ℕ := (Finset.Icc 1 ((b - 1) / m)).image (fun k => m * k)
      set SmoothF : Finset ℕ := (Finset.range b).filter (fun n => n ∈ Smooth)
      have hsub : ((Mults \ SmoothF : Finset ℕ) : Set ℕ) ⊆ Target ∩ Set.Iio b := by
        intro n hn
        rw [Finset.mem_coe, Finset.mem_sdiff] at hn
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn.1
        have hkI := Finset.mem_Icc.mp hk
        have hmk_lt_b : m * k < b := by
          have : m * k ≤ m * ((b - 1) / m) := Nat.mul_le_mul_left m hkI.2
          have : m * ((b - 1) / m) ≤ b - 1 := Nat.mul_div_le (b - 1) m
          omega
        have hnot_smooth : ¬ (m * k).primeFactors ⊆ S := by
          intro hsub_pf
          exact hn.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmk_lt_b,
            ⟨by nlinarith, hsub_pf⟩⟩)
        -- There exists a prime `q ∈ (m * k).primeFactors` with `q ∉ m.primeFactors`.
        obtain ⟨q, hq_mk, hq_not_m⟩ : ∃ q ∈ (m * k).primeFactors, q ∉ m.primeFactors := by
          by_contra hall
          push Not at hall
          exact hnot_smooth hall
        refine ⟨?_, hmk_lt_b⟩
        simp only [Target, Set.mem_setOf_eq]
        have hmk_pos : 0 < m * k := by nlinarith
        have hmk_posR : (0 : ℝ) < ((m * k : ℕ) : ℝ) := by exact_mod_cast hmk_pos
        rw [← div_lt_iff₀ hmk_posR]
        -- `φ(m*k)/(m*k) = ∏_{p ∈ (m*k).primeFactors} (1 - 1/p) < ∏_{p ∈ m.primeFactors} (1 - 1/p) = x`.
        have hratio_mk : (φ (m * k) : ℝ) / ((m * k : ℕ) : ℝ) =
            ∏ p ∈ (m * k).primeFactors, (1 - 1 / (p : ℝ)) := by
          have hR := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (m * k))
          rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR
          rw [hR, mul_div_cancel_left₀ _ (ne_of_gt hmk_posR)]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
          push_cast; field_simp
        have hratio_m : x = ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) := by
          dsimp [x]
          have hR := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors m)
          rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR
          rw [hR, mul_div_cancel_left₀ _ (ne_of_gt hm_pos)]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
          push_cast; field_simp
        rw [hratio_mk, hratio_m]
        have hpf_sub : m.primeFactors ⊆ (m * k).primeFactors := fun p hp =>
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
            dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) k, hmk_pos.ne'⟩
        rw [← Finset.prod_sdiff hpf_sub]
        have hq_sdiff : q ∈ (m * k).primeFactors \ m.primeFactors :=
          Finset.mem_sdiff.mpr ⟨hq_mk, hq_not_m⟩
        have hsdiff_lt1 : ∏ p ∈ (m * k).primeFactors \ m.primeFactors, (1 - 1 / (p : ℝ)) < 1 := by
          rw [← Finset.mul_prod_erase _ _ hq_sdiff]
          have hqp := Nat.prime_of_mem_primeFactors hq_mk
          have hq_lt1 : 1 - 1 / (q : ℝ) < 1 := by
            have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
            have : (0 : ℝ) < 1 / (q : ℝ) := by positivity
            linarith
          have hq_nn : 0 ≤ 1 - 1 / (q : ℝ) := by
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
            have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
            linarith
          have herase_le : ∏ p ∈ ((m * k).primeFactors \ m.primeFactors).erase q, (1 - 1 / (p : ℝ)) ≤ 1 :=
            Finset.prod_le_one
              (fun p hp => by
                have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                  exact_mod_cast (Nat.prime_of_mem_primeFactors
                    (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hp)).1).two_le
                have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
                linarith)
              (fun p _ => sub_le_self 1 (by positivity))
          nlinarith
        have hm_prod_pos : 0 < ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) := Finset.prod_pos fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith
        nlinarith
      have hcard_mults : Mults.card = (b - 1) / m := by
        have hinj : Set.InjOn (fun k => m * k) (Finset.Icc 1 ((b - 1) / m) : Set ℕ) :=
          fun a _ b' _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h
        rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
        exact Nat.add_sub_cancel _ 1
      have hcard_smooth : SmoothF.card = (Smooth ∩ Set.Iio b).ncard := by
        have h : Smooth ∩ Set.Iio b = (SmoothF : Set ℕ) := by
          ext n; simp only [SmoothF, Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe,
            Finset.mem_filter, Finset.mem_range]; tauto
        rw [h, Set.ncard_coe_finset]
      have hcard_target : (Mults \ SmoothF).card ≤ (Target ∩ Set.Iio b).ncard := by
        have hfin : (Target ∩ Set.Iio b).Finite := (Set.finite_lt_nat b).subset Set.inter_subset_right
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub hfin
      have hsdiff_ge : (Mults.card : ℝ) - (SmoothF.card : ℝ) ≤ ((Mults \ SmoothF).card : ℝ) := by
        have h1 : Mults.card ≤ (Mults \ SmoothF).card + SmoothF.card := by
          have := Finset.card_sdiff_add_card_inter Mults SmoothF
          have h2 : (Mults ∩ SmoothF).card ≤ SmoothF.card := Finset.card_le_card Finset.inter_subset_right
          omega
        have hR : (Mults.card : ℝ) ≤ (((Mults \ SmoothF).card + SmoothF.card : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at hR; linarith
      have hdiv_lb : (b : ℝ) / (m : ℝ) - 1 ≤ (((b - 1) / m : ℕ) : ℝ) := by
        have hlt : b - 1 < ((b - 1) / m + 1) * m := by
          have h1 := Nat.lt_div_mul_add (by omega : 0 < m) (a := b - 1)
          have h2 : ((b - 1) / m + 1) * m = ((b - 1) / m) * m + m := by ring
          omega
        have hbm : b ≤ ((b - 1) / m + 1) * m := by omega
        have hR : (b : ℝ) ≤ ((((b - 1) / m : ℕ) : ℝ) + 1) * (m : ℝ) := by
          have : (b : ℝ) ≤ ((((b - 1) / m + 1) * m : ℕ) : ℝ) := by exact_mod_cast hbm
          push_cast at this; linarith
        rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]; linarith
      rw [hcard_mults, hcard_smooth] at hsdiff_ge
      have htarget_R : ((Mults \ SmoothF).card : ℝ) ≤ ((Target ∩ Set.Iio b).ncard : ℝ) := by
        exact_mod_cast hcard_target
      have hnum : (b : ℝ) / (m : ℝ) - 1 - ((Smooth ∩ Set.Iio b).ncard : ℝ) ≤
          ((Target ∩ Set.Iio b).ncard : ℝ) := by linarith
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hb_pos)
      have hlhs : ((b : ℝ) / (m : ℝ) - 1 - ((Smooth ∩ Set.Iio b).ncard : ℝ)) / (b : ℝ) =
          1 / (m : ℝ) - 1 / (b : ℝ) - ((Smooth ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) := by
        field_simp
      linarith
    have htend_lhs : Tendsto (fun b : ℕ => 1 / (m : ℝ) - 1 / (b : ℝ) - partialDensity Smooth Set.univ b)
        atTop (𝓝 (1 / (m : ℝ))) := by
      have h1 : Tendsto (fun b : ℕ => (1 : ℝ) / (b : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 1
      have h2 : Tendsto (fun b : ℕ => 1 / (m : ℝ) - 1 / (b : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
        simpa using tendsto_const_nhds.sub h1
      simpa using h2.sub hsmooth
    exact le_of_tendsto_of_tendsto htend_lhs (hf x hx_mem) hlow

end Erdos50.BoundaryContinuity
