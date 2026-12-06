import proofs.mertens_log_sharpen

/-!
# Erdős Problem #50 (Target 25A): Elementary Double-Logarithmic Lower Bound `φ(n)/n ≫ 1 / (log log n)^2`

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`):
1. `totient_div_ge_of_smooth`: If every prime factor of `n ≥ 1` is `≤ M`, then
   `φ (primorialUpTo M) / primorialUpTo M ≤ (φ n : ℝ) / n`, hence
   `Real.exp (-3) / (2 * (Nat.log 2 M + 1)^2) ≤ (φ n : ℝ) / n`.
2. `totient_div_ge_double_log`: For EVERY `n ≥ 1`,
   `Real.exp (-3) / (4 * (Nat.log 2 (2 * Nat.log 2 n + 2) + 1)^2) ≤ (φ n : ℝ) / n`.
-/

namespace Erdos50.TotientDoubleLogLB

open Filter Set Finset Topology Erdos50 Erdos50.Comeager Erdos50.StrictMonoAndAtoms
  Erdos50.MertensExponent Erdos50.MertensLogSharpen
open scoped Nat

private lemma totient_div_eq_prod_primeFactors'' {k : ℕ} (hk : 0 < k) :
    (φ k : ℝ) / (k : ℝ) = ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hR := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors k)
  rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR
  rw [hR, mul_div_cancel_left₀ _ hk_ne]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  push_cast; field_simp

private lemma one_sub_sum_le_prod_one_sub'' {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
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

private lemma primorial_primeFactors_eq (M : ℕ) :
    (primorialUpTo M).primeFactors = (Finset.Icc 1 M).filter Nat.Prime := by
  have hW_pos : 0 < primorialUpTo M := by
    unfold primorialUpTo
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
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

/-- For any `M`-smooth `n ≥ 1`, `φ(W_M)/W_M ≤ φ(n)/n` and `exp(-3)/(2*(log₂ M + 1)^2) ≤ φ(n)/n`. -/
theorem totient_div_ge_of_smooth {n M : ℕ} (hn : 1 ≤ n)
    (hsmooth : ∀ p ∈ n.primeFactors, p ≤ M) :
    Real.exp (-3) / (2 * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) ≤ (φ n : ℝ) / (n : ℝ) := by
  have hW_pos : 0 < primorialUpTo M := by
    unfold primorialUpTo
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  set P := (Finset.Icc 1 M).filter Nat.Prime
  have hsub : n.primeFactors ⊆ P := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le, hsmooth p hp⟩,
      Nat.prime_of_mem_primeFactors hp⟩
  rw [totient_div_eq_prod_primeFactors'' hn]
  have hW_eq : (φ (primorialUpTo M) : ℝ) / (primorialUpTo M : ℝ) =
      ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    rw [totient_div_eq_prod_primeFactors'' hW_pos, primorial_primeFactors_eq]
  have hprod_le : ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_sdiff hsub]
    have h1 : ∏ p ∈ P \ n.primeFactors, (1 - 1 / (p : ℝ)) ≤ 1 :=
      Finset.prod_le_one
        (fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
          have : 0 ≤ 1 / (p : ℝ) := by positivity
          have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith)
        (fun p _ => by
          have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
          linarith)
    have h2 : 0 ≤ ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) :=
      Finset.prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have : 1 / (p : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
        linarith
    calc (∏ p ∈ P \ n.primeFactors, (1 - 1 / (p : ℝ))) * (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)))
        ≤ 1 * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := mul_le_mul_of_nonneg_right h1 h2
      _ = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := one_mul _
  linarith [primorial_totient_mertens_sq_lb M]

/-- **Elementary Double-Logarithmic Totient Lower Bound**:
For EVERY `n ≥ 1`,
`Real.exp (-3) / (4 * (Nat.log 2 (2 * Nat.log 2 n + 2) + 1)^2) ≤ (φ n : ℝ) / n`. -/
theorem totient_div_ge_double_log {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-3) / (4 * ((Nat.log 2 (2 * Nat.log 2 n + 2) + 1 : ℕ) : ℝ) ^ 2) ≤
      (φ n : ℝ) / (n : ℝ) := by
  set K : ℕ := 2 * Nat.log 2 n + 2
  set S_lo := n.primeFactors.filter (fun p => p ≤ K)
  set S_hi := n.primeFactors.filter (fun p => K < p)
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hunion : n.primeFactors = S_lo ∪ S_hi := by
    ext p
    simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hpK : p ≤ K
      · left; exact ⟨hp, hpK⟩
      · right; exact ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  rw [totient_div_eq_prod_primeFactors'' hn, hunion, Finset.prod_union hdisj]
  -- Lower bound on `S_lo` via `primorial_totient_mertens_sq_lb K`.
  have hlo_ge : Real.exp (-3) / (2 * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2) ≤
      ∏ p ∈ S_lo, (1 - 1 / (p : ℝ)) := by
    have hW_pos : 0 < primorialUpTo K := by
      unfold primorialUpTo
      exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    set P := (Finset.Icc 1 K).filter Nat.Prime
    have hsub : S_lo ⊆ P := fun p hp => by
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp'.1).one_le, hp'.2⟩,
        Nat.prime_of_mem_primeFactors hp'.1⟩
    have hW_eq : (φ (primorialUpTo K) : ℝ) / (primorialUpTo K : ℝ) =
        ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
      rw [totient_div_eq_prod_primeFactors'' hW_pos, primorial_primeFactors_eq]
    have hprod_le : ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ S_lo, (1 - 1 / (p : ℝ)) := by
      rw [← Finset.prod_sdiff hsub]
      have h1 : ∏ p ∈ P \ S_lo, (1 - 1 / (p : ℝ)) ≤ 1 :=
        Finset.prod_le_one
          (fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
            have : 0 ≤ 1 / (p : ℝ) := by positivity
            linarith)
          (fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
            have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            linarith)
      have h2 : 0 ≤ ∏ p ∈ S_lo, (1 - 1 / (p : ℝ)) :=
        Finset.prod_nonneg fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          have : 1 / (p : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
          linarith
      calc (∏ p ∈ P \ S_lo, (1 - 1 / (p : ℝ))) * (∏ p ∈ S_lo, (1 - 1 / (p : ℝ)))
          ≤ 1 * ∏ p ∈ S_lo, (1 - 1 / (p : ℝ)) := mul_le_mul_of_nonneg_right h1 h2
        _ = ∏ p ∈ S_lo, (1 - 1 / (p : ℝ)) := one_mul _
    linarith [primorial_totient_mertens_sq_lb K]
  -- Lower bound on `S_hi`: `S_hi.card ≤ Nat.log 2 n`, so `∑ 1/p ≤ 1/2`, hence `1/2 ≤ ∏ (1 - 1/p)`.
  have hhi_ge : (1 / 2 : ℝ) ≤ ∏ p ∈ S_hi, (1 - 1 / (p : ℝ)) := by
    have hcard_le : S_hi.card ≤ Nat.log 2 n := by
      have hpow_le : 2 ^ S_hi.card ≤ ∏ p ∈ S_hi, p := by
        calc 2 ^ S_hi.card = ∏ _p ∈ S_hi, (2 : ℕ) := by simp
          _ ≤ ∏ p ∈ S_hi, p := Finset.prod_le_prod' fun p hp =>
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      have hprod_dvd : ∏ p ∈ S_hi, p ∣ n := by
        have hsub_pf : S_hi ⊆ n.primeFactors := Finset.filter_subset _ _
        exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id hsub_pf) (Nat.prod_primeFactors_dvd n)
      have hle_n : 2 ^ S_hi.card ≤ n := le_trans hpow_le (Nat.le_of_dvd hn hprod_dvd)
      exact Nat.le_log_of_pow_le (by norm_num) hle_n
    have h0 : ∀ p ∈ S_hi, (0 : ℝ) ≤ 1 / (p : ℝ) := fun _ _ => by positivity
    have h1 : ∀ p ∈ S_hi, 1 / (p : ℝ) ≤ 1 := fun p hp => by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
      exact div_le_one_of_le₀ hp1 (by positivity)
    have hprod := one_sub_sum_le_prod_one_sub'' S_hi (fun p => 1 / (p : ℝ)) h0 h1
    have hsum_le : ∑ p ∈ S_hi, (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      calc ∑ p ∈ S_hi, (1 : ℝ) / (p : ℝ) ≤ ∑ _p ∈ S_hi, (1 : ℝ) / (K : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpK : (K : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.le
            exact div_le_div_of_nonneg_left (by norm_num) hK_pos hpK
        _ = (S_hi.card : ℝ) / (K : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ (Nat.log 2 n : ℝ) / (K : ℝ) := by
            apply div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hK_pos.le
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hK_pos (by norm_num)]
            have hK_eq : (K : ℝ) = 2 * (Nat.log 2 n : ℝ) + 2 := by push_cast [K]; ring
            linarith
    linarith
  have hlo_nn : 0 ≤ Real.exp (-3) / (2 * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2) := by positivity
  calc Real.exp (-3) / (4 * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2)
      = (Real.exp (-3) / (2 * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2)) * (1 / 2) := by ring
    _ ≤ (∏ p ∈ S_lo, (1 - 1 / (p : ℝ))) * (∏ p ∈ S_hi, (1 - 1 / (p : ℝ))) :=
        mul_le_mul hlo_ge hhi_ge (by norm_num) (le_trans hlo_nn hlo_ge)

end Erdos50.TotientDoubleLogLB
