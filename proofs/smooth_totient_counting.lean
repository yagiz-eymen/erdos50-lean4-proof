import proofs.boundary_continuity
import proofs.prime_tail_markov

/-!
# Erdős Problem #50 (Piece 4): Logarithmic Growth of `M`-Smooth Harmonic Weight

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`):
1. `prod_one_sub_prime_sq_ge`: `1 / 4 ≤ ∏ p ∈ (Icc 1 M).filter Nat.Prime, (1 - 1 / p^2)`.
2. `prod_one_add_inv_prime_ge`:
   `(1 + (Nat.log 2 M : ℝ) / 2) / 4 ≤ ∏ p ∈ (Icc 1 M).filter Nat.Prime, (1 + 1 / p)` for `M ≥ 1`.
3. `sum_inv_squarefree_smooth_ge`: There exists a finite set `S` of positive squarefree
   `M`-smooth integers (all products of subsets of primes `≤ M`) whose total harmonic weight
   grows logarithmically: `(1 + (Nat.log 2 M : ℝ) / 2) / 4 ≤ ∑ m ∈ S, 1 / m`.
-/

namespace Erdos50.SmoothTotientCounting

open Filter Set Finset Topology Erdos50 Erdos50.Comeager Erdos50.StrictMonoAndAtoms
  Erdos50.BoundaryContinuity Erdos50.PrimeTailMarkov
open scoped Nat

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

/-- Uniform lower bound on the Euler product `∏_{p ≤ M} (1 - 1/p^2) ≥ 1 / 4`. -/
theorem prod_one_sub_prime_sq_ge (M : ℕ) :
    (1 / 4 : ℝ) ≤ ∏ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2) := by
  set P := (Finset.Icc 1 M).filter Nat.Prime
  have h0 : ∀ p ∈ P, (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 := fun _ _ => by positivity
  have h1 : ∀ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ 1 := fun p hp => by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
    have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    exact div_le_one_of_le₀ hp2 (by positivity)
  have hprod := one_sub_sum_le_prod_one_sub' P (fun p => 1 / (p : ℝ) ^ 2) h0 h1
  have hsum_le : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3 / 4 := by
    have hsplit : P ⊆ insert 2 (Finset.Icc 3 M) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp_Icc := Finset.mem_Icc.mp hp'.1
      have hp2 : 2 ≤ p := hp'.2.two_le
      by_cases hpeq2 : p = 2
      · exact Finset.mem_insert_self 2 _ |>.mp (by rw [hpeq2]; exact Finset.mem_insert_self 2 _)
      · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hp_Icc.2⟩)
    have hsum1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ k ∈ insert 2 (Finset.Icc 3 M), (1 : ℝ) / (k : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => by positivity)
    have hnotmem : (2 : ℕ) ∉ Finset.Icc 3 M := by simp [Finset.mem_Icc]
    rw [Finset.sum_insert hnotmem] at hsum1
    have htail := sum_inv_sq_Icc_le 2 M (by norm_num)
    have h2sq : (1 : ℝ) / ((2 : ℕ) : ℝ) ^ 2 = 1 / 4 := by norm_num
    linarith
  linarith

/-- **Logarithmic Growth of Prime Harmonic Product**:
For every `M ≥ 1`, `(1 + (Nat.log 2 M : ℝ) / 2) / 4 ≤ ∏_{p ≤ M prime} (1 + 1/p)`. -/
theorem prod_one_add_inv_prime_ge {M : ℕ} (hM : 1 ≤ M) :
    (1 + (Nat.log 2 M : ℝ) / 2) / 4 ≤
      ∏ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (1 + 1 / (p : ℝ)) := by
  set P := (Finset.Icc 1 M).filter Nat.Prime
  have hW_pos : 0 < primorialUpTo M := by
    unfold primorialUpTo
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hratio : (φ (primorialUpTo M) : ℝ) / (primorialUpTo M : ℝ) =
      ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    have hR := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (primorialUpTo M))
    rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR
    rw [hR, mul_div_cancel_left₀ _ (by exact_mod_cast hW_pos.ne')]
    have hpf : (primorialUpTo M).primeFactors = P := by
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
  have h_ub : ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ 1 / (1 + (Nat.log 2 M : ℝ) / 2) := by
    rw [← hratio]
    exact primorial_totient_upper_bound hM
  have h_prod_eq : (∏ p ∈ P, (1 + 1 / (p : ℝ))) * (∏ p ∈ P, (1 - 1 / (p : ℝ))) =
      ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by ring
  have h_sq := prod_one_sub_prime_sq_ge M
  have h_add_nn : 0 ≤ ∏ p ∈ P, (1 + 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have h_sub_pos : 0 < ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
    linarith
  have hmul_le : (1 / 4 : ℝ) ≤ (∏ p ∈ P, (1 + 1 / (p : ℝ))) * (1 / (1 + (Nat.log 2 M : ℝ) / 2)) := by
    calc (1 / 4 : ℝ) ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2) := h_sq
      _ = (∏ p ∈ P, (1 + 1 / (p : ℝ))) * (∏ p ∈ P, (1 - 1 / (p : ℝ))) := h_prod_eq.symm
      _ ≤ (∏ p ∈ P, (1 + 1 / (p : ℝ))) * (1 / (1 + (Nat.log 2 M : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h_ub h_add_nn
  have hlog_pos : 0 < 1 + (Nat.log 2 M : ℝ) / 2 := by positivity
  calc (1 + (Nat.log 2 M : ℝ) / 2) / 4
      = (1 / 4 : ℝ) * (1 + (Nat.log 2 M : ℝ) / 2) := by ring
    _ ≤ ((∏ p ∈ P, (1 + 1 / (p : ℝ))) * (1 / (1 + (Nat.log 2 M : ℝ) / 2))) *
          (1 + (Nat.log 2 M : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hmul_le hlog_pos.le
    _ = ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by field_simp

/-- **Logarithmic Growth of `M`-Smooth Harmonic Sum**:
For every `M ≥ 1`, there exists a finite set `S` of positive `M`-smooth integers
(`S = P.powerset.image (∏ p ∈ ·, p)`) such that `(1 + (Nat.log 2 M : ℝ) / 2) / 4 ≤ ∑ m ∈ S, 1 / m`. -/
theorem sum_inv_squarefree_smooth_ge {M : ℕ} (hM : 1 ≤ M) :
    ∃ S : Finset ℕ,
      (∀ m ∈ S, 1 ≤ m) ∧
      (∀ m ∈ S, ∀ p ∈ m.primeFactors, p ≤ M) ∧
      (1 + (Nat.log 2 M : ℝ) / 2) / 4 ≤ ∑ m ∈ S, (1 : ℝ) / (m : ℝ) := by
  set P := (Finset.Icc 1 M).filter Nat.Prime
  set S := P.powerset.image (fun s => ∏ p ∈ s, p)
  have hS_pos : ∀ m ∈ S, 1 ≤ m := by
    intro m hm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
    have hs_sub : s ⊆ P := Finset.mem_powerset.mp hs
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hs_sub hp)).2.pos
  have hS_smooth : ∀ m ∈ S, ∀ q ∈ m.primeFactors, q ≤ M := by
    intro m hm q hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
    have hs_sub : s ⊆ P := Finset.mem_powerset.mp hs
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ ∏ p ∈ s, p := Nat.dvd_of_mem_primeFactors hq
    have hq_mem : q ∈ s := by
      classical
      clear hm hq hS_pos
      revert hs_sub hq_dvd
      induction s using Finset.induction_on with
      | empty => intro _ h1; simp at h1; exact absurd h1 hq_prime.ne_one
      | @insert p t hp ih =>
        intro hs_sub hq_dvd
        rw [Finset.prod_insert hp] at hq_dvd
        rcases hq_prime.dvd_mul.mp hq_dvd with hqp | hqt
        · have hp_prime := (Finset.mem_filter.mp (hs_sub (Finset.mem_insert_self p t))).2
          rcases hp_prime.eq_one_or_self_of_dvd q hqp with h1 | rfl
          · exact absurd h1 hq_prime.ne_one
          · exact Finset.mem_insert_self q t
        · exact Finset.mem_insert_of_mem (ih (fun r hr => hs_sub (Finset.mem_insert_of_mem hr)) hqt)
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hs_sub hq_mem)).1).2
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (P.powerset : Set (Finset ℕ)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hs₁_sub : s₁ ⊆ P := Finset.mem_powerset.mp (Finset.mem_coe.mp hs₁)
    have hs₂_sub : s₂ ⊆ P := Finset.mem_powerset.mp (Finset.mem_coe.mp hs₂)
    have hmem_pf : ∀ (s : Finset ℕ), s ⊆ P → ∀ p, p ∈ s ↔ p ∈ (∏ q ∈ s, q).primeFactors := by
      intro s hs_sub p
      have hprod_pos : 0 < ∏ q ∈ s, q :=
        Finset.prod_pos fun q hq => (Finset.mem_filter.mp (hs_sub hq)).2.pos
      constructor
      · intro hp
        exact Nat.mem_primeFactors.mpr
          ⟨(Finset.mem_filter.mp (hs_sub hp)).2, Finset.dvd_prod_of_mem _ hp, hprod_pos.ne'⟩
      · intro hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        classical
        revert hs_sub hprod_pos hp_dvd
        induction s using Finset.induction_on with
        | empty => intro _ _ h1; simp at h1; exact absurd h1 hp_prime.ne_one
        | @insert q t hqt ih =>
          intro hs_sub _ hp_dvd
          rw [Finset.prod_insert hqt] at hp_dvd
          rcases hp_prime.dvd_mul.mp hp_dvd with hpq | hpt
          · have hq_prime := (Finset.mem_filter.mp (hs_sub (Finset.mem_insert_self q t))).2
            rcases hq_prime.eq_one_or_self_of_dvd p hpq with h1 | rfl
            · exact absurd h1 hp_prime.ne_one
            · exact Finset.mem_insert_self p t
          · exact Finset.mem_insert_of_mem (ih (fun r hr => hs_sub (Finset.mem_insert_of_mem hr))
              (Finset.prod_pos fun r hr => (Finset.mem_filter.mp (hs_sub (Finset.mem_insert_of_mem hr))).2.pos) hpt)
    ext p
    have h1 := hmem_pf s₁ hs₁_sub p
    have h2 := hmem_pf s₂ hs₂_sub p
    rw [heq] at h1
    exact h1.trans h2.symm
  have hsum_eq : ∑ m ∈ S, (1 : ℝ) / (m : ℝ) =
      ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by
    rw [Finset.prod_one_add, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.cast_prod, one_div]
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p t hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp, mul_inv, ih, one_div]
  refine ⟨S, hS_pos, hS_smooth, ?_⟩
  rw [hsum_eq]
  exact prod_one_add_inv_prime_ge hM

end Erdos50.SmoothTotientCounting
