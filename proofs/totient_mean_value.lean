import proofs.prime_tail_markov

/-!
# Erdős Problem #50 (Target 27A): Elementary Two-Sided Mean-Value Bounds for `φ(n)/n`

Proves unconditionally (0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`):
1. `sum_totient_div_le`: Elementary upper bound via parity (`2 ∣ n → φ(n)/n ≤ 1/2`):
   `∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / n ≤ (3 / 4) * N + 1`.
2. `sum_one_sub_totient_div_le`: Elementary lower bound via prime-reciprocal tail (`1/4 + 1/9 + 1/25 + 1/49 + 1/7 < 3/5`):
   `∑ n ∈ Finset.Icc 1 N, (1 - (φ n : ℝ) / n) ≤ (3 / 5) * N`.
3. `sum_totient_div_ge`: `(2 / 5) * N ≤ ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / n`.
-/

namespace Erdos50.TotientMeanValue

open Filter Set Finset Topology Erdos50 Erdos50.PrimeTailMarkov
open scoped Nat

private lemma totient_div_eq_prod_primeFactors''' {k : ℕ} (hk : 0 < k) :
    (φ k : ℝ) / (k : ℝ) = ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hR := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors k)
  rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod] at hR
  rw [hR, mul_div_cancel_left₀ _ hk_ne]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  push_cast; field_simp

private lemma totient_div_le_half_of_even {n : ℕ} (hn : 1 ≤ n) (heven : 2 ∣ n) :
    (φ n : ℝ) / (n : ℝ) ≤ 1 / 2 := by
  rw [totient_div_eq_prod_primeFactors''' hn]
  have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, by omega⟩
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => (1 - 1 / (p : ℝ))) h2_mem]
  have h2_val : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [h2_val]
  have hprod_le1 : ∏ p ∈ n.primeFactors.erase 2, (1 - 1 / (p : ℝ)) ≤ 1 :=
    Finset.prod_le_one
      (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le
        have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith)
      (fun p _ => by
        have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        linarith)
  linarith

/-- **Elementary Mean-Value Upper Bound**:
`∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / n ≤ (3 / 4) * N + 1`. -/
theorem sum_totient_div_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) ≤ (3 / 4 : ℝ) * (N : ℝ) + 1 := by
  set S := Finset.Icc 1 N
  set S_even := S.filter (fun n => 2 ∣ n)
  set S_odd := S.filter (fun n => ¬ 2 ∣ n)
  have hsum_split : ∑ n ∈ S, (φ n : ℝ) / (n : ℝ) =
      (∑ n ∈ S_even, (φ n : ℝ) / (n : ℝ)) + (∑ n ∈ S_odd, (φ n : ℝ) / (n : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => 2 ∣ n)]
  have heven_le : ∑ n ∈ S_even, (φ n : ℝ) / (n : ℝ) ≤ (S_even.card : ℝ) * (1 / 2) := by
    calc ∑ n ∈ S_even, (φ n : ℝ) / (n : ℝ) ≤ ∑ _n ∈ S_even, (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn' := Finset.mem_filter.mp hn
          exact totient_div_le_half_of_even (Finset.mem_Icc.mp hn'.1).1 hn'.2
      _ = (S_even.card : ℝ) * (1 / 2) := by simp [Finset.sum_const]
  have hodd_le : ∑ n ∈ S_odd, (φ n : ℝ) / (n : ℝ) ≤ (S_odd.card : ℝ) := by
    calc ∑ n ∈ S_odd, (φ n : ℝ) / (n : ℝ) ≤ ∑ _n ∈ S_odd, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          rw [div_le_one hn_pos]
          exact_mod_cast Nat.totient_le n
      _ = (S_odd.card : ℝ) := by simp [Finset.sum_const]
  have hcard_eq : S_even.card + S_odd.card = N := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S) (p := fun n => 2 ∣ n)
    have hS : S.card = N := by simp [S]
    dsimp only [S_even, S_odd]
    linarith
  have hcard_even_ge : N / 2 ≤ S_even.card := by
    have hsub : (Finset.Icc 1 (N / 2)).image (fun k => 2 * k) ⊆ S_even := by
      intro n hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
    have hinj : Set.InjOn (fun k : ℕ => 2 * k) (Finset.Icc 1 (N / 2) : Set ℕ) := by
      intro a _ b _ heq; exact Nat.eq_of_mul_eq_mul_left (by norm_num) heq
    calc N / 2 = (Finset.Icc 1 (N / 2)).card := by simp
      _ = ((Finset.Icc 1 (N / 2)).image (fun k => 2 * k)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S_even.card := Finset.card_le_card hsub
  have hcard_R : (S_even.card : ℝ) + (S_odd.card : ℝ) = (N : ℝ) := by exact_mod_cast hcard_eq
  have heven_R : ((N / 2 : ℕ) : ℝ) ≤ (S_even.card : ℝ) := by exact_mod_cast hcard_even_ge
  have hN_div : (N : ℝ) - 1 ≤ 2 * ((N / 2 : ℕ) : ℝ) := by
    have h1 : N ≤ 2 * (N / 2) + 1 := by omega
    have h1R : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  rw [hsum_split]
  linarith

/-- **Elementary Mean-Value Tail Upper Bound**:
`∑ n ∈ Finset.Icc 1 N, (1 - (φ n : ℝ) / n) ≤ (3 / 5) * N`. -/
theorem sum_one_sub_totient_div_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 - (φ n : ℝ) / (n : ℝ)) ≤ (3 / 5 : ℝ) * (N : ℝ) := by
  set S := Finset.Icc 1 N
  have hle1 : ∑ n ∈ S, (1 - (φ n : ℝ) / (n : ℝ)) ≤
      ∑ n ∈ S, ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum fun n hn => one_sub_totient_div_le_sum (Finset.mem_Icc.mp hn).1
  set P := (Finset.Icc 1 N).filter Nat.Prime
  have hsub_pf : ∀ n ∈ S, n.primeFactors ⊆ P := fun n hn p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
        le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 (Nat.dvd_of_mem_primeFactors hp))
          (Finset.mem_Icc.mp hn).2⟩,
      Nat.prime_of_mem_primeFactors hp⟩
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
        have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hn).2
        refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Nat.pos_of_ne_zero (fun hk0 => by rw [hk0, mul_zero] at hn_Icc; omega)
        · exact Nat.le_div_iff_mul_le hp_prime.pos |>.mpr (by linarith [hn_Icc.2])
      exact le_trans (Finset.card_le_card hsub_mult) (le_trans Finset.card_image_le (by simp))
    have hcardR : ((S.filter (fun n => p ∣ n)).card : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
      have h1 : ((S.filter (fun n => p ∣ n)).card : ℝ) ≤ ((N / p : ℕ) : ℝ) := by exact_mod_cast hcard_dvd
      have h2 : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self N p
      exact le_trans h1 h2
    calc ((S.filter (fun n => p ∣ n)).card : ℝ) * ((1 : ℝ) / (p : ℝ))
        ≤ ((N : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p : ℝ)) := mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (N : ℝ) / (p : ℝ) ^ 2 := by ring
  have hsum_P_sq : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3 / 5 := by
    have hsub_P : P ⊆ ({2, 3, 5, 7} : Finset ℕ) ∪ Finset.Icc 8 N := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp_Icc := Finset.mem_Icc.mp hp'.1
      have hp_prime := hp'.2
      rw [Finset.mem_union]
      by_cases hp7 : p ≤ 7
      · left
        have hp2 := hp_prime.two_le
        have hcas : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
          rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hp_prime (by decide)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd hp_prime (by decide)
          · exact Or.inr (Or.inr (Or.inr rfl))
        rcases hcas with rfl | rfl | rfl | rfl <;> simp
      · right; exact Finset.mem_Icc.mpr ⟨by omega, hp_Icc.2⟩
    have h1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ k ∈ ({2, 3, 5, 7} : Finset ℕ) ∪ Finset.Icc 8 N, (1 : ℝ) / (k : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_P (fun _ _ _ => by positivity)
    have hdisj : Disjoint ({2, 3, 5, 7} : Finset ℕ) (Finset.Icc 8 N) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h2 := (Finset.mem_Icc.mp hx2).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      omega
    rw [Finset.sum_union hdisj] at h1
    have hsmall : ∑ k ∈ ({2, 3, 5, 7} : Finset ℕ), (1 : ℝ) / (k : ℝ) ^ 2 =
        1 / 4 + 1 / 9 + 1 / 25 + 1 / 49 := by
      norm_num
    have htail := sum_inv_sq_Icc_le 7 N (by norm_num)
    linarith
  have hle4 : ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ 2 ≤ (3 / 5 : ℝ) * (N : ℝ) := by
    have hfactor : ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ 2 = (N : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [hfactor]
    calc (N : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (N : ℝ) * (3 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_P_sq (Nat.cast_nonneg N)
      _ = (3 / 5 : ℝ) * (N : ℝ) := by ring
  linarith

/-- **Elementary Mean-Value Lower Bound**:
`(2 / 5) * N ≤ ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / n`. -/
theorem sum_totient_div_ge (N : ℕ) :
    (2 / 5 : ℝ) * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) := by
  have h1 := sum_one_sub_totient_div_le N
  have h2 : ∑ n ∈ Finset.Icc 1 N, (1 - (φ n : ℝ) / (n : ℝ)) =
      (N : ℝ) - ∑ n ∈ Finset.Icc 1 N, (φ n : ℝ) / (n : ℝ) := by
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const]
  linarith

end Erdos50.TotientMeanValue
