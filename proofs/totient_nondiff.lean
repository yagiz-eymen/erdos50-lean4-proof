import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #50: Structural Properties & Dense Non-Differentiability of `f`

Matches the exact definitions from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/50.lean` and `FormalConjecturesForMathlib/Data/Set/Density.lean`)
with 0 `sorry`, 0 `admit`, 0 `axiom`, and 0 `native_decide`.

## Main Unconditional Results
For ANY function `f : ℝ → ℝ` satisfying `IsDistributionOfPhiRatio f`:
1. `dist_zero`: `f 0 = 0`
2. `dist_one`: `f 1 = 1`
3. `dist_mono`: `MonotoneOn f (Set.Icc 0 1)`
4. `dist_mem_Icc`: `∀ c ∈ Set.Icc 0 1, 0 ≤ f c ∧ f c ≤ 1`
5. `primorial_totient_lower_bound`: Elementary odd-product lower bound (no Mertens needed!)
   `1 / (2 * Real.sqrt (2 * M + 1)) ≤ (φ (primorial M) : ℝ) / (primorial M : ℝ)`.
6. `erdos_50_not_deriv_at_totient_values`: For EVERY positive integer `m ≥ 1`, letting
   `x = (φ m : ℝ) / m ∈ [0, 1]`, the distribution function `f` has **NO finite derivative** at `x`:
   `¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) ((φ m : ℝ) / m)`.
   In particular:
   - `erdos_50_not_deriv_at_one`: `¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) 1`,
   - `erdos_50_no_pos_deriv_at_totient_values`: no totient value `φ(m)/m` (a dense subset of `[0, 1]`)
     can witness a counterexample to Erdős Problem #50.
-/

namespace Erdos50

open Filter Set Finset Topology
open scoped Nat

/-! ## 1. Verbatim Definitions from `FormalConjectures/ErdosProblems/50.lean` -/

noncomputable abbrev partialDensity (S : Set ℕ) (A : Set ℕ := Set.univ) (b : ℕ) : ℝ :=
  (((S ∩ A) ∩ Set.Iio b).ncard : ℝ) / ((A ∩ Set.Iio b).ncard : ℝ)

def HasDensity (S : Set ℕ) (α : ℝ) (A : Set ℕ := Set.univ) : Prop :=
  Tendsto (fun (b : ℕ) => partialDensity S A b) atTop (𝓝 α)

def IsDistributionOfPhiRatio (f : ℝ → ℝ) : Prop :=
  ∀ c ∈ Set.Icc (0 : ℝ) 1, HasDensity {n : ℕ | (φ n : ℝ) < c * n} (f c)

/-! ## 2. Basic Density & Structural Properties of `f` -/

private lemma univ_inter_Iio_ncard (b : ℕ) : (Set.univ ∩ Set.Iio b).ncard = b := by
  rw [Set.univ_inter]
  have h : Set.Iio b = (Finset.range b : Set ℕ) := by
    ext x; simp [Finset.mem_range, Set.mem_Iio]
  rw [h, Set.ncard_coe_finset, Finset.card_range]

lemma partialDensity_univ_eq (S : Set ℕ) (b : ℕ) :
    partialDensity S Set.univ b = ((S ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) := by
  simp only [partialDensity, Set.inter_univ, univ_inter_Iio_ncard]

lemma partialDensity_nonneg (S : Set ℕ) (b : ℕ) : 0 ≤ partialDensity S Set.univ b := by
  rw [partialDensity_univ_eq]
  positivity

lemma partialDensity_le_one (S : Set ℕ) (b : ℕ) : partialDensity S Set.univ b ≤ 1 := by
  rw [partialDensity_univ_eq]
  by_cases hb : b = 0
  · subst hb; simp
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hb)]
    have hsub : S ∩ Set.Iio b ⊆ (Finset.range b : Set ℕ) := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_range]
      exact hx.2
    have hcard : (S ∩ Set.Iio b).ncard ≤ b := by
      calc (S ∩ Set.Iio b).ncard ≤ ((Finset.range b : Set ℕ)).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = b := by rw [Set.ncard_coe_finset, Finset.card_range]
    exact_mod_cast hcard

lemma partialDensity_mono {S T : Set ℕ} (hST : S ⊆ T) (b : ℕ) :
    partialDensity S Set.univ b ≤ partialDensity T Set.univ b := by
  rw [partialDensity_univ_eq, partialDensity_univ_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg b)
  have hfin : (T ∩ Set.Iio b).Finite :=
    (Set.finite_lt_nat b).subset Set.inter_subset_right
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ hST) hfin

theorem dist_zero {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) : f 0 = 0 := by
  have h0 : HasDensity {n : ℕ | (φ n : ℝ) < (0 : ℝ) * n} (f 0) :=
    hf 0 ⟨le_rfl, zero_le_one⟩
  have hempty : {n : ℕ | (φ n : ℝ) < (0 : ℝ) * n} = ∅ := by
    ext n
    simp only [Set.mem_setOf_eq, zero_mul, Set.mem_empty_iff_false, iff_false, not_lt]
    exact Nat.cast_nonneg _
  have hconst : HasDensity {n : ℕ | (φ n : ℝ) < (0 : ℝ) * n} 0 := by
    rw [HasDensity, hempty]
    have : (fun b : ℕ => partialDensity (∅ : Set ℕ) Set.univ b) = fun _ => (0 : ℝ) := by
      ext b; simp [partialDensity_univ_eq]
    rw [this]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h0 hconst

theorem dist_one {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) : f 1 = 1 := by
  have h1 : HasDensity {n : ℕ | (φ n : ℝ) < (1 : ℝ) * n} (f 1) :=
    hf 1 ⟨zero_le_one, le_rfl⟩
  have hset : {n : ℕ | (φ n : ℝ) < (1 : ℝ) * n} = {n : ℕ | 2 ≤ n} := by
    ext n
    simp only [Set.mem_setOf_eq, one_mul]
    constructor
    · intro hlt
      by_contra hlt2
      have hn : n = 0 ∨ n = 1 := by omega
      rcases hn with rfl | rfl <;> simp at hlt
    · intro hn2
      have : φ n < n := Nat.totient_lt n (by omega)
      exact_mod_cast this
  have htend : HasDensity {n : ℕ | (φ n : ℝ) < (1 : ℝ) * n} 1 := by
    rw [HasDensity, hset]
    have hcard : ∀ b : ℕ, 2 ≤ b →
        partialDensity {n : ℕ | 2 ≤ n} Set.univ b = ((b : ℝ) - 2) / (b : ℝ) := by
      intro b hb
      rw [partialDensity_univ_eq]
      have heq : {n : ℕ | 2 ≤ n} ∩ Set.Iio b = (Finset.Ico 2 b : Set ℕ) := by
        ext x; simp [Finset.mem_Ico, Set.mem_Iio]
      rw [heq, Set.ncard_coe_finset, Nat.card_Ico, Nat.cast_sub hb]
      norm_num
    have hev : (fun b : ℕ => partialDensity {n : ℕ | 2 ≤ n} Set.univ b) =ᶠ[atTop]
        (fun b : ℕ => 1 - 2 / (b : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with b hb
      rw [hcard b hb]
      have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      field_simp
    rw [tendsto_congr' hev]
    have hinv : Tendsto (fun b : ℕ => (2 : ℝ) / (b : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    simpa using tendsto_const_nhds.sub hinv
  exact tendsto_nhds_unique h1 htend

theorem dist_mono {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    MonotoneOn f (Set.Icc 0 1) := by
  intro c₁ hc₁ c₂ hc₂ hle
  have h1 := hf c₁ hc₁
  have h2 := hf c₂ hc₂
  refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun b => ?_)
  refine partialDensity_mono (fun n hn => ?_) b
  simp only [Set.mem_setOf_eq] at hn ⊢
  have hmul : c₁ * (n : ℝ) ≤ c₂ * (n : ℝ) := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)
  linarith

theorem dist_mem_Icc {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ f c ∧ f c ≤ 1 := by
  have hm := dist_mono hf
  exact ⟨by rw [← dist_zero hf]; exact hm ⟨le_rfl, zero_le_one⟩ hc hc.1,
         by rw [← dist_one hf]; exact hm hc ⟨zero_le_one, le_rfl⟩ hc.2⟩

/-! ## 3. Elementary Odd-Product Lower Bound for Primorial Totient Density -/

/-- Primorial up to `M`: product of all primes `p ≤ M`. -/
def primorialUpTo (M : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 M).filter Nat.Prime, p

private lemma primorialUpTo_pos (M : ℕ) : 0 < primorialUpTo M := by
  unfold primorialUpTo
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

private lemma prod_primes_totient_ratio (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (φ (∏ p ∈ S, p) : ℝ) / (∏ p ∈ S, p : ℕ) = ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr (fun h => hp (h ▸ hq))
    rw [Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hp_prime,
        Finset.prod_insert hp]
    push_cast
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    have hs_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs_prime q hq).pos
    have hs_ne : ((∏ q ∈ s, q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hs_pos.ne'
    have h1 : ((p - 1 : ℕ) : ℝ) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
      rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one]
      field_simp
    calc ((p - 1 : ℕ) : ℝ) * (φ (∏ q ∈ s, q) : ℝ) / ((p : ℝ) * ((∏ q ∈ s, q : ℕ) : ℝ))
        = (((p - 1 : ℕ) : ℝ) / (p : ℝ)) * ((φ (∏ q ∈ s, q) : ℝ) / ((∏ q ∈ s, q : ℕ) : ℝ)) := by
          field_simp
      _ = (1 - 1 / (p : ℝ)) * ∏ q ∈ s, (1 - 1 / (q : ℝ)) := by rw [h1, ih hs_prime]

private lemma odd_prod_sq_ge (M : ℕ) :
    (1 : ℝ) / (2 * (M : ℝ) + 1) ≤ (∏ j ∈ Finset.Icc 1 M, (2 * (j : ℝ)) / (2 * (j : ℝ) + 1)) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ M + 1), mul_pow]
    have hpos1 : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < 2 * ((M : ℝ) + 1) + 1 := by positivity
    have hstep : (1 : ℝ) / (2 * ((M : ℝ) + 1) + 1) ≤
        ((1 : ℝ) / (2 * (M : ℝ) + 1)) * ((2 * ((M : ℝ) + 1)) / (2 * ((M : ℝ) + 1) + 1)) ^ 2 := by
      rw [div_pow, mul_div_assoc', one_mul, div_le_div_iff₀ hpos2 (by positivity)]
      nlinarith
    have hmul : ((1 : ℝ) / (2 * (M : ℝ) + 1)) * ((2 * ((M : ℝ) + 1)) / (2 * ((M : ℝ) + 1) + 1)) ^ 2 ≤
        (∏ j ∈ Finset.Icc 1 M, (2 * (j : ℝ)) / (2 * (j : ℝ) + 1)) ^ 2 *
          ((2 * ((M : ℝ) + 1)) / (2 * ((M : ℝ) + 1) + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right ih (sq_nonneg _)
    push_cast
    linarith

/-- Elementary odd-product lower bound (no Mertens' theorem required):
`1 / (2 * √(2*M + 1)) ≤ φ(primorialUpTo M) / primorialUpTo M`. -/
theorem primorial_totient_lower_bound (M : ℕ) :
    1 / (2 * Real.sqrt (2 * (M : ℝ) + 1)) ≤
      (φ (primorialUpTo M) : ℝ) / (primorialUpTo M : ℝ) := by
  unfold primorialUpTo
  rw [prod_primes_totient_ratio _ (fun _ hp => (Finset.mem_filter.mp hp).2)]
  set P := (Finset.Icc 1 M).filter Nat.Prime
  set O := (Finset.Icc 1 M).image (fun j => 2 * j + 1)
  have hsub : P ⊆ insert 2 O := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp_Icc := Finset.mem_Icc.mp hp'.1
    have hp_prime := hp'.2
    rcases eq_or_lt_of_le hp_prime.two_le with rfl | hgt
    · exact Finset.mem_insert_self 2 O
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(p - 1) / 2, ?_, ?_⟩)
      · rw [Finset.mem_Icc]; omega
      · have hodd : p % 2 = 1 := by
          rcases Nat.Prime.eq_two_or_odd hp_prime with rfl | h
          · omega
          · exact h
        omega
  have hge_insert : ∏ p ∈ insert 2 O, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    have hle1 : ∀ p ∈ insert 2 O, (1 - 1 / (p : ℝ)) ≤ 1 := by
      intro p _
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
    have hnn : ∀ p ∈ insert 2 O, 0 ≤ 1 - 1 / (p : ℝ) := by
      intro p hp
      have hp1 : 1 ≤ p := by
        rcases Finset.mem_insert.mp hp with rfl | hO
        · omega
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hO
          omega
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
      have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
      linarith
    exact Finset.prod_le_prod_of_subset_of_le_one' hsub
      (fun p hp _ => hle1 p hp) (fun p hp => hnn p hp)
  have h2_not : 2 ∉ O := by
    intro hmem
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_Icc] at hj
    omega
  rw [Finset.prod_insert h2_not] at hge_insert
  have hO_eq : ∏ p ∈ O, (1 - 1 / (p : ℝ)) =
      ∏ j ∈ Finset.Icc 1 M, (2 * (j : ℝ)) / (2 * (j : ℝ) + 1) := by
    rw [Finset.prod_image (fun a _ b _ hab => by omega)]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj_pos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    push_cast
    field_simp
    ring
  rw [hO_eq] at hge_insert
  have hhalf : (1 : ℝ) - 1 / (2 : ℝ) = 1 / 2 := by norm_num
  rw [show (2 : ℕ) = (2 : ℝ) from rfl] at hge_insert
  have hprod_ge : 1 / Real.sqrt (2 * (M : ℝ) + 1) ≤
      ∏ j ∈ Finset.Icc 1 M, (2 * (j : ℝ)) / (2 * (j : ℝ) + 1) := by
    have hnn : 0 ≤ ∏ j ∈ Finset.Icc 1 M, (2 * (j : ℝ)) / (2 * (j : ℝ) + 1) :=
      Finset.prod_nonneg fun j _ => by positivity
    have hsq := odd_prod_sq_ge M
    have hsqrt_le := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hnn, Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt_le
    exact hsqrt_le
  have h12 : 1 / (2 * Real.sqrt (2 * (M : ℝ) + 1)) =
      (1 - 1 / (2 : ℝ)) * (1 / Real.sqrt (2 * (M : ℝ) + 1)) := by
    ring
  calc 1 / (2 * Real.sqrt (2 * (M : ℝ) + 1))
      = (1 - 1 / (2 : ℝ)) * (1 / Real.sqrt (2 * (M : ℝ) + 1)) := h12
    _ ≤ (1 - 1 / (2 : ℝ)) * ∏ j ∈ Finset.Icc 1 M, (2 * (j : ℝ)) / (2 * (j : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left hprod_ge (by norm_num)
    _ ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by simpa using hge_insert

/-! ## 4. Elementary Counting Bounds for Coprime Integers & Tail Prime Reciprocals -/

/-- Number of integers in `[1, K]` coprime to `W` is at least `(K / W) * φ(W)`. -/
private lemma card_coprime_Icc_ge (K W : ℕ) (hW : 0 < W) :
    (K / W) * φ W ≤ ((Finset.Icc 1 K).filter (fun k => Nat.Coprime k W)).card := by
  set q := K / W
  -- Partition `{1, ..., q * W}` into `q` blocks `[b*W + 1, (b+1)*W]`, each having `φ W` coprimes.
  let blk : ℕ → Finset ℕ := fun b =>
    ((Finset.range W).filter (fun r => Nat.Coprime r W)).image (fun r => b * W + (if r = 0 then W else r))
  have hsub : (Finset.range q).biUnion blk ⊆ (Finset.Icc 1 K).filter (fun k => Nat.Coprime k W) := by
    intro k hk
    obtain ⟨b, hb, hk_blk⟩ := Finset.mem_biUnion.mp hk
    rw [Finset.mem_range] at hb
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk_blk
    have hr' := Finset.mem_filter.mp hr
    rw [Finset.mem_range] at hr'
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hqW : q * W ≤ K := Nat.div_mul_le_self K W
    split_ifs with hr0
    · refine ⟨⟨by nlinarith, ?_⟩, ?_⟩
      · have : b * W + W = (b + 1) * W := by ring
        have : (b + 1) * W ≤ q * W := Nat.mul_le_mul_right W hb
        omega
      · rw [hr0] at hr'
        have hW1 : W = 1 := by simpa using hr'.2
        subst hW1; simp
    · refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have : b * W + r ≤ (b + 1) * W := by nlinarith
        have : (b + 1) * W ≤ q * W := Nat.mul_le_mul_right W hb
        omega
      · rw [Nat.coprime_add_mul_left_left]
        exact hr'.2
  have hdisj : Set.PairwiseDisjoint (Finset.range q : Set ℕ) blk := by
    intro b₁ _ b₂ _ hne
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hk₁
    obtain ⟨r₂, hr₂, heq⟩ := Finset.mem_image.mp hk₂
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    split_ifs at heq <;> {
      have hdiv : ∀ b t, 1 ≤ t → t ≤ W → (b * W + t - 1) / W = b := by
        intro b t ht1 htW
        have : b * W + t - 1 = (t - 1) + b * W := by omega
        rw [this, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt (by omega), zero_add]
      have hb1 := hdiv b₁ (if r₁ = 0 then W else r₁) (by split_ifs <;> omega) (by split_ifs <;> omega)
      have hb2 := hdiv b₂ (if r₂ = 0 then W else r₂) (by split_ifs <;> omega) (by split_ifs <;> omega)
      simp_all
    }
  have hblk_card : ∀ b ∈ Finset.range q, (blk b).card = φ W := by
    intro b _
    dsimp only [blk]
    rw [Finset.card_image_of_injOn]
    · rw [Nat.totient_eq_card_coprime]
      congr 1; ext r; simp [Nat.coprime_comm]
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      split_ifs at heq <;> omega
  calc q * φ W
      = ∑ _b ∈ Finset.range q, φ W := by simp [Finset.sum_const, Finset.card_range]
    _ = ∑ b ∈ Finset.range q, (blk b).card := Finset.sum_congr rfl fun b hb => (hblk_card b hb).symm
    _ = ((Finset.range q).biUnion blk).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.Icc 1 K).filter (fun k => Nat.Coprime k W)).card := Finset.card_le_card hsub

/-- Number of integers in `[1, K]` coprime to `W` is at most `(K / W + 1) * φ(W)`. -/
private lemma card_coprime_Icc_le (K W : ℕ) (hW : 0 < W) :
    ((Finset.Icc 1 K).filter (fun k => Nat.Coprime k W)).card ≤ (K / W + 1) * φ W := by
  set q := K / W + 1
  let f : ℕ → ℕ × ℕ := fun k => ((k - 1) / W, k % W)
  have hf_inj : Set.InjOn f ((Finset.Icc 1 K).filter (fun k => Nat.Coprime k W) : Set ℕ) := by
    intro a ha b hb heq
    have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    have hdiv : (a - 1) / W = (b - 1) / W := congrArg Prod.fst heq
    have hmod : a % W = b % W := congrArg Prod.snd heq
    have ha_div := Nat.div_add_mod (a - 1) W
    have hb_div := Nat.div_add_mod (b - 1) W
    -- Compare `(a - 1) % W` and `(b - 1) % W` using `a % W = b % W`.
    by_cases ha0 : a % W = 0
    · have hb0 : b % W = 0 := by omega
      have hda : (a - 1) % W = W - 1 := by
        obtain ⟨t, ht⟩ : W ∣ a := Nat.dvd_of_mod_eq_zero ha0
        have ht1 : 1 ≤ t := by nlinarith
        have : a - 1 = W * (t - 1) + (W - 1) := by
          have : W * t = W * (t - 1) + W := by
            conv_lhs => rw [← Nat.sub_add_cancel ht1]; ring
          omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdb : (b - 1) % W = W - 1 := by
        obtain ⟨t, ht⟩ : W ∣ b := Nat.dvd_of_mod_eq_zero hb0
        have ht1 : 1 ≤ t := by nlinarith
        have : b - 1 = W * (t - 1) + (W - 1) := by
          have : W * t = W * (t - 1) + W := by
            conv_lhs => rw [← Nat.sub_add_cancel ht1]; ring
          omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hb0 : b % W ≠ 0 := by omega
      have hda : (a - 1) % W = a % W - 1 := by
        have hlt := Nat.mod_lt a hW
        have h1 := Nat.div_add_mod a W
        have : a - 1 = W * (a / W) + (a % W - 1) := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdb : (b - 1) % W = b % W - 1 := by
        have hlt := Nat.mod_lt b hW
        have h1 := Nat.div_add_mod b W
        have : b - 1 = W * (b / W) + (b % W - 1) := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
  have hf_sub : ((Finset.Icc 1 K).filter (fun k => Nat.Coprime k W)).image f ⊆
      (Finset.range q) ×ˢ ((Finset.range W).filter (fun r => Nat.Coprime r W)) := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    have hk' := Finset.mem_filter.mp hk
    have hk_Icc := Finset.mem_Icc.mp hk'.1
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt k hW, ?_⟩
    · have : (k - 1) / W ≤ K / W := Nat.div_le_div_right (by omega)
      omega
    · exact (Nat.coprime_self_add_left.mp ?_) |> fun _ => by
        rw [Nat.coprime_comm]
        exact (Nat.coprime_comm.mp hk'.2).symm |> fun h => by
          simpa [Nat.ModEq] using Nat.Coprime.coprime_dvd_left (dvd_refl _) (by
            rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm,
              ← Nat.coprime_iff_gcd_eq_one] at hk'.2)
  calc ((Finset.Icc 1 K).filter (fun k => Nat.Coprime k W)).card
      = (((Finset.Icc 1 K).filter (fun k => Nat.Coprime k W)).image f).card :=
        (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ ((Finset.range q) ×ˢ ((Finset.range W).filter (fun r => Nat.Coprime r W))).card :=
        Finset.card_le_card hf_sub
    _ = q * φ W := by
        rw [Finset.card_product, Finset.card_range, Nat.totient_eq_card_coprime]
        congr 2; ext r; simp [Nat.coprime_comm]

/-- Telescoping bound: `∑_{j = a + 1}^b 1 / j^2 ≤ 1 / a` for `a ≥ 1`. -/
private lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  have hterm : ∀ j ∈ Finset.Icc (a + 1) b,
      (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) := by
    intro j hj
    have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
      have : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
      linarith
    rw [div_sub_div _ _ (ne_of_gt hj1_pos) (ne_of_gt hj_pos)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hle : ∑ j ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((j : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.Icc (a + 1) b, (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) :=
    Finset.sum_le_sum hterm
  have htele : ∀ n : ℕ, ∑ j ∈ Finset.Icc (a + 1) (a + n), (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) =
      1 / (a : ℝ) - 1 / ((a + n : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : Finset.Icc (a + 1) (a + (n + 1)) =
          insert (a + n + 1) (Finset.Icc (a + 1) (a + n)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : a + n + 1 ∉ Finset.Icc (a + 1) (a + n) := by simp
      rw [hsplit, Finset.sum_insert hnot, ih]
      push_cast
      ring
  by_cases hba : b ≤ a
  · have hempty : Finset.Icc (a + 1) b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity
  · have hbeq : b = a + (b - a) := by omega
    rw [hbeq] at hle
    rw [htele (b - a)] at hle
    have hnn : (0 : ℝ) ≤ 1 / ((a + (b - a) : ℕ) : ℝ) := by positivity
    linarith

/-- Bernoulli-style product lower bound: `1 - ∑_{i ∈ s} a i ≤ ∏_{i ∈ s} (1 - a i)`
whenever `0 ≤ a i ≤ 1` for all `i ∈ s`. -/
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

/-- `φ(k) / k = ∏_{p ∈ k.primeFactors} (1 - 1 / p)` for `k ≥ 1`. -/
private lemma totient_div_eq_prod_primeFactors {k : ℕ} (hk : 0 < k) :
    (φ k : ℝ) / (k : ℝ) = ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ)) := by
  rw [Nat.totient_eq_mul_prod_factors k]
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hk_ne]
  have h1 : ∀ p ∈ k.primeFactors, ((p - 1 : ℕ) : ℝ) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one]
    field_simp
  -- `Nat.totient_eq_mul_prod_factors` returns a product over `k.primeFactors` in `ℚ`,
  -- so we cast via `Rat.cast_prod`.
  push_cast
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
  field_simp

/-! ## 5. Main Theorem: Non-Differentiability at Every Totient Value `φ(m) / m` -/

/-- Quantitative left-increment lower bound at any totient value `x = φ(m) / m` (`m ≥ 1`):
for every `0 < h < x` and `M = max m (Nat.ceil (2 * x / h) + 1)`,
`f x - f (x - h) ≥ 1 / (4 * m * √(2 * M + 1))`. -/
theorem dist_left_increment_ge_at_totient {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh0 : 0 < h) (hhx : h < (φ m : ℝ) / (m : ℝ)) :
    let x : ℝ := (φ m : ℝ) / (m : ℝ)
    let M : ℕ := max m (Nat.ceil (2 * x / h) + 1)
    1 / (4 * (m : ℝ) * Real.sqrt (2 * (M : ℝ) + 1)) ≤ f x - f (x - h) := by
  intro x M
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hφm_pos : 0 < φ m := Nat.totient_pos.mpr (by omega)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_le1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one hm_pos]
    exact_mod_cast Nat.totient_le m
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx_pos, hx_le1⟩
  have hxh_mem : x - h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hM_ge_m : m ≤ M := le_max_left _ _
  have hM_ge_2 : 2 ≤ M := by
    have h1 : 1 ≤ Nat.ceil (2 * x / h) := by
      have : 0 < 2 * x / h := by positivity
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
    have : Nat.ceil (2 * x / h) + 1 ≤ M := le_max_right _ _
    omega
  have hM_ge_ratio : 2 * x / h ≤ (M : ℝ) := by
    have h1 : 2 * x / h ≤ (Nat.ceil (2 * x / h) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * x / h) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right m _))
    linarith
  set W : ℕ := primorialUpTo M
  have hW_pos : 0 < W := primorialUpTo_pos M
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  -- Sets `A = {n | φ n < x * n}` and `B = {n | φ n < (x - h) * n}`.
  set A : Set ℕ := {n : ℕ | (φ n : ℝ) < x * n}
  set B : Set ℕ := {n : ℕ | (φ n : ℝ) < (x - h) * n}
  have hBA : B ⊆ A := fun n hn => by
    simp only [B, A, Set.mem_setOf_eq] at hn ⊢
    have : (x - h) * (n : ℝ) ≤ x * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    linarith
  have hdiff_tend : Tendsto (fun b : ℕ => partialDensity A Set.univ b - partialDensity B Set.univ b)
      atTop (𝓝 (f x - f (x - h))) := (hf x hx_mem).sub (hf (x - h) hxh_mem)
  -- For large `b`, bound `partialDensity A b - partialDensity B b` from below by constructing
  -- `n = m * k < b` with `k ≥ 2`, `Nat.Coprime k W`, and `∑_{q ∈ k.primeFactors} 1/q < h/x`.
  have hlow : ∀ᶠ b : ℕ in atTop,
      (φ W : ℝ) / (2 * (m : ℝ) * (W : ℝ)) -
        ((2 * (W : ℝ) + 2) / ((b : ℝ) / (m : ℝ) - 1) +
         (x / h) * (((W : ℝ) + 2) / Real.sqrt ((b : ℝ) / (m : ℝ) - 1))) ≤
      partialDensity A Set.univ b - partialDensity B Set.univ b := by
    filter_upwards [eventually_ge_atTop (m * (M * M + 4 * W + 16) + 1)] with b hb
    set K : ℕ := (b - 1) / m
    have hK_ge : M * M + 4 * W + 16 ≤ K := by
      have : m * (M * M + 4 * W + 16) ≤ b - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by linarith)
    have hK_pos : 0 < K := by omega
    have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hb_pos : 0 < b := by omega
    have hb_posR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    -- `G = {k ∈ [2, K] | Nat.Coprime k W}`.
    set G : Finset ℕ := (Finset.Icc 2 K).filter (fun k => Nat.Coprime k W)
    -- `Bad = {k ∈ G | h / x ≤ ∑ q ∈ k.primeFactors, 1 / q}`.
    set Bad : Finset ℕ := G.filter (fun k => h / x ≤ ∑ q ∈ k.primeFactors, (1 : ℝ) / (q : ℝ))
    set Good : Finset ℕ := G \ Bad
    -- Every `k ∈ Good` maps injectively to `m * k ∈ (A \ B) ∩ Iio b`.
    have hGood_sub : Good.image (fun k => m * k) ⊆
        ((Finset.range b).filter (fun n => n ∈ A ∧ n ∉ B)) := by
      intro n hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      have hkG : k ∈ G := (Finset.mem_sdiff.mp hk).1
      have hkNotBad : k ∉ Bad := (Finset.mem_sdiff.mp hk).2
      have hkIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hkG).1
      have hkCopW : Nat.Coprime k W := (Finset.mem_filter.mp hkG).2
      have hk_sum_lt : ∑ q ∈ k.primeFactors, (1 : ℝ) / (q : ℝ) < h / x := by
        by_contra hge
        push Not at hge
        exact hkNotBad (Finset.mem_filter.mpr ⟨hkG, hge⟩)
      -- `Nat.Coprime m k` since every prime dividing `m` divides `W`.
      have hcop_mk : Nat.Coprime m k := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
        have hpm : p ∣ m := dvd_trans hpdvd (Nat.gcd_dvd_left m k)
        have hpk : p ∣ k := dvd_trans hpdvd (Nat.gcd_dvd_right m k)
        have hp_le_M : p ≤ M := le_trans (Nat.le_of_dvd (by omega) hpm) hM_ge_m
        have hpW : p ∣ W := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hp_le_M⟩, hp⟩)
        have hpgcd : p ∣ Nat.gcd k W := Nat.dvd_gcd hpk hpW
        rw [hkCopW.gcd_eq_one] at hpgcd
        exact hp.not_dvd_one hpgcd
      have hmk_lt_b : m * k < b := by
        have : k ≤ (b - 1) / m := hkIcc.2
        have : m * k ≤ m * ((b - 1) / m) := Nat.mul_le_mul_left m this
        have : m * ((b - 1) / m) ≤ b - 1 := Nat.mul_div_le (b - 1) m
        omega
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hmk_lt_b, ?_, ?_⟩
      · -- `m * k ∈ A`: `φ(m * k) < x * (m * k)` since `φ(k) < k`.
        simp only [A, Set.mem_setOf_eq]
        rw [Nat.totient_mul hcop_mk]
        have hφk_lt : (φ k : ℝ) < (k : ℝ) := by exact_mod_cast Nat.totient_lt k (by omega)
        have hφm_posR : (0 : ℝ) < (φ m : ℝ) := by exact_mod_cast hφm_pos
        push_cast
        have : x * ((m : ℝ) * (k : ℝ)) = (φ m : ℝ) * (k : ℝ) := by dsimp [x]; field_simp
        rw [this]
        exact mul_lt_mul_of_pos_left hφk_lt hφm_posR
      · -- `m * k ∉ B`: `(x - h) * (m * k) ≤ φ(m * k)`.
        simp only [B, Set.mem_setOf_eq, not_lt]
        rw [Nat.totient_mul hcop_mk]
        have hprod_ge : 1 - ∑ q ∈ k.primeFactors, (1 : ℝ) / (q : ℝ) ≤ (φ k : ℝ) / (k : ℝ) := by
          rw [totient_div_eq_prod_primeFactors (by omega : 0 < k)]
          refine one_sub_sum_le_prod_one_sub k.primeFactors (fun q => (1 : ℝ) / (q : ℝ))
            (fun q _ => by positivity) (fun q hq => ?_)
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le
          exact div_le_one_of_le₀ hq1 (by positivity)
        have hratio : 1 - h / x < (φ k : ℝ) / (k : ℝ) := by linarith
        have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hmul_k : (1 - h / x) * (k : ℝ) < (φ k : ℝ) := by
          rwa [lt_div_iff₀ hk_posR] at hratio
        have hmul_m : (x - h) * ((m : ℝ) * (k : ℝ)) < (φ m : ℝ) * (φ k : ℝ) := by
          have hlhs : (x - h) * ((m : ℝ) * (k : ℝ)) = (φ m : ℝ) * ((1 - h / x) * (k : ℝ)) := by
            dsimp [x]; field_simp
          rw [hlhs]
          exact mul_lt_mul_of_pos_left hmul_k (by exact_mod_cast hφm_pos)
        push_cast
        linarith
    -- Relate `partialDensity A b - partialDensity B b` to `Good.card / b`.
    have hAB_card : (Good.card : ℝ) / (b : ℝ) ≤
        partialDensity A Set.univ b - partialDensity B Set.univ b := by
      rw [partialDensity_univ_eq, partialDensity_univ_eq, ← sub_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg b)
      have hA_fin : (A ∩ Set.Iio b).Finite := (Set.finite_lt_nat b).subset Set.inter_subset_right
      have hB_fin : (B ∩ Set.Iio b).Finite := (Set.finite_lt_nat b).subset Set.inter_subset_right
      have hBA_inter : B ∩ Set.Iio b ⊆ A ∩ Set.Iio b := Set.inter_subset_inter_left _ hBA
      have hsdiff_eq : (A ∩ Set.Iio b) \ (B ∩ Set.Iio b) =
          (((Finset.range b).filter (fun n => n ∈ A ∧ n ∉ B) : Finset ℕ) : Set ℕ) := by
        ext n; simp [Finset.mem_range, Set.mem_Iio]
      have hncard_diff : (A ∩ Set.Iio b).ncard - (B ∩ Set.Iio b).ncard =
          ((Finset.range b).filter (fun n => n ∈ A ∧ n ∉ B)).card := by
        rw [← Set.ncard_diff hBA_inter hA_fin, hsdiff_eq, Set.ncard_coe_finset]
      have hgood_le : Good.card ≤ ((Finset.range b).filter (fun n => n ∈ A ∧ n ∉ B)).card := by
        have hinj : Set.InjOn (fun k => m * k) (Good : Set ℕ) := fun a _ b _ h =>
          Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h
        calc Good.card = (Good.image (fun k => m * k)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.range b).filter (fun n => n ∈ A ∧ n ∉ B)).card := Finset.card_le_card hGood_sub
      have hle_AB : (B ∩ Set.Iio b).ncard ≤ (A ∩ Set.Iio b).ncard :=
        Set.ncard_le_ncard hBA_inter hA_fin
      have : (Good.card : ℝ) ≤ (((A ∩ Set.Iio b).ncard - (B ∩ Set.Iio b).ncard : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Good.card ≤ (A ∩ Set.Iio b).ncard - (B ∩ Set.Iio b).ncard)
      rwa [Nat.cast_sub hle_AB] at this
    -- Lower bound `G.card`:
    have hG_card : ((K / W) * φ W : ℝ) - 1 ≤ (G.card : ℝ) := by
      have h1 := card_coprime_Icc_ge K W hW_pos
      have hsub1 : (Finset.Icc 1 K).filter (fun k => Nat.Coprime k W) ⊆ insert 1 G := by
        intro k hk
        have hk' := Finset.mem_filter.mp hk
        have hkI := Finset.mem_Icc.mp hk'.1
        by_cases hk1 : k = 1
        · subst hk1; exact Finset.mem_insert_self 1 G
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkI.2⟩, hk'.2⟩)
      have hle_ins : ((Finset.Icc 1 K).filter (fun k => Nat.Coprime k W)).card ≤ G.card + 1 :=
        le_trans (Finset.card_le_card hsub1) (Finset.card_insert_le 1 G)
      have : (K / W) * φ W ≤ G.card + 1 := le_trans h1 hle_ins
      have hR : (((K / W) * φ W : ℕ) : ℝ) ≤ ((G.card + 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR
      linarith
    -- Upper bound `Bad.card` via Markov inequality on `∑_{k ∈ G} ∑_{q ∈ k.primeFactors} 1/q`.
    set S_sqrt : ℕ := Nat.sqrt K
    have hS_ge_M : M ≤ S_sqrt := by
      rw [Nat.le_sqrt]
      nlinarith
    have hS_pos : 0 < S_sqrt := by omega
    have hS_posR : (0 : ℝ) < (S_sqrt : ℝ) := by exact_mod_cast hS_pos
    have hmarkov : (h / x) * (Bad.card : ℝ) ≤ ∑ k ∈ G, ∑ q ∈ k.primeFactors, (1 : ℝ) / (q : ℝ) := by
      calc (h / x) * (Bad.card : ℝ)
          = ∑ _k ∈ Bad, (h / x) := by simp [Finset.sum_const, mul_comm]
        _ ≤ ∑ k ∈ Bad, ∑ q ∈ k.primeFactors, (1 : ℝ) / (q : ℝ) :=
            Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2
        _ ≤ ∑ k ∈ G, ∑ q ∈ k.primeFactors, (1 : ℝ) / (q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    -- Swap summation order: `∑_{k ∈ G} ∑_{q ∈ k.primeFactors} 1/q = ∑_{q ∈ (M, K] prime} (1/q) * |{k ∈ G : q | k}|`.
    set P_tail : Finset ℕ := (Finset.Icc (M + 1) K).filter Nat.Prime
    have hswap : ∑ k ∈ G, ∑ q ∈ k.primeFactors, (1 : ℝ) / (q : ℝ) ≤
        ∑ q ∈ P_tail, (1 : ℝ) / (q : ℝ) * ((G.filter (fun k => q ∣ k)).card : ℝ) := by
      have h1 : ∑ k ∈ G, ∑ q ∈ k.primeFactors, (1 : ℝ) / (q : ℝ) ≤
          ∑ k ∈ G, ∑ q ∈ P_tail, if q ∣ k then (1 : ℝ) / (q : ℝ) else 0 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_filter.mp hk
        have hkI := Finset.mem_Icc.mp hk'.1
        have hsub_pf : k.primeFactors ⊆ P_tail.filter (fun q => q ∣ k) := by
          intro q hq
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hqk : q ∣ k := Nat.dvd_of_mem_primeFactors hq
          have hq_le_K : q ≤ K := le_trans (Nat.le_of_dvd (by omega) hqk) hkI.2
          have hq_gt_M : M < q := by
            by_contra hleM
            have hqW : q ∣ W := Finset.dvd_prod_of_mem _
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_le, by omega⟩, hqp⟩)
            have hqgcd : q ∣ Nat.gcd k W := Nat.dvd_gcd hqk hqW
            rw [hk'.2.gcd_eq_one] at hqgcd
            exact hqp.not_dvd_one hqgcd
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hq_le_K⟩, hqp⟩, hqk⟩
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_pf (fun _ _ _ => by positivity)
      refine le_trans h1 ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun q _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Split `P_tail` at `S_sqrt = Nat.sqrt K`:
    set P_lo : Finset ℕ := P_tail.filter (fun q => q ≤ S_sqrt)
    set P_hi : Finset ℕ := P_tail.filter (fun q => S_sqrt < q)
    have hsplit_P : ∑ q ∈ P_tail, (1 : ℝ) / (q : ℝ) * ((G.filter (fun k => q ∣ k)).card : ℝ) =
        ∑ q ∈ P_lo, (1 : ℝ) / (q : ℝ) * ((G.filter (fun k => q ∣ k)).card : ℝ) +
        ∑ q ∈ P_hi, (1 : ℝ) / (q : ℝ) * ((G.filter (fun k => q ∣ k)).card : ℝ) := by
      have := (Finset.sum_filter_add_sum_filter_not P_tail (fun q => q ≤ S_sqrt)
        (fun q => (1 : ℝ) / (q : ℝ) * ((G.filter (fun k => q ∣ k)).card : ℝ))).symm
      rw [this]
      congr 2; ext q; simp [P_hi, not_le]
    -- Bound `P_lo`: for `q ∈ P_lo`, `|{k ∈ G : q ∣ k}| ≤ (K / (q * W) + 1) * φ W`.
    have hP_lo : ∑ q ∈ P_lo, (1 : ℝ) / (q : ℝ) * ((G.filter (fun k => q ∣ k)).card : ℝ) ≤
        ((K : ℝ) * (φ W : ℝ) / (W : ℝ)) * (1 / (M : ℝ)) + (φ W : ℝ) * (S_sqrt : ℝ) := by
      have hterm : ∀ q ∈ P_lo,
          (1 : ℝ) / (q : ℝ) * ((G.filter (fun k => q ∣ k)).card : ℝ) ≤
          ((K : ℝ) * (φ W : ℝ) / (W : ℝ)) * (1 / ((q : ℝ) ^ 2)) + (φ W : ℝ) := by
        intro q hq
        have hq_tail := (Finset.mem_filter.mp hq).1
        have hq_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hq_tail).1
        have hqp : q.Prime := (Finset.mem_filter.mp hq_tail).2
        -- Map `k ∈ G.filter (q ∣ ·)` to `j = k / q ∈ (Icc 1 (K / q)).filter (Coprime · W)`.
        have hcard_q : (G.filter (fun k => q ∣ k)).card ≤ (K / (q * W) + 1) * φ W := by
          have hinj : Set.InjOn (fun k => k / q) (G.filter (fun k => q ∣ k) : Set ℕ) := by
            intro a ha b hb hab
            have hqa := (Finset.mem_filter.mp ha).2
            have hqb := (Finset.mem_filter.mp hb).2
            rw [← Nat.mul_div_cancel' hqa, ← Nat.mul_div_cancel' hqb, hab]
          have hsub_q : (G.filter (fun k => q ∣ k)).image (fun k => k / q) ⊆
              (Finset.Icc 1 (K / q)).filter (fun j => Nat.Coprime j W) := by
            intro j hj
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
            have hkG := (Finset.mem_filter.mp hk).1
            have hqk := (Finset.mem_filter.mp hk).2
            have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hkG).1
            have hkCopW := (Finset.mem_filter.mp hkG).2
            rw [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hqk) hqp.pos, Nat.div_le_div_right hkI.2⟩, ?_⟩
            exact hkCopW.coprime_dvd_left (Nat.div_dvd_of_dvd hqk)
          calc (G.filter (fun k => q ∣ k)).card
              = ((G.filter (fun k => q ∣ k)).image (fun k => k / q)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ ((Finset.Icc 1 (K / q)).filter (fun j => Nat.Coprime j W)).card :=
                Finset.card_le_card hsub_q
            _ ≤ ((K / q) / W + 1) * φ W := card_coprime_Icc_le (K / q) W hW_pos
            _ = (K / (q * W) + 1) * φ W := by rw [Nat.div_div_eq_div_mul]
        have hcard_R : ((G.filter (fun k => q ∣ k)).card : ℝ) ≤
            ((K : ℝ) / ((q : ℝ) * (W : ℝ)) + 1) * (φ W : ℝ) := by
          have h1 : ((G.filter (fun k => q ∣ k)).card : ℝ) ≤ (((K / (q * W) + 1) * φ W : ℕ) : ℝ) := by
            exact_mod_cast hcard_q
          have h2 : ((K / (q * W) : ℕ) : ℝ) ≤ (K : ℝ) / ((q : ℝ) * (W : ℝ)) := by
            have : (K / (q * W)) * (q * W) ≤ K := Nat.div_mul_le_self K (q * W)
            have hR : ((K / (q * W) : ℕ) : ℝ) * ((q : ℝ) * (W : ℝ)) ≤ (K : ℝ) := by exact_mod_cast this
            exact (le_div_iff₀ (mul_pos (by exact_mod_cast hqp.pos) hW_posR)).mpr hR
          push_cast at h1
          have hφW_nn : (0 : ℝ) ≤ (φ W : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
        have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.one_le
        have hmul := mul_le_mul_of_nonneg_left hcard_R (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
        have hsimp : (1 : ℝ) / (q : ℝ) * (((K : ℝ) / ((q : ℝ) * (W : ℝ)) + 1) * (φ W : ℝ)) =
            ((K : ℝ) * (φ W : ℝ) / (W : ℝ)) * (1 / ((q : ℝ) ^ 2)) + (φ W : ℝ) / (q : ℝ) := by
          field_simp
        have hdiv_le : (φ W : ℝ) / (q : ℝ) ≤ (φ W : ℝ) :=
          div_le_self (Nat.cast_nonneg _) hq_ge1
        linarith
      have hsum1 := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum1
      have hP_lo_sub : P_lo ⊆ Finset.Icc (M + 1) S_sqrt := fun q hq => by
        have h1 := Finset.mem_filter.mp hq
        have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1
        exact Finset.mem_Icc.mpr ⟨h2.1, h1.2⟩
      have hinv_sq : ∑ q ∈ P_lo, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / (M : ℝ) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hP_lo_sub (fun _ _ _ => by positivity))
          (sum_inv_sq_Icc_le M S_sqrt (by omega))
      have hcard_Plo : (P_lo.card : ℝ) ≤ (S_sqrt : ℝ) := by
        have : P_lo.card ≤ (Finset.Icc 1 S_sqrt).card := Finset.card_le_card fun q hq => by
          have := Finset.mem_Icc.mp (hP_lo_sub hq)
          exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
        rw [Nat.card_Icc] at this
        exact_mod_cast (by omega : P_lo.card ≤ S_sqrt)
      have hcoef_nn : 0 ≤ (K : ℝ) * (φ W : ℝ) / (W : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hinv_sq hcoef_nn,
                 mul_le_mul_of_nonneg_right hcard_Plo (Nat.cast_nonneg (φ W))]
    -- Bound `P_hi`: for `q ∈ P_hi`, `|{k ∈ G : q ∣ k}| ≤ K / q`, so sum `≤ K / S_sqrt`.
    have hP_hi : ∑ q ∈ P_hi, (1 : ℝ) / (q : ℝ) * ((G.filter (fun k => q ∣ k)).card : ℝ) ≤
        (K : ℝ) / (S_sqrt : ℝ) := by
      have hterm : ∀ q ∈ P_hi,
          (1 : ℝ) / (q : ℝ) * ((G.filter (fun k => q ∣ k)).card : ℝ) ≤ (K : ℝ) * (1 / ((q : ℝ) ^ 2)) := by
        intro q hq
        have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        have hcard_q : (G.filter (fun k => q ∣ k)).card ≤ K / q := by
          have hinj : Set.InjOn (fun k => k / q) (G.filter (fun k => q ∣ k) : Set ℕ) := by
            intro a ha b hb hab
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
                ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, hab]
          have hsub_q : (G.filter (fun k => q ∣ k)).image (fun k => k / q) ⊆ Finset.Icc 1 (K / q) := by
            intro j hj
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
            have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
            exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Finset.mem_filter.mp hk).2) hqp.pos,
              Nat.div_le_div_right hkI.2⟩
          calc (G.filter (fun k => q ∣ k)).card
              = ((G.filter (fun k => q ∣ k)).image (fun k => k / q)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc 1 (K / q)).card := Finset.card_le_card hsub_q
            _ = K / q := by simp [Nat.card_Icc]
        have hcard_R : ((G.filter (fun k => q ∣ k)).card : ℝ) ≤ (K : ℝ) / (q : ℝ) := by
          have h1 : ((G.filter (fun k => q ∣ k)).card : ℝ) ≤ ((K / q : ℕ) : ℝ) := by exact_mod_cast hcard_q
          have h2 : ((K / q : ℕ) : ℝ) ≤ (K : ℝ) / (q : ℝ) := by
            have : (K / q) * q ≤ K := Nat.div_mul_le_self K q
            have hR : ((K / q : ℕ) : ℝ) * (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast this
            exact (le_div_iff₀ (by exact_mod_cast hqp.pos)).mpr hR
          linarith
        have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
        have hmul := mul_le_mul_of_nonneg_left hcard_R (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
        have hsimp : (1 : ℝ) / (q : ℝ) * ((K : ℝ) / (q : ℝ)) = (K : ℝ) * (1 / ((q : ℝ) ^ 2)) := by
          field_simp
        linarith
      have hsum1 := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at hsum1
      have hP_hi_sub : P_hi ⊆ Finset.Icc (S_sqrt + 1) K := fun q hq => by
        have h1 := Finset.mem_filter.mp hq
        have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1
        exact Finset.mem_Icc.mpr ⟨by omega, h2.2⟩
      have hinv_sq : ∑ q ∈ P_hi, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / (S_sqrt : ℝ) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hP_hi_sub (fun _ _ _ => by positivity))
          (sum_inv_sq_Icc_le S_sqrt K hS_pos)
      calc ∑ q ∈ P_hi, (1 : ℝ) / (q : ℝ) * ((G.filter (fun k => q ∣ k)).card : ℝ)
          ≤ (K : ℝ) * ∑ q ∈ P_hi, (1 : ℝ) / ((q : ℝ) ^ 2) := hsum1
        _ ≤ (K : ℝ) * (1 / (S_sqrt : ℝ)) := mul_le_mul_of_nonneg_left hinv_sq (Nat.cast_nonneg K)
        _ = (K : ℝ) / (S_sqrt : ℝ) := by ring
    -- Combine `hmarkov`, `hswap`, `hsplit_P`, `hP_lo`, `hP_hi` to bound `Bad.card`.
    have hBad_le : (Bad.card : ℝ) ≤
        ((K : ℝ) * (φ W : ℝ)) / (2 * (W : ℝ)) +
        (x / h) * ((φ W : ℝ) * (S_sqrt : ℝ) + (K : ℝ) / (S_sqrt : ℝ)) := by
      have htot : (h / x) * (Bad.card : ℝ) ≤
          ((K : ℝ) * (φ W : ℝ) / (W : ℝ)) * (1 / (M : ℝ)) +
          ((φ W : ℝ) * (S_sqrt : ℝ) + (K : ℝ) / (S_sqrt : ℝ)) := by
        linarith [hmarkov, hswap, hsplit_P, hP_lo, hP_hi]
      have hxh_pos : 0 < x / h := by positivity
      have hmul := mul_le_mul_of_nonneg_left htot (le_of_lt hxh_pos)
      have hlhs : (x / h) * ((h / x) * (Bad.card : ℝ)) = (Bad.card : ℝ) := by field_simp
      have hM_term : (x / h) * (((K : ℝ) * (φ W : ℝ) / (W : ℝ)) * (1 / (M : ℝ))) ≤
          ((K : ℝ) * (φ W : ℝ)) / (2 * (W : ℝ)) := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        have h1 : (x / h) * (1 / (M : ℝ)) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ hM_pos (by norm_num)]
          have : 2 * (x / h) = 2 * x / h := by ring
          linarith
        have h2 : (x / h) * (((K : ℝ) * (φ W : ℝ) / (W : ℝ)) * (1 / (M : ℝ))) =
            ((K : ℝ) * (φ W : ℝ) / (W : ℝ)) * ((x / h) * (1 / (M : ℝ))) := by ring
        rw [h2]
        have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (K : ℝ) * (φ W : ℝ) / (W : ℝ))
        linarith
      linarith
    -- Now lower bound `Good.card = G.card - Bad.card` and divide by `b`!
    have hBad_sub : Bad ⊆ G := Finset.filter_subset _ _
    have hGood_card : (G.card : ℝ) - (Bad.card : ℝ) = (Good.card : ℝ) := by
      have : Good.card = G.card - Bad.card := Finset.card_sdiff hBad_sub
      rw [this, Nat.cast_sub (Finset.card_le_card hBad_sub)]
    -- Note `(K / W) * φ W ≥ (K / W - 1) * φ W` -> `((K : ℝ) / W - 1) * φ W ≤ (K / W : ℕ) * φ W`.
    have hKW_lb : ((K : ℝ) / (W : ℝ) - 1) * (φ W : ℝ) ≤ ((K / W) * φ W : ℝ) := by
      have hdiv : K < (K / W + 1) * W := by
        have := Nat.lt_div_mul_add hW_pos (a := K)
        nlinarith
      have hdivR : (K : ℝ) < ((K / W : ℕ) : ℝ) * (W : ℝ) + (W : ℝ) := by
        have : (K : ℝ) < (((K / W + 1) * W : ℕ) : ℝ) := by exact_mod_cast hdiv
        push_cast at this; linarith
      have h1 : (K : ℝ) / (W : ℝ) - 1 ≤ ((K / W : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hW_posR]; linarith
      have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (φ W))
      push_cast; linarith
    have hGood_lb : ((K : ℝ) * (φ W : ℝ)) / (2 * (W : ℝ)) - ((φ W : ℝ) + 1) -
        (x / h) * ((φ W : ℝ) * (S_sqrt : ℝ) + (K : ℝ) / (S_sqrt : ℝ)) ≤ (Good.card : ℝ) := by
      have h1 : ((K : ℝ) * (φ W : ℝ)) / (W : ℝ) - (φ W : ℝ) - 1 ≤ (G.card : ℝ) := by
        have : ((K : ℝ) / (W : ℝ) - 1) * (φ W : ℝ) = ((K : ℝ) * (φ W : ℝ)) / (W : ℝ) - (φ W : ℝ) := by ring
        linarith [hG_card, hKW_lb]
      linarith [hGood_card, hBad_le]
    -- Compare `K` with `b / m`: `(b : ℝ) / m - 1 ≤ K ≤ (b : ℝ) / m`.
    have hK_le_bm : (K : ℝ) ≤ (b : ℝ) / (m : ℝ) := by
      have : K * m ≤ b - 1 := Nat.div_mul_le_self (b - 1) m
      have hR : (K : ℝ) * (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : K * m ≤ b)
      exact (le_div_iff₀ hm_pos).mpr hR
    have hbm_sub1_le_K : (b : ℝ) / (m : ℝ) - 1 ≤ (K : ℝ) := by
      have hlt : b - 1 < (K + 1) * m := by
        have := Nat.lt_div_mul_add (by omega : 0 < m) (a := b - 1)
        nlinarith
      have hR : (b : ℝ) - 1 < ((K : ℝ) + 1) * (m : ℝ) := by
        have : ((b - 1 : ℕ) : ℝ) < (((K + 1) * m : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [Nat.cast_sub (by omega : 1 ≤ b)] at this
        push_cast at this; linarith
      have : (b : ℝ) ≤ ((K : ℝ) + 1) * (m : ℝ) := by
        have hbm : b ≤ (K + 1) * m := by omega
        have : (b : ℝ) ≤ (((K + 1) * m : ℕ) : ℝ) := by exact_mod_cast hbm
        push_cast at this; linarith
      rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]; linarith
    have hbm1_pos : 0 < (b : ℝ) / (m : ℝ) - 1 := by
      have : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 16 ≤ K)
      have h1 : (b : ℝ) / (m : ℝ) ≥ (K : ℝ) := hK_le_bm
      linarith
    have hsqrt_K : Real.sqrt ((b : ℝ) / (m : ℝ) - 1) ≤ (S_sqrt : ℝ) + 1 := by
      have h1 : (b : ℝ) / (m : ℝ) - 1 ≤ ((S_sqrt + 1 : ℕ) : ℝ) ^ 2 := by
        have hsq : K < (S_sqrt + 1) * (S_sqrt + 1) := Nat.lt_succ_sqrt K
        have hsqR : (K : ℝ) ≤ ((S_sqrt + 1 : ℕ) : ℝ) ^ 2 := by
          have : (K : ℝ) < (((S_sqrt + 1) * (S_sqrt + 1) : ℕ) : ℝ) := by exact_mod_cast hsq
          push_cast at this; nlinarith
        linarith [hbm_sub1_le_K]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by positivity)] at h2
      push_cast at h2; exact h2
    have hS_ge_half_sqrt : Real.sqrt ((b : ℝ) / (m : ℝ) - 1) / 2 ≤ (S_sqrt : ℝ) := by
      have hS2 : (2 : ℝ) ≤ (S_sqrt : ℝ) := by
        have : 4 ≤ K := by omega
        have : 2 ≤ S_sqrt := Nat.le_sqrt.mpr (by omega)
        exact_mod_cast this
      linarith [hsqrt_K]
    have hS_le_sqrt : (S_sqrt : ℝ) ≤ Real.sqrt (K : ℝ) := by
      have h1 : (S_sqrt : ℝ) ^ 2 ≤ (K : ℝ) := by
        have : S_sqrt * S_sqrt ≤ K := Nat.sqrt_le K
        have : ((S_sqrt * S_sqrt : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast this
        push_cast at this; nlinarith
      rw [← Real.sqrt_sq (Nat.cast_nonneg S_sqrt)]
      exact Real.sqrt_le_sqrt h1
    -- Divide `hGood_lb` by `b` and bound each error term cleanly!
    have hdiv_Good := div_le_div_of_nonneg_right hGood_lb (le_of_lt hb_posR)
    have hterm1 : (φ W : ℝ) / (2 * (m : ℝ) * (W : ℝ)) - 1 / ((b : ℝ) / (m : ℝ) - 1) ≤
        ((K : ℝ) * (φ W : ℝ)) / (2 * (W : ℝ)) / (b : ℝ) := by
      have hφW_le_W : (φ W : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
      have h1 : (φ W : ℝ) / (2 * (m : ℝ) * (W : ℝ)) - ((K : ℝ) * (φ W : ℝ)) / (2 * (W : ℝ)) / (b : ℝ) =
          ((b : ℝ) / (m : ℝ) - (K : ℝ)) * (φ W : ℝ) / (2 * (W : ℝ) * (b : ℝ)) := by
        field_simp
      rw [sub_le_iff_le_add]
      have h2 : ((b : ℝ) / (m : ℝ) - (K : ℝ)) * (φ W : ℝ) / (2 * (W : ℝ) * (b : ℝ)) ≤
          1 / ((b : ℝ) / (m : ℝ) - 1) := by
        have hdiff_le1 : (b : ℝ) / (m : ℝ) - (K : ℝ) ≤ 1 := by linarith [hbm_sub1_le_K]
        have hnum : ((b : ℝ) / (m : ℝ) - (K : ℝ)) * (φ W : ℝ) ≤ (W : ℝ) := by
          have : ((b : ℝ) / (m : ℝ) - (K : ℝ)) * (φ W : ℝ) ≤ 1 * (φ W : ℝ) :=
            mul_le_mul_of_nonneg_right hdiff_le1 (Nat.cast_nonneg _)
          linarith
        have hden : (b : ℝ) / (m : ℝ) - 1 ≤ 2 * (b : ℝ) := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have : (b : ℝ) / (m : ℝ) ≤ (b : ℝ) := div_le_self (le_of_lt hb_posR) hm1
          linarith
        rw [div_le_div_iff₀ (by positivity) hbm1_pos]
        nlinarith
      linarith
    have hterm2 : ((φ W : ℝ) + 1) / (b : ℝ) ≤ (2 * (W : ℝ) + 1) / ((b : ℝ) / (m : ℝ) - 1) := by
      have hφW_le_W : (φ W : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hbm_le_b : (b : ℝ) / (m : ℝ) - 1 ≤ (b : ℝ) := by
        have : (b : ℝ) / (m : ℝ) ≤ (b : ℝ) := div_le_self (le_of_lt hb_posR) hm1
        linarith
      rw [div_le_div_iff₀ hb_posR hbm1_pos]
      nlinarith
    have hterm3 : ((φ W : ℝ) * (S_sqrt : ℝ) + (K : ℝ) / (S_sqrt : ℝ)) / (b : ℝ) ≤
        ((W : ℝ) + 2) / Real.sqrt ((b : ℝ) / (m : ℝ) - 1) := by
      have hφW_le_W : (φ W : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
      have hsq_pos : 0 < Real.sqrt ((b : ℝ) / (m : ℝ) - 1) := Real.sqrt_pos.mpr hbm1_pos
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      -- First piece: `φ W * S_sqrt / b ≤ W / √(b/m - 1)` since `S_sqrt ≤ √K ≤ √b` and `√(b/m - 1) ≤ √b`.
      have hp1 : (φ W : ℝ) * (S_sqrt : ℝ) / (b : ℝ) ≤ (W : ℝ) / Real.sqrt ((b : ℝ) / (m : ℝ) - 1) := by
        have hK_le_b : (K : ℝ) ≤ (b : ℝ) := le_trans hK_le_bm (div_le_self (le_of_lt hb_posR) hm1)
        have hS_le_sqb : (S_sqrt : ℝ) ≤ Real.sqrt (b : ℝ) := le_trans hS_le_sqrt (Real.sqrt_le_sqrt hK_le_b)
        have hbm_le_b : (b : ℝ) / (m : ℝ) - 1 ≤ (b : ℝ) := by
          have : (b : ℝ) / (m : ℝ) ≤ (b : ℝ) := div_le_self (le_of_lt hb_posR) hm1
          linarith
        have hsq_le_sqb : Real.sqrt ((b : ℝ) / (m : ℝ) - 1) ≤ Real.sqrt (b : ℝ) := Real.sqrt_le_sqrt hbm_le_b
        have hmul_sq : (S_sqrt : ℝ) * Real.sqrt ((b : ℝ) / (m : ℝ) - 1) ≤ (b : ℝ) := by
          calc (S_sqrt : ℝ) * Real.sqrt ((b : ℝ) / (m : ℝ) - 1)
              ≤ Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) :=
                mul_le_mul hS_le_sqb hsq_le_sqb (le_of_lt hsq_pos) (Real.sqrt_nonneg _)
            _ = (b : ℝ) := Real.mul_self_sqrt (le_of_lt hb_posR)
        rw [div_le_div_iff₀ hb_posR hsq_pos]
        calc (φ W : ℝ) * (S_sqrt : ℝ) * Real.sqrt ((b : ℝ) / (m : ℝ) - 1)
            = (φ W : ℝ) * ((S_sqrt : ℝ) * Real.sqrt ((b : ℝ) / (m : ℝ) - 1)) := by ring
          _ ≤ (W : ℝ) * (b : ℝ) := mul_le_mul hφW_le_W hmul_sq (by positivity) (by positivity)
      -- Second piece: `(K / S_sqrt) / b ≤ 2 / √(b/m - 1)` since `K ≤ b` and `S_sqrt ≥ √(b/m - 1)/2`.
      have hp2 : ((K : ℝ) / (S_sqrt : ℝ)) / (b : ℝ) ≤ 2 / Real.sqrt ((b : ℝ) / (m : ℝ) - 1) := by
        have hK_le_b : (K : ℝ) ≤ (b : ℝ) := le_trans hK_le_bm (div_le_self (le_of_lt hb_posR) hm1)
        rw [div_div, div_le_div_iff₀ (by positivity) hsq_pos]
        have h1 : (K : ℝ) * Real.sqrt ((b : ℝ) / (m : ℝ) - 1) ≤ (b : ℝ) * (2 * (S_sqrt : ℝ)) := by
          calc (K : ℝ) * Real.sqrt ((b : ℝ) / (m : ℝ) - 1)
              ≤ (b : ℝ) * (2 * (S_sqrt : ℝ)) :=
                mul_le_mul hK_le_b (by linarith [hS_ge_half_sqrt]) (le_of_lt hsq_pos) (le_of_lt hb_posR)
        linarith
      rw [add_div]
      have : ((W : ℝ) + 2) / Real.sqrt ((b : ℝ) / (m : ℝ) - 1) =
          (W : ℝ) / Real.sqrt ((b : ℝ) / (m : ℝ) - 1) + 2 / Real.sqrt ((b : ℝ) / (m : ℝ) - 1) := by ring
      linarith
    have hxh_pos : 0 ≤ x / h := by positivity
    have hterm3' := mul_le_mul_of_nonneg_left hterm3 hxh_pos
    have hsplit_div :
        (((K : ℝ) * (φ W : ℝ)) / (2 * (W : ℝ)) - ((φ W : ℝ) + 1) -
          (x / h) * ((φ W : ℝ) * (S_sqrt : ℝ) + (K : ℝ) / (S_sqrt : ℝ))) / (b : ℝ) =
        ((K : ℝ) * (φ W : ℝ)) / (2 * (W : ℝ)) / (b : ℝ) -
        ((φ W : ℝ) + 1) / (b : ℝ) -
        (x / h) * (((φ W : ℝ) * (S_sqrt : ℝ) + (K : ℝ) / (S_sqrt : ℝ)) / (b : ℝ)) := by
      ring
    have hcomb : (2 * (W : ℝ) + 2) / ((b : ℝ) / (m : ℝ) - 1) =
        1 / ((b : ℝ) / (m : ℝ) - 1) + (2 * (W : ℝ) + 1) / ((b : ℝ) / (m : ℝ) - 1) := by ring
    linarith [hAB_card, hdiv_Good, hsplit_div, hterm1, hterm2, hterm3', hcomb]
  -- Take `b → ∞`: the error terms vanish, leaving `(φ W : ℝ) / (2 * m * W) ≤ f x - f (x - h)`.
  have hbm_atTop : Tendsto (fun b : ℕ => (b : ℝ) / (m : ℝ) - 1) atTop atTop := by
    have h1 : Tendsto (fun b : ℕ => (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun b : ℕ => (b : ℝ) / (m : ℝ)) atTop atTop :=
      Tendsto.atTop_div_const hm_pos h1
    exact Tendsto.atTop_add h2 tendsto_const_nhds
  have herr1 : Tendsto (fun b : ℕ => (2 * (W : ℝ) + 2) / ((b : ℝ) / (m : ℝ) - 1)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop hbm_atTop _
  have hsqrt_atTop : Tendsto (fun b : ℕ => Real.sqrt ((b : ℝ) / (m : ℝ) - 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hbm_atTop
  have herr2 : Tendsto (fun b : ℕ => (x / h) * (((W : ℝ) + 2) / Real.sqrt ((b : ℝ) / (m : ℝ) - 1)))
      atTop (𝓝 0) := by
    have h := Tendsto.const_div_atTop hsqrt_atTop ((W : ℝ) + 2)
    simpa using h.const_mul (x / h)
  have hlhs_tend : Tendsto (fun b : ℕ =>
      (φ W : ℝ) / (2 * (m : ℝ) * (W : ℝ)) -
        ((2 * (W : ℝ) + 2) / ((b : ℝ) / (m : ℝ) - 1) +
         (x / h) * (((W : ℝ) + 2) / Real.sqrt ((b : ℝ) / (m : ℝ) - 1))))
      atTop (𝓝 ((φ W : ℝ) / (2 * (m : ℝ) * (W : ℝ)))) := by
    simpa using tendsto_const_nhds.sub (herr1.add herr2)
  have hmain : (φ W : ℝ) / (2 * (m : ℝ) * (W : ℝ)) ≤ f x - f (x - h) :=
    le_of_tendsto_of_tendsto hlhs_tend hdiff_tend hlow
  -- Apply `primorial_totient_lower_bound M`.
  have hprim := primorial_totient_lower_bound M
  have hdiv2m : (1 / (2 * Real.sqrt (2 * (M : ℝ) + 1))) / (2 * (m : ℝ)) ≤
      ((φ W : ℝ) / (W : ℝ)) / (2 * (m : ℝ)) :=
    div_le_div_of_nonneg_right hprim (by positivity)
  have hl : (1 / (2 * Real.sqrt (2 * (M : ℝ) + 1))) / (2 * (m : ℝ)) =
      1 / (4 * (m : ℝ) * Real.sqrt (2 * (M : ℝ) + 1)) := by ring
  have hr : ((φ W : ℝ) / (W : ℝ)) / (2 * (m : ℝ)) = (φ W : ℝ) / (2 * (m : ℝ) * (W : ℝ)) := by ring
  linarith

/-- **Dense Non-Differentiability Theorem for Erdős Problem #50**:
For ANY distribution function `f` of `φ(n)/n` and ANY integer `m ≥ 1`, `f` has **no finite
derivative** within `[0, 1]` at the totient value `x = φ(m) / m`. -/
theorem erdos_50_not_deriv_at_totient_values {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) ((φ m : ℝ) / (m : ℝ)) := by
  rintro ⟨y, hy⟩
  set x : ℝ := (φ m : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hφm_pos : (0 : ℝ) < (φ m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  have hx_pos : 0 < x := div_pos hφm_pos hm_pos
  have hx_le1 : x ≤ 1 := by
    rw [div_le_one hm_pos]
    exact_mod_cast Nat.totient_le m
  -- Extract slope convergence along `x - h_k → x` from `HasDerivWithinAt`.
  have hslope := hy.tendsto_slope_zero_left
  -- Actually use `hasDerivWithinAt_iff_tendsto_slope` directly along the sequence `h_k = x / (k + 2)`.
  have hseq : Tendsto (fun k : ℕ => x - x / ((k : ℝ) + 2)) atTop (𝓝[Set.Icc 0 1 \ {x}] x) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h0 : Tendsto (fun k : ℕ => x / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
          Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
        exact Tendsto.const_div_atTop h1 x
      simpa using tendsto_const_nhds.sub h0
    · refine Eventually.of_forall fun k => ?_
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_pos : 0 < x / ((k : ℝ) + 2) := div_pos hx_pos (by linarith)
      have hdiv_lt : x / ((k : ℝ) + 2) < x := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      simp only [Set.mem_singleton_iff]
      linarith
  have hderiv_seq : Tendsto (fun k : ℕ => (f x - f (x - x / ((k : ℝ) + 2))) / (x / ((k : ℝ) + 2)))
      atTop (𝓝 y) := by
    have hcomp := (hasDerivWithinAt_iff_tendsto_slope.mp hy).comp hseq
    refine hcomp.congr fun k => ?_
    simp only [Function.comp_apply, slope_def_field]
    have hne : x / ((k : ℝ) + 2) ≠ 0 := ne_of_gt (div_pos hx_pos (by positivity))
    have hsub : x - x / ((k : ℝ) + 2) - x = -(x / ((k : ℝ) + 2)) := by ring
    rw [hsub]
    field_simp
    ring
  -- On the other hand, `dist_left_increment_ge_at_totient` forces the slope to tend to `+∞`!
  have hslope_atTop : Tendsto (fun k : ℕ => (f x - f (x - x / ((k : ℝ) + 2))) / (x / ((k : ℝ) + 2)))
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ?_ (f := fun k : ℕ =>
        ((k : ℝ) + 2) / (4 * (m : ℝ) * x * Real.sqrt (4 * ((k : ℝ) + 2) + 9)))
    · filter_upwards [eventually_ge_atTop m] with k hk
      set h := x / ((k : ℝ) + 2)
      have hh0 : 0 < h := div_pos hx_pos (by positivity)
      have hhx : h < x := by
        dsimp [h]
        rw [div_lt_iff₀ (by positivity)]
        have : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      have hinc := dist_left_increment_ge_at_totient hf hm hh0 hhx
      set M : ℕ := max m (Nat.ceil (2 * x / h) + 1)
      have h2xh : 2 * x / h = 2 * ((k : ℝ) + 2) := by
        dsimp [h]; field_simp
      have hceil_le : Nat.ceil (2 * x / h) ≤ 2 * (k + 2) := by
        rw [h2xh]
        have : (2 * ((k : ℝ) + 2)) = ((2 * (k + 2) : ℕ) : ℝ) := by push_cast; ring
        rw [this, Nat.ceil_natCast]
      have hM_le : (M : ℝ) ≤ 2 * ((k : ℝ) + 2) + 1 := by
        have hM_nat : M ≤ 2 * (k + 2) + 1 := by
          dsimp [M]
          exact max_le (by omega) (by omega)
        have : (M : ℝ) ≤ ((2 * (k + 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hM_nat
        push_cast at this; linarith
      have hsqrt_le : Real.sqrt (2 * (M : ℝ) + 1) ≤ Real.sqrt (4 * ((k : ℝ) + 2) + 9) := by
        apply Real.sqrt_le_sqrt
        linarith
      have hdiv_ge := div_le_div_of_nonneg_right hinc (le_of_lt hh0)
      have hlhs : ((k : ℝ) + 2) / (4 * (m : ℝ) * x * Real.sqrt (4 * ((k : ℝ) + 2) + 9)) ≤
          (1 / (4 * (m : ℝ) * Real.sqrt (2 * (M : ℝ) + 1))) / h := by
        dsimp [h]
        have hsqrt1 : 0 < Real.sqrt (2 * (M : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
        have hsqrt2 : 0 < Real.sqrt (4 * ((k : ℝ) + 2) + 9) := Real.sqrt_pos.mpr (by positivity)
        rw [div_div_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : ((k : ℝ) + 2) * (4 * (m : ℝ) * Real.sqrt (2 * (M : ℝ) + 1) * x) ≤
            ((k : ℝ) + 2) * (4 * (m : ℝ) * x * Real.sqrt (4 * ((k : ℝ) + 2) + 9)) := by
          have : 4 * (m : ℝ) * Real.sqrt (2 * (M : ℝ) + 1) * x ≤
              4 * (m : ℝ) * x * Real.sqrt (4 * ((k : ℝ) + 2) + 9) := by
            have := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 4 * (m : ℝ) * x)
            linarith
          exact mul_le_mul_of_nonneg_left this (by positivity)
        linarith
      linarith
    · -- `((k + 2) / (4 * m * x * √(4*(k+2) + 9))) → +∞`.
      rw [tendsto_atTop_atTop]
      intro C
      -- For `k` large enough, `√(4*(k+2) + 9) ≤ 3 * √(k + 2)`, so ratio `≥ √(k + 2) / (12 * m * x)`.
      set B := max 0 C
      refine ⟨Nat.ceil ((12 * (m : ℝ) * x * B) ^ 2), fun k hk => ?_⟩
      have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hsq_le : Real.sqrt (4 * ((k : ℝ) + 2) + 9) ≤ 3 * Real.sqrt ((k : ℝ) + 2) := by
        have h9 : 4 * ((k : ℝ) + 2) + 9 ≤ 9 * ((k : ℝ) + 2) := by
          have : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          linarith
        calc Real.sqrt (4 * ((k : ℝ) + 2) + 9)
            ≤ Real.sqrt (9 * ((k : ℝ) + 2)) := Real.sqrt_le_sqrt h9
          _ = Real.sqrt 9 * Real.sqrt ((k : ℝ) + 2) := Real.sqrt_mul (by norm_num) _
          _ = 3 * Real.sqrt ((k : ℝ) + 2) := by
              rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hB_le : 12 * (m : ℝ) * x * B ≤ Real.sqrt ((k : ℝ) + 2) := by
        have h1 : (12 * (m : ℝ) * x * B) ^ 2 ≤ (k : ℝ) + 2 := by
          have hc : (12 * (m : ℝ) * x * B) ^ 2 ≤ (Nat.ceil ((12 * (m : ℝ) * x * B) ^ 2) : ℝ) :=
            Nat.le_ceil _
          have hkR : (Nat.ceil ((12 * (m : ℝ) * x * B) ^ 2) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by positivity)] at h2
      have hCB : C ≤ B := le_max_right 0 C
      have hden_pos : 0 < 4 * (m : ℝ) * x * Real.sqrt (4 * ((k : ℝ) + 2) + 9) := by positivity
      rw [le_div_iff₀ hden_pos]
      have h1 : C * (4 * (m : ℝ) * x * Real.sqrt (4 * ((k : ℝ) + 2) + 9)) ≤
          B * (4 * (m : ℝ) * x * (3 * Real.sqrt ((k : ℝ) + 2))) := by
        calc C * (4 * (m : ℝ) * x * Real.sqrt (4 * ((k : ℝ) + 2) + 9))
            ≤ B * (4 * (m : ℝ) * x * Real.sqrt (4 * ((k : ℝ) + 2) + 9)) :=
              mul_le_mul_of_nonneg_right hCB (le_of_lt hden_pos)
          _ ≤ B * (4 * (m : ℝ) * x * (3 * Real.sqrt ((k : ℝ) + 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (by positivity)) (le_max_left 0 C)
      have h2 : B * (4 * (m : ℝ) * x * (3 * Real.sqrt ((k : ℝ) + 2))) =
          (12 * (m : ℝ) * x * B) * Real.sqrt ((k : ℝ) + 2) := by ring
      have h3 : (12 * (m : ℝ) * x * B) * Real.sqrt ((k : ℝ) + 2) ≤
          Real.sqrt ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hB_le (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt (le_of_lt hk2_pos)] at h3
      linarith
  exact not_tendsto_atTop_of_tendsto_nhds hderiv_seq hslope_atTop

/-- Corollary: `f` is not differentiable at `x = 1`. -/
theorem erdos_50_not_deriv_at_one {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) 1 := by
  have h := erdos_50_not_deriv_at_totient_values hf (m := 1) le_rfl
  simpa using h

/-- Corollary: No totient value `x = φ(m)/m` (`m ≥ 1`) can have a positive derivative `f'(x) > 0`. -/
theorem erdos_50_no_pos_deriv_at_totient_values {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f)
    {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) ((φ m : ℝ) / (m : ℝ)) := by
  rintro ⟨y, _, hy⟩
  exact erdos_50_not_deriv_at_totient_values hf hm ⟨y, hy⟩

end Erdos50
