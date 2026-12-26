module

public import Runs.EndpointBasic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

theorem small_prime_cost (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p e : ℕ, 2 ≤ p →
      (e : ℝ) + 1 ≤ B * (((p:ℝ)^e)^ε) := by
  let t := (2:ℝ)^ε - 1
  have ht : 0 < t := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
  refine ⟨1 + 1 / t, by linarith [show 0 < 1/t by positivity], ?_⟩
  intro p e hp
  have he : 1 + (e:ℝ) * t ≤ ((p:ℝ)^e)^ε := by
    refine (one_add_mul_le_pow (by linarith : -2 ≤ t) e).trans ?_
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm, Real.rpow_mul_natCast
      (Nat.cast_nonneg p)]
    apply pow_le_pow_left₀ (by linarith)
    rw [show 1 + t = (2:ℝ)^ε by dsimp [t]; ring]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 + 1/t))
  field_simp
  nlinarith [show 0 ≤ (e:ℝ) * t^2 by positivity]

theorem divisor_cost (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ D * (n:ℝ)^ε := by
  obtain ⟨B,hB,h⟩ := small_prime_cost ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hε).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 2))
  refine ⟨B^T, one_le_pow₀ hB, ?_⟩
  intro n hn
  have hf : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  have hprod : ∏ p ∈ n.primeFactors, ((p:ℝ) ^ n.factorization p)^ε = (n:ℝ)^ε := by
    rw [Real.finsetProd_rpow _ _ (by intros; positivity)]
    congr 1
    exact_mod_cast hf
  rw [Nat.card_divisors hn.ne', Nat.cast_prod, ← hprod]
  let small := n.primeFactors.filter (· < T)
  have hs : #small ≤ T := by
    rw [← card_range T]
    exact card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < T then B else 1) * ((p:ℝ) ^ n.factorization p)^ε := by
      apply prod_le_prod₀ (by intro; intros; positivity)
      intro p hp
      have hp' := (Nat.prime_of_mem_primeFactors hp).two_le
      rw [Nat.cast_add, Nat.cast_one]
      split_ifs with ht
      · exact h p (n.factorization p) hp'
      · rw [one_mul, ← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm,
          Real.rpow_mul_natCast (Nat.cast_nonneg p)]
        have h₁ : (n.factorization p:ℝ)+1 ≤ (2:ℝ)^(n.factorization p) := by
          exact_mod_cast (Nat.lt_two_pow_self (n:=n.factorization p))
        exact h₁.trans (pow_le_pow_left₀ (by norm_num) (hT p (le_of_not_gt ht)) _)
    _ ≤ _ := by
      rw [prod_mul_distrib, ← prod_filter, prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hs) (by positivity)

end Consecutive.Endpoint

end
