module

public import Runs.FinalBridge
public import Runs.FinalSubcubic
public import Runs.EndpointLow

@[expose] public section

/-! # Finiteness with an endpoint constraint and reduction to two estimates

The first two theorems have no divisor-estimate hypotheses. The two
statements at the end retain exactly those hypotheses. -/

namespace Consecutive.Final

open Ratio Filter

theorem polynomialExclusion {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    PolynomialExclusion a b := Consecutive.Endpoint.eventually_no_low ha hb

/-- For any fixed exponent C, if the later interval has length
strictly greater than C then the earlier starting point eventually
exceeds k^C. Neither y nor the later length has an upper bound. -/
theorem finite_power_range {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (C : ℝ) (hC : 0 ≤ C) :
    {(x,k,y,l) : ℕ × ℕ × ℕ × ℕ | 2 < k ∧ 2 < l ∧ x+k ≤ y ∧
      a * P x k = b * P y l ∧ C < l ∧ (x : ℝ) ≤ (k : ℝ)^C}.Finite := by
  let r := (↑(⌊C⌋₊+1) : ℝ)
  have h : C < r := by simpa [r] using Nat.lt_floor_add_one C
  have hr : 1 ≤ r := Nat.one_le_cast.mpr (Nat.succ_pos _)
  refine (finite_below_second_length ha hb (polynomialExclusion ha hb)
    r (r-C) hr (sub_pos.mpr h) (sub_le_self _ hC)).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq,hCl,hx⟩
  have hl' : ⌊C⌋₊ < l := (Nat.floor_lt hC).mpr hCl
  exact ⟨hk,hl,hxy,heq,Nat.cast_le.mpr hl',by simpa only [sub_sub_cancel] using hx⟩

/-- The original problem in the range x ≤ k^(4-ε), with no
restriction on the separation of the intervals. -/
theorem finite_erdos_388_below_four (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 4) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j) ∧
      (m₁ : ℝ) ≤ (k₁ : ℝ)^(4-ε)}.Finite := by
  refine (finite_power_range (a:=1) (b:=1) zero_lt_one zero_lt_one (4-ε)
    (sub_nonneg.mpr hε')).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq,hx⟩
  have hl' : (4 : ℝ) ≤ l := by exact_mod_cast (show 4 ≤ l by omega)
  exact ⟨by omega, by omega, hxy, congrArg (fun t : ℕ => 1*t) heq, by linarith, hx⟩

theorem erdos_388_general_of_divisor_estimates (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (fixed : FixedExclusion b) (moving : PairEstimate) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 2 < k₁ ∧ 2 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      a * ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = b * ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite :=
  erdos_388_general_of_laws a b ha hb fixed moving Endpoint.mangoldtLaw

theorem erdos_388_of_divisor_estimates (fixed : FixedExclusion 1) (moving : PairEstimate) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite :=
  erdos_388_of_laws fixed moving Endpoint.mangoldtLaw

end Consecutive.Final
