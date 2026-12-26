module

public import Runs.FinalPair
public import Runs.FinalBlocks
public import Runs.RatioLow

@[expose] public section

/-! # Finiteness under the two divisor estimates and reciprocal-prime law -/

namespace Consecutive.Final

open Ratio Endpoint

theorem erdos_388_general_of_laws (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (fixed : FixedExclusion b) (moving : PairEstimate) (primeSums : MangoldtLaw) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 2 < k₁ ∧ 2 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      a * ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = b * ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite :=
  general_of_estimates a b ha hb fixed moving.highPair (eventually_no_low primeSums ha hb)

theorem erdos_388_of_laws (fixed : FixedExclusion 1)
    (moving : PairEstimate) (primeSums : MangoldtLaw) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite :=
  main_of_estimates fixed moving.highPair
    (eventually_no_low primeSums zero_lt_one zero_lt_one)

end Consecutive.Final
