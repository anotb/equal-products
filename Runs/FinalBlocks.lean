module

public import Runs.FinalHigh
public import Runs.RatioFixed

@[expose] public section

/-! # A finite bound for the first length suffices

This file combines the unconditional fixed-pair theorem with the
sequence reductions, and proves the fixed-ratio finiteness conclusions
under the three remaining analytic and common-divisor inputs. -/

namespace Consecutive.Final

open Ratio Filter Real

variable {a b : ℕ}

theorem fixedPair (ha : 0 < a) (hb : 0 < b) : FixedPair a b := fixed_pair ha hb

/-- A bounded first length suffices for finiteness, even if there is
no given bound for the second length or for either starting point. -/
theorem finite_bounded_first (ha : 0 < a) (hb : 0 < b) (K : ℕ) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 2 < k₁ ∧ 2 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      a * ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = b * ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j) ∧
      k₁ ≤ K}.Finite := by
  let f := fun k l : ℕ => fun z : ℕ × ℕ => (z.1,k,z.2,l)
  let A := fun k l : ℕ => {(x,y) : ℕ × ℕ | x+k ≤ y ∧ a * P x k = b * P y l}
  have hs : (⋃ k ∈ Set.Ioc 2 K, ⋃ l ∈ Set.Ioc 2 k, f k l '' A k l).Finite :=
    (Set.finite_Ioc 2 K).biUnion fun k _ =>
      (Set.finite_Ioc 2 k).biUnion fun l hl =>
        (fixed_pair ha hb k l hl.1 hl.2).image (f k l)
  refine ((finite_k_lt_l a b hb).union hs).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq,hK⟩
  rcases lt_or_ge k l with hkl | hkl
  · exact Or.inl ⟨by omega,hxy,hkl,heq⟩
  · exact Or.inr (Set.mem_biUnion ⟨hk,hK⟩
      (Set.mem_biUnion ⟨hl,hkl⟩ ⟨(x,y),⟨hxy,heq⟩,rfl⟩))

/-- The fixed-ratio finiteness reduction. -/
theorem general_of_estimates (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hfixed : FixedExclusion b) (hpair : HighPair) (hlow : PolynomialExclusion a b) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 2 < k₁ ∧ 2 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      a * ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = b * ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite :=
  general_of_bound ha hb (fixedPair ha hb) hfixed (longBound_of_pair ha hb hpair hlow)

/-- The equal-product finiteness reduction. -/
theorem main_of_estimates (hfixed : FixedExclusion 1)
    (hpair : HighPair) (hlow : PolynomialExclusion 1 1) :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite := by
  refine (general_of_estimates 1 1 zero_lt_one zero_lt_one hfixed hpair hlow).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq⟩
  exact ⟨by omega, by omega, hxy, congrArg (fun t : ℕ => 1*t) heq⟩

end Consecutive.Final
