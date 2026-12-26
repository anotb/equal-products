module

public import Runs.ExtremaSlopes
public import Runs.ExtremaRatio

@[expose] public section

noncomputable section

namespace Consecutive.Extrema

open Polynomial Finset

variable {a b k l i j : ℕ}

theorem slope_longer (ha : 0 < a) (hb : 0 < b) (hl : 3 ≤ l) (hkl : l < k) :
    (∃ B, Slope (poly a k) (poly b l) B) ∨ (∃ B, Slope (poly b l) (poly a k) B) := by
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · rcases Nat.mod_two_eq_zero_or_one l with he' | ho'
    · exact Or.inl (slope_both_even ha hb hl hkl he he')
    · exact Or.inr (slope_even_odd ha hb hl hkl he ho')
  · rcases Nat.mod_two_eq_zero_or_one l with he' | ho'
    · exact Or.inl (slope_odd_even ha hb hl hkl ho he')
    · exact Or.inl (slope_both_odd ha hb hl hkl ho ho')

/-- For any two distinct scaled consecutive products of lengths at least
three, the derivative on one side has a rational factor whose critical
values avoid sufficiently many derivative roots on the other side. -/
theorem slope_or_rev (ha : 0 < a) (hb : 0 < b) (hk : 3 ≤ k) (hl : 3 ≤ l)
    (hd : k ≠ l ∨ a ≠ b) :
    (∃ B, Slope (poly a k) (poly b l) B) ∨ (∃ B, Slope (poly b l) (poly a k) B) := by
  rcases lt_trichotomy l k with h | h | h
  · exact slope_longer ha hb hl h
  · subst l
    rcases lt_or_gt_of_ne (hd.resolve_left (by simp)) with h | h
    · exact Or.inr (slope_equal ha h hk)
    · exact Or.inl (slope_equal hb h hk)
  · exact (slope_longer hb ha hk h).symm

end Consecutive.Extrema

end
