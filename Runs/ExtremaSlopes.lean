module

public import Runs.ExtremaSixFour

@[expose] public section

noncomputable section

namespace Consecutive.Extrema

open Polynomial Finset

variable {a b k l i j : ℕ}

theorem slope_of (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hl : 0 < l)
    {B : ℚ[X]} (hd : B ∣ (poly b l).derivative)
    (h : k*l < l * (unmatched (poly a k) (poly b l) B).ncard + k * B.natDegree) :
    Slope (poly a k) (poly b l) B := by
  have hne := deriv_nonzero hb hl
  refine ⟨ne_zero_of_dvd_ne_zero hne hd, hd,
    (critical_split hb l).of_dvd (Polynomial.map_ne_zero hne)
      (Polynomial.map_dvd (algebraMap ℚ ℝ) hd),
    (critical_sep hb hl).of_dvd hd, critical_split ha k, critical_sep ha hk, ?_⟩
  simpa only [poly_natDegree ha, poly_natDegree hb] using h

theorem full_slope (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hl : 0 < l)
    (h : k < l * (unmatched (poly a k) (poly b l) (poly b l).derivative).ncard) :
    Slope (poly a k) (poly b l) (poly b l).derivative := by
  apply slope_of ha hb hk hl (dvd_refl _)
  rw [deriv_degree hb]
  have e := congrArg (k * ·) (Nat.sub_add_cancel (show 1 ≤ l from hl))
  rw [mul_add, mul_one] at e
  omega

theorem slope_equal (hb : 0 < b) (hab : b < a) (hk : 3 ≤ k) :
    ∃ B, Slope (poly a k) (poly b k) B := by
  refine ⟨_, full_slope (hb.trans hab) hb (by omega) (by omega) ?_⟩
  exact lt_of_lt_of_le (by omega : k < k * 2)
    (Nat.mul_le_mul_left _ (equal_length_two hb hab hk))

theorem slope_both_odd (ha : 0 < a) (hb : 0 < b) (hl : 3 ≤ l) (hkl : l < k)
    (hk' : k % 2 = 1) (hl' : l % 2 = 1) :
    ∃ B, Slope (poly a k) (poly b l) B := by
  refine ⟨_, full_slope ha hb (by omega) (by omega) ?_⟩
  have hm := hits_le_odd ha hk' (values_finite (poly b l) (poly b l).derivative)
  have ht := values_le (poly b l) (poly b l).derivative
  rw [deriv_degree hb] at ht
  have h := hits_bound ha k (poly b l) (poly b l).derivative
  have h₀ : k-l ≤ (unmatched (poly a k) (poly b l) (poly b l).derivative).ncard := by
    omega
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left l h₀)
  have he : 2 ≤ k-l := by omega
  nlinarith [Nat.sub_add_cancel hkl.le, Nat.mul_le_mul_left (k-l) hl]

theorem slope_odd_even (ha : 0 < a) (hb : 0 < b) (hl : 3 ≤ l) (hkl : l < k)
    (hk' : k % 2 = 1) (hl' : l % 2 = 0) :
    ∃ B, Slope (poly a k) (poly b l) B := by
  refine ⟨_, full_slope ha hb (by omega) (by omega) ?_⟩
  have hm := (hits_le_odd ha hk' (values_finite (poly b l) (poly b l).derivative)).trans
    (values_even_le hb hl')
  have h := hits_bound ha k (poly b l) (poly b l).derivative
  have h₀ : k-l+1 ≤ (unmatched (poly a k) (poly b l) (poly b l).derivative).ncard := by
    omega
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left l h₀)
  nlinarith [Nat.sub_add_cancel hkl.le, Nat.mul_le_mul_left (k-l) hl]

theorem slope_even_odd (ha : 0 < a) (hb : 0 < b) (hl : 3 ≤ l) (hkl : l < k)
    (hk' : k % 2 = 0) (hl' : l % 2 = 1) :
    ∃ B, Slope (poly b l) (poly a k) B := by
  refine ⟨_, full_slope hb ha (by omega) (by omega) ?_⟩
  have hm := values_odd_avoid b hl' ha hk'
  have h := hits_bound hb l (poly a k) (poly a k).derivative
  have h₀ : 1 ≤ (unmatched (poly b l) (poly a k) (poly a k).derivative).ncard := by
    omega
  exact lt_of_lt_of_le (by omega : l < k*1) (Nat.mul_le_mul_left k h₀)

theorem slope_both_even (ha : 0 < a) (hb : 0 < b) (hl : 3 ≤ l) (hkl : l < k)
    (hk' : k % 2 = 0) (hl' : l % 2 = 0) :
    ∃ B, Slope (poly a k) (poly b l) B := by
  by_cases h : k = 6 ∧ l = 4
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, full_slope ha hb (by decide) (by decide) ?_⟩
    exact lt_of_lt_of_le (by decide : 6 < 4*4) (Nat.mul_le_mul_left _ (six_four ha hb))
  obtain ⟨B, hd, hn, hv⟩ := omit_centre hb (by omega) hl'
  refine ⟨B, slope_of ha hb (by omega) (by omega) hd ?_⟩
  rw [hn]
  have hm := hits_le_twice ha k (values_finite (poly b l) B)
  have hc := hits_bound ha k (poly b l) B
  have h₀ : k-l+1 ≤ (unmatched (poly a k) (poly b l) B).ncard := by omega
  have he := congrArg (k * ·) (Nat.sub_add_cancel (by omega : 2 ≤ l))
  rw [mul_add] at he
  have ht : 2*k < l*(k-l+1) := by
    have e : 2 ≤ k-l := by omega
    by_cases h₄ : l = 4
    · subst l; omega
    · have h₆ : 6 ≤ l := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le e
      rw [hd]
      have hkd : k = l + (2 + d) := by omega
      nlinarith [Nat.mul_le_mul_right d h₆]
  have hm' := Nat.mul_le_mul_left l h₀
  omega

end Consecutive.Extrema

end
