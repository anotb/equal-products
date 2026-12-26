module

public import Runs.RatioSlope
public import Runs.Extrema

/-! # Finiteness of each fixed pair of lengths in Erdős problem 388

The proof uses ordinary abc and a polynomial construction on the two
sets of critical values. No theorem on integral points on curves is needed. -/

@[expose] public section

namespace Consecutive.Ratio

open Polynomial Consecutive.Extrema

variable {a b k l : ℕ}

private theorem eval_poly_nat (a k x : ℕ) :
    (poly a k).eval (x : ℚ) = (↑(a * P x k) : ℚ) := aeval_poly_nat a k x

private theorem finite_of_threshold (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hl : 0 < l)
    (N : ℕ) (hN : ∀ x y z : ℕ, N ≤ x → N ≤ y → N ≤ z →
      (poly a k).eval (x : ℚ) = z → (poly b l).eval (y : ℚ) = z → False) :
    {(x,y) : ℕ × ℕ | a * P x k = b * P y l}.Finite := by
  let Z := N + a*(N+k)^k + b*(N+l)^l
  refine (Set.finite_Iic (Z,Z)).subset ?_
  rintro ⟨x,y⟩ (he : a * P x k = b * P y l)
  let z := a * P x k
  have hx : x + 1 ≤ z :=
    (Nat.le_self_pow hk.ne' _).trans ((pow_le_P x k).trans (Nat.le_mul_of_pos_left _ ha))
  have hy : y + 1 ≤ z :=
    (Nat.le_self_pow hl.ne' _).trans ((pow_le_P y l).trans
      ((Nat.le_mul_of_pos_left _ hb).trans_eq he.symm))
  have hz : z ≤ Z := by
    by_contra! h
    have hx' : N ≤ x := by
      by_contra! h'
      have : z ≤ a*(N+k)^k := Nat.mul_le_mul_left _ ((P_le_pow x k).trans
        (Nat.pow_le_pow_left (by omega) _))
      unfold Z at h
      omega
    have hy' : N ≤ y := by
      by_contra! h'
      have : z ≤ b*(N+l)^l := he.trans_le (Nat.mul_le_mul_left _ ((P_le_pow y l).trans
        (Nat.pow_le_pow_left (by omega) _)))
      unfold Z at h
      omega
    exact hN x y z hx' hy' (by unfold Z at h; omega)
      (eval_poly_nat _ _ _) ((eval_poly_nat _ _ _).trans (by rw [← he]))
  exact ⟨show x ≤ Z by omega, show y ≤ Z by omega⟩

/-- For distinct polynomials of the indicated form, finiteness holds
without requiring the two blocks to be disjoint. -/
theorem finite_distinct_polynomials (ha : 0 < a) (hb : 0 < b) (hk : 2 < k) (hl : 2 < l)
    (hd : k ≠ l ∨ a ≠ b) :
    {(x,y) : ℕ × ℕ | a * P x k = b * P y l}.Finite := by
  have h₁ : 0 < (poly a k).natDegree := by rw [poly_natDegree ha]; omega
  have h₂ : 0 < (poly b l).natDegree := by rw [poly_natDegree hb]; omega
  rcases slope_or_rev ha hb hk hl hd with ⟨B,hB⟩ | ⟨B,hB⟩
  · obtain ⟨N,hN⟩ := Transfer.no_large_solution hB h₁ h₂
    exact finite_of_threshold ha hb (by omega) (by omega) N hN
  · obtain ⟨N,hN⟩ := Transfer.no_large_solution hB h₂ h₁
    exact finite_of_threshold ha hb (by omega) (by omega) N fun x y z hx hy hz hfx hgy =>
      hN y x z hy hx hz hgy hfx

/-- Finiteness for any fixed pair of lengths at least three. -/
theorem finite_fixed_lengths (ha : 0 < a) (hb : 0 < b) (hk : 2 < k) (hl : 2 < l) :
    {(x,y) : ℕ × ℕ | x+k ≤ y ∧ a * P x k = b * P y l}.Finite := by
  by_cases hd : k ≠ l ∨ a ≠ b
  · exact (finite_distinct_polynomials ha hb hk hl hd).subset fun _ h => h.2
  · push Not at hd
    refine Set.finite_empty.subset ?_
    rintro ⟨x,y⟩ ⟨hxy,he⟩
    have := length_lt_of_multiplier_le hd.2.le hb (by omega) hxy he
    omega

theorem fixed_pair (ha : 0 < a) (hb : 0 < b) (k l : ℕ) (hl : 2 < l) (hlk : l ≤ k) :
    {(x,y) : ℕ × ℕ | x+k ≤ y ∧ a * P x k = b * P y l}.Finite :=
  finite_fixed_lengths ha hb (hl.trans_le hlk) hl

end Consecutive.Ratio
