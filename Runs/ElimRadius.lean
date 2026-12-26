module

public import Runs.ElimLog

/-!
# Widths of the target grid and its projected intervals
-/

@[expose] public section
namespace Consecutive.Elim.Direction
open Real Consecutive.Detect

variable {A k l hx hy H U x y : ℕ} {c : ℝ}

/-- Largest possible displacement of the form within the target grid. -/
def radius (ν : Direction A k l) (hx hy : ℕ) : ℕ :=
  ν.val.1.natAbs * hx + ν.val.2.natAbs * hy

lemma value_displacement (ν : Direction A k l) (u : Bool → ℤ)
    (hx' : |u false| ≤ hx) (hy' : |u true| ≤ hy) :
    |directionValue u ν| ≤ ν.radius hx hy := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,radius,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  simp only [Int.natCast_natAbs]
  exact add_le_add (mul_le_mul_of_nonneg_left hx' (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy' (abs_nonneg _))

lemma coeff_length_X (ν : Direction A k l) :
    ν.val.1.natAbs * k ≤ A*A*ν.length := by
  have ha := ν.property.1
  have h := ν.property.2.2.2.2
  by_cases h0 : ν.val.1 = 0
  · simp [h0]
  have hA : 1 ≤ A := by omega
  rw [mul_assoc]
  apply Nat.mul_le_mul ha
  unfold length
  rw [ite_eq_right h0]
  split
  · exact Nat.le_mul_of_pos_left _ hA
  · omega

lemma coeff_length_Y (ν : Direction A k l) :
    ν.val.2.natAbs * l ≤ A*A*ν.length := by
  have ha := ν.property.2.1
  have h := ν.property.2.2.2.2
  by_cases h0 : ν.val.2 = 0
  · simp [h0]
  have hA : 1 ≤ A := by omega
  rw [mul_assoc]
  apply Nat.mul_le_mul ha
  unfold length
  rw [ite_eq_right h0]
  split
  · exact Nat.le_mul_of_pos_left _ hA
  · omega

lemma radius_bound (ν : Direction A k l) (hx' : H*hx ≤ k) (hy' : H*hy ≤ l) :
    H * ν.radius hx hy ≤ 2*A*A*ν.length := by
  rw [radius,mul_add,mul_left_comm H,mul_left_comm H]
  apply (Nat.add_le_add ((Nat.mul_le_mul_left _ hx').trans ν.coeff_length_X)
    ((Nat.mul_le_mul_left _ hy').trans ν.coeff_length_Y)).trans
  exact le_of_eq (by ring)

lemma radius_small (ν : Direction A k l) (hH : 0 < H) (hU : 4*A*A ≤ H*U)
    (hx' : H*hx ≤ k) (hy' : H*hy ≤ l) :
    2*ν.radius hx hy ≤ U*ν.length := by
  apply Nat.le_of_mul_le_mul_left _ hH
  rw [mul_left_comm H, ← mul_assoc H U]
  apply (Nat.mul_le_mul_left 2 (ν.radius_bound hx' hy')).trans
  apply le_trans _ (Nat.mul_le_mul_right ν.length hU)
  exact le_of_eq (by ring)

lemma length_le_max (ν : Direction A k l) : ν.length ≤ max k l := by
  unfold length
  split_ifs <;> omega

lemma value_large (ν : Direction A k l)
    (hr : 2*ν.radius hx hy ≤ U*ν.length)
    (hc : 0 < c) (hc1 : c ≤ 1) (hsep : Separation A c x y)
    (hbig : 4*(U:ℝ)*(max k l:ℕ) ≤ c * min (x:ℝ) (y:ℝ)) :
    2 * (ν.radius hx hy + (↑(U*ν.length : ℕ):ℤ)) ≤ |directionValue (point x y) ν| := by
  have h : 4*(U:ℝ)*(max k l:ℕ) ≤ |(directionValue (point x y) ν : ℝ)| :=
    (hbig.trans (mul_le_mul_of_nonneg_left (min_le_scale ν x y) hc.le)).trans
      (value_lower ν hc1 hsep)
  have he : 4*(U:ℤ)*(max k l:ℕ) ≤ |directionValue (point x y) ν| := by
    exact_mod_cast h
  have hm := Nat.mul_le_mul_left U ν.length_le_max
  rw [mul_assoc] at he
  rw [← Nat.cast_mul] at he
  omega

end Consecutive.Elim.Direction
