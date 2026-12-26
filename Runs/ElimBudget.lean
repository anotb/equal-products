module

public import Runs.ElimRadius

/-!
# A common width budget for all the directions
-/

@[expose] public section
namespace Consecutive.Elim.Direction
open Real Consecutive.Detect

variable {A k l hx hy H U : ℕ} {g M C R : ℝ} {a : Direction A k l → ℝ}

/-- Number of directions before checking the two bidegrees. -/
def cap (A : ℕ) : ℕ := (2*A+1)*(2*A+1)

lemma sum_le_cap (f : Direction A k l → ℝ) {b : ℝ} (hb : 0 ≤ b) (h : ∀ ν, f ν ≤ b) :
    (∑ ν, f ν) ≤ cap A * b := by
  apply (Finset.sum_le_sum (fun ν (_ : ν ∈ Finset.univ) => h ν)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_le) hb

lemma mass_upper (U : ℕ) (hC : 0 ≤ C) (ha : ∀ ν, ν.length * a ν ≤ C) :
    (∑ ν, ↑(U*ν.length : ℕ) * a ν) ≤ cap A * (U:ℝ) * C := by
  rw [mul_assoc]
  apply sum_le_cap _ (by positivity)
  intro ν
  rw [Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha ν) (Nat.cast_nonneg _)

lemma width_upper (A k l U : ℕ) :
    (∑ ν : Direction A k l, (↑(U*ν.length : ℕ) : ℝ)) ≤ cap A * (U:ℝ) * (max k l:ℕ) := by
  rw [mul_assoc]
  apply sum_le_cap _ (by positivity)
  intro ν
  exact_mod_cast Nat.mul_le_mul_left U ν.length_le_max

lemma total_error (A k l U : ℕ) (hR : 0 ≤ R)
    (herr : (R+log 2) * (cap A * (U:ℝ) * (max k l:ℕ)) ≤ g*M/2) :
    (R+log 2) * (∑ ν : Direction A k l, (↑(U*ν.length : ℕ) : ℝ)) ≤ g*M/2 :=
  (mul_le_mul_of_nonneg_left (width_upper A k l U)
    (add_nonneg hR (log_nonneg (by norm_num)))).trans herr

lemma loss_upper (hC : 0 ≤ C) (ha : ∀ ν, 0 ≤ a ν) (hc : ∀ ν, ν.length * a ν ≤ C)
    (hH : 0 < H) (hx' : H*hx ≤ k) (hy' : H*hy ≤ l)
    (hs : 8 * cap A * (A:ℝ)*A*C ≤ g*H) :
    2 * ∑ ν, ν.radius hx hy * a ν ≤ g/2 := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hH : (0:ℝ) < H)
  rw [mul_left_comm,Finset.mul_sum]
  have hb (ν : Direction A k l) :
      (H:ℝ) * (ν.radius hx hy * a ν) ≤ 2*A*A*C := by
    have he : (H:ℝ) * ν.radius hx hy ≤ 2*A*A*ν.length := by
      exact_mod_cast ν.radius_bound hx' hy'
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right he (ha ν)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc ν) (by positivity)
  have h := sum_le_cap _ (by positivity) hb
  linarith

end Consecutive.Elim.Direction
