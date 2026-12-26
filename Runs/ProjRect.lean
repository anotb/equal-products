module

public import Runs.ProjBases

/-! Weighted bounds for the projected sum and its error. -/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.Elim
open Finsupp (weight)
open scoped Polynomial

variable {K : Type} [Field K] {p m n k l z : ℕ}

theorem scaled_of_rows {dx dy : ℝ} {f : WP Bool (m+1) K}
    (hx : Deg (row p false) (dx * (p:ℝ)^m) f)
    (hy : Deg (row p true) (dy * (p:ℝ)^m) f)
    {v : Bool → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Deg (scaledWt p v) ((dx * v false + dy * v true) * (p:ℝ)^m) f := by
  have he : scaledWt (s := m+1) p v =
      v false • row p false + v true • row p true := by
    funext i
    rcases i with ⟨(_|_), j⟩ <;> simp [row, scaledWt]
  rw [he, add_mul, mul_comm dx, mul_comm dy, mul_assoc, mul_assoc (v true)]
  exact (hx.scaled (hv _)).add_weight (hy.scaled (hv _))

theorem deg_of_sides {B : MvPolynomial Bool K}
    (hx : B.degreeOf false ≤ k) (hy : B.degreeOf true ≤ l)
    {v : Bool → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Deg v (k * v false + l * v true) B := by
  intro t ht
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_bool, add_comm]
  simpa only [nsmul_eq_mul] using add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degreeOf_le_iff.mp hx _ ht)) (hv false))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degreeOf_le_iff.mp hy _ ht)) (hv true))

theorem atXY_mul_side {A B : K[X]} (hx : A.natDegree ≤ k) (hy : B.natDegree ≤ l)
    {v : Bool → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Deg v (k * v false + l * v true) (atX A * atY B) := by
  refine deg_of_sides ?_ ?_ hv
  · exact (degreeOf_mul_le ..).trans (by simpa using Nat.add_le_add (atX_degree hx) (atY_other B))
  · exact (degreeOf_mul_le ..).trans (by simpa using Nat.add_le_add (atX_other A) (atY_degree hy))

/-- The part outside the designated product on the left of the detector identity. -/
def fixedError (t VX VY : K[X]) (z : ℕ) : MvPolynomial Bool K :=
  atX (t + VX) * atY (Polynomial.X^z + VY) - atX t * X true ^ z

theorem fixedError_deg {t VX VY : K[X]} (ht : t.natDegree ≤ n)
    (hx : VX.natDegree ≤ n-k) (hy : VY.natDegree ≤ z-1)
    {v : Bool → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Deg v (max (↑(n-k : ℕ) * v false + z * v true)
        (n * v false + ↑(z-1 : ℕ) * v true)) (fixedError t VX VY z) := by
  have he : fixedError t VX VY z = atX VX * atY (Polynomial.X ^ z + VY) + atX t * atY VY := by
    unfold fixedError
    rw [map_add, map_add, map_pow, show atY (Polynomial.X : K[X]) = X true by simp [atY]]
    ring
  rw [he]
  refine Deg.add ((atXY_mul_side hx ?_ hv).mono (le_max_left ..))
    ((atXY_mul_side ht hy hv).mono (le_max_right ..))
  exact Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le _)
    (hy.trans (Nat.sub_le ..))

end Consecutive.WittGrid
