module

public import Runs.ProjShift
public import Runs.ElimSum

/-! Degree and energy of polynomial functions of the projected bases. -/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)
open scoped Polynomial

variable {K : Type} [Field K] {p m D : ℕ}

theorem toBases_deg {i : Bool} {B : MvPolynomial Bool K} (hd : B.degreeOf i ≤ D) :
    Deg (row p i) ((D : ℝ) * (p : ℝ)^m) (toBases p m B) := by
  let v : Bool → ℝ := fun j => if j = i then 1 else 0
  have h : Deg v D B := by
    intro t ht
    have he := Nat.cast_le (α := ℝ) |>.mpr (degreeOf_le_iff.mp hd t ht)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    cases i <;> simpa [v] using he
  rw [mul_comm]
  refine (h.scaled (pow_nonneg (Nat.cast_nonneg p) m)).subst
    (fun c => by rw [toBases_C]; exact Deg.C le_rfl) (fun j => ?_)
  rw [toBases_X, Pi.smul_apply, smul_eq_mul, ← Nat.cast_pow]
  apply Deg.pow
  exact Deg.X (by simp [row, v, scaledWt, wt])

theorem toBases_en (B : MvPolynomial Bool K) :
    Deg (energy p) 0 (toBases p m B) := by
  have h : Deg 0 0 B := fun n _ => (weight_zero n).le
  refine h.subst (fun c => by rw [toBases_C]; exact Deg.C le_rfl) (fun i => ?_)
  rw [toBases_X, Pi.zero_apply]
  simpa [energy] using (Deg.X (w := energy p) (i := (i,(0 : Fin (m+1))))
    (R := K) le_rfl).pow (p ^ m)

open Consecutive.Elim

theorem atX_degree {R : K[X]} (hR : R.natDegree ≤ D) :
    (atX R).degreeOf false ≤ D := by
  refine (tower_X_le _).mp fun j => ?_
  rw [tower_atX, Polynomial.coeff_C]
  split
  · exact hR
  · simp

theorem atX_other (R : K[X]) : (atX R).degreeOf true ≤ 0 := by
  rw [← tower_Y_degree, tower_atX, Polynomial.natDegree_C]

theorem atY_degree {R : K[X]} (hR : R.natDegree ≤ D) :
    (atY R).degreeOf true ≤ D := by
  rw [← tower_Y_degree, tower_atY]
  exact Polynomial.natDegree_map_le.trans hR

theorem atY_other (R : K[X]) : (atY R).degreeOf false ≤ 0 := by
  refine (tower_X_le _).mp fun j => ?_
  rw [tower_atY, Polynomial.coeff_map, Polynomial.natDegree_C]

theorem atXY_degrees {R : K[X]} {d : ℕ} (hR : R.natDegree ≤ D) :
    (atX R * X true ^ d).degreeOf false ≤ D ∧
      (atX R * X true ^ d).degreeOf true ≤ d := by
  constructor
  · refine (degreeOf_mul_le ..).trans ?_
    simpa [degreeOf_X_of_ne] using
      Nat.add_le_add (atX_degree hR) (degreeOf_pow_le false (X true : MvPolynomial Bool K) d)
  · refine (degreeOf_mul_le ..).trans ?_
    simpa using Nat.add_le_add (atX_other R)
      (degreeOf_pow_le true (X true : MvPolynomial Bool K) d)

end Consecutive.WittGrid
