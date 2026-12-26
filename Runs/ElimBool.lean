module

public import Runs.ElimMove

/-!
# Fixed-length elimination on the two-variable projection
-/

@[expose] public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F]

/-- Evaluate a univariate polynomial at the X-coordinate. -/
noncomputable def atX : F[X] →ₐ[F] MvPolynomial Bool F := Polynomial.aeval (X false)

/-- Evaluate a univariate polynomial at the Y-coordinate. -/
noncomputable def atY : F[X] →ₐ[F] MvPolynomial Bool F := Polynomial.aeval (X true)

@[simp] lemma tower_atX (P : F[X]) : tower (atX P) = Polynomial.C P := by
  induction P using Polynomial.induction_on with
  | C a => simp [atX, algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp [atX, algebraMap_eq]

@[simp] lemma tower_atY (P : F[X]) : tower (atY P) = P.map Polynomial.C := by
  induction P using Polynomial.induction_on with
  | C a => simp [atY, algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp [atY, algebraMap_eq]

/-- Shift identity for a nonzero projected polynomial B. The multipliers
are univariate. This includes degree zero in either variable. -/
theorem fixed_mv {m D : ℕ} (B : MvPolynomial Bool F) (hB : B ≠ 0)
    (hX : B.degreeOf false ≤ D) (hY : B.degreeOf true ≤ m)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : F))) :
    ∃ PX PY : F[X], ∃ Q : Fin (m+1) → F[X],
      PX.Monic ∧ PY.Monic ∧ PX.natDegree ≤ (m+1)*D ∧ PY.natDegree ≤ m ∧
      (∀ i, (Q i).natDegree ≤ m*D) ∧
      atX PX * atY PY = ∑ j, atX (Q j) * move (j.val : F) 0 B := by
  have hne : tower B ≠ 0 := by
    intro hz
    exact hB (tower_injective (hz.trans (map_zero tower).symm))
  obtain ⟨PX,PY,Q,a,b,c,d,e,f⟩ :=
    fixed (tower B) hne ((tower_X_le B).mpr hX) ((tower_Y_le B).mpr hY) hchar
  refine ⟨PX,PY,Q,a,b,c,d,e,?_⟩
  apply tower_injective
  simpa only [map_mul, tower_atX, tower_atY, map_sum, tower_move_X] using f

end Consecutive.Elim
