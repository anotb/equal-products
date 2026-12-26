module

public import Runs.ElimResidual

/-!
# Polynomial evaluation on a line

Restricting all but one variable to zero recovers the full degree of
a polynomial in a linear form whenever the surviving coefficient is
nonzero. Everything is over the original field.
-/

@[expose] public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F]

/-- The linear form aX+bY. -/
noncomputable def line (a b : F) : MvPolynomial Bool F := C a * X false + C b * X true

@[simp] lemma line_X : line (1:F) 0 = X false := by simp [line]
@[simp] lemma line_Y : line (0:F) 1 = X true := by simp [line]

/-- Set the other coordinate to zero. -/
noncomputable def cut (i : Bool) : MvPolynomial Bool F →ₐ[F] F[X] :=
  aeval (fun j => if i = j then Polynomial.X else 0)

@[simp] lemma cut_C (i : Bool) (c : F) : cut i (C c) = Polynomial.C c := by
  simp [cut, Polynomial.algebraMap_eq]

@[simp] lemma cut_X (i j : Bool) :
    cut i (X j : MvPolynomial Bool F) = if i = j then Polynomial.X else 0 := by
  simp [cut]

lemma cut_degree (i : Bool) (P : MvPolynomial Bool F) :
    (cut i P).natDegree ≤ P.degreeOf i := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [cut, aeval_monomial, Finsupp.prod_fintype, Fintype.prod_bool, Polynomial.algebraMap_eq]
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_mul_le.trans
    apply (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le).trans
    have h := le_degreeOf_of_mem_support i hd
    cases i <;> simpa using h
  · simp

lemma line_degree_le (a b : F) (i : Bool) : degreeOf i (line a b) ≤ 1 := by
  apply (degreeOf_add_le _ _ _).trans
  apply max_le
  · apply (degreeOf_C_mul_le _ _ _).trans
    cases i <;> simp [degreeOf_X_of_ne]
  · apply (degreeOf_C_mul_le _ _ _).trans
    cases i <;> simp [degreeOf_X_of_ne]

lemma eval_degree_le (L : MvPolynomial Bool F) (f : F[X]) (i : Bool) :
    degreeOf i (Polynomial.aeval L f) ≤ f.natDegree * degreeOf i L := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro j hj
  apply (degreeOf_C_mul_le _ _ _).trans
  exact (degreeOf_pow_le _ _ _).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

lemma eval_line_le (a b : F) (f : F[X]) (i : Bool) :
    degreeOf i (Polynomial.aeval (line a b) f) ≤ f.natDegree :=
  (eval_degree_le _ f i).trans ((Nat.mul_le_mul_left _ (line_degree_le a b i)).trans
    (Nat.mul_one _).le)

lemma cut_line (a b : F) (i : Bool) (f : F[X]) :
    cut i (Polynomial.aeval (line a b) f) =
      f.comp (Polynomial.C (if i then b else a) * Polynomial.X) := by
  rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_def, Polynomial.algebraMap_eq]
  unfold Polynomial.comp
  cases i <;> simp [line]

lemma degree_line (a b : F) (i : Bool) (h : (if i then b else a) ≠ 0) (f : F[X]) :
    degreeOf i (Polynomial.aeval (line a b) f) = f.natDegree := by
  refine le_antisymm (eval_line_le _ _ _ _) ?_
  have e := cut_degree i (Polynomial.aeval (line a b) f)
  rwa [cut_line, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ h, mul_one] at e

lemma line_injective {a b : F} (h : a ≠ 0 ∨ b ≠ 0) :
    Function.Injective (Polynomial.aeval (R := F) (line a b)) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro f hf
  have hz : f.natDegree = 0 := by
    rcases h with ha | hb
    · rw [← degree_line a b false ha, hf, degreeOf_zero]
    · rw [← degree_line a b true hb, hf, degreeOf_zero]
  rw [Polynomial.eq_C_of_natDegree_eq_zero hz] at hf ⊢
  rw [Polynomial.aeval_C, algebraMap_eq] at hf
  rw [(C_injective Bool F) (hf.trans (map_zero _).symm), map_zero]

lemma move_line (a b u v : F) :
    move u v (line a b) = line a b + C (a*u + b*v) := by
  simp [line]
  ring

lemma move_eval_line (a b u v : F) (f : F[X]) :
    move u v (Polynomial.aeval (line a b) f) =
      Polynomial.aeval (line a b) (Polynomial.taylor (a*u + b*v) f) := by
  rw [← Polynomial.aeval_algHom_apply, move_line, Polynomial.taylor_apply, Polynomial.aeval_comp]
  simp [algebraMap_eq]

end Consecutive.Elim
