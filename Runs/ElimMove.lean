module

public import Runs.ElimMv

/-!
# Translation of bivariate polynomials

Translations preserve both degrees and become ordinary Taylor maps on
the corresponding variable in the polynomial tower.
-/

@[expose] public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F]

/-- Translation by the pair (u,v). -/
noncomputable def move (u v : F) : MvPolynomial Bool F →ₐ[F] MvPolynomial Bool F :=
  aeval fun b => X b + C (if b then v else u)

@[simp] lemma move_X (u v : F) (b : Bool) :
    move u v (X b) = X b + C (if b then v else u) := by simp [move]

@[simp] lemma move_C (u v c : F) : move u v (C c) = C c := by
  simp [move, algebraMap_eq]

@[simp] lemma move_zero (B : MvPolynomial Bool F) : move 0 0 B = B := by
  suffices move (0 : F) 0 = AlgHom.id F (MvPolynomial Bool F) by rw [this]; rfl
  apply algHom_ext
  intro i
  simp

lemma move_move (u v w z : F) (B : MvPolynomial Bool F) :
    move u v (move w z B) = move (u+w) (v+z) B := by
  suffices (move u v).comp (move w z) = move (u+w) (v+z) by
    exact DFunLike.congr_fun this B
  apply algHom_ext
  intro i
  cases i <;> simp [add_assoc]

@[simp] lemma move_move_neg (u v : F) (B : MvPolynomial Bool F) :
    move (-u) (-v) (move u v B) = B := by rw [move_move]; simp

lemma move_injective (u v : F) : Function.Injective (move u v) :=
  Function.LeftInverse.injective (move_move_neg u v)

@[simp] lemma move_eq_zero (u v : F) (B : MvPolynomial Bool F) :
    move u v B = 0 ↔ B = 0 := by
  rw [← map_zero (move u v)]
  exact (move_injective u v).eq_iff

lemma move_degree_le (u v : F) (i : Bool) (B : MvPolynomial Bool F) :
    degreeOf i (move u v B) ≤ degreeOf i B := by
  conv_lhs => rw [B.as_sum, map_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro d hd
  rw [move, aeval_monomial, Finsupp.prod_fintype, Fintype.prod_bool, algebraMap_eq]
  · apply (degreeOf_C_mul_le _ _ _).trans
    apply (degreeOf_mul_le _ _ _).trans
    apply (Nat.add_le_add (degreeOf_pow_le _ _ _) (degreeOf_pow_le _ _ _)).trans
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ (degreeOf_add_le _ _ _))
      (Nat.mul_le_mul_left _ (degreeOf_add_le _ _ _))).trans
    have b := le_degreeOf_of_mem_support i hd
    cases i <;> simpa [degreeOf_X_of_ne] using b
  · simp

@[simp] lemma move_degree (u v : F) (i : Bool) (B : MvPolynomial Bool F) :
    degreeOf i (move u v B) = degreeOf i B := by
  refine le_antisymm (move_degree_le u v i B) ?_
  simpa using move_degree_le (-u) (-v) i (move u v B)

lemma tower_move (u v : F) (B : MvPolynomial Bool F) :
    tower (move u v B) =
      Polynomial.taylor (Polynomial.C v) (shiftX u (tower B)) := by
  induction B using MvPolynomial.induction_on with
  | C a => simp [shiftX]
  | add p q hp hq => simp only [map_add, hp, hq, shiftX, Polynomial.map_add]
  | mul_X p b hp =>
    rw [map_mul, map_mul, hp, map_mul, shiftX, shiftX, Polynomial.map_mul,
      Polynomial.taylor_mul]
    cases b <;> simp [Polynomial.taylor_X]

@[simp] lemma tower_move_X (u : F) (B : MvPolynomial Bool F) :
    tower (move u 0 B) = shiftX u (tower B) := by simp [tower_move]

@[simp] lemma shiftX_zero (B : Polynomial F[X]) : shiftX 0 B = B := by
  apply Polynomial.ext
  intro i
  simp

@[simp] lemma tower_move_Y (v : F) (B : MvPolynomial Bool F) :
    tower (move 0 v B) = Polynomial.taylor (Polynomial.C v) (tower B) := by
  simp [tower_move]

end Consecutive.Elim
