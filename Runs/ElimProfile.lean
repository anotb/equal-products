module

public import Runs.ElimInertia

/-!
# Invariance along an affine line

A single translation fixes a polynomial identically along that direction
when its bidegree sum is below the characteristic. The argument also
permits a polynomial parameter that depends on the two coordinates.
-/

@[expose] public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {P : MvPolynomial Bool F} {u v : F} {N : ℕ}

/-- A parameter T in the direction (u,v). -/
noncomputable def profile (u v : F) :
    MvPolynomial Bool F →ₐ[F] Polynomial (MvPolynomial Bool F) :=
  aeval (fun i => Polynomial.C (X i) +
    Polynomial.C (C (if i then v else u)) * Polynomial.X)

/-- Substitution of an arbitrary parameter in the direction (u,v). -/
noncomputable def along (u v : F) (z : MvPolynomial Bool F) :
    MvPolynomial Bool F →ₐ[F] MvPolynomial Bool F :=
  aeval (fun i => X i + C (if i then v else u) * z)

lemma eval_profile (u v : F) (z B : MvPolynomial Bool F) :
    (profile u v B).eval z = along u v z B := by
  induction B using MvPolynomial.induction_on with
  | C a => simp [profile,along,Polynomial.algebraMap_apply,algebraMap_eq]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul]
    simp [profile,along]

lemma profile_constant (u v c : F) (B : MvPolynomial Bool F) :
    (profile u v B).eval (C c) = move (c*u) (c*v) B := by
  rw [eval_profile]
  suffices along u v (C c) = move (c*u) (c*v) by rw [this]
  apply algHom_ext
  intro i
  cases i <;> simp [along, mul_comm]

lemma profile_degree (u v : F) (B : MvPolynomial Bool F) :
    (profile u v B).natDegree ≤ bideg B := by
  conv_lhs => rw [B.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [profile, aeval_monomial, Finsupp.prod_fintype, Fintype.prod_bool,
    Polynomial.algebraMap_apply]
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_mul_le.trans
    apply (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le).trans
    have e (i : Bool) (a : F) :
        (Polynomial.C (X i) + Polynomial.C (C a) * Polynomial.X :
          Polynomial (MvPolynomial Bool F)).natDegree ≤ 1 :=
      Polynomial.natDegree_add_le_of_degree_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ (e _ _))
      (Nat.mul_le_mul_left _ (e _ _))).trans
    have hX := le_degreeOf_of_mem_support false hd
    have hY := le_degreeOf_of_mem_support true hd
    simp only [mul_one,bideg]
    omega
  · simp

lemma move_iterate (h : move u v P = P) (i : ℕ) :
    move ((i:F)*u) ((i:F)*v) P = P := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,← move_move,h,ih]

lemma invariant_along (h : move u v P = P) (hd : bideg P < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F)))
    (z : MvPolynomial Bool F) : along u v z P = P := by
  have hi : Function.Injective (fun i : Fin N => (C (i.val : F) : MvPolynomial Bool F)) :=
    (C_injective Bool F).comp hchar
  have hz : profile u v P - Polynomial.C P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi (fun i => ?_) ?_
    · rw [Polynomial.eval_sub, profile_constant, move_iterate h, Polynomial.eval_C, sub_self]
    · rw [Fintype.card_fin]
      apply lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans _) hd
      exact max_le (profile_degree _ _ _) (by simp)
  rw [← eval_profile, sub_eq_zero.mp hz, Polynomial.eval_C]

end Consecutive.Elim
