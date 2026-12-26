module

public import Runs.ElimProfile

/-!
# A polynomial with a period is univariate in the normal direction
-/

public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {P : MvPolynomial Bool F} {u v : F} {N : ℕ}

lemma cancel_Y (u : F) (hv : v ≠ 0) (B : MvPolynomial Bool F) :
    along u v (C (-v⁻¹) * X true) B =
      Polynomial.aeval (line 1 (u * -v⁻¹)) (cut false B) := by
  suffices along u v (C (-v⁻¹) * X true) =
      (Polynomial.aeval (line 1 (u * -v⁻¹))).comp (cut (F := F) false) by
    exact DFunLike.congr_fun this B
  apply algHom_ext
  intro i
  cases i
  · simp [along,line,mul_assoc]
  · simp only [along,aeval_X,ite_true,← mul_assoc,← map_mul,mul_neg,
      mul_inv_cancel₀ hv, map_neg, map_one, neg_mul, one_mul,add_neg_cancel]
    simp

lemma cancel_X_zero (hu : u ≠ 0) (B : MvPolynomial Bool F) :
    along u 0 (C (-u⁻¹) * X false) B = atY (cut true B) := by
  suffices along u 0 (C (-u⁻¹) * X false) = atY.comp (cut (F := F) true) by
    exact DFunLike.congr_fun this B
  apply algHom_ext
  intro i
  cases i
  · simp only [along,aeval_X,Bool.false_eq_true,ite_false]
    rw [← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hu]
    simp
  · simp [along,atY]

lemma period_form (h : move u v P = P) (hv : v ≠ 0) (hd : bideg P < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F)))
    {a b : F} (ha : a ≠ 0) (hab : a*u + b*v = 0) :
    ∃ f : F[X], P = Polynomial.aeval (line a b) f := by
  have e : a⁻¹*b = u * -v⁻¹ := by
    apply mul_left_cancel₀ ha
    apply mul_right_cancel₀ hv
    rw [← mul_assoc a a⁻¹, mul_inv_cancel₀ ha, one_mul]
    calc
      _ = -(a*u) := eq_neg_of_add_eq_zero_right hab
      _ = _ := by field_simp
  refine ⟨(cut false P).comp (Polynomial.C a⁻¹ * Polynomial.X), ?_⟩
  have ee : line 1 (u * -v⁻¹) = C a⁻¹ * line a b := by
    simp only [line,← e,mul_add,← mul_assoc,← map_mul,inv_mul_cancel₀ ha]
  rw [Polynomial.aeval_comp,map_mul,Polynomial.aeval_C,algebraMap_eq,Polynomial.aeval_X,← ee,
      ← cancel_Y u hv, invariant_along h hd hchar]

lemma period_X (h : move u 0 P = P) (hx : 0 < P.degreeOf false)
    (hd : bideg P < N) (hchar : Function.Injective (fun i : Fin N => (i.val : F))) :
    u = 0 := by
  by_contra hu
  have he := invariant_along h hd hchar (C (-u⁻¹) * X false)
  rw [cancel_X_zero hu] at he
  have b := eval_degree_le (X true) (cut true P) false
  change degreeOf false (atY (cut true P)) ≤ _ at b
  rw [he,degreeOf_X_of_ne (by decide : false ≠ true),mul_zero] at b
  exact hx.not_ge b

lemma period_Y (h : move 0 v P = P) (hy : 0 < P.degreeOf true)
    (hd : bideg P < N) (hchar : Function.Injective (fun i : Fin N => (i.val : F))) :
    v = 0 := by
  by_contra hv
  obtain ⟨f,hf⟩ := period_form h hv hd hchar (a:=1) (b:=0) one_ne_zero (by simp)
  rw [line_X] at hf
  have b := eval_degree_le (X false) f true
  rw [← hf,degreeOf_X_of_ne (by decide : true ≠ false),mul_zero] at b
  exact hy.not_ge b

lemma period_scale (h : move u v P = P) (hd : bideg P < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F))) (z : F) :
    move (z*u) (z*v) P = P := by
  rw [← profile_constant, eval_profile, invariant_along h hd hchar]

/-- Periods of a polynomial that depends on X have zero determinant. -/
lemma period_det {w z : F} (h : move u v P = P) (h' : move w z P = P)
    (hx : 0 < P.degreeOf false) (hd : bideg P < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F))) :
    u*z - w*v = 0 := by
  refine period_X (P := P) ?_ hx hd hchar
  have e := congrArg (move (z*u) (z*v)) (period_scale h' hd hchar (-v))
  rw [move_move, period_scale h hd hchar z,
      show z*u + -v*w = u*z-w*v by ring,show z*v + -v*z = 0 by ring] at e
  exact e

end Consecutive.Elim
