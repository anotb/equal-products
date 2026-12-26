module

public import Runs.ElimRect
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# A short relation in a rectangle

For a pair P,Q of relatively prime bivariate polynomials of bidegrees
bounded by (a,b), the first of exact bidegree (a,b), find a nonzero
combination of bidegree at most (d,e) when (d+1)(e+1)>2ab.
The ambient space and the relation space both use bounded degrees.
-/

@[expose] public section
namespace Consecutive.Elim
open MvPolynomial Module

variable {F : Type*} [Field F] {a b d e : ℕ} {P Q : MvPolynomial Bool F}

/-- The map (U,V) ↦ P U + Q V on a rectangle of allowed multipliers. -/
noncomputable def combine (P Q : MvPolynomial Bool F) (d e : ℕ) :
    (rect F d e × rect F d e) →ₗ[F] MvPolynomial Bool F :=
  ((LinearMap.mulLeft F P).domRestrict _).coprod ((LinearMap.mulLeft F Q).domRestrict _)

@[simp] lemma combine_apply (A : rect F d e × rect F d e) :
    combine P Q d e A = P * A.1.val + Q * A.2.val := rfl

/-- A single generator of the relations between P and Q. -/
noncomputable def syzygy (hP : P ∈ rect F a b) (hQ : Q ∈ rect F a b) (d e : ℕ) :
    rect F d e →ₗ[F] (rect F (a+d) (b+e) × rect F (a+d) (b+e)) :=
  (LinearMap.codRestrict _ ((LinearMap.mulLeft F (-Q)).domRestrict (rect F d e))
    (fun t => rect_mul ((rect F a b).neg_mem hQ) t.property)).prod
  (LinearMap.codRestrict _ ((LinearMap.mulLeft F P).domRestrict (rect F d e))
    (fun t => rect_mul hP t.property))

lemma syzygy_bound (h : IsRelPrime P Q) (hp : P ≠ 0)
    (hx : degreeOf false P = a) (hy : degreeOf true P = b)
    (hQ : Q ∈ rect F a b) (d e : ℕ) :
    finrank F (LinearMap.ker (combine P Q (a+d) (b+e))) ≤ (d+1)*(e+1) := by
  have hP : P ∈ rect F a b := mem_rect.mpr ⟨hx.le,hy.le⟩
  let J := syzygy hP hQ d e
  have hs : LinearMap.ker (combine P Q (a+d) (b+e)) ≤ LinearMap.range J := by
    rintro ⟨u,v⟩ huv
    change P*u.val + Q*v.val = 0 at huv
    have hdvd : P ∣ Q*v.val := by
      refine ⟨-u.val, ?_⟩
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans huv)
    obtain ⟨t,ht⟩ := h.dvd_of_dvd_mul_left hdvd
    have tmem : t ∈ rect F d e := rect_cancel hp hx hy (ht ▸ v.property)
    refine ⟨⟨t,tmem⟩, Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      change -Q*t = u.val
      apply mul_left_cancel₀ hp
      rw [ht] at huv
      calc
        _ = -(Q*(P*t)) := by ring
        _ = _ := (eq_neg_of_add_eq_zero_left huv).symm
    · exact Subtype.ext ht.symm
  exact (Submodule.finrank_mono hs).trans ((LinearMap.finrank_range_le J).trans
    (finrank_rect _ _).le)

lemma combine_le (hP : P ∈ rect F a b) (hQ : Q ∈ rect F a b) (d e : ℕ) :
    LinearMap.range (combine P Q d e) ≤ rect F (a+d) (b+e) := by
  rintro _ ⟨⟨u,v⟩,rfl⟩
  exact (rect F _ _).add_mem (rect_mul hP u.property) (rect_mul hQ v.property)

/-- A small relation obtained by taking two intersecting rectangles. -/
theorem small_relation (h : IsRelPrime P Q) (hp : P ≠ 0)
    (hx : degreeOf false P = a) (hy : degreeOf true P = b)
    (hQ : Q ∈ rect F a b) (hsize : 2*a*b < (d+1)*(e+1)) :
    ∃ U V : MvPolynomial Bool F, U ∈ rect F (a+d) (b+e) ∧ V ∈ rect F (a+d) (b+e) ∧
      P*U + Q*V ≠ 0 ∧ P*U + Q*V ∈ rect F d e := by
  let S := combine P Q (a+d) (b+e)
  have hP : P ∈ rect F a b := mem_rect.mpr ⟨hx.le,hy.le⟩
  have hs : LinearMap.range S ⊔ rect F d e ≤ rect F (a+(a+d)) (b+(b+e)) :=
    sup_le (combine_le hP hQ _ _) (rect_mono (by omega) (by omega))
  have ht : LinearMap.range S ⊓ rect F d e ≠ ⊥ := by
    intro hz
    have h1 := Submodule.finrank_mono hs
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range S) (rect F d e)
    have h3 := LinearMap.finrank_range_add_finrank_ker S
    have h4 : finrank F (LinearMap.ker S) ≤ (d+1)*(e+1) := syzygy_bound h hp hx hy hQ d e
    rw [hz, finrank_bot] at h2
    simp only [finrank_rect, finrank_prod] at h1 h2 h3
    have hdim :
        2 * ((a+d+1)*(b+e+1)) + (d+1)*(e+1) >
        (a+(a+d)+1)*(b+(b+e)+1) + (d+1)*(e+1) := by
      linarith
    omega
  obtain ⟨A, ⟨⟨⟨U,V⟩,rfl⟩, hA⟩, hn⟩ := Submodule.ne_bot_iff _ |>.mp ht
  exact ⟨U.val,V.val,U.property,V.property,hn,hA⟩

end Consecutive.Elim
