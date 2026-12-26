module

public import Runs.ElimPair
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Prime factors of a bivariate polynomial
-/

@[expose] public section
namespace Consecutive.Elim
open MvPolynomial UniqueFactorizationMonoid

variable {F : Type*} [Field F] {P Q : MvPolynomial Bool F}

/-- Sum of the two individual degrees. -/
noncomputable def bideg (B : MvPolynomial Bool F) : ℕ :=
  B.degreeOf false + B.degreeOf true

lemma degree_le_of_dvd (i : Bool) (h : P ∣ Q) (hq : Q ≠ 0) :
    degreeOf i P ≤ degreeOf i Q := by
  obtain ⟨T,rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

lemma bideg_mul (hp : P ≠ 0) (hq : Q ≠ 0) : bideg (P*Q) = bideg P + bideg Q := by
  simp only [bideg, degreeOf_mul_eq hp hq]
  omega

lemma bideg_le_of_dvd (h : P ∣ Q) (hq : Q ≠ 0) : bideg P ≤ bideg Q :=
  Nat.add_le_add (degree_le_of_dvd false h hq) (degree_le_of_dvd true h hq)

/-- Nonzero bidegree-zero elements are units over a field. -/
lemma bideg_zero (hp : P ≠ 0) (hd : bideg P = 0) : IsUnit P := by
  have hY : (tower P).natDegree = 0 := by rw [tower_Y_degree]; unfold bideg at hd; omega
  have hX : degreeOf false P ≤ 0 := by unfold bideg at hd; omega
  have h0 := (tower_X_le P).mpr hX 0
  let a := ((tower P).coeff 0).coeff 0
  have e : P = C a := by
    apply tower_injective
    rw [tower_C]
    exact (Polynomial.eq_C_of_natDegree_eq_zero hY).trans
      (congrArg Polynomial.C (Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)))
  have ha : a ≠ 0 := by intro hz; exact hp (e.trans (by rw [hz, map_zero]))
  rw [e]
  exact IsUnit.map C (isUnit_iff_ne_zero.mpr ha)

lemma bideg_prime (hp : Prime P) : 1 ≤ bideg P :=
  Nat.pos_of_ne_zero (fun hz => hp.not_isUnit (bideg_zero hp.ne_zero hz))

lemma bideg_prod_ge (s : Multiset (MvPolynomial Bool F)) (h : ∀ p ∈ s, Prime p) :
    s.prod ≠ 0 ∧ s.card ≤ bideg s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp := h p (by simp)
    obtain ⟨hs,hb⟩ := ih (fun x hx => h x (by simp [hx]))
    rw [Multiset.prod_cons, Multiset.card_cons, bideg_mul hp.ne_zero hs]
    exact ⟨mul_ne_zero hp.ne_zero hs, by have := bideg_prime hp; omega⟩

lemma factors_le (hp : P ≠ 0) : (factors P).card ≤ bideg P :=
  (bideg_prod_ge (factors P) prime_of_factor).2.trans (bideg_le_of_dvd (factors_prod hp).dvd hp)

lemma prime_member (hp : Prime P) (s : Multiset (MvPolynomial Bool F)) (hd : P ∣ s.prod) :
    ∃ p ∈ s, P ∣ p := by
  induction s using Multiset.induction_on with
  | empty => exact (hp.not_isUnit (isUnit_iff_dvd_one.mpr (by simpa using hd))).elim
  | cons p s ih =>
    rw [Multiset.prod_cons] at hd
    rcases hp.dvd_or_dvd hd with h | h
    · exact ⟨p, by simp, h⟩
    · obtain ⟨q,hq,hqd⟩ := ih h
      exact ⟨q,by simp [hq],hqd⟩

lemma factor_associated (hq : Q ≠ 0) (hp : Prime P) (hd : P ∣ Q) :
    ∃ p ∈ factors Q, Associated P p := by
  obtain ⟨p,hm,h⟩ := prime_member hp (factors Q) (hd.trans (factors_prod hq).symm.dvd)
  exact ⟨p,hm,hp.irreducible.associated_of_dvd (irreducible_of_factor p hm) h⟩

lemma coprime_of_avoid (hp : P ≠ 0) (h : ∀ t ∈ factors P, ¬ t ∣ Q) : IsRelPrime P Q := by
  apply (isRelPrime_iff_no_prime_factors hp).mpr
  intro t h1 h2 ht
  obtain ⟨p,hm,e⟩ := factor_associated hp ht h1
  exact h p hm (e.symm.dvd.trans h2)

end Consecutive.Elim
