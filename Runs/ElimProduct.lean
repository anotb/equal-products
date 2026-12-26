module

public import Runs.ElimClassify

/-!
# Grouping irreducible factors by normal direction
-/

@[expose] public section
namespace Consecutive.Elim
open MvPolynomial UniqueFactorizationMonoid
open scoped Polynomial

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

/-- Multiplying one coordinate of a product. -/
lemma insert_factor (L : ι → MvPolynomial Bool F) (q : ι → F[X])
    (hq : ∀ i, (q i).Monic) (j : ι) (r : F[X]) (hr : r.Monic) :
    ∃ Q : ι → F[X], (∀ i, (Q i).Monic) ∧ Q j = r * q j ∧ (∀ i, i ≠ j → Q i = q i) ∧
      (∏ i, Polynomial.aeval (L i) (Q i)) =
        Polynomial.aeval (L j) r * ∏ i, Polynomial.aeval (L i) (q i) := by
  classical
  refine ⟨fun i => (if j = i then r else 1) * q i, fun i => ?_, by simp, ?_, ?_⟩
  · exact Polynomial.Monic.mul (by split; exact hr; exact Polynomial.monic_one) (hq i)
  · intro i hi
    simp [hi.symm]
  · simp only [map_mul,apply_ite,map_one, Finset.prod_mul_distrib,Fintype.prod_ite_eq]

lemma normalize_eval (L : MvPolynomial Bool F) (q : F[X]) (h : Polynomial.aeval L q ≠ 0) :
    ∃ r : F[X], r.Monic ∧ Associated (Polynomial.aeval L q) (Polynomial.aeval L r) := by
  have hq : q ≠ 0 := by intro e; exact h (by rw [e,map_zero])
  let v := q.leadingCoeff⁻¹
  have hu : IsUnit (Polynomial.aeval L (Polynomial.C v)) :=
    IsUnit.map (Polynomial.aeval L) (IsUnit.map Polynomial.C (isUnit_iff_ne_zero.mpr
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq))))
  refine ⟨q * Polynomial.C v, Polynomial.monic_mul_leadingCoeff_inv hq, ?_⟩
  rw [map_mul]
  exact ⟨hu.unit,rfl⟩

lemma group_factors (L : ι → MvPolynomial Bool F) (s : Multiset (MvPolynomial Bool F))
    (hs : ∀ p ∈ s, p ≠ 0 ∧ ∃ i, ∃ q : F[X], p = Polynomial.aeval (L i) q) :
    ∃ Q : ι → F[X], (∀ i, (Q i).Monic) ∧
      Associated s.prod (∏ i, Polynomial.aeval (L i) (Q i)) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Polynomial.monic_one, by simp⟩
  | cons p s ih =>
    obtain ⟨Q,hQ,e⟩ := ih (fun t ht => hs t (by simp [ht]))
    obtain ⟨hp,i,q,hq⟩ := hs p (by simp)
    obtain ⟨r,hr,ha⟩ := normalize_eval (L i) q (hq ▸ hp)
    obtain ⟨W,hW,_,_,he⟩ := insert_factor L Q hQ i r hr
    exact ⟨W,hW,by rw [Multiset.prod_cons,he,hq]; exact ha.mul_mul e⟩

/-- Group on the ground field, without factoring into geometric lines. -/
theorem decompose (L : ι → MvPolynomial Bool F) {G : MvPolynomial Bool F}
    (hg : G ≠ 0) (h : ∀ p, Prime p → p ∣ G → ∃ i, ∃ q : F[X], p = Polynomial.aeval (L i) q) :
    ∃ Q : ι → F[X], (∀ i, (Q i).Monic) ∧
      Associated G (∏ i, Polynomial.aeval (L i) (Q i)) := by
  obtain ⟨Q,hQ,e⟩ := group_factors L (factors G)
    (fun p hp => ⟨(prime_of_factor p hp).ne_zero,
      h p (prime_of_factor p hp) (dvd_of_mem_factors hp)⟩)
  exact ⟨Q,hQ,(factors_prod hg).symm.trans e⟩

end Consecutive.Elim
