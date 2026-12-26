module

public import Runs.FibreTags

/-!
# One diagonal clearing of all multivariate jets

Dilation by `L` in every variable multiplies each coefficient of total
order `j` by `L^j`. Working in the inverse image of the coefficient
ring lets one extract a common divisor before converting all orders to
the same denominator.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Fibre

open MvPolynomial Finset

variable {σ A K : Type*} [CommRing A] [CommRing K]

/-- Simultaneous dilation of every increment. -/
def dilate (L : ℕ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  bind₁ fun i => C (L : K) * X i

theorem dilate_monomial (L : ℕ) (m : σ →₀ ℕ) (c : K) :
    dilate L (monomial m c) = monomial m ((L : K) ^ m.degree * c) := by
  rw [dilate, bind₁_monomial, monomial_eq]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.prod,
    Finsupp.degree_apply, map_mul, map_pow]
  ring

theorem coeff_dilate (L : ℕ) (m : σ →₀ ℕ) (p : MvPolynomial σ K) :
    coeff m (dilate L p) = (L : K) ^ m.degree * coeff m p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum_apply]
  rw [Finset.sum_eq_single m]
  · rw [dilate_monomial]
    exact (MvPolynomial.coeff_monomial _ _ _).trans (ite_eq_left rfl)
  · intro i _ hi
    rw [dilate_monomial]
    exact (MvPolynomial.coeff_monomial _ _ _).trans (ite_eq_right hi)
  · intro hm
    have hz := MvPolynomial.notMem_support_iff.mp hm
    rw [dilate_monomial, hz, mul_zero, map_zero, coeff_zero_apply]

theorem constantCoeff_dilate (L : ℕ) (p : MvPolynomial σ K) :
    constantCoeff (dilate L p) = constantCoeff p := by
  change coeff 0 (dilate L p) = coeff 0 p
  rw [coeff_dilate, map_zero, pow_zero, one_mul]

/-- A common scaled-coefficient subring. -/
def integralJets (σ : Type*) (f : A →+* K) (L : ℕ) : Subring (MvPolynomial σ K) :=
  (MvPolynomial.map f).range.comap (dilate L).toRingHom

variable {L J : ℕ} {f : A →+* K} {p q : MvPolynomial σ K}

theorem mem_integralJets_iff :
    p ∈ integralJets σ f L ↔ ∃ P : MvPolynomial σ A, MvPolynomial.map f P = dilate L p :=
  Iff.rfl

theorem monomial_mem_integralJets {m : σ →₀ ℕ} {c : K}
    (h : (L : K) ^ m.degree * c ∈ f.range) : monomial m c ∈ integralJets σ f L := by
  obtain ⟨r, hr⟩ := h
  exact mem_integralJets_iff.mpr ⟨monomial m r, by rw [map_monomial, hr, dilate_monomial]⟩

theorem C_mem_integralJets {x : K} (hx : x ∈ f.range) (L : ℕ) :
    C x ∈ integralJets σ f L := by
  obtain ⟨r, hr⟩ := hx
  exact mem_integralJets_iff.mpr ⟨C r, by rw [map_C, hr, dilate, bind₁_C_right]⟩

theorem X_mem_integralJets (f : A →+* K) (L : ℕ) (i : σ) :
    X i ∈ integralJets σ f L := by
  apply mem_integralJets_iff.mpr
  exact ⟨C (L : A) * X i, by rw [map_mul, map_C, map_natCast, map_X, dilate, bind₁_X_right]⟩

theorem integralJets_coeff (hp : p ∈ integralJets σ f L)
    {k : σ →₀ ℕ} (hk : k.degree ≤ J) :
    ∃ r : A, f r = (L : K) ^ J * coeff k p := by
  obtain ⟨P, hP⟩ := mem_integralJets_iff.mp hp
  refine ⟨(L : A) ^ (J - k.degree) * coeff k P, ?_⟩
  rw [map_mul, map_pow, map_natCast, ← coeff_map_apply, hP, coeff_dilate,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

theorem constantCoeff_of_scaled {P : MvPolynomial σ A} (hP : MvPolynomial.map f P = dilate L p) :
    f (constantCoeff P) = constantCoeff p := by
  rw [← constantCoeff_map, hP, constantCoeff_dilate]

/-- A factor `p^b` leaves `b−J` copies of any common divisor of the
constant coefficient. This is divisibility inside the coefficient
ring `A`, even if the unscaled polynomial is only defined over `K`. -/
theorem integralJets_dvd (hf : Function.Injective f) (hp : p ∈ integralJets σ f L)
    (hq : q ∈ integralJets σ f L) {M c : A} (hc : f c = constantCoeff p)
    (hMc : M ∣ c) (b : ℕ) {k : σ →₀ ℕ} (hk : k.degree ≤ J) :
    ∃ r : A, M ^ (b - J) ∣ r ∧ f r = (L : K) ^ J * coeff k (p ^ b * q) := by
  obtain ⟨P, hP⟩ := mem_integralJets_iff.mp hp
  obtain ⟨Q, hQ⟩ := mem_integralJets_iff.mp hq
  have hP₀ : constantCoeff P = c := hf ((constantCoeff_of_scaled hP).trans hc.symm)
  have hdiv : constantCoeff P ^ (b - J) ∣ coeff k (P ^ b * Q) := by
    simpa only [Finset.prod_singleton] using
      OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul
        ({()} : Finset Unit) (fun _ => P) (fun _ => b) Q k hk
  rw [hP₀] at hdiv
  refine ⟨(L : A) ^ (J - k.degree) * coeff k (P ^ b * Q),
    dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hMc _).trans hdiv) _, ?_⟩
  have he : MvPolynomial.map f (P ^ b * Q) = dilate L (p ^ b * q) := by
    rw [map_mul, map_pow, hP, hQ, map_mul, map_pow]
  rw [map_mul, map_pow, map_natCast, ← coeff_map_apply, he, coeff_dilate,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

end Consecutive.Fibre
