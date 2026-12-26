module

public import Runs.Fibre
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Integral polynomial remainders

Apply the subring statement to the universal root in `ℚ[X]/(F)`.
No separability, irreducibility or interpolation hypothesis is needed.
-/

@[expose] public section

namespace Consecutive.Fibre

open Polynomial

/-- `F(X) = (X + 1) ⋯ (X + d) - d!a`. -/
noncomputable def fibrePolynomial (R : Type*) [CommRing R] (d : ℕ) (a : ℤ) : R[X] :=
  (ascPochhammer R d).comp (X + 1) - C ((d.factorial : R) * (a : R))

theorem map_fibrePolynomial {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (d : ℕ) (a : ℤ) :
    (fibrePolynomial R d a).map f = fibrePolynomial T d a := by
  simp [fibrePolynomial, map_comp]

theorem eval₂_fibrePolynomial {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (d : ℕ) (a : ℤ) (α : T) :
    (fibrePolynomial R d a).eval₂ f α =
      (ascPochhammer T d).eval (α + 1) - (d.factorial : T) * (a : T) := by
  rw [fibrePolynomial, eval₂_sub, eval₂_comp, eval₂_add, eval₂_X, eval₂_one,
    eval₂_C, ← ascPochhammer_eval₂, map_mul, map_natCast, map_intCast]

section Degree

variable (R : Type*) [CommRing R] [IsDomain R]

theorem natDegree_fibrePolynomial (d : ℕ) (a : ℤ) :
    (fibrePolynomial R d a).natDegree = d := by
  rw [fibrePolynomial, natDegree_sub_C, natDegree_comp, ascPochhammer_natDegree,
    natDegree_add_one, natDegree_X, mul_one]

theorem monic_fibrePolynomial {d : ℕ} (hd : 0 < d) (a : ℤ) :
    (fibrePolynomial R d a).Monic := by
  have h : (X + 1 : R[X]).Monic := by simpa using monic_X_add_C (1 : R)
  apply ((monic_ascPochhammer R d).comp h (by simp)).sub_of_left
  apply degree_lt_degree
  rw [natDegree_C, natDegree_comp, ascPochhammer_natDegree, natDegree_add_one,
    natDegree_X, mul_one]
  exact hd

theorem fibrePolynomial_ne_one {d : ℕ} (hd : 0 < d) (a : ℤ) :
    fibrePolynomial R d a ≠ 1 := by
  intro h
  have hh := natDegree_fibrePolynomial R d a
  rw [h, natDegree_one] at hh
  exact hd.ne hh

end Degree

/-- Represent a residue in the monogenic order by an integral polynomial
of strictly smaller degree, by dividing its integral lift by the monic equation. -/
theorem integral_remainder_of_mem {p : ℤ[X]} (hp : p.Monic) (hp₁ : p ≠ 1) {q : ℚ[X]}
    (h : AdjoinRoot.mk (p.map (algebraMap ℤ ℚ)) q ∈
      Algebra.adjoin ℤ {AdjoinRoot.root (p.map (algebraMap ℤ ℚ))}) :
    ∃ r : ℤ[X], r.natDegree < p.natDegree ∧
      r.map (algebraMap ℤ ℚ) = q %ₘ (p.map (algebraMap ℤ ℚ)) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨s, hs⟩ := h
  change aeval (AdjoinRoot.root (p.map (algebraMap ℤ ℚ))) s = _ at hs
  rw [AdjoinRoot.aeval_eq_of_algebra, AdjoinRoot.mk_eq_mk] at hs
  refine ⟨s %ₘ p, natDegree_modByMonic_lt _ hp hp₁, ?_⟩
  rw [map_modByMonic _ hp]
  exact modByMonic_eq_of_dvd_sub (hp.map _) hs

/-- The universal root satisfies the required factorial equation. -/
theorem universal_root (d : ℕ) (a : ℤ) :
    let p := fibrePolynomial ℚ d a
    (ascPochhammer (AdjoinRoot p) d).eval (AdjoinRoot.root p + 1) =
      (d.factorial : AdjoinRoot p) * (a : AdjoinRoot p) := by
  let p := fibrePolynomial ℚ d a
  have h : aeval (AdjoinRoot.root p) p = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [aeval_def] at h
  exact sub_eq_zero.mp ((eval₂_fibrePolynomial (algebraMap ℚ (AdjoinRoot p)) d a
    (AdjoinRoot.root p)).symm.trans h)

/-- The normalized polynomial remainder belongs to `ℤ[X]`, with degree
strictly below the fibre degree. The conclusion includes the constant term
convention `normalized d N x 0 = 1`. -/
theorem integral_remainder {d N m : ℕ} (hd : 0 < d) (hm : m ≤ N) (a v : ℤ) :
    ∃ r : ℤ[X], r.natDegree < d ∧
      r.map (algebraMap ℤ ℚ) =
        normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a := by
  have h : AdjoinRoot.mk ((fibrePolynomial ℤ d a).map (algebraMap ℤ ℚ))
      (normalized d N (X + (v : ℚ[X])) m) ∈
      Algebra.adjoin ℤ {AdjoinRoot.root ((fibrePolynomial ℤ d a).map (algebraMap ℤ ℚ))} := by
    rw [map_fibrePolynomial, map_normalized, map_add, AdjoinRoot.mk_X, map_intCast]
    exact normalized_mem_adjoin hd (universal_root d a) hm v
  have h' := integral_remainder_of_mem (monic_fibrePolynomial ℤ hd a)
    (fibrePolynomial_ne_one ℤ hd a) h
  rwa [map_fibrePolynomial, natDegree_fibrePolynomial] at h'

end Consecutive.Fibre
