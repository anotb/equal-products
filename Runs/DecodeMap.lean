module

public import Runs.DecodeFromPair
public import Runs.FibreForms

/-!
# Change of coefficients for ordinary probes and normalized rows

The coefficient maps in this file commute with translation and Taylor
extraction. For changes of characteristic via a ring of integers use the
localized formulas in DecodeReduction.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.Fibre

variable {σ τ R S K L : Type*} [CommRing R] [CommRing S] [Field K] [Field L]
  [DecidableEq τ]

theorem map_probe (f : R →+* S) (J : ℕ) (I : τ → Finset (σ →₀ ℕ))
    (h : τ → MvPolynomial σ R) (x : σ → R) (b : τ) :
    (probe J I h x b).map f = probe J I (fun t => map f (h t)) (f ∘ x) b := by
  ext r k
  simp only [Matrix.map_apply, probe, Matrix.of_apply]
  split
  · rw [← coeff_map, map_translate, map_mul, map_monomial, map_one]
  · exact map_zero f

theorem map_lift (f : K →+* L) (q : σ) (P : Polynomial K) :
    map f (liftUniv q P) = liftUniv q (P.map f) := by
  rw [liftUniv, liftUniv, Polynomial.map_aeval_eq_aeval_map (φ := f) (ψ := map f)
    (by ext; simp [algebraMap_eq]), map_X]

theorem map_basis (f : K →+* L) (q : σ) (B T : ℕ) (m : σ →₀ ℕ) :
    map f (basisMonomial K q B T m) = basisMonomial L q B T m := by
  rw [basisMonomial, basisMonomial, map_mul, map_lift, map_basisPoly,
    map_monomial, map_one]

theorem map_binomialProbe (f : K →+* L) (q : σ) (B N T J j : ℕ)
    (I : τ → Finset (σ →₀ ℕ)) (h : τ → MvPolynomial σ K) (x : σ → K) (b : τ) :
    (binomialProbe q B N T J j I h x b).map f =
    binomialProbe q B N T J j I (fun t => map f (h t)) (f ∘ x) b := by
  ext r k
  simp only [Matrix.map_apply, binomialProbe, Matrix.of_apply]
  split
  · rw [map_mul, map_pow, map_natCast, ← coeff_map, map_translate, map_mul, map_basis]
  · exact map_zero f

theorem map_multiplier (f : K →+* L) (Q : MvPolynomial σ K) (T J : ℕ) (b : Bool) :
    map f (Decode.multiplier Q T J b) = Decode.multiplier (map f Q) T J b := by
  cases b <;> simp [Decode.multiplier]

theorem map_fixed (f : K →+* L) (q : σ) (B n b m : ℕ) (D Y : MvPolynomial σ ℤ) :
    map f (Fibre.multiplier K q B n b m D Y) = Fibre.multiplier L q B n b m D Y := by
  have h : f.comp (Int.castRingHom K) = Int.castRingHom L := Subsingleton.elim ..
  simp only [Fibre.multiplier, shiftedFactor, map_mul, map_pow, map_map,
    h, map_lift, Polynomial.map_comp, map_binomialPoly, Polynomial.map_add,
    Polynomial.map_X, Int.cast_one, map_one, Polynomial.map_one]

theorem map_coupled (f : K →+* L) (q : σ) (B N T J j : ℕ)
    (I : Bool → Finset (σ →₀ ℕ)) (P : MvPolynomial σ K) (x : σ → K) (b : Bool) (a c : ℕ) :
    (coupledProbe q B N T J j I P x b a c).map f =
    coupledProbe q B N T J j I (map f P) (f ∘ x) b a c := by
  ext r k
  simp only [Matrix.map_apply, coupledProbe, Matrix.of_apply, probeEntry, freeProduct, tag]
  split
  · rw [map_mul, map_pow, map_natCast, ← coeff_map, map_translate]
    simp only [map_mul, map_pow, map_basis, map_lift, map_basisPoly]
  · exact map_zero f

end Consecutive.Decode
