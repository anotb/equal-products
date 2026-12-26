module

public import Runs.DecodeMap
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Integral formulas away from the factorial

The same expression specializes to the characteristic zero probe and
the residue probe whenever the characteristic exceeds the factorial
indices. This is the compatibility needed when the raw labels are
algebraic integers.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode.Local

open Consecutive.Fibre MvPolynomial

variable {σ R K : Type*} [CommRing R] [Field K]
  {T B N a c i n b m J j : ℕ}

def bin (R : Type*) [CommRing R] (B n : ℕ) : Polynomial R :=
  Polynomial.C ((basisFactor B n : R)*Ring.inverse (n.factorial : R)) * ascPochhammer R n

def balanced (R : Type*) [CommRing R] (B T a : ℕ) : Polynomial R :=
  bin R B (a/T)^(T-a%T) * bin R B (a/T+1)^(a%T)

def lift (q : σ) (P : Polynomial R) : MvPolynomial σ R :=
  Polynomial.aeval (X q) P

def factor (R : Type*) [CommRing R] (q : σ) (B n b m : ℕ) (D Y : MvPolynomial σ ℤ) :
    MvPolynomial σ R :=
  map (Int.castRingHom R) D ^ b *
    (lift q ((bin R B n).comp (Polynomial.X + 1)) * map (Int.castRingHom R) Y ^ m)

def products (R : Type*) [CommRing R] (q : σ) (B T : ℕ) (i : σ →₀ ℕ) (a c : ℕ) :
    MvPolynomial σ R :=
  lift q (balanced R B T (i q)) * monomial (i.erase q) 1 *
    (lift q (balanced R B T a) * lift q (balanced R B T c))

def entry (q : σ) (B N T J : ℕ) (x : σ → R) (u : σ →₀ ℕ)
    (P : MvPolynomial σ R) (i : σ →₀ ℕ) (a c : ℕ) : R :=
  (N.lcmUpto : R)^J * coeff u (translate x (P * products R q B T i a c))

theorem map_lift (f : R →+* K) (q : σ) (P : Polynomial R) :
    map f (lift q P) = liftUniv q (P.map f) := by
  rw [lift, liftUniv, Polynomial.map_aeval_eq_aeval_map (φ := f) (ψ := map f)
    (by ext; simp [algebraMap_eq]), map_X]

theorem map_inverse (f : R →+* K) {x : R} (hx : IsUnit x) :
    f (Ring.inverse x) = (f x)⁻¹ := by
  have hi := congrArg f (Ring.inverse_mul_cancel x hx)
  rw [map_mul, map_one] at hi
  exact (eq_inv_of_mul_eq_one_left hi)

theorem map_bin (f : R →+* K) (hN : IsUnit (N.factorial : R)) (hn : n ≤ N) (B : ℕ) :
    (bin R B n).map f = binomialPoly K B n := by
  have ht : IsUnit (n.factorial : R) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hn)) hN
  simp [bin, binomialPoly, map_inverse f ht, div_eq_mul_inv]

theorem map_balanced (f : R →+* K) (hN : IsUnit (N.factorial : R)) (hT : 0 < T)
    (ha : a < N*T) (B : ℕ) :
    (balanced R B T a).map f = basisPoly K B T a := by
  have he : a / T < N := (Nat.div_lt_iff_lt_mul hT).mpr ha
  rw [balanced, basisPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
    map_bin f hN he.le, map_bin f hN he]

theorem map_factor (f : R →+* K) (hN : IsUnit (N.factorial : R)) (hn : n ≤ N)
    (q : σ) (B b m : ℕ) (D Y : MvPolynomial σ ℤ) :
    map f (factor R q B n b m D Y) = Fibre.multiplier K q B n b m D Y := by
  have h : f.comp (Int.castRingHom R) = Int.castRingHom K := Subsingleton.elim ..
  simp only [factor, Fibre.multiplier, shiftedFactor, map_mul, map_pow, map_map,
    h, map_lift, Polynomial.map_comp, map_bin f hN hn, Polynomial.map_add,
    Polynomial.map_X, Int.cast_one, map_one, Polynomial.map_one]

theorem map_products (f : R →+* K) (hN : IsUnit (N.factorial : R)) (hT : 0 < T)
    {q : σ} {i : σ →₀ ℕ} (hi : i q < N*T) (ha : a < N*T) (hc : c < N*T) (B : ℕ) :
    map f (products R q B T i a c) = freeProduct K q B T i a c := by
  simp only [products, freeProduct, basisMonomial, tag, map_mul, map_lift, map_monomial,
    map_one, map_balanced f hN hT hi, map_balanced f hN hT ha, map_balanced f hN hT hc]

theorem map_entry (f : R →+* K) (hN : IsUnit (N.factorial : R))
    (hn : n ≤ N) (hT : 0 < T) {q : σ} {i : σ →₀ ℕ}
    (hi : i q < N*T) (ha : a < N*T) (hc : c < N*T)
    (B J b m : ℕ) (D Y : MvPolynomial σ ℤ) (x : σ → R) (u : σ →₀ ℕ) (e : ℕ) :
    f (entry q B N T J x u (factor R q B n b m D Y ^ e) i a c) =
    probeEntry q B N T J (f ∘ x) u (Fibre.multiplier K q B n b m D Y ^ e) i a c := by
  rw [entry, probeEntry, map_mul, map_pow, map_natCast, ← coeff_map, map_translate, map_mul,
    map_pow, map_factor f hN hn, map_products f hN hT hi ha hc]

end Consecutive.Decode.Local
