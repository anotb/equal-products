module

public import Runs.FibreHeight
public import Mathlib.Data.ZMod.Basic

public import Mathlib.Data.Nat.Prime.Factorial

/-!
# The same polynomial at algebraic roots and integral residue classes

Multiply the remainder identity by the index factorial and descend
to `ℤ[X]`. Evaluation at a residue class then only requires the
factorial to be invertible. In characteristic zero the representative
evaluates to the normalized binomial at every root.
-/

@[expose] public section

namespace Consecutive.Fibre

open Polynomial

/-- Scalar used in the normalized binomial polynomial. -/
def normalizingFactor (d N m : ℕ) : ℕ := if m = 0 then 1 else clearing d N

theorem normalized_eq {R : Type*} [CommRing R] [BinomialRing R]
    (d N : ℕ) (x : R) (m : ℕ) :
    normalized d N x m = (normalizingFactor d N m : R) * Ring.multichoose x m := by
  unfold normalized normalizingFactor
  split
  · subst m
    rw [Nat.cast_one, Ring.multichoose_zero_right, one_mul]
  · rfl

/-- The unnormalized numerator, formed over the integers. -/
noncomputable def numerator (d N m : ℕ) (v : ℤ) : ℤ[X] :=
  C (normalizingFactor d N m : ℤ) * rising v m

theorem eval_numerator (d N m : ℕ) (v x : ℤ) :
    (numerator d N m v).eval x = (m.factorial : ℤ) * normalized d N (x + v : ℤ) m := by
  rw [numerator, eval_mul, eval_C, rising, eval_comp, eval_add, eval_X, eval_C,
    normalized_eq, mul_left_comm (m.factorial : ℤ), factorial_mul_multichoose]

theorem map_numerator (d N m : ℕ) (v : ℤ) :
    (numerator d N m v).map (algebraMap ℤ ℚ) =
      C (m.factorial : ℚ) * normalized d N (X + (v : ℚ[X])) m := by
  rw [numerator, Polynomial.map_mul, map_C, map_natCast, normalized_eq, C_eq_natCast,
    C_eq_natCast, mul_left_comm (m.factorial : ℚ[X]), ← C_eq_intCast,
    factorial_mul_multichoose_poly, rising, rising, map_comp, ascPochhammer_map,
    Polynomial.map_add, map_X, map_C]
  rfl

variable {d N m : ℕ} {v a : ℤ} {r : ℤ[X]}

/-- Integral descent of the remainder identity. -/
theorem numerator_modByMonic (hd : 0 < d)
    (hr : r.map (algebraMap ℤ ℚ) =
      normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a) :
    numerator d N m v %ₘ fibrePolynomial ℤ d a = C (m.factorial : ℤ) * r := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  rw [map_modByMonic _ (monic_fibrePolynomial ℤ hd a), map_numerator, map_fibrePolynomial,
    C_mul_modByMonic, Polynomial.map_mul, map_C, map_natCast, hr]
  simp only [map_natCast]

theorem eval_fibre_dvd_mul_sub (hd : 0 < d)
    (hr : r.map (algebraMap ℤ ℚ) =
      normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a) (x : ℤ) :
    (fibrePolynomial ℤ d a).eval x ∣
      (m.factorial : ℤ) * (r.eval x - normalized d N (x + v : ℤ) m) := by
  have h := map_dvd (evalRingHom x) (dvd_modByMonic_sub
    (numerator d N m v) (fibrePolynomial ℤ d a))
  rw [coe_evalRingHom, numerator_modByMonic hd hr, eval_sub, eval_mul, eval_C, eval_numerator,
    ← mul_sub] at h
  exact h

/-- Reduction modulo every power of a simulation prime. -/
theorem eval_remainder_modEq {x : ℤ} {ℓ n : ℕ} (hd : 0 < d)
    (hr : r.map (algebraMap ℤ ℚ) =
      normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a)
    (hℓ : ℓ.Prime) (hml : m < ℓ) (hx : (ℓ : ℤ) ^ n ∣ (fibrePolynomial ℤ d a).eval x) :
    r.eval x ≡ normalized d N (x + v : ℤ) m [ZMOD (ℓ : ℤ) ^ n] := by
  have hcop : ℓ.Coprime m.factorial :=
    hℓ.coprime_iff_not_dvd.mpr (fun h => hml.not_ge (hℓ.dvd_factorial.mp h))
  have hcop' := (hcop.pow_left n).isCoprime
  rw [Nat.cast_pow] at hcop'
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  exact hcop'.dvd_of_dvd_mul_left (hx.trans (eval_fibre_dvd_mul_sub hd hr x))

/-- Evaluation at every root in a rational algebra. -/
theorem aeval_remainder {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R] {α : R}
    (hr : r.map (algebraMap ℤ ℚ) =
      normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a)
    (hroot : (ascPochhammer R d).eval (α + 1) = (d.factorial : R) * (a : R)) :
    aeval α r = normalized d N (α + v) m := by
  have h : aeval α (fibrePolynomial ℚ d a) = 0 := by
    rw [aeval_def, eval₂_fibrePolynomial, hroot, sub_self]
  rw [← aeval_map_algebraMap ℚ, hr, aeval_modByMonic_eq_self_of_root h,
    normalized_eq, normalized_eq, map_mul, map_natCast, Ring.map_multichoose,
    map_add, map_intCast, aeval_X]

end Consecutive.Fibre
