module

public import Runs.Flat
public import Runs.FlatBezout
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

/-!
# Removing the selected prime from the flattening denominator

Work directly in the residue ring modulo a prime power. A simple root at a
nilpotent offset from zero factors out, leaving a unit modulo any power of X.
-/

noncomputable section

open Polynomial

namespace Consecutive.Flat

section Local

variable {R : Type*} [CommRing R]

/-- Cancellation in a truncated polynomial ring, including rings with zero divisors. -/
theorem X_pow_dvd_cancel {U V : R[X]} {s : ℕ}
    (hU : IsUnit (U.coeff 0)) (h : X ^ s ∣ U * V) : X ^ s ∣ V := by
  induction s generalizing V with
  | zero => simp
  | succ s ih =>
    have h0 := X_pow_dvd_iff.mp h 0 (Nat.succ_pos _)
    rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero] at h0
    obtain ⟨W, rfl⟩ := X_dvd_iff.mpr ((hU.mul_right_eq_zero).mp h0)
    rw [pow_succ', mul_left_comm U X, isRegular_X.left.dvd_cancel_left] at h
    rw [pow_succ', isRegular_X.left.dvd_cancel_left]
    exact ih h

/-- Moving a unit by a nilpotent amount preserves its invertibility. -/
theorem unit_coeff_zero {U : R[X]} {x : R}
    (hx : IsNilpotent x) (hu : IsUnit (U.eval x)) : IsUnit (U.coeff 0) := by
  obtain ⟨a, ha⟩ := sub_dvd_eval_sub 0 x U
  have hn : IsNilpotent (U.eval 0 - U.eval x) := by
    obtain ⟨n, hn⟩ := hx.neg
    refine ⟨n, ?_⟩
    rw [ha, zero_sub, mul_pow, hn, zero_mul]
  rw [coeff_zero_eq_eval_zero]
  simpa using hn.isUnit_add_right_of_commute hu (Commute.all _ _)

/-- If F^s U vanishes modulo X^s, so does U P for every P flat to zero
at the chosen simple root x, provided that x is nilpotent. -/
theorem local_transfer {F P U : R[X]} {x : R} {s : ℕ}
    (hx : IsNilpotent x) (hF : F.eval x = 0) (hD : IsUnit (F.derivative.eval x))
    (hP : (X - C x) ^ s ∣ P) (hU : X ^ s ∣ F ^ s * U) :
    X ^ s ∣ U * P := by
  obtain ⟨H, hH⟩ := dvd_iff_isRoot.mpr (show F.IsRoot x from hF)
  have hh : IsUnit (H.eval x) := by
    rw [hH, derivative_mul] at hD
    simpa using hD
  have hc : IsUnit ((H ^ s).coeff 0) := by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    exact (unit_coeff_zero hx hh).pow s
  apply X_pow_dvd_cancel hc
  obtain ⟨V, hV⟩ := hP
  rw [hV]
  rw [hH, mul_pow] at hU
  convert hU.mul_right V using 1
  ring

end Local


/-- If N divides the inverse denominator, a flat local value allows the
factor N to be removed integrally from every coefficient of the truncation. -/
theorem exists_second {F P : ℤ[X]} {s N : ℕ} {d : ℤ}
    (hN : 0 < N) (hd : (F.coeff 0) ^ (2 * s - 1) = (N : ℤ) * d)
    {x : ZMod N} (hx : IsNilpotent x)
    (hF : (F.map (Int.castRingHom (ZMod N))).eval x = 0)
    (hD : IsUnit ((F.map (Int.castRingHom (ZMod N))).derivative.eval x))
    (hP : (X - C x) ^ s ∣ P.map (Int.castRingHom (ZMod N))) :
    ∃ Q : ℤ[X], X ^ s ∣ C d * P - F ^ s * Q ∧ Q.natDegree ≤ s ∧
      mass Q ≤ (1 + 2 * mass F) ^ (2 * s - 1) * mass P := by
  let f := Int.castRingHom (ZMod N)
  obtain ⟨U, hU, hM⟩ := exists_inverse F s s
  rw [← two_mul, ← C_pow, hd, C_mul] at hU
  rw [← two_mul] at hM
  have hU' : X ^ s ∣ (F.map f) ^ s * U.map f := by
    have h := Polynomial.map_dvd f hU
    have hz : f (N : ℤ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd_rfl
    simpa only [Polynomial.map_pow, map_X, Polynomial.map_sub, Polynomial.map_mul,
      map_C, hz, C_0, zero_mul, zero_sub, dvd_neg] using h
  have hz : X ^ s ∣ (U * P).map f := by
    rw [Polynomial.map_mul]
    exact local_transfer hx hF hD hP hU'
  obtain ⟨Q, hQ, hQd, hQM⟩ := exists_scaled_trunc hN hz
  refine ⟨Q, ?_, hQd, hQM.trans ((mass_mul U P).trans (Nat.mul_le_mul_right _ hM))⟩
  have ht : X ^ s ∣ C (N : ℤ) * (C d * P - F ^ s * Q) := by
    convert dvd_add (hU.mul_right P) (hQ.mul_left (F ^ s)) using 1
    ring
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hc := X_pow_dvd_iff.mp ht i hi
  rw [coeff_C_mul] at hc
  exact (mul_eq_zero.mp hc).resolve_left (by omega)

end Consecutive.Flat
