module

public import Runs.FlatBounds
public import Runs.FibreNorm

@[expose] public section

/-!
# Flattening on the rising-product fibres

For a simulation prime ℓ > d, the congruence with the integral binomial
coefficient makes x a root modulo ℓ^(2s). Excluding the derivative primes
makes it a simple root. The degree and mass bounds are uniform in the fibre.
-/

noncomputable section

open Polynomial
open Consecutive.Fibre

namespace Consecutive.Flat

/-- The two coefficient norms agree after coercion to ℝ. -/
theorem mass_eq_coeffNorm (P : ℤ[X]) : (mass P : ℝ) = coeffNorm P := by
  rw [mass_range (Nat.lt_succ_self P.natDegree),
    coeffNorm_eq_sum (Nat.lt_succ_self P.natDegree), Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem atRoot_int {R : Type*} [CommRing R] (P : ℤ[X]) (x : ℤ) :
    atRoot P (x : R) = (↑(P.eval x) : R) :=
  eval_map_apply (Int.castRingHom R) _

theorem isUnit_of_not_dvd {ℓ n : ℕ} {a : ℤ}
    (hℓ : ℓ.Prime) (hn : 0 < n) (ha : ¬ (ℓ : ℤ) ∣ a) : IsUnit (a : ZMod (ℓ ^ n)) := by
  have ha' : ¬ ℓ ∣ a.natAbs := fun h => ha
    (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hℓ hn).mpr ha'
  rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with hp | hm
  · rw [hp, Int.cast_natCast]
    exact hu
  · rw [hm, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

theorem eval_fibre_int (d : ℕ) (a x : ℤ) :
    (fibrePolynomial ℤ d a).eval x =
      (d.factorial : ℤ) * (Ring.multichoose (x + 1) d - a) := by
  rw [fibrePolynomial, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C,
    Int.cast_id, mul_sub, factorial_mul_multichoose]

/-- A simple root in the residue ring from the integer data of the fibre. -/
theorem fibre_simple {ℓ n d : ℕ} {x a : ℤ} (hℓ : ℓ.Prime) (hn : 0 < n)
    (hD : ¬ (ℓ : ℤ) ∣ (rising (1 : ℤ) d).derivative.eval x)
    (ha : (a : ZMod (ℓ ^ n)) = ↑(Ring.multichoose (x + 1) d)) :
    atRoot (fibrePolynomial ℤ d a) (x : ZMod (ℓ ^ n)) = 0 ∧
    IsUnit (atRoot (fibrePolynomial ℤ d a).derivative (x : ZMod (ℓ ^ n))) := by
  constructor
  · rw [atRoot_int, eval_fibre_int, Int.cast_mul, Int.cast_sub, ha, sub_self, mul_zero]
  · rw [fibrePolynomial_eq_rising, derivative_sub, derivative_C, sub_zero, atRoot_int]
    exact isUnit_of_not_dvd hℓ hn hD

/-- A simple upper bound using only the linear factors. -/
theorem mass_rising_one (d : ℕ) : mass (rising (1 : ℤ) d) ≤ (d + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [rising_succ, pow_succ']
    refine (mass_mul _ _).trans (Nat.mul_le_mul ?_ (ih.trans (Nat.pow_le_pow_left (by omega) d)))
    refine (mass_add _ _).trans ?_
    rw [mass_X, mass_C]
    omega

/-- The exponent used for all fibres of the same order. -/
def fibreCost (s : ℕ) := 2 * s + 3

theorem mass_fibre_le {d ℓ s : ℕ} {a : ℤ} (hd : 1 ≤ d) (hℓ : d < ℓ)
    (ha : a.natAbs ≤ (d + 1) * ℓ ^ (2 * s)) :
    mass (fibrePolynomial ℤ d a) ≤ ℓ ^ (fibreCost s * d) := by
  have hp : 0 < ℓ := by omega
  have hP := (mass_rising_one d).trans (Nat.pow_le_pow_left hℓ d)
  have hQ : mass (C ((d.factorial : ℤ) * (a : ℤ))) ≤ ℓ ^ (d + 1 + 2 * s) := by
    rw [mass_C, Int.natAbs_mul, Int.natAbs_natCast, add_assoc, pow_add, pow_add ℓ 1, pow_one]
    exact Nat.mul_le_mul ((Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left hℓ.le d))
      (ha.trans (Nat.mul_le_mul_right _ hℓ))
  rw [fibrePolynomial_eq_rising, Int.cast_id]
  refine (mass_sub _ _).trans ?_
  have hP' := hP.trans (Nat.pow_le_pow_right hp (by omega : d ≤ d + 1 + 2 * s))
  refine (Nat.add_le_add hP' hQ).trans ?_
  rw [← two_mul]
  apply (Nat.mul_le_mul_right _ (by omega : 2 ≤ ℓ)).trans
  rw [← pow_succ']
  apply Nat.pow_le_pow_right hp
  unfold fibreCost
  have hs := Nat.le_mul_of_pos_right (2 * s) hd
  rw [add_mul]
  omega

end Consecutive.Flat
