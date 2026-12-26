module

public import Runs.FibreRemainder
public import Mathlib.Analysis.Complex.Basic

/-!
# Coefficient sums and rising products

We use the coefficient ℓ¹ norm and its behavior under multiplication by
a linear factor. No analytic bounds on the roots are needed to control
a remainder.
-/

@[expose] public section

namespace Consecutive.Fibre

open Polynomial Finset

section Norm

variable {R : Type*} [NormedRing R]

/-- Sum of the norms of all coefficients. -/
noncomputable def coeffNorm (p : R[X]) : ℝ := p.sum fun _ a => ‖a‖

theorem coeffNorm_nonneg (p : R[X]) : 0 ≤ coeffNorm p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem coeffNorm_eq_sum {p : R[X]} {n : ℕ} (h : p.natDegree < n) :
    coeffNorm p = ∑ i ∈ range n, ‖p.coeff i‖ :=
  Polynomial.sum_over_range' p (f := fun _ a => ‖a‖) (fun _ => norm_zero) n h

@[simp] theorem coeffNorm_C (a : R) : coeffNorm (C a) = ‖a‖ :=
  Polynomial.sum_C_index (f := fun _ b => ‖b‖) norm_zero

@[simp] theorem coeffNorm_one [NormOneClass R] : coeffNorm (1 : R[X]) = 1 := by
  rw [← C_1, coeffNorm_C, norm_one]

theorem coeffNorm_add_le (p q : R[X]) : coeffNorm (p + q) ≤ coeffNorm p + coeffNorm q := by
  let n := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < n := Nat.lt_succ_of_le (le_max_left _ _)
  have hq : q.natDegree < n := Nat.lt_succ_of_le (le_max_right _ _)
  rw [coeffNorm_eq_sum (Nat.lt_succ_of_le (natDegree_add_le p q)), coeffNorm_eq_sum hp,
    coeffNorm_eq_sum hq, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact norm_add_le _ _

theorem coeffNorm_C_mul [NormMulClass R] (a : R) (p : R[X]) :
    coeffNorm (C a * p) = ‖a‖ * coeffNorm p := by
  rw [coeffNorm_eq_sum (Nat.lt_succ_of_le (natDegree_C_mul_le a p)),
    coeffNorm_eq_sum (Nat.lt_succ_self p.natDegree), Finset.mul_sum]
  simp only [coeff_C_mul, norm_mul]

theorem coeffNorm_X_mul (p : R[X]) : coeffNorm (X * p) = coeffNorm p := by
  have h : (X * p).natDegree < p.natDegree + 1 + 1 := by
    apply Nat.lt_succ_of_le
    exact (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_X_le _)).trans_eq (add_comm _ _)
  rw [coeffNorm_eq_sum h, coeffNorm_eq_sum (Nat.lt_succ_self p.natDegree),
    Finset.sum_range_succ']
  simp only [coeff_X_mul, coeff_X_mul_zero, norm_zero, add_zero]

theorem coeffNorm_X_add_C_mul_le [NormMulClass R] (a : R) (p : R[X]) :
    coeffNorm ((X + C a) * p) ≤ (1 + ‖a‖) * coeffNorm p := by
  rw [add_mul]
  apply (coeffNorm_add_le _ _).trans
  rw [coeffNorm_X_mul, coeffNorm_C_mul, add_mul, one_mul]

theorem coeffNorm_map_int (p : ℤ[X]) :
    coeffNorm (p.map (algebraMap ℤ ℂ)) = coeffNorm p := by
  rw [coeffNorm_eq_sum (Nat.lt_succ_of_le natDegree_map_le),
    coeffNorm_eq_sum (Nat.lt_succ_self p.natDegree)]
  simp only [coeff_map, algebraMap_int_eq, Int.coe_castRingHom, Complex.norm_intCast, Int.norm_eq_abs]

end Norm

section Rising

variable {R : Type*} [CommRing R]

/-- The unnormalized rising product `(X + x) ⋯ (X + x + m − 1)`. -/
noncomputable def rising (x : R) (m : ℕ) : R[X] :=
  (ascPochhammer R m).comp (X + C x)

@[simp] theorem rising_zero (x : R) : rising x 0 = 1 := by simp [rising]

theorem rising_succ (x : R) (m : ℕ) :
    rising x (m + 1) = (X + C (x + m)) * rising x m := by
  rw [rising, rising, ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp,
    map_add, C_eq_natCast, ← add_assoc, mul_comm]

theorem natDegree_rising [IsDomain R] (x : R) (m : ℕ) :
    (rising x m).natDegree = m := by
  rw [rising, natDegree_comp, ascPochhammer_natDegree, natDegree_add_C, natDegree_X, mul_one]

theorem fibrePolynomial_eq_rising (R : Type*) [CommRing R] (d : ℕ) (a : ℤ) :
    fibrePolynomial R d a = rising (1 : R) d - C ((d.factorial : R) * (a : R)) := by
  rw [fibrePolynomial, rising, C_1]

theorem factorial_mul_multichoose_poly [BinomialRing R[X]] (x : R) (m : ℕ) :
    (m.factorial : R[X]) * Ring.multichoose (X + C x) m = rising x m := by
  rw [factorial_mul_multichoose, ascPochhammer_eval₂ (C : R →+* R[X])]
  rfl

end Rising

theorem coeffNorm_rising_le {m : ℕ} {x : ℂ} {T : ℝ}
    (hT : 0 ≤ T) (h : ∀ i < m, 1 + ‖x + i‖ ≤ T) : coeffNorm (rising x m) ≤ T ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rising_succ, pow_succ']
    apply (coeffNorm_X_add_C_mul_le _ _).trans
    exact mul_le_mul (h m (Nat.lt_succ_self m))
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (coeffNorm_nonneg _) hT

end Consecutive.Fibre
