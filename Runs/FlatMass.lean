module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# Integral coefficient estimates for two-point flattening

The coefficient mass is the ℓ¹ norm over the integers. All bounds are in ℕ.
-/

noncomputable section

open Polynomial

namespace Consecutive.Flat

/-- Sum of absolute values of the coefficients. -/
def mass (P : ℤ[X]) : ℕ := P.sum fun _ a => a.natAbs

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]

@[simp] theorem mass_monomial (i : ℕ) (a : ℤ) : mass (monomial i a) = a.natAbs := by
  simp [mass]

@[simp] theorem mass_C (a : ℤ) : mass (C a) = a.natAbs := by
  rw [← monomial_zero_left, mass_monomial]

@[simp] theorem mass_one : mass 1 = 1 := by simpa using mass_C 1

@[simp] theorem mass_X : mass X = 1 := by simp [mass]

theorem mass_range {P : ℤ[X]} {n : ℕ} (h : P.natDegree < n) :
    mass P = ∑ i ∈ Finset.range n, (P.coeff i).natAbs :=
  P.sum_over_range' (f := fun _ a => a.natAbs) (fun _ => rfl) n h

theorem coeff_le_mass (P : ℤ[X]) (i : ℕ) : (P.coeff i).natAbs ≤ mass P := by
  rw [mass_range (n := max i P.natDegree + 1) (by omega)]
  exact Finset.single_le_sum (f := fun j => (P.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

theorem mass_add (P Q : ℤ[X]) : mass (P + Q) ≤ mass P + mass Q := by
  let n := max P.natDegree Q.natDegree + 1
  have h : (P + Q).natDegree < n := (natDegree_add_le P Q).trans_lt (Nat.lt_succ_self _)
  rw [mass_range h, mass_range (P := P) (n := n) (by unfold n; omega),
    mass_range (P := Q) (n := n) (by unfold n; omega), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_add]
  exact Int.natAbs_add_le _ _

@[simp] theorem mass_neg (P : ℤ[X]) : mass (-P) = mass P := by simp [mass, sum_def]

theorem mass_sub (P Q : ℤ[X]) : mass (P - Q) ≤ mass P + mass Q := by
  simpa [sub_eq_add_neg] using mass_add P (-Q)

theorem mass_sum {ι : Type*} (S : Finset ι) (f : ι → ℤ[X]) :
    mass (∑ i ∈ S, f i) ≤ ∑ i ∈ S, mass (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mass_add _ _).trans (Nat.add_le_add_left ih _)

theorem mass_mul (P Q : ℤ[X]) : mass (P * Q) ≤ mass P * mass Q := by
  rw [mul_eq_sum_sum]
  refine (mass_sum _ _).trans ?_
  rw [show mass P = ∑ i ∈ P.support, (P.coeff i).natAbs by rfl, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [sum_def]
  refine (mass_sum _ _).trans ?_
  simp [mass_monomial, Int.natAbs_mul, show mass Q =
    ∑ j ∈ Q.support, (Q.coeff j).natAbs by rfl, Finset.mul_sum]

theorem mass_pow (P : ℤ[X]) (n : ℕ) : mass (P ^ n) ≤ mass P ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mass_mul _ _).trans (Nat.mul_le_mul_right _ ih)

theorem mass_hasseDeriv (P : ℤ[X]) (k : ℕ) :
    mass (hasseDeriv k P) ≤ 2 ^ P.natDegree * mass P := by
  rw [hasseDeriv_apply, sum_def]
  refine (mass_sum _ _).trans ?_
  rw [show mass P = ∑ i ∈ P.support, (P.coeff i).natAbs by rfl, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mass_monomial, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow i k).trans
    (Nat.pow_le_pow_right (by decide) (le_natDegree_of_mem_supp _ hi)))

theorem mass_taylor (P : ℤ[X]) (r : ℤ) :
    mass (taylor r P) ≤ (1 + r.natAbs) ^ P.natDegree * mass P := by
  conv_lhs => rw [P.as_sum_support, map_sum]
  refine (mass_sum _ _).trans ?_
  rw [show mass P = ∑ i ∈ P.support, (P.coeff i).natAbs by rfl, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [taylor_monomial, mul_comm ((1 + r.natAbs) ^ P.natDegree)]
  refine (mass_mul _ _).trans (Nat.mul_le_mul (mass_C _).le ?_)
  apply (mass_pow _ _).trans
  have h : mass (X + C r) ≤ 1 + r.natAbs := by simpa only [mass_X, mass_C] using mass_add X (C r)
  exact (Nat.pow_le_pow_left h _).trans
    (Nat.pow_le_pow_right (by omega) (le_natDegree_of_mem_supp _ hi))

theorem eval_le_mass (P : ℤ[X]) (r : ℤ) :
    (P.eval r).natAbs ≤ (1 + r.natAbs) ^ P.natDegree * mass P := by
  simpa using (coeff_le_mass (taylor r P) 0).trans (mass_taylor P r)

end Consecutive.Flat
