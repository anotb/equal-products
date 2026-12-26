module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Positivity
public import Mathlib.FieldTheory.Separable
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Critical points of scaled products of consecutive integers

The obstruction for fixed lengths is the existence of many derivative
roots whose values avoid a selected set of critical values of the
other polynomial. -/

@[expose] public section

namespace Consecutive.Extrema

open Polynomial Finset

noncomputable section

def poly (a k : ℕ) : ℚ[X] := C (a:ℚ) * ∏ i ∈ Icc 1 k, (X + C (i:ℚ))

def unmatched (f g B : ℚ[X]) : Set ℝ :=
  {u ∈ f.derivative.rootSet ℝ | ∀ v ∈ B.rootSet ℝ, aeval u f ≠ aeval v g}

/-- Sufficient ramification on disjoint sets of values. -/
structure Slope (f g B : ℚ[X]) : Prop where
  ne : B ≠ 0
  dvd : B ∣ g.derivative
  split : (B.map (algebraMap ℚ ℝ)).Splits
  sep : B.Separable
  split_left : (f.derivative.map (algebraMap ℚ ℝ)).Splits
  sep_left : f.derivative.Separable
  slope : f.natDegree * g.natDegree <
    g.natDegree * (unmatched f g B).ncard + f.natDegree * B.natDegree

variable {a k : ℕ}

theorem poly_natDegree (ha : 0 < a) (k : ℕ) : (poly a k).natDegree = k := by
  rw [poly, natDegree_C_mul (by positivity : (a:ℚ) ≠ 0),
    natDegree_prod _ _ (by intro i _; exact X_add_C_ne_zero _)]
  simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
  omega

theorem aeval_poly_real (a k : ℕ) (x : ℝ) :
    aeval x (poly a k) = (a:ℝ) * ∏ i ∈ Icc 1 k, (x + (i:ℝ)) := by
  simp [poly]

end

end Consecutive.Extrema
