module

public import Runs.ProjCore
public import Runs.ProjAxes
public import Runs.ElimDirection

/-!
# Leading products fixed before the characteristic

Every primitive integral direction in the elimination theorem supplies
a signed run of integer linear factors. Its reduction modulo any
certificate prime agrees with the polynomial used in the detector.
-/

@[expose] public section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial Consecutive.Elim Finset
open scoped Polynomial

variable {A k l : ℕ} {K : Type} [Field K]

/-- Signed value of a direction. -/
def directionValue (x : Bool → ℤ) (ν : Direction A k l) : ℤ :=
  ν.val.1 * x false + ν.val.2 * x true

def directionForm (ν : Direction A k l) : MvPolynomial Bool ℤ :=
  linear false true ν.val.1 ν.val.2

def formProduct (n : Direction A k l → ℕ) : MvPolynomial Bool ℤ :=
  ∏ ν, ∏ i ∈ range (n ν), (directionForm ν + C (1 + (i:ℤ)))

def tPolynomial (K : Type) [Field K] (n : ℕ) : K[X] :=
  ∏ i ∈ range n, (Polynomial.X + Polynomial.C (1 + (i : K)))

theorem tPolynomial_degree (K : Type) [Field K] (n : ℕ) :
    (tPolynomial K n).natDegree ≤ n := by
  unfold tPolynomial
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    exact Polynomial.natDegree_mul_le_of_le ih (Polynomial.natDegree_X_add_C _).le

@[simp] theorem eval_directionForm (x : Bool → ℤ) (ν : Direction A k l) :
    eval x (directionForm ν) = directionValue x ν := by
  simp [directionForm, linear, directionValue]

theorem eval_formProduct (x : Bool → ℤ) (n : Direction A k l → ℕ) :
    eval x (formProduct n) = ∏ ν, raw (directionValue x ν) (n ν) := by
  simp only [formProduct, map_prod, map_add, eval_directionForm, eval_C, raw, add_assoc]

theorem eval_formProduct_shift (x u : Bool → ℤ) (n : Direction A k l → ℕ) :
    eval (x + u) (formProduct n) = ∏ ν, raw (directionValue x ν + directionValue u ν) (n ν) := by
  rw [eval_formProduct]
  refine prod_congr rfl fun ν _ => ?_
  congr 1
  simp only [directionValue, Pi.add_apply]
  ring

theorem lift_formProduct (K : Type) [Field K] (n : Direction A k l → ℕ) :
    liftPoly K (formProduct n) =
      ∏ ν, Polynomial.aeval (Direction.form K ν) (tPolynomial K (n ν)) := by
  simp [formProduct, tPolynomial, liftPoly, directionForm, linear, Direction.form, line]

end Consecutive.Detect
