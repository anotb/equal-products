module

public import Runs.ProjDegree
public import Runs.ElimCore
import OAI.NumberTheory.ABC.Rational.ProbesDigits
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-! Coefficient sums of the signed leading product and of the ordinary multiplier. -/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.Detect Consecutive.Elim Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {ι : Type} {A k l N b : ℕ}

theorem directionForm_norm (ν : Direction A k l) :
    ‖directionForm ν‖ ≤ 2 * (A:ℝ) := by
  have hn (a : ℤ) (i : Bool) :
      ‖(C a * X i : MvPolynomial Bool ℤ)‖ ≤ (a.natAbs : ℝ) := by
    refine (norm_mul_le ..).trans ?_
    rw [norm_C, norm_X, mul_one, Int.norm_eq_abs]
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  refine (norm_add_le ..).trans ?_
  rw [two_mul]
  exact add_le_add ((hn _ _).trans (Nat.cast_le.mpr ν.property.1))
    ((hn _ _).trans (Nat.cast_le.mpr ν.property.2.1))

theorem leading_degrees (A k l N : ℕ) :
    (∑ ν : Direction A k l, lengths N ν) ≤ Direction.cap A * N * max k l := by
  refine le_trans (Finset.sum_le_sum
    (fun ν _ => Nat.mul_le_mul_left N (Direction.length_le_max ν))) ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Direction.card_le)

theorem movingLeading_norm (hA : 0 < A) :
    ‖movingLeading A k l N‖ ≤
      (2 * (A:ℝ) + N * (max k l : ℕ)) ^ (Direction.cap A * N * max k l) := by
  have hb : 1 ≤ 2 * (A:ℝ) + N * (max k l : ℕ) :=
    le_add_of_le_of_nonneg (by have := Nat.one_le_cast (α:=ℝ) |>.mpr hA; linarith)
      (by positivity)
  refine le_trans ?_ (pow_le_pow_right₀ hb (leading_degrees A k l N))
  rw [← Finset.prod_pow_eq_pow_sum]
  unfold movingLeading formProduct
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
  intro ν _
  let cap := 2 * (A:ℝ) + N * (max k l : ℕ)
  rw [show cap ^ lengths N ν = ∏ _ ∈ Finset.range (lengths N ν), cap by simp]
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
  intro i hi
  refine (norm_add_le ..).trans (add_le_add (directionForm_norm ν) ?_)
  rw [norm_C, Int.norm_eq_abs, Int.cast_add, Int.cast_one, Int.cast_natCast,
    abs_of_nonneg (by positivity), add_comm]
  exact_mod_cast (Finset.mem_range.mp hi).trans_le
    (Nat.mul_le_mul_left N (Direction.length_le_max ν))

theorem readPoly_norm (len : Entry ι → ℕ) (i : Entry ι) :
    ‖readPoly len i‖ ≤ (len i : ℝ) := by
  exact OAI.NumberTheory.ABC.Rational.Probes.Digits.norm_le radix (digit (len:=len) i)

theorem mZero_norm (len : Entry ι → ℕ) (hA : 0 < A) :
    ‖mZero len b (movingLeading A k l N)‖ ≤
      (len divSlot : ℝ)^b * (2 * (A:ℝ) + N * (max k l : ℕ)) ^
        (Direction.cap A * N * max k l) := by
  refine (norm_mul_le ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
  · exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (readPoly_norm _ _) _)
  · exact (norm_rename_le _ _).trans (movingLeading_norm hA)

end Consecutive.HighLabels
