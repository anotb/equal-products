module

public import Runs.ElimGeneral
public import OAI.NumberTheory.ABC.Witt.WeightsBasic

/-!
# Summing degree and weight bounds for the predetermined directions
-/

@[expose] public section
namespace Consecutive.Elim.Direction
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {A k l : ℕ}

lemma single_degree_X (F : Type*) [Field F] (ν : Direction A k l) :
    ν.length * degreeOf false (form F ν) ≤ k := by
  by_cases h : ν.val.1 = 0
  · have e : degreeOf false (form F ν) = 0 := by
      simp only [form,line,h,Int.cast_zero,map_zero,zero_mul,zero_add]
      exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans
        (degreeOf_X_of_ne (by decide : false ≠ true)).le)
    simp [e]
  · have hl : ν.length ≤ k := by unfold length; rw [ite_eq_right h]; split <;> omega
    exact (Nat.mul_le_mul_left _ (line_degree_le _ _ false)).trans (by simpa using hl)

lemma degree_sum_X (F : Type*) [Field F] (U : ℕ) :
    (∑ ν : Direction A k l, U * ν.length * degreeOf false (form F ν)) ≤
      (2*A+1)*(2*A+1)*U*k := by
  calc
    _ ≤ ∑ _ : Direction A k l, U*k := by
      apply Finset.sum_le_sum
      intro ν _
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (single_degree_X F ν)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_le)

lemma single_degree_Y (F : Type*) [Field F] (ν : Direction A k l) :
    ν.length * degreeOf true (form F ν) ≤ l := by
  by_cases h : ν.val.2 = 0
  · have e : degreeOf true (form F ν) = 0 := by
      simp only [form,line,h,Int.cast_zero,map_zero,zero_mul,add_zero]
      exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans
        (degreeOf_X_of_ne (by decide : true ≠ false)).le)
    simp [e]
  · have hl : ν.length ≤ l := by unfold length; rw [ite_eq_right h]; split <;> omega
    exact (Nat.mul_le_mul_left _ (line_degree_le _ _ true)).trans (by simpa using hl)

lemma degree_sum_Y (F : Type*) [Field F] (U : ℕ) :
    (∑ ν : Direction A k l, U * ν.length * degreeOf true (form F ν)) ≤
      (2*A+1)*(2*A+1)*U*l := by
  calc
    _ ≤ ∑ _ : Direction A k l, U*l := by
      apply Finset.sum_le_sum
      intro ν _
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (single_degree_Y F ν)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_le)

/-- Ordinary logarithmic cost of the linear form before multiplication. -/
noncomputable def cost (ν : Direction A k l) (wx wy : ℝ) : ℝ :=
  if ν.val.1 = 0 then wy else if ν.val.2 = 0 then wx else max wx wy

lemma cost_nonneg (ν : Direction A k l) {wx wy : ℝ} (hx : 0 ≤ wx) (hy : 0 ≤ wy) :
    0 ≤ ν.cost wx wy := by
  unfold cost
  split
  · exact hy
  · split
    · exact hx
    · exact hx.trans (le_max_left _ _)

lemma form_deg (F : Type*) [Field F] (ν : Direction A k l) (wx wy : ℝ) :
    Deg (fun i : Bool => if i then wy else wx) (ν.cost wx wy) (form F ν) := by
  unfold cost form line
  split
  · next h =>
    rw [h,Int.cast_zero,map_zero,zero_mul,zero_add]
    exact Deg.C_mul (Deg.X le_rfl) _
  · split
    · next h =>
      rw [h,Int.cast_zero,map_zero,zero_mul,add_zero]
      exact Deg.C_mul (Deg.X le_rfl) _
    · exact Deg.add (Deg.C_mul (Deg.X (le_max_left wx wy)) _)
        (Deg.C_mul (Deg.X (le_max_right wx wy)) _)

lemma length_cost (ν : Direction A k l) {wx wy c C : ℝ} (hx : 0 ≤ wx) (hy : 0 ≤ wy)
    (hxl : c ≤ k*wx) (hxu : k*wx ≤ C) (hyl : c ≤ l*wy) (hyu : l*wy ≤ C) :
    c ≤ ν.length * ν.cost wx wy ∧ ν.length * ν.cost wx wy ≤ C := by
  unfold length cost
  split
  · exact ⟨hyl,hyu⟩
  · split
    · exact ⟨hxl,hxu⟩
    · constructor
      · rcases le_total k l with h | h
        · rw [min_eq_left h]
          exact hxl.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        · rw [min_eq_right h]
          exact hyl.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      · rcases le_total wx wy with h | h
        · rw [max_eq_right h]
          exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hy).trans hyu
        · rw [max_eq_left h]
          exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) hx).trans hxu

end Consecutive.Elim.Direction
