module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Exponents
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Concentration
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Divisibility
public import OAI.NumberTheory.ABC.Witt.Bounds
public import OAI.NumberTheory.ABC.Witt.WeightsSupport

/-!
# Rectangular boxes for the two rows of Witt variables

The positive-slot exponents come from the shifted-energy simplex of the
OpenAI Vojta development. The base-slot exponents range independently in
a rectangle. Increasing its side lengths pays for more grid points without
increasing the number of slots or the energy bound.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

variable {m p u v : ℕ}

/-- Row zero is X, row one is Y. -/
def row (p : ℕ) (i : Bool) {s : ℕ} : Bool × Fin s → ℝ :=
  scaledWt p (fun j => if j = i then 1 else 0)

theorem row_weight (e : Exps Bool (m+1)) (i : Bool) :
    weight (row p i) e = e (i,0) + rowWt p i (above e) := by
  simp [row, scaledWt_above, ite_mul]

/-- With the two base slots removed, the energy is bounded by the
sum of the positive row weights times the highest slot. -/
theorem energy_bound (e : Exps Bool (m+1)) :
    weight (energy p) e ≤ m * (rowWt p false (above e) + rowWt p true (above e)) := by
  have aux :
      weight (energy p) e ≤ weight (fun a => (m : ℝ) * (if a.2 = (0 : Fin (m+1))
        then 0 else wt p a)) e := by
    apply weight_mono
    rintro ⟨i,j⟩
    change j.val * wt p (i,j) ≤ m * (if j = 0 then 0 else wt p (i,j))
    split
    · subst j
      simp
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt))
        (wt_nonneg _ _)
  refine aux.trans_eq ?_
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type,
    Fin.sum_univ_succ, rowWt, above, wt, mul_add, Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

private def pairSlots (x : Exps Bool m × Fin u × Fin v) : Exps Bool (m+1) :=
  Finsupp.equivFunOnFinite.symm fun a =>
    Fin.cases (if a.1 then x.2.2.val else x.2.1.val) (fun j => x.1 (a.1,j)) a.2

private lemma pairSlots_inj :
    Function.Injective (pairSlots (u := u) (v := v) (m := m)) := by
  intro x y h
  have hpos (z : Exps Bool m × Fin u × Fin v) : above (pairSlots z) = z.1 := by
    ext ⟨i,j⟩
    simp [pairSlots, above]
  refine Prod.ext ?_ (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · rw [← hpos x, ← hpos y, h]
  · simpa [pairSlots] using DFunLike.congr_fun h (false,0)
  · simpa [pairSlots] using DFunLike.congr_fun h (true,0)

theorem rectangle (s : Finset (Exps Bool m)) (u v : ℕ) :
    ∃ t : Finset (Exps Bool (m+1)), t.card = s.card * (u * v) ∧
      ∀ e, e ∈ t ↔ above e ∈ s ∧ e (false,0) < u ∧ e (true,0) < v := by
  classical
  refine ⟨(s ×ˢ Finset.univ).image (pairSlots (u:=u) (v:=v)), ?_, fun e => ?_⟩
  · rw [Finset.card_image_of_injective _ pairSlots_inj, Finset.card_product,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hpos : above (pairSlots x) = x.1 := by
      ext ⟨i,j⟩
      simp [pairSlots, above]
    rw [hpos]
    exact ⟨(Finset.mem_product.mp hx).1, by simp [pairSlots], by simp [pairSlots]⟩
  · rintro ⟨he, hx, hy⟩
    refine ⟨(above e, ⟨_, hx⟩, ⟨_, hy⟩),
      Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩, ?_⟩
    ext ⟨i,j⟩
    cases j using Fin.cases
    · cases i <;> simp [pairSlots]
    · simp [pairSlots, above]

end Consecutive.WittGrid
