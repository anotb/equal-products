module

public import Runs.ElimPeriodic
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Directions determined before selecting the certificate field
-/

@[expose] public section
namespace Consecutive.Elim

/-- A primitive integer normal with first nonzero entry positive.
The axes are always present for A≥1. -/
def admissible (A k l : ℕ) (ν : ℤ × ℤ) : Prop :=
  ν.1.natAbs ≤ A ∧ ν.2.natAbs ≤ A ∧ IsCoprime ν.1 ν.2 ∧
  (0 < ν.1 ∨ ν.1 = 0 ∧ ν.2 = 1) ∧
  (ν.1 = 0 ∨ ν.2 = 0 ∨ max k l ≤ A * min k l)

abbrev Direction (A k l : ℕ) := {ν : ℤ × ℤ // admissible A k l ν}

namespace Direction

variable {A k l : ℕ}

noncomputable def toPair : Direction A k l → Fin (2*A+1) × Fin (2*A+1) := fun ν =>
  (⟨(ν.val.1 + A).toNat, by have := ν.property.1; omega⟩,
   ⟨(ν.val.2 + A).toNat, by have := ν.property.2.1; omega⟩)

lemma toPair_injective : Function.Injective (toPair (A:=A) (k:=k) (l:=l)) := by
  rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,d⟩,hc⟩ e
  simp only [toPair, Prod.mk.injEq, Fin.mk.injEq] at e
  apply Subtype.ext
  change (a,b) = (c,d)
  rw [Prod.mk.injEq]
  simp only [admissible] at ha hc
  omega

noncomputable instance : Fintype (Direction A k l) := Fintype.ofInjective toPair toPair_injective

lemma card_le : Fintype.card (Direction A k l) ≤ (2*A+1)*(2*A+1) := by
  simpa using Fintype.card_le_of_injective (toPair (A:=A) (k:=k) (l:=l)) toPair_injective

def axisX (hA : 1 ≤ A) : Direction A k l := ⟨(1,0), by simp [admissible,hA]; exact ⟨1,0,by simp⟩⟩
def axisY (hA : 1 ≤ A) : Direction A k l := ⟨(0,1), by simp [admissible,hA]; exact ⟨0,1,by simp⟩⟩

def length (ν : Direction A k l) : ℕ :=
  if ν.val.1 = 0 then l else if ν.val.2 = 0 then k else min k l

noncomputable def form (F : Type*) [Field F] (ν : Direction A k l) : MvPolynomial Bool F :=
  line (ν.val.1 : F) (ν.val.2 : F)

end Direction

abbrev Grid (k l : ℕ) := Fin l × Fin k × Fin (2*l)

/-- A strip in the second variable on top of a reflected rectangle. -/
def gridShift {k l : ℕ} (j : Grid k l) (b : Bool) : ℤ :=
  if b then (j.1.val:ℤ) - j.2.2.val else -(j.2.1.val:ℤ)

lemma gridShift_bound {k l : ℕ} (j : Grid k l) :
    (gridShift j false).natAbs ≤ k ∧ (gridShift j true).natAbs ≤ 2*l := by
  simp only [gridShift,Bool.false_eq_true,ite_false,ite_true]
  omega

end Consecutive.Elim
