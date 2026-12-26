module

public import Runs.ElimBool
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rectangles of bivariate polynomials
-/

@[expose] public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F]

/-- Allowed exponents of X and Y. -/
def box (a b : ℕ) : Set (Bool →₀ ℕ) := {d | d false ≤ a ∧ d true ≤ b}

/-- Coefficients supported in a rectangle of degrees. -/
noncomputable def rect (F : Type*) [Field F] (a b : ℕ) : Submodule F (MvPolynomial Bool F) :=
  restrictSupport F (box a b)

@[simp] lemma mem_rect {a b : ℕ} {P : MvPolynomial Bool F} :
    P ∈ rect F a b ↔ degreeOf false P ≤ a ∧ degreeOf true P ≤ b := by
  simp only [rect, mem_restrictSupport_iff, box, Set.subset_def,
    Finset.mem_coe, Set.mem_ofPred_eq, degreeOf_le_iff]
  aesop

/-- The exponent rectangle has (a+1)(b+1) elements. -/
noncomputable def boxEquiv (a b : ℕ) : box a b ≃ Fin (a+1) × Fin (b+1) where
  toFun d := (⟨d.val false, Nat.lt_succ_of_le d.property.1⟩,
    ⟨d.val true, Nat.lt_succ_of_le d.property.2⟩)
  invFun i := ⟨idx i.1.val i.2.val, by simp [box]; omega⟩
  left_inv d := Subtype.ext ((idx_eq_iff _ _ _).mpr ⟨rfl,rfl⟩)
  right_inv i := by ext <;> simp

noncomputable def basisRect (F : Type*) [Field F] (a b : ℕ) :
    Module.Basis (Fin (a+1) × Fin (b+1)) F (rect F a b) :=
  (basisRestrictSupport F (box a b)).reindex (boxEquiv a b)

instance rectFinite (a b : ℕ) : Module.Finite F (rect F a b) :=
  Module.Finite.of_basis (basisRect F a b)

@[simp] lemma finrank_rect (a b : ℕ) :
    Module.finrank F (rect F a b) = (a+1)*(b+1) := by
  rw [Module.finrank_eq_card_basis (basisRect F a b)]
  simp

lemma rect_mono {a b d e : ℕ} (ha : a ≤ d) (hb : b ≤ e) :
    rect F a b ≤ rect F d e := by
  intro p hp
  exact mem_rect.mpr ⟨(mem_rect.mp hp).1.trans ha, (mem_rect.mp hp).2.trans hb⟩

lemma rect_mul {a b d e : ℕ} {P Q : MvPolynomial Bool F}
    (hp : P ∈ rect F a b) (hq : Q ∈ rect F d e) : P*Q ∈ rect F (a+d) (b+e) :=
  mem_rect.mpr ⟨(degreeOf_mul_le _ _ _).trans
    (Nat.add_le_add (mem_rect.mp hp).1 (mem_rect.mp hq).1),
    (degreeOf_mul_le _ _ _).trans
    (Nat.add_le_add (mem_rect.mp hp).2 (mem_rect.mp hq).2)⟩

lemma rect_move {a b : ℕ} {P : MvPolynomial Bool F}
    (hp : P ∈ rect F a b) (u v : F) : move u v P ∈ rect F a b := by
  simpa using hp

lemma rect_cancel {a b d e : ℕ} {P Q : MvPolynomial Bool F}
    (hp : P ≠ 0) (hx : degreeOf false P = a) (hy : degreeOf true P = b)
    (h : P*Q ∈ rect F (a+d) (b+e)) : Q ∈ rect F d e := by
  by_cases hq : Q = 0
  · simp [hq]
  simpa [degreeOf_mul_eq hp hq, hx, hy] using h

end Consecutive.Elim
