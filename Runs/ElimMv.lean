module

public import Runs.ElimFixed
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Two variables as a polynomial tower

The Boolean indices false and true denote X and Y, respectively.
-/

@[expose] public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F]

/-- A bivariate polynomial with Y as the outer variable. -/
noncomputable def tower : MvPolynomial Bool F →ₐ[F] Polynomial F[X] :=
  aeval fun i => if i then Polynomial.X else Polynomial.C Polynomial.X

/-- The exponent vector in (X,Y)-order. -/
noncomputable def idx (i j : ℕ) : Bool →₀ ℕ :=
  Finsupp.single false i + Finsupp.single true j

@[simp] lemma idx_false (i j) : idx i j false = i := by simp [idx]
@[simp] lemma idx_true (i j) : idx i j true = j := by simp [idx]

lemma idx_eq_iff (i j : ℕ) (d : Bool →₀ ℕ) : idx i j = d ↔ i = d false ∧ j = d true := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨rfl, rfl⟩
    ext b
    cases b <;> simp

@[simp] lemma tower_X : tower (X false : MvPolynomial Bool F) =
    Polynomial.C Polynomial.X := by simp [tower]
@[simp] lemma tower_Y : tower (X true : MvPolynomial Bool F) =
    Polynomial.X := by simp [tower]
@[simp] lemma tower_C (a : F) : tower (C a : MvPolynomial Bool F) =
    Polynomial.C (Polynomial.C a) := by simp [tower, Polynomial.algebraMap_apply]

lemma tower_monomial (d : Bool →₀ ℕ) (c : F) :
    tower (monomial d c) =
    Polynomial.C (Polynomial.C c * Polynomial.X ^ d false) * Polynomial.X ^ d true := by
  rw [tower, aeval_monomial, Finsupp.prod_fintype]
  · simp [Polynomial.algebraMap_apply]
    ring
  · simp

lemma tower_coeff (B : MvPolynomial Bool F) (i j : ℕ) :
    ((tower B).coeff j).coeff i = B.coeff (idx i j) := by
  induction B using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial d c =>
    rw [tower_monomial, Polynomial.coeff_C_mul_X_pow, coeff_monomial]
    simp only [eq_comm (a := d) (b := idx i j), idx_eq_iff]
    by_cases h : j = d true <;> simp [h]

lemma tower_injective : Function.Injective (tower (F := F)) := by
  intro p q h
  apply MvPolynomial.ext
  intro d
  have e := congrArg (fun Q : Polynomial F[X] => (Q.coeff (d true)).coeff (d false)) h
  simpa only [tower_coeff, (idx_eq_iff _ _ _).mpr (And.intro rfl rfl)] using e

lemma tower_Y_le (B : MvPolynomial Bool F) {m : ℕ} :
    (tower B).natDegree ≤ m ↔ degreeOf true B ≤ m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero, degreeOf_le_iff]
  constructor
  · intro h d hd
    by_contra! hn
    apply mem_support_iff.mp hd
    have e : idx (d false) (d true) = d := (idx_eq_iff _ _ _).mpr ⟨rfl, rfl⟩
    rw [← e, ← tower_coeff, h _ hn, Polynomial.coeff_zero]
  · intro h j hj
    apply Polynomial.ext
    intro i
    rw [tower_coeff, Polynomial.coeff_zero]
    by_contra hn
    have := h _ (mem_support_iff.mpr hn)
    exact hj.not_ge (by simpa using this)

lemma tower_X_le (B : MvPolynomial Bool F) {D : ℕ} :
    (∀ j, ((tower B).coeff j).natDegree ≤ D) ↔ degreeOf false B ≤ D := by
  simp only [Polynomial.natDegree_le_iff_coeff_eq_zero, degreeOf_le_iff, tower_coeff]
  constructor
  · intro h d hd
    by_contra! hn
    apply mem_support_iff.mp hd
    have e : idx (d false) (d true) = d := (idx_eq_iff _ _ _).mpr ⟨rfl, rfl⟩
    rw [← e, h _ _ hn]
  · intro h j i hi
    by_contra hn
    have := h _ (mem_support_iff.mpr hn)
    exact hi.not_ge (by simpa using this)

lemma tower_Y_degree (B : MvPolynomial Bool F) :
    (tower B).natDegree = degreeOf true B :=
  le_antisymm ((tower_Y_le B).mpr le_rfl) ((tower_Y_le B).mp le_rfl)

end Consecutive.Elim
