module

public import Runs.FibreNorm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Data.Int.ModEq

/-!
# Separable integral choices in every residue class

There are strictly fewer than `d` critical values. Consequently one of
the first `d` positive representatives of any residue class gives a
separable fibre. The conclusion is over `ℚ`.
-/

@[expose] public section

namespace Consecutive.Fibre

open Polynomial Finset

theorem derivative_fibrePolynomial (R : Type*) [CommRing R] (d : ℕ) (a : ℤ) :
    (fibrePolynomial R d a).derivative = (rising (1 : R) d).derivative := by
  rw [fibrePolynomial_eq_rising, derivative_sub, derivative_C, sub_zero]

/-- At least one of any `d` distinct integer parameters has a separable fibre. -/
theorem separable_choice {d : ℕ} (hd : 0 < d) {f : ℕ → ℤ} (hf : Function.Injective f) :
    ∃ i < d, (fibrePolynomial ℚ d (f i)).Separable := by
  classical
  let P := rising (1 : ℂ) d
  let bad := P.derivative.roots.toFinset.image fun z => P.eval z
  let good := fun i : ℕ => (d.factorial : ℂ) * (f i : ℂ)
  have hP : P.natDegree = d := natDegree_rising _ _
  have hP' : P.derivative ≠ 0 := derivative_ne_zero.mpr (by rw [hP]; exact hd.ne')
  have hbad : bad.card < d := calc
    _ ≤ P.derivative.roots.toFinset.card := Finset.card_image_le
    _ ≤ P.derivative.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.derivative.natDegree := Polynomial.card_roots' _
    _ < P.natDegree := natDegree_derivative_lt (derivative_ne_zero.mp hP')
    _ = d := hP
  have hgood : Function.Injective good := by
    intro i j hij
    exact hf (Int.cast_injective (α := ℂ) (mul_left_cancel₀
      (show (d.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero d) hij))
  have hcard : bad.card < ((range d).image good).card := by
    rw [Finset.card_image_of_injective _ hgood, Finset.card_range]
    exact hbad
  obtain ⟨w, hw, hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨i, Finset.mem_range.mp hi, ?_⟩
  rw [Polynomial.separable_def, Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  rw [← eval_map_algebraMap, ← eval_map_algebraMap, ← derivative_map, map_fibrePolynomial,
    derivative_fibrePolynomial, fibrePolynomial_eq_rising, eval_sub, eval_C]
  by_cases hz : P.derivative.eval z = 0
  · left
    intro hz'
    exact hw' (Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hP').mpr hz), sub_eq_zero.mp hz'⟩)
  · exact Or.inr hz

/-- A positive parameter with prescribed residue. The bound `d*q` saves
one full modulus compared with the estimate `(d+1)*q`. -/
theorem exists_separable_residue {d : ℕ} {q : ℤ} (hd : 0 < d) (hq : 0 < q) (b : ℤ) :
    ∃ a : ℤ, 1 ≤ a ∧ a ≤ d * q ∧ a ≡ b [ZMOD q] ∧
      (fibrePolynomial ℚ d a).Separable := by
  let r := (b - 1) % q + 1
  have hr : 1 ≤ r := by
    unfold r
    have := Int.emod_nonneg (b - 1) hq.ne'
    omega
  have hr' : r ≤ q := by
    unfold r
    have := Int.emod_lt_of_pos (b - 1) hq
    omega
  let f := fun i : ℕ => r + i * q
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.cast_injective (R := ℤ) (mul_right_cancel₀ hq.ne' (add_left_cancel hij))
  obtain ⟨i, hi, hs⟩ := separable_choice hd hf
  refine ⟨f i, ?_, ?_, ?_, hs⟩
  · exact hr.trans (le_add_of_nonneg_right (by positivity))
  · have hh : (i : ℤ) + 1 ≤ d := by exact_mod_cast hi
    unfold f
    linarith [mul_le_mul_of_nonneg_right hh hq.le]
  · have h₁ : r ≡ b [ZMOD q] := by
      simpa only [sub_add_cancel] using (Int.mod_modEq (b - 1) q).add_right 1
    apply Int.ModEq.trans _ h₁
    rw [Int.modEq_iff_dvd]
    exact ⟨-(i : ℤ), by unfold f; ring⟩

end Consecutive.Fibre
