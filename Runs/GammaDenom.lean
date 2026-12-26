module

public import Runs.GammaSchur
import Mathlib.Tactic.Ring
public import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Localization.Integral
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section
noncomputable section
namespace Consecutive.Gamma

open Polynomial
open scoped nonZeroDivisors

/-- Clear the denominators without affecting the set of roots in
characteristic zero. -/
theorem clear_rat (P : ℚ[X]) :
    ∃ Q : ℤ[X], ∃ c : ℤ, c ≠ 0 ∧ Q.map (Int.castRingHom ℚ) = C (c : ℚ) * P := by
  obtain ⟨c, hc, hQ⟩ := IsLocalization.integerNormalization_spec ℤ⁰ P
  refine ⟨IsLocalization.integerNormalization ℤ⁰ P, c, mem_nonZeroDivisors_iff_ne_zero.mp hc, ?_⟩
  rw [algebraMap_int_eq, zsmul_eq_mul] at hQ
  rw [C_eq_intCast]
  exact hQ

/-- A nonzero integral Bézout constant for the denominator-cleared
polynomial and its derivative. -/
theorem integral_bezout {P : ℚ[X]} (hP : P.Separable) {F : ℤ[X]} {c : ℤ} (hc : c ≠ 0)
    (hF : F.map (Int.castRingHom ℚ) = C (c : ℚ) * P) :
    ∃ D : ℤ, D ≠ 0 ∧ ∃ A B : ℤ[X], A * F + B * F.derivative = C D := by
  obtain ⟨a, b, hab⟩ := (separable_def P).mp hP
  obtain ⟨A, u, hu, hA⟩ := clear_rat a
  obtain ⟨B, v, hv, hB⟩ := clear_rat b
  refine ⟨u * v * c, mul_ne_zero (mul_ne_zero hu hv) hc, C v * A, C u * B, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hA, hB, ← derivative_map, hF,
    derivative_C_mul, Int.coe_castRingHom, map_mul]
  calc
    _ = C (u : ℚ) * C (v : ℚ) * C (c : ℚ) * (a * P + b * P.derivative) := by ring
    _ = _ := by rw [hab, mul_one]

theorem primitive_integral_equation (K : Type) [Field K] [NumberField K] :
    ∃ F : ℤ[X], 0 < F.natDegree ∧
      (∃ D : ℤ, D ≠ 0 ∧ ∃ A B : ℤ[X], A * F + B * F.derivative = C D) ∧
      ∀ (L : Type) [Field L] [CharZero L] (z : L), (F.map (Int.castRingHom L)).eval z = 0 →
        Nonempty (K →+* L) := by
  let p := Field.powerBasisOfFiniteOfSeparable ℚ K
  let P := minpoly ℚ p.gen
  have hP : P.Separable := Algebra.IsSeparable.isSeparable ℚ p.gen
  obtain ⟨F, c, hc, hF⟩ := clear_rat P
  refine ⟨F, ?_, integral_bezout hP hc hF, ?_⟩
  · rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective F, hF,
      natDegree_C_mul (Int.cast_ne_zero.mpr hc)]
    exact minpoly.natDegree_pos p.isIntegral_gen
  · intro L _ _ z hz
    have he : aeval z P = 0 := by
      have hm := congrArg (aeval z) hF
      rw [← eval_map_algebraMap, Polynomial.map_map,
        show (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L from
          Subsingleton.elim _ _, hz, map_mul, aeval_C, map_intCast] at hm
      exact (mul_eq_zero.mp hm.symm).resolve_left (Int.cast_ne_zero.mpr hc)
    exact ⟨(p.lift z he).toRingHom⟩

end Consecutive.Gamma
