module

public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Clearing the denominators in polynomial divisibility

All polynomials used for algebraic separation live over the rationals.
We clear denominators once per polynomial or Bézout relation. The constants
below therefore do not depend on the point of evaluation. -/

@[expose] public section

namespace Consecutive.Ratio.Transfer

open Polynomial
open scoped nonZeroDivisors

noncomputable section

def clear (P : ℚ[X]) : ℤ[X] := IsLocalization.integerNormalization ℤ⁰ P

def value (P : ℤ[X]) (x : ℕ) : ℕ := (P.eval (x : ℤ)).natAbs

theorem clear_spec (P : ℚ[X]) :
    ∃ d : ℤ, d ≠ 0 ∧ (clear P).map (algebraMap ℤ ℚ) = C (d : ℚ) * P := by
  obtain ⟨d,hd,h⟩ := IsLocalization.integerNormalization_spec ℤ⁰ P
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [clear, h, ← IsScalarTower.algebraMap_smul ℚ d P, Polynomial.smul_eq_C_mul]
  rfl

theorem clear_ne_zero {P : ℚ[X]} (hp : P ≠ 0) : clear P ≠ 0 :=
  fun h => hp (IsFractionRing.integerNormalization_eq_zero_iff.mp h)

theorem clear_degree (P : ℚ[X]) : (clear P).natDegree = P.natDegree := by
  obtain ⟨d,hd,h⟩ := clear_spec P
  rw [← natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ) (clear P), h,
    natDegree_C_mul (by exact_mod_cast hd : (d : ℚ) ≠ 0)]

theorem clear_associated (P : ℚ[X]) :
    Associated ((clear P).map (algebraMap ℤ ℚ)) P := by
  obtain ⟨d,hd,h⟩ := clear_spec P
  rw [h, mul_comm]
  exact associated_mul_unit_left _ _ ((isUnit_iff_ne_zero.mpr
    (by exact_mod_cast hd : (d : ℚ) ≠ 0)).map C)

theorem value_mul (P Q : ℤ[X]) (x : ℕ) : value (P*Q) x = value P x * value Q x := by
  rw [value, eval_mul, Int.natAbs_mul, value, value]

theorem value_pow (P : ℤ[X]) (x e : ℕ) : value (P^e) x = value P x ^ e := by
  rw [value, eval_pow, Int.natAbs_pow, value]

theorem rational_eval (P : ℤ[X]) (x : ℕ) :
    (P.map (algebraMap ℤ ℚ)).eval (x : ℚ) = (↑(P.eval (x : ℤ)) : ℚ) := by
  rw [eval_natCast_map]
  rfl

variable {P Q : ℤ[X]} {f g : ℚ[X]}

/-- The composition need only take integral values at the points in the statement. -/
theorem values_dvd_of_comp
    (h : P.map (algebraMap ℤ ℚ) ∣ (Q.map (algebraMap ℤ ℚ)).comp f) :
    ∃ d : ℕ, 0 < d ∧ ∀ x z : ℕ, f.eval (x : ℚ) = z → value P x ∣ d * value Q z := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨d,hd,he⟩ := clear_spec R
  have heq : C (d : ℚ) * (Q.map (algebraMap ℤ ℚ)).comp f =
      P.map (algebraMap ℤ ℚ) * (clear R).map (algebraMap ℤ ℚ) := by
    rw [he, hR]
    ring
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, fun x z hx => ?_⟩
  have hv := congrArg (Polynomial.eval (x : ℚ)) heq
  rw [eval_mul, eval_C, eval_comp, hx, rational_eval, eval_mul, rational_eval, rational_eval] at hv
  have hZ : d * Q.eval (z : ℤ) = P.eval (x : ℤ) * (clear R).eval (x : ℤ) := by
    exact_mod_cast hv
  rw [value, value, ← Int.natAbs_mul, Int.natAbs_dvd_natAbs, hZ]
  exact dvd_mul_right _ _

theorem values_coprime_of_comp
    (h : IsCoprime (P.map (algebraMap ℤ ℚ)) ((Q.map (algebraMap ℤ ℚ)).comp f)) :
    ∃ d : ℕ, 0 < d ∧ ∀ x z : ℕ, f.eval (x : ℚ) = z → Nat.gcd (value P x) (value Q z) ∣ d := by
  obtain ⟨L,R,hLR⟩ := h
  obtain ⟨d,hd,he⟩ := clear_spec L
  obtain ⟨e,he',he₁⟩ := clear_spec R
  have heq : (C (e : ℚ) * (clear L).map (algebraMap ℤ ℚ)) * P.map (algebraMap ℤ ℚ) +
      (C (d : ℚ) * (clear R).map (algebraMap ℤ ℚ)) * (Q.map (algebraMap ℤ ℚ)).comp f =
      C (d : ℚ) * C (e : ℚ) := by
    rw [he, he₁]
    calc
      _ = C (d : ℚ) * C (e : ℚ) *
          (L * P.map (algebraMap ℤ ℚ) + R * (Q.map (algebraMap ℤ ℚ)).comp f) := by ring
      _ = _ := by rw [hLR, mul_one]
  refine ⟨(d*e).natAbs, Int.natAbs_pos.mpr (mul_ne_zero hd he'), fun x z hx => ?_⟩
  have hv := congrArg (Polynomial.eval (x : ℚ)) heq
  simp only [eval_add, eval_mul, eval_C, eval_comp, hx, rational_eval] at hv
  have hZ : e * (clear L).eval (x : ℤ) * P.eval (x : ℤ) +
      d * (clear R).eval (x : ℤ) * Q.eval (z : ℤ) = d*e := by exact_mod_cast hv
  let v := Nat.gcd (value P x) (value Q z)
  have hp : (v : ℤ) ∣ P.eval (x : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Nat.gcd_dvd_left _ _
  have hq : (v : ℤ) ∣ Q.eval (z : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Nat.gcd_dvd_right _ _
  have h₀ : (v : ℤ) ∣ d*e := by
    rw [← hZ]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right hq _)
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h₀

theorem values_gcd_bound {A B T : ℤ[X]}
    (hc : IsCoprime (A.map (algebraMap ℤ ℚ)) ((T.map (algebraMap ℤ ℚ)).comp f))
    (hd : B.map (algebraMap ℤ ℚ) ∣ (T.map (algebraMap ℤ ℚ)).comp g) :
    ∃ D : ℕ, 0 < D ∧ ∀ x y z : ℕ, f.eval (x : ℚ) = z → g.eval (y : ℚ) = z →
      Nat.gcd (value A x) (value B y) ≤ D := by
  obtain ⟨c,hc',hc₁⟩ := values_coprime_of_comp hc
  obtain ⟨d,hd',hd₁⟩ := values_dvd_of_comp hd
  refine ⟨d*c, Nat.mul_pos hd' hc', fun x y z hx hy => ?_⟩
  apply Nat.le_of_dvd (Nat.mul_pos hd' hc')
  refine dvd_trans ?_ (mul_dvd_mul_left d (hc₁ x z hx))
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
    ((Nat.gcd_dvd_right _ _).trans (hd₁ y z hy))

end

end Consecutive.Ratio.Transfer
