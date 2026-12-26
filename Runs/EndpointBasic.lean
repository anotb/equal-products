module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Reciprocal exponential sums for polynomially bounded endpoints -/

@[expose] public section

noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

/-- A normalized reciprocal phase. -/
def phase (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

/-- An estimate uniform in the polynomially bounded reciprocal frequency. -/
def MangoldtLaw : Prop :=
  ∀ C : ℝ, 2 ≤ C → ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ ξ : ℝ,
    (k:ℝ) ^ ((99:ℝ)/50) ≤ |ξ| → |ξ| ≤ (k:ℝ)^C →
    ‖∑ n ∈ Ioc (4*k) (16*k), (Λ n:ℂ) * Complex.exp (2 * Real.pi * Complex.I * ξ / n)‖
        ≤ ε * k

/-- Integer phase input on all subintervals of the dyadic interval. -/
def IntegerLaw : Prop :=
  ∀ C : ℝ, 4 ≤ C → ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
    ∀ᶠ U : ℝ in atTop, ∀ (Z : ℝ) (L R : ℕ), U ^ ((3:ℝ)/2) ≤ |Z| → |Z| ≤ U ^ C →
      U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
      ‖∑ n ∈ Icc L R, phase (Z / (n : ℝ))‖ ≤ A * U ^ (1 - δ)

end Consecutive.Endpoint

end
