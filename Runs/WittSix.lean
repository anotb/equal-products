module

public import Runs.WittCentered

/-!
# A common unit in the two product equations

The two normalization constants κ are Witt constants. The unit, by
contrast, is a coordinate and may take different values at the labels.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

open Five

inductive Six
  | five (i : Five)
  | unit
  deriving DecidableEq, Fintype

variable {p m : ℕ} [Fact p.Prime] {K : Type} [Field K]

/-- Equations after clearing the unit at an individual center. -/
def Normalized (H T : Finset ℤ) (κ : Bool → W p (m+1) K)
    (z : Six → W p (m+1) K) : Prop :=
  W.base (z .unit) ≠ 0 ∧
  z .unit * block H (z (.five (.coord false))) =
    z (.five .common) * (κ false * z (.five (.aux false))) ∧
  z .unit * block T (z (.five (.coord true))) =
    z (.five .common) * (κ true * z (.five (.aux true)))

def denExp (m C : ℕ) : ℕ := (m+1) * (2*C)

/-- The unit-cleared multiplier has a single denominator exponent
common to the entire family of derivatives and translates. -/
structure SixContact (b C : ℕ) (lx ly : ℝ) (H T : Finset ℤ)
    (κ : Bool → W p (m+1) K) (g : WP Bool (m+1) K) (L : WP Six (m+1) K) : Prop where
  deg : ∀ v : Six → ℝ, (∀ i, 0 ≤ v i) →
    Deg (scaledWt p v)
      ((lx * v (.five (.coord false)) + ly * v (.five (.coord true)) +
        C * (v (.five .common) + v (.five (.aux false)) + v (.five (.aux true))) +
        denExp m C * v .unit) * (p:ℝ)^m) L
  en : Deg (energy p) (C * (p:ℝ)^m) L
  jet : ∀ z : Six → W p (m+1) K, Normalized H T κ z →
    Jet z ((p:ℝ)^m/2)
      (X (.unit,0) ^ (denExp m C * p^m) *
        waeval (p:=p) (fun j => wx (Six.five (coord j))) g)
      (X (.five .common,0) ^ (b*p^m) * L)

end Consecutive.WittGrid
