module

public import Runs.WittGrid
public import OAI.NumberTheory.ABC.Witt.JetBasic
public import OAI.NumberTheory.ABC.Witt.Expand
public import Mathlib.Tactic.DeriveFintype

/-!
# The five variables in the common-divisor jet identity
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

/-- Coordinates X and Y, common divisor D, and quotients R and S. -/
inductive Five
  | coord (i : Bool)
  | common
  | aux (i : Bool)
  deriving DecidableEq, Fintype

def block {R : Type} [CommRing R] (I : Finset ℤ) (x : R) : R :=
  ∏ i ∈ I, (x + i)

def point (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] (i j : ℤ) (t : Bool) : W p s K :=
  if t then -(j : W p s K) else -(i : W p s K)

open Five
variable {p m : ℕ} [Fact p.Prime] {K : Type} [Field K]

/-- The multiplier degree bound and contact at every simultaneous center. -/
structure Contact (b C : ℕ) (dx dy : ℝ) (I J : Finset ℤ) (f : WP Bool (m+1) K)
    (a : Bool × Fin (m+1) →₀ ℕ) (L : WP Five (m+1) K) : Prop where
  deg : ∀ v : Five → ℝ, (∀ i, 0 ≤ v i) →
    Deg (scaledWt p v)
      (((dx + C*I.card) * v (coord false) + (dy + C*J.card) * v (coord true) +
        C * (v common + v (aux false) + v (aux true))) * (p:ℝ)^m) L
  en : Deg (energy p) (C * (p:ℝ)^m) L
  jet : ∀ z : Five → W p (m+1) K,
    block I (z (coord false)) = z common * z (aux false) →
    block J (z (coord true)) = z common * z (aux true) →
    Jet z ((p:ℝ)^m)
      (waeval (p:=p) (fun j => wx (coord j)) (invDeriv p a f))
      (X (common,0)^(b*p^m) * L)

end Consecutive.WittGrid
