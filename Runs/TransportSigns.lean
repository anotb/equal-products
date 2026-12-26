module

public import Runs.TransportConstruct
public import Runs.FlatLabels
public import OAI.NumberTheory.Transcendence.Arith.Scl

@[expose] public section

/-!
# A common sign matrix

Choose the number of channels after the number of label coordinates is
known. Taking signed sums preserves the congruence and polynomial degree.
A single cardinality allowance absorbs the increase in the coefficient sum.
-/

noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport
open Consecutive.Flat Consecutive.Fibre

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {L : ℝ} {T d W q : ℕ} {Q : Families P.s P.s}
    {K : Type} [Field K]


open OAI.NumberTheory.ABC Polynomial

variable {Axis : Type} [Fintype Axis]

namespace Signing

variable (A : Signing P Axis)

def poly (j : Fin P.σ.n) (x : Axis → Polynomial ℤ) : Polynomial ℤ :=
  ∑ a, C (A.M j a) * x a

theorem degree {x : Axis → Polynomial ℤ} (hx : ∀ a, (x a).natDegree ≤ d)
    (j : Fin P.σ.n) : (A.poly j x).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a _
  apply natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, zero_add]
  exact hx a

theorem poly_mass {x : Axis → Polynomial ℤ} (j : Fin P.σ.n) {r : ℝ}
    (hx : ∀ a, (mass (x a) : ℝ) ≤ exp r) :
    (mass (A.poly j x) : ℝ) ≤ Fintype.card Axis * exp r := by
  unfold poly
  apply (Nat.cast_le.mpr (mass_sum _ _)).trans
  rw [Nat.cast_sum]
  have hs : ∑ _a : Axis, exp r = Fintype.card Axis * exp r := by simp
  rw [← hs]
  refine Finset.sum_le_sum fun a _ => (Nat.cast_le.mpr (mass_mul _ _)).trans ?_
  rw [mass_C, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, ← Int.cast_abs, A.sign,
    Int.cast_one, one_mul]
  exact hx a

theorem poly_eval (j : Fin P.σ.n) (x : Axis → Polynomial ℤ) (u : ℤ) :
    (A.poly j x).eval u = A.total j (fun a => (x a).eval u) := by
  simp [poly, total, Polynomial.eval_finsetSum]

theorem poly_coord (j : Fin P.σ.n) (x : Axis → Polynomial ℤ)
    (F : Polynomial ℤ) (r t : ℤ) (ℓ s : ℕ)
    {R : Type} [CommRing R] (β : R) :
    coordinate F (A.poly j x) r t ℓ s β =
      ∑ a, (A.M j a : R) * coordinate F (x a) r t ℓ s β := by
  simp only [coordinate, atRoot, poly, Polynomial.map_sum, Polynomial.map_mul, map_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, eval_C, Int.coe_castRingHom, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Signing

end Consecutive.IntegerProxy.PrimeTransport
