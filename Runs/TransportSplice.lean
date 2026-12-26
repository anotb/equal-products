module

public import Runs.TransportInteger
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.ChangeOfRings
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Lines
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.ErrorBounds
import OAI.NumberTheory.ABC.Transport.Good
import OAI.NumberTheory.ABC.Decoder.Group

/-!
# Splicing a central algebraic correction into the integer schedule

The helper moves through its proxy, then uses a matrix with identity
reduction on the wide list. The same return matrix works for every center,
because the added shift is central. This construction takes place in the
individual field of the helper, before extending to the joint field.
-/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (red red_mul)

attribute [local instance] s_ne_zero

abbrev castMask (K : Type) [Field K] {s : ℕ} (u : G s ℤ) : G s (𝓞 K) :=
  Unitriangular.map (Int.castRingHom _) u

abbrev castMatrix (K : Type) [Field K] {D : Type} (U : Matrix D D ℤ) :
    Matrix D D (𝓞 K) := U.map (Int.castRingHom _)

lemma castMatrix_map {K : Type} [Field K] {D : Type} {m : ℕ}
    (φ : 𝓞 K →+* ZMod m) (U : Matrix D D ℤ) :
    (castMatrix K U).map φ = red m U := by
  ext i j
  simp [red]

variable {P : ProbeParameters} {L : ℝ} {T : ℕ} {W : Families P.s P.s}
    {y : P.I → P.Target × Fin P.σ.n → ℤ}
    {K : Type} [Field K] [CharZero K]

namespace Buffered

variable (b : Buffered P L T W.onInt y) (i : P.I) (j : P.Target × Fin P.σ.n)

/-- After the return, the wide mask indices have disappeared. -/
def Ready (z : 𝓞 K) (U : Matrix b.D b.D (𝓞 K)) : Prop :=
  Good K W (fun d => castMask K (b.plus d).val)
    (fun d => castMask K (b.plus d).val * central P.s z) U
    (allowance P T i) (error P)

/-- A correction on the wide intermediate list, translated to its proxy. -/
def Middle (z : 𝓞 K) (V : Matrix b.D b.D (𝓞 K)) : Prop :=
  Good K W (fun d => central P.s (y i j : 𝓞 K) * castMask K (b.buffer d).val)
    (fun d => central P.s z * castMask K (b.buffer d).val)
    V (allowance P T i / 2) (error P / 2)

/-- The return matrix is placed at the left. -/
def join (V : Matrix b.D b.D (𝓞 K)) : Matrix b.D b.D (𝓞 K) :=
  castMatrix K b.back * (V * castMatrix K (b.outward i j))

theorem join_ready {z : 𝓞 K} {V : Matrix b.D b.D (𝓞 K)} (h : b.Middle i j z V) :
    b.Ready i z (b.join i j V) := by
  have hf := Good.of_int K (𝓞 K) (b.outward_good i j)
  have hr := (Good.of_int K (𝓞 K) (b.back_good i)).leftTranslate (central P.s z)
  simp only [Function.comp_def, map_mul, map_central, Int.coe_castRingHom] at hf
  unfold Middle at h
  have r := (hf.trans h).trans hr
  unfold Ready
  simp_rw [← central_comm]
  apply r.mono
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

omit [CharZero K] in
theorem join_cong (hi : i ≠ P.star)
    (φ : 𝓞 K →+* ZMod (P.prime i ^ P.prec T))
    {V : Matrix b.D b.D (𝓞 K)} (hV : V.map φ = 1) :
    (b.join i j V).map φ = red (P.prime i ^ P.prec T) (b.close.leg P.star j) := by
  rw [join, Matrix.map_mul, Matrix.map_mul, castMatrix_map, castMatrix_map, hV,
    one_mul, b.outward_cong i hi j]
  exact (red_mul _ _ _).symm

theorem ready_int :
    b.Ready i (y i j : 𝓞 K) (castMatrix K (b.close.leg i j)) := by
  have h := Good.of_int K (𝓞 K) (b.close.leg_good i j)
  unfold Ready
  simpa only [Function.comp_def, map_mul, map_central, Int.coe_castRingHom] using! h

end Buffered

end Consecutive.IntegerProxy.PrimeTransport
