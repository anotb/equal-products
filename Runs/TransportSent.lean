module

public import Runs.TransportFamily
import OAI.NumberTheory.ABC.Transport.Good

/-! Choose the helper matrices independently and keep a single target matrix.
The binary predicate can test congruence at one or more finite places. -/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Transport (red red_mul)
open OAI.NumberTheory.ABC.Witt (W)

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {L : ℝ} {T : ℕ} {Q : Families P.s P.s}
    {y : P.I → P.Target × Fin P.σ.n → ℤ}
    {K : Type} [Field K]

namespace Buffered

variable (b : Buffered P L T Q.onInt y)

/-- Full target matrix before reduction. -/
def goal (j : P.Target × Fin P.σ.n) := b.back * b.outward P.star j * b.via

/-- One algebraic lift at one signed sum. The relation is on the entries
of the full matrix, including the common first transport. -/
def Sent (i : P.I) (j : P.Target × Fin P.σ.n) (z : 𝓞 K)
    (E : 𝓞 K → 𝓞 K → Prop) : Prop :=
  ∃ U, b.Ready i z U ∧
    ∀ u v, E ((U * castMatrix K b.via) u v) ((b.goal j u v : ℤ) : 𝓞 K)

variable {b} {z : P.I → P.Target × Fin P.σ.n → 𝓞 K}

/-- Simultaneous transport preserves all the local relations at once. -/
theorem assemble [CharZero K]
    (E : P.I → 𝓞 K → 𝓞 K → Prop)
    (hstar : ∀ j, z P.star j = (y P.star j : 𝓞 K))
    (h : ∀ i, i ≠ P.star → ∀ j, b.Sent i j (z i j) (E i)) :
    ∃ A : b.Family z, ∀ i, i ≠ P.star → ∀ j u v,
      E i (A.total i j u v) (A.total P.star j u v) := by
  have h' (i : P.I) (j : P.Target × Fin P.σ.n) :
      ∃ U, b.Ready i (z i j) U ∧
      (i = P.star → U = castMatrix K (b.close.leg P.star j)) ∧
      (i ≠ P.star → ∀ u v, E i ((U * castMatrix K b.via) u v) ((b.goal j u v : ℤ) : 𝓞 K)) := by
    by_cases hi : i = P.star
    · subst i
      rw [hstar]
      exact ⟨_, b.ready_int _ j, fun _ => rfl, fun hh => (hh rfl).elim⟩
    obtain ⟨U, hg, he⟩ := h i hi j
    exact ⟨U, hg, fun h0 => (hi h0).elim, fun _ => he⟩
  choose U hg h0 he using h'
  let A : b.Family z := ⟨U, hg, fun j => h0 _ j rfl⟩
  refine ⟨A, ?_⟩
  intro i hi j u v
  have htotal : A.total P.star j = castMatrix K (b.goal j) := by
    rw [Family.total, A.at_star, goal, castMatrix, castMatrix, castMatrix, Matrix.map_mul]
    rfl
  rw [htotal]
  exact he i j hi u v

variable {i : P.I} {j : P.Target × Fin P.σ.n} {E : 𝓞 K → 𝓞 K → Prop}

/-- A second-stage matrix identical to the corresponding target matrix
modulo the local precision is enough. -/
theorem sent_of_red
    (φ : 𝓞 K →+* ZMod (P.prime i ^ P.prec T))
    (he : ∀ u v, φ u = φ v → E u v)
    {z' : 𝓞 K} {U : Matrix b.D b.D (𝓞 K)}
    (ready : b.Ready i z' U)
    (same : U.map φ = red (P.prime i ^ P.prec T) (b.close.leg P.star j)) :
    b.Sent i j z' E := by
  refine ⟨U, ready, ?_⟩
  intro u v
  apply he
  have eq : (U * castMatrix K b.via).map φ = (castMatrix K (b.goal j)).map φ := by
    rw [Matrix.map_mul, same, castMatrix_map, castMatrix_map, goal, red_mul]
    rfl
  exact congrArg (fun A => A u v) eq

theorem sent_integer [CharZero K] (hi : i ≠ P.star)
    (φ : 𝓞 K →+* ZMod (P.prime i ^ P.prec T))
    (he : ∀ u v, φ u = φ v → E u v) :
    b.Sent i j (y i j : 𝓞 K) E :=
  sent_of_red φ he (b.ready_int i j) ((castMatrix_map _ _).trans (b.close.leg_cong i hi j))

theorem sent_middle [CharZero K] (hi : i ≠ P.star)
    (φ : 𝓞 K →+* ZMod (P.prime i ^ P.prec T))
    (he : ∀ u v, φ u = φ v → E u v)
    {z' : 𝓞 K} {V : Matrix b.D b.D (𝓞 K)}
    (hv : b.Middle i j z' V) (hV : V.map φ = 1) :
    b.Sent i j z' E :=
  sent_of_red φ he (b.join_ready i j hv) (b.join_cong i j hi φ hV)

end Buffered
end Consecutive.IntegerProxy.PrimeTransport
