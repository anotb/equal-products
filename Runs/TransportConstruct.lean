module

public import Runs.TransportJoint
public import Runs.TransportPlain

@[expose] public section

/-!
# The exact and the algebraic schedules

For each sufficiently large T choose a compatible q and a single system
of packets for every target and helper. List size is polynomial in T
at the fixed integer instance. Even the algebraic construction uses
integral matrices.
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



variable [CharZero K]

/-- Algebraic lifts with arbitrary local comparisons. -/
theorem presented_readers {t : Column P → ℤ} {v : P.I → Column P → 𝓞 K}
    {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}
    (h : Presented P d W t v E) :
    ∃ e : ℕ, ∀ᶠ T : ℕ in atTop,
      ∃ r : Readers P T v E, Fintype.card r.b.D ≤ T ^ e := by
  obtain ⟨e, hs⟩ := simultaneous (K := K) P d W
  refine ⟨2 * e, ?_⟩
  filter_upwards [OAI.NumberTheory.ABC.Assembly.eventually_fit P.σ
    ((eventually_ge_atTop (P.s^3)).and hs)] with T hT
  obtain ⟨q, fit, hq, hs⟩ := hT
  obtain ⟨Q, str, grid⟩ := Decode.exists_readers (Gamma.fullFlag P.s) P.σ.a q hq
    P.σ.a_pos P.σ.a_le
  obtain ⟨L, y, b, A, hc, hA⟩ := hs T Q fit.lo fit.hi str t v E h
  refine ⟨⟨q, fit, Q, Gamma.fullFlag P.s, str, grid, L, y, b, A, hA⟩, ?_⟩
  rw [pow_mul]
  exact hc.trans (Nat.pow_le_pow_left fit.q_le _)

end Consecutive.IntegerProxy.PrimeTransport
