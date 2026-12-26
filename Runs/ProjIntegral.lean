module

public import Runs.DecodeMoving
public import Runs.TransportHigh

/-! Integral probe rows indexed by the transport parameters. -/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial NumberField
open Consecutive.Decode Consecutive.IntegerProxy Consecutive.Price.Readout
open OAI.NumberTheory.Transcendence.PolyAction

variable {P : ProbeParameters} {K σ : Type} [Field K]

/-- In detector order the large power T precedes the Taylor order J. -/
abbrev probeRows (P : ProbeParameters) (K : Type) [Field K] (I : Bool → Finset (σ →₀ ℕ))
    (q : MvPolynomial σ ℤ) (T J : ℕ) (z : P.I × P.Target → σ → ℤ) :
    Rows P (Row I) (Mon σ J) (𝓞 K) :=
  Rank.Moving.ordinary (P:=P) K J T I q z

theorem probeRows_apply {I : Bool → Finset (σ →₀ ℕ)}
    (q : MvPolynomial σ ℤ) (T J : ℕ) (z : P.I × P.Target → σ → ℤ)
    (i : P.I × P.Target) (a : Bool) :
    probeRows P K I q T J z i a =
      (Decode.probe J I (IntegerProbe.factor q T J) (z i) a).map (Int.castRingHom _) := rfl

end Consecutive.HighLabels
