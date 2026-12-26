module

public import Runs.TransportFrame
public import Runs.TransportRestrict

@[expose] public section

/-! A single prime window for all smaller algebraic label sets. -/

noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

variable {Axis Sub : Type} [Fintype Axis] [Fintype Sub] {R : Tuning Axis}
  {H : ℝ} {d W : ℕ} {S : Finset ℕ}

theorem Frame.restrict (f : Frame R H d W S) (e : Sub ↪ Axis) :
    Frame (R.restrict e) H d W S :=
  ⟨f.ready.restrict e, f.pos, f.order, f.fee, f.lo, f.hi, f.ne, f.weight⟩

end Consecutive.IntegerProxy.PrimeTransport
