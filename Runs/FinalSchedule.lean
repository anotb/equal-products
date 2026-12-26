module

public import Runs.DecodeReady

/-! # Archimedean and finite-place allowances at the schedule parameters -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed.Frame.Schedule

open Real Realize IntegerProbe

variable {l : ℕ} {f : Frame l} (s : f.Schedule) {p : Params} {M : ℝ}

abbrev prices (r : Ready f p s.ω M) (T : ℕ) : Prices T ⌊s.ρ*T⌋₊ :=
  r.prices s.aperture s.small s.zeta_pos s.saving T

theorem margins (r : Ready f p s.ω M) (hs : Slack f p s.ω M) {T : ℕ} (hT : 6 ≤ T) :
    Fibre.Margins p (s.prices r T) f.N f.U (⌊s.ρ*T⌋₊/2) s.ω :=
  r.margins hs s.aperture s.small s.zeta_pos s.saving hT

end Consecutive.Final.Fixed.Frame.Schedule
