module

public import Runs.PriceEventual

/-! The geometry charge can be fixed before the number of channels.
The simulation precision then fits within the ordinary Taylor tail. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open Consecutive.IntegerProxy

namespace Numeric

/-- This threshold depends on the master scale, the fixed geometric
charges and no varying parameter. -/
def channelFloor (S c f : ℝ) : ℕ :=
  ⌈Label.fee ⟨1/100,2*S^20,1/S^40,by norm_num,by positivity⟩ c f⌉₊

theorem channel_floor (σ : OAI.NumberTheory.ABC.Scale) {c f : ℝ}
    (h : channelFloor σ.S c f ≤ σ.n) :
    Label.fee (scene σ) c f ≤ σ.n :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr h)

theorem small_prec (P : ProbeParameters) :
    exp (-400 * P.X) ≤ P.σ.rho := by
  scl unfold [ProbeParameters.X, OAI.NumberTheory.ABC.Scale.B,
    OAI.NumberTheory.ABC.Scale.rho] only [P.σ.hS, P.σ.hn]

theorem prec_le (P : ProbeParameters) (T : ℕ) {ρ : ℝ} {J j : ℕ}
    (hρ : P.σ.rho ≤ ρ/2) (hJ : J = ⌊ρ*T⌋₊) (hj : j = J/2) :
    j + P.prec T ≤ J + 1 := by
  have ha : ((P.prec T : ℕ) : ℝ) ≤ ρ / 2 * T :=
    (Nat.floor_le (by positivity : 0 ≤ exp (-400 * P.X) * T)).trans
      (mul_le_mul_of_nonneg_right ((small_prec P).trans hρ) (Nat.cast_nonneg _))
  have hb : ρ * T < J + 1 := hJ.symm ▸ Nat.lt_floor_add_one _
  have hc : 2 * P.prec T < J + 1 := by
    exact_mod_cast (show 2 * (P.prec T : ℝ) < J + 1 from by linarith only [ha, hb])
  omega

end Numeric

end Consecutive.Price
