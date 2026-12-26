module

public import Runs.FinalReady

/-! # The normalized sequence supplies every sufficiently large instance -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

variable {b₀ l : ℕ} {x k y : ℕ → ℕ} {ω ε : ℝ}

namespace Source

variable (h : Source b₀ l x k y) (f : Frame l)
include h

theorem eventually_clearing (hω : 0 < ω) (he : 0 < ε)
    (he' : ε < 1/2) (hs : f.U*ε ≤ ω/8) :
    ∀ᶠ i in atTop, log (f.B ε (k i)) ≤ ω * mass (x i) (k i) / 4 := by
  filter_upwards [h.grows.eventually (Fibre.eventually_log_clearing_le f.Upos he he'
    (show 0 < ω/8 by positivity)),h.large_x] with i hi hx
  have h₁ : log (k i) ≤ log (x i) := by
    exact log_mono_nat (by have := hx.1; omega)
  have h₂ : f.U*ε + ω/8 ≤ ω/4 := by linarith only [hs]
  unfold Frame.B mass
  linarith only [hi,mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (Nat.cast_nonneg (k i)) (log_nat_nonneg (k i))),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ω*k i by positivity)]

/-- The finite detector, the integer labels and all their normalized
cost bounds hold uniformly after choosing ω and then ε. -/
theorem eventually_ready (hp : f.prec ω) (he : 0 < ε)
    (he' : ε < 1/2) (hs : f.U*ε ≤ ω/8) :
    ∀ᶠ i in atTop,
      Ready f (f.inst ω ε b₀ (x i) (k i) (y i)) ω (mass (x i) (k i)) := by
  have hk := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp h.grows
  have hg := f.gpos (lt_trans (by decide) h.length)
  have hs' := precision_small hp.1 hp.2
  filter_upwards [h.grows.eventually (eventually_ge_atTop 51),
    h.grows.eventually (eventually_ge_atTop f.z),
    hk.eventually (eventually_ge_atTop (16/f.g)),
    hk.eventually (eventually_ge_atTop (1/ω)),
    h.small_linear 70 ω hp.1, h.eventually_regime f.b f.z hp.1 hs',
    h.eventually_clearing f hp.1 he he' hs] with i hi hz h₁ h₂ hu hr hb
  exact ⟨rfl,rfl,rfl,hr _ (f.Bpos ε (k i)) hb,hp,hi,hz,
    (div_le_iff₀' hg).mp h₁,hu,(div_le_iff₀' hp.1).mp h₂⟩

end Source

/-- The remaining fixed-length assertion can use normalized binomial
coefficients as its arithmetic inputs throughout. -/
theorem fixedExclusion_of_source (hb : 0 < b₀)
    (h : ∀ l : ℕ, ∀ x k y, Source b₀ l x k y → False) :
    FixedExclusion b₀ := by
  intro l hl x k y hk hp hlow hbal hd
  refine h l x k y ⟨hb,hl,hk,hp,hlow,hbal,fun i => ?_⟩
  specialize hd i
  rwa [P_eq_factorial_binom,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] at hd

end Consecutive.Final.Fixed
