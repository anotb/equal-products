module

public import Runs.FinalSize
public import Runs.FibreMargins

/-! # Prices for a calibrated fixed-length setup -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid IntegerProbe

variable {l : ℕ} {f : Frame l} {p : Params} {ω M : ℝ}

def Frame.tilt (f : Frame l) (M : ℝ) : ℝ := f.g/(4*f.C)*M

/-- These inequalities hold for all sufficiently large sequence indices
once the uniform frame and the digit precision have been chosen. -/
structure Slack (f : Frame l) (p : Params) (ω M : ℝ) : Prop where
  charges : (10*(f.U:ℝ)+15)*p.k ≤ f.g*M/8
  coding : 70*(p.k:ℝ)+10*((p.b:ℝ)+p.m) ≤ ω*M
  radix : p.θ = Fixed.radix ω M
  tilt : log 3 ≤ ω*f.tilt M

namespace Ready

variable (r : Ready f p ω M)
include r

theorem gamma : 8*f.g ≤ fixedΓ p (xWeight p M) (yWeight p M) (gain p M) ∧
    fixedΓ p (xWeight p M) (yWeight p M) (gain p M)+f.g ≤ f.C := by
  have he := r.setup.cost_le
  rw [r.cap_eq] at he
  exact ⟨sub_nonneg.mp r.setup.gamma_low,he⟩

theorem tilt_nonneg : 0 ≤ f.tilt M := by
  have hg := r.regime.gpos
  have hc := f.Cpos
  have hm := r.regime.m_pos
  unfold Frame.tilt
  positivity

theorem tilt_small : f.tilt M ≤ M := by
  have h : f.g ≤ 4*f.C := by linarith only [r.regime.gsmall,f.cap_ge]
  have hc := f.Cpos
  exact mul_le_of_le_one_left r.regime.m_pos.le
    ((div_le_one (by positivity : 0 < 4*f.C)).mpr h)

omit r in
theorem truncation {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit f.C f.g) (T : ℕ) :
    3*(↑⌊ρ*T⌋₊:ℝ)*f.C ≤ f.g*T := by
  have hi := (le_min_iff.mp (le_min_iff.mp hr).2).1
  have hc := f.Cpos
  have h₁ := (le_div_iff₀ (by positivity : 0 < 3*(f.C+1))).mp hi
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg T)
  have h₃ := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ ρ*T)) hc.le
  linarith only [h₂,h₃,mul_nonneg hρ.le (Nat.cast_nonneg T)]

variable {ρ ζ : ℝ}

def prices (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit f.C f.g)
    (hz : 0 < ζ) (hz' : ζ ≤ f.g/(2*(3*f.C+4))) (T : ℕ) :
    Prices T ⌊ρ*T⌋₊ where
  M := M
  H := (3*f.C+4)*M
  tilt := f.tilt M
  Γ := fixedΓ p (xWeight p M) (yWeight p M) (gain p M)
  g := f.g
  D := f.C
  R := f.C+2
  ζ := ζ
  main_pos := r.regime.m_pos
  tilt_nonneg := r.tilt_nonneg
  tilt_small := r.tilt_small
  tilt_budget := by
    unfold Frame.tilt
    have hc := f.Cpos
    apply le_of_eq
    field_simp
  slack_pos := r.regime.gpos
  slack_le := r.gamma.1
  price_le := by linarith only [r.gamma.2,r.regime.gpos]
  rows_pos := by linarith only [f.cap_ge]
  observer := by apply le_of_eq; ring
  truncation := truncation hρ hr T
  gap_pos := hz
  gap_le := by
    have hc := f.Cpos
    have h := (le_div_iff₀ (by positivity : 0 < 2*(3*f.C+4))).mp hz'
    linarith only [mul_le_mul_of_nonneg_right h r.regime.m_pos.le,
      mul_pos r.regime.gpos r.regime.m_pos]

theorem margins (hs : Slack f p ω M) (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit f.C f.g)
    (hz : 0 < ζ) (hz' : ζ ≤ f.g/(2*(3*f.C+4))) {T : ℕ} (hT : 6 ≤ T) :
    Fibre.Margins p (r.prices hρ hr hz hz' T) f.N f.U (⌊ρ*T⌋₊/2) ω := by
  refine ⟨r.regime,rfl,r.gamma.2,r.precision_bound,?_,?_,hT,?_,
    hs.charges,hs.coding,hs.radix,hs.tilt⟩
  · unfold Frame.U cutoffScale
    omega
  · change max f.C (f.C+2) < f.U * (32*f.g)
    rw [max_eq_right (by linarith : f.C ≤ f.C+2)]
    exact cutoffScale_large _ _ _ r.regime.gpos
  · exact Nat.mul_div_le _ _

end Ready


namespace Source

variable {b₀ : ℕ} {x k y : ℕ → ℕ}

theorem eventually_slack (h : Source b₀ l x k y) (f : Frame l)
    (hp : f.prec ω) (ε : ℝ) :
    ∀ᶠ i in atTop,
      Slack f (f.inst ω ε b₀ (x i) (k i) (y i)) ω (mass (x i) (k i)) := by
  have hg := f.gpos (lt_trans (by decide) h.length)
  have hc := f.Cpos
  have hω := hp.1
  let η := ω*(f.g/(4*f.C))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [h.small_linear (10*(f.U:ℝ)+15) (f.g/8) (by positivity),
    h.small_linear 70 (ω/2) (by positivity), h.mass_tendsto.eventually
      (eventually_ge_atTop (10*((f.b:ℝ)+f.z)/(ω/2))),
    h.mass_tendsto.eventually (eventually_ge_atTop (log 3/η))]
    with i he hu hm ht
  constructor
  · change (10*(f.U:ℝ)+15)*k i ≤ f.g*mass (x i) (k i)/8
    linarith only [he]
  · change 70*(k i:ℝ)+10*((f.b:ℝ)+f.z) ≤ ω*mass (x i) (k i)
    linarith only [hu,(div_le_iff₀ (by positivity : 0 < ω/2)).mp hm]
  · exact rfl
  · unfold Frame.tilt
    rw [← mul_assoc]
    exact (div_le_iff₀' hη).mp ht

end Source

end Consecutive.Final.Fixed
