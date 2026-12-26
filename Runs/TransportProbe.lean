module

public import Runs.ProjFrame
public import Runs.ElimCard

/-!
# Uniform detector parameters for the two moving lengths

First fix an observation height proportional to the input logarithm,
a positive saving and the relative Taylor order. The order of vanishing
and all integer truncations are chosen last, after the instance. The
allowable error is a positive fixed fraction of the input logarithm.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Elim.Plan

open Filter Real IntegerProbe

variable {U γ ρ ζ ω M E a : ℝ} {x k y l T J : ℕ} (P : Plan U γ)

theorem multiplierCap_pos : 0 < P.multiplierCap := by
  have := P.G_nonneg
  have := P.R_nonneg
  have := P.degree
  have := P.U_pos
  unfold multiplierCap Final.movingCap Final.cap
  positivity

def probeRadius : ℝ :=
  min (1/4) (min (P.g / (3*(P.multiplierCap+1))) (P.g / (2*(6*U+1))))

def probeTilt : ℝ := min (1/5) (P.g / (4*(P.multiplierCap+1)))

def observerRate : ℝ := 3*P.multiplierCap + 4

lemma probeRadius_pos : 0 < P.probeRadius := by
  have := P.U_pos
  have := P.saving
  have := P.multiplierCap_pos
  unfold probeRadius
  positivity

lemma probeTilt_pos : 0 < P.probeTilt := by
  have := P.saving
  have := P.multiplierCap_pos
  unfold probeTilt
  positivity

lemma probeTilt_le : P.probeTilt ≤ 1 :=
  (min_le_left ..).trans (by norm_num)

lemma observerRate_one : 1 ≤ P.observerRate := by
  unfold observerRate
  linarith only [P.multiplierCap_pos]

lemma observerRate_pos : 0 < P.observerRate := zero_lt_one.trans_le P.observerRate_one

namespace Frame

variable {P} (h : Frame P x k y l M ω E)
include h

theorem probe_price : P.price x k y l M ≤ P.multiplierCap :=
  (le_add_of_nonneg_right P.saving.le).trans (h.admissible.gamma_le_cap P.C₀)

theorem probe_plan (hr : 0 < ρ) (hr' : ρ ≤ P.probeRadius) :
    Decode.Plan (P.price x k y l M) P.g P.multiplierCap (6*U) ρ := by
  have hc := P.multiplierCap_pos
  have hu := P.U_pos
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr'
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₂
  refine ⟨hc.le, by positivity, P.saving, P.small, sub_nonneg.mpr h.Γ_lower, hr, h₁, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at h₂
    linarith only [h₂, hr]
  · rw [le_div_iff₀ (by positivity)] at h₃
    linarith only [h₃]

theorem probe_parameters (ha : P.observerRate ≤ a)
    (hr : 0 < ρ) (hr' : ρ ≤ P.probeRadius) (hz : 0 < ζ) (hz' : ζ ≤ P.g / a)
    (he : E ≤ P.probeTilt*M) (ht : 8 ≤ ρ*T) (hj : J = ⌊ρ*T⌋₊) :
    Parameters (P.price x k y l M) P.g P.multiplierCap (6*U) ρ M E (a*M) ζ T J := by
  have hc := P.multiplierCap_pos
  have hm := h.mass
  have he' := h.tilt
  refine ⟨h.probe_plan hr hr', h.probe_price, hm, he', ?_, ?_,
    mul_le_mul_of_nonneg_right ha hm.le, hz, ?_, ht, hj⟩
  · have h₁ := he.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hm.le)
    linarith only [h₁]
  · have h₂ := he.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hm.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h₂
    linarith only [h₂, he']
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (P.observerRate_pos.trans_le ha)).mp hz') hm.le

theorem eventual_probe (ha : P.observerRate ≤ a)
    (hr : 0 < ρ) (hr' : ρ ≤ P.probeRadius) (hz : 0 < ζ) (hz' : ζ ≤ P.g / a)
    (he : E ≤ P.probeTilt*M) :
    ∀ᶠ T : ℕ in atTop, Parameters (P.price x k y l M) P.g P.multiplierCap
      (6*U) ρ M E (a*M) ζ T ⌊ρ*T⌋₊ := by
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hr).eventually
    (eventually_ge_atTop 8)] with T ht using h.probe_parameters ha hr hr' hz hz' he ht rfl

end Frame
end Consecutive.Elim.Plan
