module

public import Runs.TransportProbe
public import Runs.TransportRestrict
public import Runs.HighLabelsPrimes
public import Runs.LabelFrame
public import Runs.LabelRates
public import Runs.PriceFee

/-!
# Simultaneous choice of all high-interval transport scales

The radius, saving and height ratio precede the transport master scale.
Next choose the digit parameter, then the digit width. This fixes the
largest alphabet, so the channel count can pay for its full interpolation
cost before any endpoints or auxiliary primes are chosen.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Elim.Plan

open Filter Real IntegerProbe HighLabels IntegerProxy.PrimeTransport

variable {U γ : ℝ} (P : Plan U γ)

def channelCost (ω ρ : ℝ) : ℝ :=
  Label.basisCost (Label.Others (P.maxDigits ω)) P.multiplierCap ρ (Label.floorWeight P ω)
    (Label.radix P.multiplierCap ρ (Label.floorWeight P ω))

structure Schedule (P : Plan U γ) where
  a : ℝ
  ρ : ℝ
  ζ : ℝ
  ω : ℝ
  R : Tuning (Col (P.maxDigits ω))
  observer : P.observerRate ≤ a
  aperture : 0 < ρ
  small : ρ ≤ P.probeRadius
  positive : 0 < ζ
  cap : ζ ≤ P.g / a
  width : 0 < ω
  precision : ω ≤ P.precision
  digits : ω ≤ R.K⁻¹
  depth : R.s = P.m + 1
  degree : P.multiplierCap + 3 ≤ R.σ.Cstar
  radius : R.σ.rho ≤ ρ/2
  saving : R.σ.zeta ≤ ζ
  fee : Price.Numeric.channelFloor R.σ.S (log 1296) (P.channelCost ω ρ) ≤ R.σ.n

theorem schedule_exists : Nonempty P.Schedule := by
  have hζ := div_pos P.saving P.observerRate_pos
  obtain ⟨S,hS⟩ := (Tuning.hierarchy (C := P.multiplierCap + 3)
    (P.m+1) (P.slots.trans (Nat.le_succ _)) (half_pos P.probeRadius_pos) hζ).exists
  obtain ⟨K,hK,hK'⟩ := (hS.and (eventually_gt_atTop 0)).exists
  let ω := min P.precision K⁻¹
  have hω : 0 < ω := lt_min P.precision_pos (inv_pos.mpr hK')
  let n := Price.Numeric.channelFloor S (log 1296) (P.channelCost ω P.probeRadius)
  obtain ⟨R,hs,hS',he,hn,hc,hr,hz⟩ := hK (Col (P.maxDigits ω)) n
  exact ⟨⟨P.observerRate, P.probeRadius, _, ω, R, le_rfl, P.probeRadius_pos, le_rfl,
    hζ, le_rfl, hω, min_le_left .., by rw [he]; exact min_le_right .., hs, hc, hr, hz,
    by rw [hS']; exact hn⟩⟩

namespace Schedule

variable {P} (s : P.Schedule)

theorem one : 1 ≤ s.a := P.observerRate_one.trans s.observer

theorem eventual_parameters {x k y l : ℕ} {M E : ℝ}
    (h : Frame P x k y l M s.ω E) (he : E ≤ P.probeTilt * M) :
    ∀ᶠ T : ℕ in atTop, Parameters (P.price x k y l M) P.g P.multiplierCap
      (6*U) s.ρ M E (s.a*M) s.ζ T ⌊s.ρ*T⌋₊ :=
  h.eventual_probe s.observer s.aperture s.small s.positive s.cap he

end Schedule

end Consecutive.Elim.Plan
