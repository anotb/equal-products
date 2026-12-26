module

public import Runs.PriceGridPlan
public import Runs.HighLabelsReady
public import Runs.LabelSizes
public import Runs.ProjBud
public import Runs.ProjFee
public import Runs.TransportMovingSchedule

/-! For one pair of intervals the interpolation geometry, congruences,
row budgets and reader all use the same integer lifts. Fix the pair
and the dyadic band before letting the degree tend to infinity. -/

@[expose] public section
noncomputable section

namespace Consecutive.Elim.Plan

open IntegerProbe IntegerProxy.PrimeTransport HighLabels Filter NumberField
open Real (log)

variable {U γ M ω E ρ ζ H A : ℝ} {x k y l : ℕ} {P : Plan U γ}
  {R : Tuning (Col (P.Digits x k y l M ω))} {S : Finset ℕ}
  {z : Rectangle (P.widths k l) → Col (P.Digits x k y l M ω) → ℤ}

namespace Prepared

variable (D : P.Prepared x k y l M ω E H A R S z)

set_option maxHeartbeats 550000 in
theorem plans (K : Type) [Field K] [NumberField K]
    (hs : R.s = P.m + 1)
    (hC : P.multiplierCap + 3 ≤ R.σ.Cstar) (hr : R.σ.rho ≤ ρ/2)
    (hζ : R.σ.zeta ≤ ζ)
    (hc : Price.Numeric.channelFloor R.σ.S (log 1296) (P.channelCost ω ρ) ≤ R.σ.n)
    (ha : ∀ᶠ T : ℕ in atTop, Parameters (P.price x k y l M) P.g P.multiplierCap
      (6*U) ρ M E H ζ T ⌊ρ*T⌋₊) :
    let σ := Col (P.Digits x k y l M ω)
    ∀ᶠ T : ℕ in atTop, Nonempty
      (Price.Readout.Plan D.params T
        (fun i j => (points (P.table k l) z S R.s i j : 𝓞 K))
        (integralMod K D.params) S (2*Fintype.card σ) 6 (2*Fintype.card σ+1)) := by
  intro σ
  let m := 2 * P.widths k l false + 1
  let n := 2 * P.widths k l true + 1
  have hN : m*n = Nat.card (Rectangle (P.widths k l)) := by
    rw [Nat.card_eq_fintype_card]
    exact Label.frame_card P k l
  obtain ⟨_,a₀⟩ := ha.exists
  have hw := Label.frame_weight D.frame
  have hpanel := Label.frame_panel K D.family D.selected.band D.selected.exclude D.lifts.widths
  have hfee := (D.frame.channel_fee R.σ.S ρ).trans hc
  filter_upwards [ha, eventually_ge_atTop (Fintype.card σ),
    Label.pair_size m n a₀.plan a₀.price_le D.frame.weights_pos] with T a ht hz
  have hcert := D.frame.probe_certified D.family K D.selected.band hs a ht hC hr
  have hbud := D.frame.probe_bud D.family K D.selected.band a hζ
    D.lifts.norm (fun p hp t => D.lifts.height p hp (z t))
  exact Price.Grid.possible (P := D.params) (K := K) (T := T)
    (x := points (P.table k l) z S R.s) (f := P.f x k y l M ω)
    (m := m) (n := n) (k := ⌊ρ*T⌋₊) (j := ⌊ρ*T⌋₊/2)
    (Label.highPair (P.Digits x k y l M ω)) hN
    a.plan a.price_le D.frame.weights_pos D.frame.weights_le a.order_pos rfl rfl
    hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hpanel (D.selected.band.covers _)
    D.integral hr hfee hcert hbud hz.1 hz.2.1 hz.2.2

include D in
theorem impossible (hs : R.s = P.m + 1)
    (hC : P.multiplierCap + 3 ≤ R.σ.Cstar) (hr : R.σ.rho ≤ ρ/2)
    (hζ : R.σ.zeta ≤ ζ)
    (hc : Price.Numeric.channelFloor R.σ.S (log 1296) (P.channelCost ω ρ) ≤ R.σ.n)
    (ha : ∀ᶠ T : ℕ in atTop, Parameters (P.price x k y l M) P.g P.multiplierCap
      (6*U) ρ M E H ζ T ⌊ρ*T⌋₊) : False := by
  let r := 2 * Fintype.card (Col (P.Digits x k y l M ω))
  obtain ⟨_,hempty,⟨q⟩⟩ :=
    ((D.obstruction ℚ r 6 (r+1)).and (D.plans ℚ hs hC hr hζ hc ha)).exists
  exact hempty.false q

end Prepared

theorem eventual_no_frame (P : Plan U γ)
    {x k y l : ℕ → ℕ} {M : ℕ → ℝ} (hs : Final.PairShape x k y l M) :
    ∃ ω, 0 < ω ∧ ω ≤ P.precision ∧ ∀ᶠ n in atTop,
      ∀ E ≤ P.probeTilt * M n, ¬ P.Frame (x n) (k n) (y n) (l n) (M n) ω E := by
  obtain ⟨s⟩ := P.schedule_exists
  obtain ⟨A,_,ha⟩ := P.prepare_eventually s.R hs s.width s.digits s.one
  refine ⟨s.ω,s.width,s.precision,?_⟩
  filter_upwards [ha] with n hn
  intro E he h
  obtain ⟨_,_,D⟩ := hn E h
  exact D.impossible s.depth s.degree s.radius s.saving s.fee (s.eventual_parameters h he)

end Consecutive.Elim.Plan
