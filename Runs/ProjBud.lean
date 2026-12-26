module

public import Runs.ProjInput
public import Runs.PriceGrid
public import Runs.LabelHighPanel

/-! Both labels and the multiplier use the smaller height at the helpers. -/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProbe.Parameters

open Real

variable {Γ g c b ρ M E H ζ X : ℝ} {T J : ℕ}

theorem helper_price (a : Parameters Γ g c b ρ M E H ζ T J) (hg : g ≤ 1)
    (hX : 0 ≤ X) :
    helperPrice a.prices (exp (-390 * X) * M) ≤ exp (-140 * X) * (T * H) := by
  let d := g + (1+c) + (c+(c+2))
  have hp : d * M ≤ H :=
    (mul_le_mul_of_nonneg_right (show d ≤ 3*c+4 from by unfold d; linarith)
      a.main_pos.le).trans a.observer
  have hh : 0 ≤ H :=
    (mul_nonneg (show 0 ≤ 3*c+4 by linarith only [a.plan.cost_nn]) a.main_pos.le).trans a.observer
  calc
    _ = exp (-390 * X) * (T * (d * M)) := by
      change d * T * (exp (-390 * X) * M) = _
      ring
    _ ≤ exp (-390 * X) * (T * H) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [hX]))
      (mul_nonneg (Nat.cast_nonneg _) hh)

end Consecutive.IntegerProbe.Parameters

namespace Consecutive.Elim.Plan

open HighLabels Detect Real Final Filter MvPolynomial NumberField
open OAI.NumberTheory.ABC.Witt
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Consecutive.IntegerProbe Consecutive.Decode Consecutive.IntegerProxy
open Consecutive.IntegerProxy.PrimeTransport Consecutive.Price.Readout

variable {U γ M ω E ρ H ζ : ℝ} {x k y l T J : ℕ} {P : Elim.Plan U γ}
  {z : Rectangle (P.widths k l) → Col (P.Digits x k y l M ω) → ℤ}

namespace Frame

variable (h : Frame P x k y l M ω E) (F : P.Labels x k y l M ω z)
include h F

theorem probe_bud (K : Type) [Field K] {S : Finset ℕ}
    {R : Tuning (Col (P.Digits x k y l M ω))} (band : R.Band H S)
    (a : Parameters (P.price x k y l M) P.g P.multiplierCap (6*U) ρ M E H ζ T J)
    (hζ : R.σ.zeta ≤ ζ)
    (hf : ‖P.f x k y l M ω‖ ≤ exp (exp (-390 * R.X) * M))
    (hy : ∀ p ∈ S, ∀ t j, |((P.table k l).lift (p^R.s) (z t) j : ℝ)| + 1 ≤
      exp (P.axisWeights x k y l M ω j * (exp (-390 * R.X) * M))) :
    let m := 2 * P.widths k l false + 1
    let n := 2 * P.widths k l true + 1
    let p := Label.highPair (P.Digits x k y l M ω)
    let Q := band.params (Rectangle (P.widths k l))
    let I := sets h.weights_pos (P.price x k y l M) P.g P.multiplierCap T
    let r := points (P.table k l) z S R.s
    Entries T (Price.Grid.tags (P := Q) K p m n (J/2) J r)
      (Price.Grid.rows (P := Q) K J T I (P.f x k y l M ω) r)
      a.prices.first (Prices.divisor |P.shared x k y l| T J (J/2)) := by
  intro m n p Q I r
  have hw : ∀ i, 0 ≤ P.axisWeights x k y l M ω i := fun i => (h.weights_pos i).le
  have hc := a.tag_budget hw h.axes_cost
  rw [spanCost, boxes_card, boxes_card] at hc
  have hH : 0 ≤ H :=
    (mul_nonneg (show 0 ≤ 3*P.multiplierCap+4 by linarith only [a.plan.cost_nn])
      a.main_pos.le).trans a.observer
  have hf' : ‖P.f x k y l M ω‖ ≤ exp M :=
    hf.trans (exp_le_exp.mpr (mul_le_of_le_one_left a.main_pos.le
      (exp_le_one_iff.mpr (by linarith only [R.X_pos]))))
  have hgrid := Rank.Moving.on_grid (P := Q) K (J/2) J T I r
    (Price.Grid.axes p m n (J/2) ℤ) (P.f x k y l M ω)
  refine OnGrid.grid_entries (A := m) (Bx := n) (u := p.i) (v := p.j)
    (D := a.prices) hgrid rfl hζ hH a.order_large (by omega)
    hw (h.probe_input F a hf') a.err_main hc
    (mul_nonneg (exp_pos _).le a.main_pos.le) ?_ hf (a.helper_price P.small R.X_pos.le)
  rintro ⟨(_|q),hq⟩
  · exact (hq rfl).elim
  exact hy _ q.property

end Frame

end Consecutive.Elim.Plan
