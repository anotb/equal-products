module

public import Runs.CRTAxes

/-!
# Common finite parameters for the decoder and arithmetic argument

The conditions specifying the row sets are precisely those of
`Decode.Plan`. The choice of log-height tilt, observation scale and
requested saving is independent of the certificate prime.
-/

@[expose] public section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ : Type} {w : σ → ℝ} {z z' : σ → ℤ} {m : σ →₀ ℕ}
variable {L H d e : ℝ} {j T J : ℕ}
variable {Λ V : Type} {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}
variable {x y : Λ → σ → ℤ} {tag : V → MvPolynomial σ ℤ} {B : ℤ}
variable {b : ℝ} {ℓ : ℕ}
open Prices
variable {axis : Bool → σ} {S : Bool → Finset ℤ} {Γ g c ρ M E ζ : ℝ}

structure Parameters (Γ g c b ρ M E H ζ : ℝ) (T J : ℕ) : Prop where
  plan : Plan Γ g c b ρ
  price_le : Γ ≤ c
  main_pos : 0 < M
  err_nonneg : 0 ≤ E
  err_main : 5 * E ≤ M
  err_budget : c * E ≤ g*M/4
  observer : (3*c + 4)*M ≤ H
  gap_pos : 0 < ζ
  gap : ζ * H ≤ g*M
  large : 8 ≤ ρ*T
  order : J = ⌊ρ*T⌋₊

namespace Parameters

variable (h : Parameters Γ g c b ρ M E H ζ T J)
include h

theorem order_large : 8 ≤ J := h.order ▸ Nat.le_floor (by exact_mod_cast h.large)
theorem order_pos : 1 ≤ ρ*T := le_trans (by norm_num) h.large
theorem order_le : (J:ℝ) ≤ ρ*T := (h.plan.sizes h.order_pos h.order).2.2.2

theorem trunc_budget : 3 * (J:ℝ) * c ≤ g * T := by
  have hJ := mul_le_mul_of_nonneg_right h.order_le h.plan.cost_nn
  have hT := mul_le_mul_of_nonneg_right h.plan.amp (Nat.cast_nonneg (α := ℝ) T)
  linarith only [hJ, hT]

theorem tag_budget (hw : ∀ i, 0 ≤ w i) (hc : spanCost w axis S ≤ b) :
    2 * J * spanCost w axis S ≤ g*T := by
  have hx : 0 ≤ spanCost w axis S :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _)) (mul_nonneg (Nat.cast_nonneg _) (hw _))
  have h1 := mul_le_mul_of_nonneg_right h.order_le hx
  have h2 := mul_le_mul_of_nonneg_left
    (hc.trans (le_add_of_nonneg_right zero_le_one)) (mul_nonneg h.plan.rho_pos.le
      (Nat.cast_nonneg (α := ℝ) T))
  have h3 := mul_le_mul_of_nonneg_right h.plan.sel (Nat.cast_nonneg (α := ℝ) T)
  linarith only [h1,h2,h3]

def prices : Prices T J where
  M := M
  H := H
  tilt := E
  Γ := Γ
  g := g
  D := c
  R := c+2
  ζ := ζ
  main_pos := h.main_pos
  tilt_nonneg := h.err_nonneg
  tilt_small := by linarith only [h.err_main, h.err_nonneg]
  tilt_budget := h.err_budget
  slack_pos := h.plan.gap
  slack_le := sub_nonneg.mp h.plan.low_nn
  price_le := h.price_le
  rows_pos := by linarith only [h.plan.cost_nn]
  observer := by linarith only [h.observer]
  truncation := h.trunc_budget
  gap_pos := h.gap_pos
  gap_le := h.gap

theorem budget_eq : h.prices.budget = Decode.budget Γ g c T := by
  funext i; cases i <;> rfl

variable [Finite σ] (hw : ∀ i, 0 < w i)

/-- Collect the consequences of the integer detector construction. The
signed common factor may be negative. Only its absolute value enters. -/
theorem input (hx : ∀ l i, |(x l i : ℝ)| + 1 ≤ exp (w i * (M+E)))
    (hd : Deg w c f) (hn : ‖f‖ ≤ exp M)
    (hB : B ≠ 0) (hdiv : ∀ l, B ∣ eval (x l) f)
    (hb : (Γ - g)*M ≤ log (B:ℝ)) :
    Input h.prices (sets hw Γ g c T) w f x |B| := by
  refine ⟨?_,hx,hd,hn,abs_pos.mpr hB,?_,?_⟩
  · rw [h.budget_eq]
    exact rowset_budget hw _
  · intro l
    exact (abs_dvd _ _).mpr (hdiv l)
  · change (Γ - g)*M ≤ log |((|B|:ℤ):ℝ)|
    simpa only [Int.cast_abs, abs_abs, log_abs] using hb

theorem saving
    (hP : Input h.prices (sets hw Γ g c T) w f x B)
    (hc : spanCost w axis S ≤ b) (hj : 2*j ≤ J) :
    Saving (coupledGrid (sets hw Γ g c T) f T J j x (axis false) (axis true)
      (S false).card (S true).card) h.prices (divisor B T J j) :=
  hP.coordinate_saving (fun i => (hw i).le) h.order_large hj h.err_main
    (h.tag_budget (fun i => (hw i).le) hc)

theorem helper
    (hP : Input h.prices (sets hw Γ g c T) w f x B)
    (hc : spanCost w axis S ≤ b) (hj : 2*j ≤ J)
    {H' : ℝ} (hH : 0 ≤ H') (hy : ∀ l i, |(y l i : ℝ)| + 1 ≤ exp (w i * H'))
    (hf : ‖f‖ ≤ exp H') (l : Λ)
    (k : Mon σ j × Label.Box ((S false).card*(j+1)) ((S true).card*(j+1)) ×
      Label.Box ((S false).card*(j+1)) ((S true).card*(j+1)) × Row (sets hw Γ g c T)) :
    let U := coupledGrid (sets hw Γ g c T) f T J j y (axis false) (axis true)
      (S false).card (S true).card
    |(↑(U false l k - U true l k) : ℝ)| ≤ exp ((g + (1+c) + (c + (c+2))) * T * H') :=
  hP.helper (fun i => (hw i).le) h.order_large hj
    (h.tag_budget (fun i => (hw i).le) hc) hH hy hf l k

end Parameters

end Consecutive.IntegerProbe
