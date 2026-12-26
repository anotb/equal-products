module

public import Runs.CRTProbeRows

/-!
# Strict saving for the two monomial row sets

Here M is the scale of the common-divisor problem, H the observation
scale. The variable tilt accounts for small errors in the logarithmic
bounds for the coordinates. The finite-place contribution comes from
one integer dividing all entries of the second block.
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
variable {x y : Λ → σ → ℤ} {B : ℤ}

/-- The only numerical restrictions needed for the probe height saving. -/
structure Prices (T J : ℕ) where
  M : ℝ
  H : ℝ
  tilt : ℝ
  Γ : ℝ
  g : ℝ
  D : ℝ
  R : ℝ
  ζ : ℝ
  main_pos : 0 < M
  tilt_nonneg : 0 ≤ tilt
  tilt_small : tilt ≤ M
  tilt_budget : D * tilt ≤ g * M / 4
  slack_pos : 0 < g
  slack_le : 8*g ≤ Γ
  price_le : Γ ≤ D
  rows_pos : 0 ≤ R
  observer : (2*D + R + 2) * M ≤ H
  truncation : 3*(J:ℝ)*D ≤ g*T
  gap_pos : 0 < ζ
  gap_le : ζ * H ≤ g * M

namespace Prices
variable (P : Prices T J)

def wide : ℝ := P.M + P.tilt
def tag : ℝ := 3/8 * P.g * T * P.M
def multiplier : ℝ := P.D * P.wide + P.M
def budget (a : Bool) : ℝ := if a then P.R * T else (P.Γ - 4*P.g)*T
def first : ℝ := (P.Γ - 3*P.g) * T * P.M
def divisor (B : ℤ) (T J j : ℕ) : ℤ := B ^ (T - (2*J+j))

theorem wide_nonneg : 0 ≤ P.wide := add_nonneg P.main_pos.le P.tilt_nonneg

theorem tag_nonneg : 0 ≤ P.tag := by
  have := P.main_pos
  have := P.slack_pos
  unfold tag
  positivity

theorem price_pos : 0 < P.D := by
  linarith only [P.price_le, P.slack_le, P.slack_pos]

theorem first_cost :
    cost T J P.budget P.wide P.multiplier P.tag false ≤ P.first := by
  simp only [cost, budget, first, tag, wide, Bool.false_eq_true, ite_false, zero_add]
  have h : (P.Γ - 4*P.g)*P.tilt ≤ P.g * P.M / 4 :=
    (mul_le_mul_of_nonneg_right
      ((sub_le_self _ (by linarith only [P.slack_pos])).trans P.price_le)
      P.tilt_nonneg).trans P.tilt_budget
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) T)]

theorem first_upper : P.first ≤ 3 * T * P.H := by
  have hx : (P.Γ - 3*P.g)*P.M ≤ 3 * P.H := by
    have hh : P.Γ - 3*P.g ≤ 3*(2*P.D + P.R + 2) := by
      linarith only [P.price_le, P.price_pos, P.rows_pos, P.slack_pos]
    linarith only [mul_le_mul_of_nonneg_right hh P.main_pos.le, P.observer]
  unfold first
  linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) T)]

theorem second_cost :
    cost T J P.budget P.wide P.multiplier P.tag true ≤ 3 * T * P.H := by
  simp only [cost, budget, tag, ite_true]
  have hm : P.multiplier ≤ (2*P.D+1)*P.M := by
    unfold multiplier wide
    linarith only [mul_le_mul_of_nonneg_left P.tilt_small P.price_pos.le]
  have hh : P.R * P.wide ≤ 2 * P.R * P.M := by
    unfold wide
    linarith only [mul_le_mul_of_nonneg_left P.tilt_small P.rows_pos]
  have hb : 3/4 * P.g + (2*P.D+1) + 2*P.R ≤ 3*(2*P.D+P.R+2) := by
    linarith only [P.price_le, P.slack_le, P.slack_pos, P.rows_pos]
  have hp := P.price_pos
  have hw := P.wide_nonneg
  have hm' := P.main_pos
  have hT : ((T-2*J:ℕ):ℝ) * P.multiplier ≤ T * ((2*P.D+1)*P.M) :=
    mul_le_mul (Nat.cast_le.mpr (Nat.sub_le ..)) hm
      (by unfold multiplier; positivity) (Nat.cast_nonneg _)
  have hc : (3/4 * P.g + (2*P.D+1) + 2*P.R) * P.M ≤ 3*P.H := by
    linarith only [mul_le_mul_of_nonneg_right hb P.main_pos.le, P.observer]
  linarith only [hT, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) T),
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) T)]

theorem upper (a : Bool) : cost T J P.budget P.wide P.multiplier P.tag a ≤ 3 * T * P.H := by
  cases a
  · exact P.first_cost.trans P.first_upper
  · exact P.second_cost

theorem divisor_positive (hB : 0 < B) (T J j : ℕ) : 0 < divisor B T J j :=
  pow_pos hB _

/-- Joint finite-place gain, robust to all coupled tags. -/
theorem gain (hj : j ≤ J) (hB : (P.Γ - P.g)*P.M ≤ log |(B:ℝ)|) :
    P.first + P.ζ * (T * P.H) ≤ log |((divisor B T J j : ℤ) : ℝ)| := by
  rw [divisor, Int.cast_pow, abs_pow, log_pow]
  have step : P.first + P.ζ * (T * P.H) ≤ (P.Γ - 2*P.g)*T*P.M := by
    unfold first
    linarith only [mul_le_mul_of_nonneg_left P.gap_le (Nat.cast_nonneg (α := ℝ) T)]
  apply step.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))
  have hJ : (T:ℝ) - 3*J ≤ ((T - (2*J+j) : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : T ≤ T - (2*J+j) + 3*J)
  have h1 : (P.Γ - 2*P.g)*T ≤ (T - 3*(J:ℝ))*(P.Γ-P.g) := by
    linarith only [P.truncation, mul_le_mul_of_nonneg_left
      (show P.Γ - P.g ≤ P.D from by linarith only [P.price_le, P.slack_pos])
      (Nat.cast_nonneg (α := ℝ) J)]
  have h2 := mul_le_mul_of_nonneg_right hJ
    (show 0 ≤ P.Γ-P.g from by linarith only [P.slack_le, P.slack_pos])
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) P.main_pos.le

end Prices

end Consecutive.IntegerProbe
