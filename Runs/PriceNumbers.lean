module

public import Runs.PriceGap
public import Runs.PriceJoint
public import Runs.PriceSecond

/-! Numerical contradiction in the recovered test. The constants include
the logarithmic summation and one-sided residue recovery costs of the
formal comparison theorem. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat

def positions (χ : ℝ) : ℕ := ⌈exp (100 * χ)⌉₊

theorem positions_ge {χ : ℝ} (hx : 0 < χ) : 2 ≤ positions χ := by
  have h : (1 : ℝ) < positions χ :=
    (Real.one_lt_exp_iff.mpr (by positivity)).trans_le (Nat.le_ceil _)
  exact_mod_cast (show 1 < positions χ by exact_mod_cast h)

theorem positions_log {χ : ℝ} (hx : 0 ≤ χ) :
    log (positions χ) ∈ Set.Icc (100 * χ) (100 * χ + log 2) := by
  have h : 1 ≤ exp (100 * χ) := Real.one_le_exp (by positivity)
  have hlo : exp (100 * χ) ≤ positions χ := Nat.le_ceil _
  have hhi : (positions χ : ℝ) ≤ exp (100 * χ) * 2 := by
    have := Nat.ceil_lt_add_one (Real.exp_pos (100 * χ)).le
    unfold positions
    linarith
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo
  · simpa only [Real.log_mul (Real.exp_pos _).ne' (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_exp] using Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi

theorem positions_card {χ : ℝ} (hx : 0 ≤ χ) {gap b : ℝ} (h0 : 0 ≤ gap)
    (hu : 1 + 8 * gap ≤ exp χ) (hb : b ≤ 1 + 4 * positions χ * gap) :
    b ≤ exp (101 * χ) := by
  have h : 1 ≤ exp (100 * χ) := Real.one_le_exp (by positivity)
  have hhi : (positions χ : ℝ) ≤ exp (100 * χ) * 2 := by
    have := Nat.ceil_lt_add_one (Real.exp_pos (100 * χ)).le
    unfold positions
    linarith
  rw [show 101 * χ = 100 * χ + χ by ring, Real.exp_add]
  linarith only [hb, h, mul_le_mul_of_nonneg_right hhi h0,
    mul_le_mul_of_nonneg_left hu (Real.exp_pos (100 * χ)).le]

namespace Stage

variable (g : Stage)

def overhead (fee h σ : ℝ) :=
  fee + max (h + dist g.A g.T * σ) ((width g.sites + g.gap) * log 2) +
    2 * width g.sites * log 2 + 1

/-- All corrections of the one-sided comparison are paid, including
the sum of exactly twice the number of tested positions. -/
theorem necessary {χ fee h σ u P v b ε : ℝ} (hx : 0 ≤ χ)
    (ha : g.a ≤ 1/20) (hu : u ≤ P + h) (hv : v ≤ b + σ)
    (herr : 100 * g.gap * χ ≤ ε)
    (hcomp : P - 7 * g.gap * χ + width {g.A, g.M, g.T} * log (positions χ) +
          dist g.A g.T * b ≤
        fee + max
          (u + dist g.A g.T * log (positions χ) + dist g.A g.T * v)
          (P + dist g.A g.T * b - ε +
            width g.sites * (log (positions χ) + log 2)) +
          2 * width g.sites * log 2 + 1) :
    83 * g.gap * χ ≤ g.overhead fee h σ := by
  let D := dist g.A g.T
  let r := log (positions χ)
  have hr : 0 ≤ r := Real.log_natCast_nonneg _
  have gain : D * r + 90 * g.gap * χ ≤ width {g.A,g.M,g.T} * r := by
    unfold D r
    linarith only [mul_le_mul_of_nonneg_left (positions_log hx).1 g.gap_nonneg,
      mul_le_mul_of_nonneg_right (g.position_gain ha) hr]
  have cost : max (u + D * r + D * v)
        (P + D * b - ε + width g.sites * (r + log 2)) ≤
      P + D * b + D * r + max (h + D * σ) ((width g.sites + g.gap) * log 2) := by
    rw [add_max]
    apply max_le
    · apply le_max_of_le_left
      linarith only [hu, mul_le_mul_of_nonneg_left hv (show 0 ≤ D from dist_nonneg)]
    · apply le_max_of_le_right
      have he : width g.sites = D + g.gap := by unfold D gap; ring
      have hd := mul_le_mul_of_nonneg_left (positions_log hx).2 g.gap_nonneg
      have hh : g.gap * r ≤ g.gap * (100 * χ + log 2) := hd
      rw [he]
      linarith only [hh, herr]
  unfold D r at gain cost
  unfold overhead
  linarith only [gain, cost, hcomp]

end Stage

end Consecutive.Price
