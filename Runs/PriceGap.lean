module

public import Runs.PriceStage

/-! Uniform quantitative geometry for the position test. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Flat.Cap

namespace Stage

variable (g : Stage)

theorem al_le : dist g.A g.L - 1 ∈ Set.Icc 0 (g.t^2 / 2) := by
  rw [g.dist_AL]
  simpa using Scene.gap (b := g.t) zero_lt_one

theorem mt_lo : 0 ≤ dist g.M g.T - g.G := by
  rw [g.dist_MT, sub_nonneg]
  exact (Real.sqrt_sq g.hG).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

theorem mt_hi (hG : 0 < g.G) : (dist g.M g.T - g.G) * g.G ≤ g.t ^ 2 / 2 := by
  rw [g.dist_MT]
  have h := (Scene.gap (b := g.t) hG).2
  rwa [← div_div, le_div_iff₀ hG] at h

theorem gap_eq : 2 * g.gap = (dist g.A g.L - 1) + (dist g.M g.T - g.G) := by
  rw [gap, g.sites_width, g.dist_AT]
  ring

theorem gap_nonneg : 0 ≤ g.gap := by
  linarith only [g.gap_eq, g.al_le.1, g.mt_lo]

theorem gap_lb (ht : g.t^2 ≤ 1) : g.t^2 / 6 ≤ g.gap := by
  have h : 1 + g.t^2 / 3 ≤ dist g.A g.L := by
    rw [g.dist_AL]
    apply Real.le_sqrt_of_sq_le
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg g.t), sq_nonneg g.t]
  linarith only [g.gap_eq, h, g.mt_lo]

theorem gap_ub (hG : 1 ≤ g.G) : g.gap ≤ g.t^2 / 2 := by
  have mt := g.mt_hi (zero_lt_one.trans_le hG)
  linarith only [g.gap_eq, g.al_le.2, mt, mul_le_mul_of_nonneg_left hG g.mt_lo]

theorem gap_masks (hG : 0 < g.G) (ht : g.t^2 ≤ 1) :
    (dist g.A g.L - 1) + g.G/2 * (dist g.M g.T - g.G) ≤ 5 * g.gap := by
  linarith only [g.gap_eq, g.gap_lb ht, g.mt_hi hG, g.mt_lo, sq_nonneg g.t]

/-- The short side causes at most one tenth of the width gain
to be lost when the helper index is copied. -/
theorem detour (ha : g.a ≤ 1 / 20) :
    dist g.A g.L + g.a - dist g.A g.M ≤ g.gap / 10 := by
  have eq : (dist g.A g.L + g.a - dist g.A g.M) *
      (dist g.A g.L + g.a + dist g.A g.M) = 2 * g.a * (dist g.A g.L - 1) := by
    rw [g.dist_AL, g.dist_AM]
    linear_combination (Real.sq_sqrt (show 0 ≤ 1 + g.t ^ 2 by positivity)) -
      (Real.sq_sqrt (show 0 ≤ (1 + g.a)^2 + g.t ^ 2 by positivity))
  have h := dist_triangle g.A g.L g.M
  rw [g.dist_LM] at h
  have am : 1 + g.a ≤ dist g.A g.M := by
    rw [g.dist_AM]
    exact (Real.sqrt_sq (show 0 ≤ 1 + g.a by linarith [g.ha])).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  have h2 : 2 ≤ dist g.A g.L + g.a + dist g.A g.M := by
    linarith only [g.al_le.1, am, g.ha]
  linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h), eq,
    mul_le_mul_of_nonneg_right ha g.al_le.1, g.gap_eq, g.mt_lo]

theorem position_gain (ha : g.a ≤ 1 / 20) :
    dist g.A g.T + 9/10 * g.gap ≤ width {g.A,g.M,g.T} := by
  have h : g.gap =
      (dist g.A g.L + g.a + dist g.M g.T + dist g.A g.T) / 2 - dist g.A g.T := by
    rw [gap, g.sites_width]
  rw [width_triangle, perim3, dist_comm g.T g.A]
  linarith only [h, g.detour ha, g.gap_nonneg]

theorem gap_saving {c : ℝ} (hG : 1 ≤ g.G) (ht : g.t ≤ 1)
    (hc : 100 * g.t ≤ c) (ht' : 0 ≤ g.t) : 100 * g.gap ≤ c := by
  linarith only [g.gap_ub hG, mul_le_mul_of_nonneg_left ht ht', hc, ht']

end Stage

end Consecutive.Price
