module

public import Runs.PriceGap
public import OAI.NumberTheory.ABC.Cost.StackBoundSpec

/-! The horizontal mirror used for the individual carrier lower bound. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Geometry

namespace Stage

variable (g : Stage)

def flat : Stage := {g with t := 0}

def reflected : Stage := {g with t := -g.t}

theorem flat_AL : dist g.A g.flat.L = 1 := by
  rw [A, flat, L, dist_horiz (by norm_num)]
  norm_num

theorem flat_MT : dist g.flat.M g.T = g.G := by
  simp only [flat, M, T]
  rw [dist_horiz (by linarith only [g.hG])]
  ring

theorem mirror : StackBound.Mirror g.A g.L g.M g.T
    g.reflected.L g.reflected.M g.flat.L g.flat.M where
  al := by
    change dist g.reflected.A g.reflected.L = _
    rw [g.reflected.dist_AL, g.dist_AL]
    simp [reflected]
  lm := by
    rw [g.reflected.dist_LM, g.dist_LM]
    rfl
  mt := by
    change dist g.reflected.M g.reflected.T = _
    rw [g.reflected.dist_MT, g.dist_MT]
    simp [reflected]
  l_mid := by ext i; fin_cases i <;> norm_num [L, pt, Scene.pt, reflected, flat]
  m_mid := by ext i; fin_cases i <;> norm_num [M, pt, Scene.pt, reflected, flat]; ring
  path := by rw [g.flat_AL, g.flat.dist_LM, g.flat_MT, g.dist_AT]; rfl

theorem fee_eq (A D B : Type) :
    StackBound.fee g.A g.L g.M g.T A D B -
      StackBound.fee g.A g.flat.L g.flat.M g.T A D B =
    (dist g.A g.L - 1) * log (Nat.card A) +
    (dist g.M g.T - g.G) * log (Nat.card B) := by
  rw [StackBound.fee, StackBound.fee, g.dist_LM, g.flat.dist_LM, g.flat_AL, g.flat_MT]
  change _ + g.a * _ + _ - (_ + g.a * _ + _) = _
  ring

theorem gap_masks_sharp (hG : 0 < g.G) (ht : g.t ^ 2 ≤ 1) :
    (dist g.A g.L - 1) + g.G/2 * (dist g.M g.T - g.G) ≤ 7/2 * g.gap := by
  linarith only [g.gap_eq, g.gap_lb ht, g.mt_hi hG, g.mt_lo]

/-- A symmetric mirror suffices. It gives seven units of loss,
which still leaves 83 units in the position test. -/
theorem mirror_fee (A D B : Type) (hG : 0 < g.G) (ht : g.t ^ 2 ≤ 1)
    {χ : ℝ} (hχ : 0 ≤ χ) (hA : log (Nat.card A) ≤ χ) (hB : log (Nat.card B) ≤ g.G/2 * χ) :
    2 * (StackBound.fee g.A g.L g.M g.T A D B -
      StackBound.fee g.A g.flat.L g.flat.M g.T A D B) ≤ 7 * g.gap * χ := by
  rw [g.fee_eq]
  linarith only [mul_le_mul_of_nonneg_left hA g.al_le.1, mul_le_mul_of_nonneg_left hB g.mt_lo,
    mul_le_mul_of_nonneg_right (g.gap_masks_sharp hG ht) hχ]

end Stage

end Consecutive.Price
