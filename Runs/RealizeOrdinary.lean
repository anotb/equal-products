module

public import Runs.RealizeArch
public import Runs.FibreCharge
public import Runs.DetectSlots
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The ordinary probe budget at lifted labels
-/

noncomputable section

namespace Consecutive.Realize.Lift

open Real
open Consecutive.Flat (atRoot)
open Consecutive.Fibre (TranslationCost helperCharge helper_translationCost fibrePolynomial)
open Consecutive.Detect (slotWeight)

variable {L J ℓ s d N T : ℕ} {a u : ℤ} {p : Params} {B : ℝ}
  {len : Entry L J → ℕ} {z : Slot len → ℤ} {β : ℂ}
  (h : Lift p u a ℓ s d N L J B)

include h in
theorem one_le_cost (T : ℕ) :
    1 ≤ B + ((labelCost p s J T : ℝ) + 2) * log (ℓ : ℝ) := by
  have hl : (2 : ℝ) ≤ ℓ := by exact_mod_cast h.prime.two_le
  have hp := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hl
  have hn := Real.log_nonneg (show (1 : ℝ) ≤ ℓ by linarith)
  linarith only [h.height_nonneg, Real.log_two_gt_d9, hp,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (labelCost p s J T)) hn]

theorem translationCost (hd : d ≤ p.k) (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) (U : ℕ) :
    TranslationCost .x p.B₀ (U * p.k) (h.values z β)
      (slotWeight len 0 (B + ((labelCost p s J T : ℝ) + 2) * log (ℓ : ℝ)))
      (helperCharge p.B₀ U p.k d a) := by
  have hroot := hβ
  rw [atRoot, Polynomial.eval_map, Fibre.eval₂_fibrePolynomial, sub_eq_zero] at hroot
  have hu : ‖u‖ ≤ (p.k : ℝ) := by rw [Int.norm_eq_abs]; exact_mod_cast h.shift
  refine helper_translationCost h.valid.clearing h.degree hd hroot (h.values_x _) hu rfl ?_ U
  intro j hj
  cases j <;> first | exact (hj rfl).elim | exact h.hcoord hl hlen hβ _ hj

end Consecutive.Realize.Lift
