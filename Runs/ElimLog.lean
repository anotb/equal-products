module

public import Runs.ElimSeparation

/-!
# Uniform cost error in a signed direction
-/

@[expose] public section
namespace Consecutive.Elim.Direction
open Real Filter Consecutive.Detect

variable {A k l x y : ℕ} {c M : ℝ}

/-- This error is independent of both lengths. -/
noncomputable def logError (A : ℕ) (c : ℝ) : ℝ := max (-log c) (log (2*A+1))

lemma logError_nonneg (A : ℕ) (c : ℝ) : 0 ≤ logError A c := by
  apply le_max_of_le_right
  exact log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) A; linarith)

lemma log_scale (ν : Direction A k l) (hx : 0 < x) (hy : 0 < y) (hM : 0 < M) :
    log (ν.scale x y) = ν.cost (log x/M) (log y/M) * M := by
  unfold scale cost
  split
  · rw [div_mul_cancel₀ _ hM.ne']
  · split
    · rw [div_mul_cancel₀ _ hM.ne']
    · rw [max_mul_of_nonneg _ _ hM.le, div_mul_cancel₀ _ hM.ne',div_mul_cancel₀ _ hM.ne']
      rcases le_total x y with h|h
      · rw [max_eq_right (Nat.cast_le.mpr h),
          max_eq_right (log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr h))]
      · rw [max_eq_left (Nat.cast_le.mpr h),
          max_eq_left (log_le_log (Nat.cast_pos.mpr hy) (Nat.cast_le.mpr h))]

theorem log_error (ν : Direction A k l) (hx : 0 < x) (hy : 0 < y) (hM : 0 < M)
    (hc : 0 < c) (hc1 : c ≤ 1) (h : Separation A c x y) :
    |log (directionValue (point x y) ν) - ν.cost (log x/M) (log y/M) * M| ≤ logError A c := by
  have hs := scale_pos ν hx hy
  have hp := mul_pos hc hs
  have hbot := value_lower ν hc1 h
  have htop := value_upper ν x y
  have hb := log_le_log hp hbot
  have ht := log_le_log (hp.trans_le hbot) htop
  rw [log_mul hc.ne' hs.ne', log_abs] at hb
  rw [log_mul (by positivity) hs.ne', log_abs] at ht
  rw [← log_scale ν hx hy hM,abs_le]
  exact ⟨by unfold logError; linarith only [hb,le_max_left (-log c) (log (2*A+1))],
    by unfold logError; linarith only [ht,le_max_right (-log c) (log (2*A+1))]⟩

end Consecutive.Elim.Direction
