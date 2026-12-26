module

public import Runs.FinalLow
public import Runs.FinalChooseGap

@[expose] public section

/-! # A near-cubic lower bound in the polynomial-height regime

The separation estimate and the length discrepancy estimate constrain
the two endpoints in opposite directions. This combines them with no
prime-distribution input. -/

namespace Consecutive.Final

open Ratio Real Filter

variable {a b x k y l : ℕ}

/-- A polynomial upper bound for y forces an upper bound for the
separation, including the case of adjacent intervals. -/
theorem eventually_separation_upper (ha : 0 < a) (hb : 0 < b)
    (C : ℝ) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a * P x k = b * P y l → log ↑(y+l) ≤ C * log k →
      k < x ∧ log k + log ↑(y-x) ≤ D + log x + 2*log (log k) := by
  obtain ⟨D,hD,h⟩ := eventually_bounded_cost a hb C hC
  refine ⟨|log (16*D)| + 1, by positivity, ?_⟩
  filter_upwards [h, eventually_endpoints_close ha hb C (1/2) hC (by norm_num),
    eventually_low_log_x ha hb C 1 hC zero_lt_one, log_k_tendsto.eventually (eventually_gt_atTop 0)]
    with k hk hc hlo hlogk
  intro x y l hl hlk hxy heq hlog
  have hkx := (hlo x y l hl hlk hxy heq hlog).1
  obtain ⟨hl',hy⟩ := hc x y l hl hlk hxy heq hlog
  have hk' := hl.trans_le hlk
  have hpos : 0 < y-x := by omega
  have h₁ : (k : ℝ) * ↑(y-x) ≤ 4 * l * (y + (l : ℝ) - (x + (k : ℝ))) := by
    have h₂ : (x : ℝ) + k ≤ y := by exact_mod_cast hxy
    have h₃ : (k : ℝ) ≤ 2*l := by linarith
    have h₄ : (y : ℝ) - x ≤ 2 * (y + (l : ℝ) - (x + (k : ℝ))) := by linarith
    rw [Nat.cast_sub (by omega : x ≤ y)]
    linarith only [mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg l),
      mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr (show (x : ℝ) ≤ y by linarith))]
  have h₂ := (hk x y l hl hlk hxy heq hlog).2
  have h₃ : (k : ℝ) * ↑(y-x) ≤ 16*D*x * (log k)^2 := by
    have hx : (y + (l : ℝ)) ≤ 4 * x := by
      linarith only [hy, (show (k : ℝ) ≤ x from Nat.cast_le.mpr hkx.le), Nat.cast_nonneg (α := ℝ) x]
    linarith only [h₁, endpoint_gap ha hb hk' hxy heq,
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ y + (l : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hx (show 0 ≤ D * (log k)^2 by positivity)]
  have hx' := hk'.trans hkx
  have h₄ := log_le_log (by positivity) h₃
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at h₄
  exact ⟨hkx, by linarith only [h₄, le_abs_self (log (16*D))]⟩

/-- With polynomially bounded endpoints, x must exceed k^(3-ε)
for every ε > 0 and all sufficiently large k. -/
theorem eventually_low_log_cubic (ha : 0 < a) (hb : 0 < b)
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a * P x k = b * P y l → log ↑(y+l) ≤ C * log k →
      k < x ∧ (3-ε) * log k < log x := by
  obtain ⟨D,_,h⟩ := eventually_separation_upper ha hb C hC
  filter_upwards [h, eventually_loglog (D + log b / 2 + (log 4 + 5)) (ε/2) (by positivity)]
    with k hk he
  intro x y l hl hlk hxy heq hlog
  obtain ⟨hkx,hu⟩ := hk x y l hl hlk hxy heq hlog
  exact ⟨hkx, by linarith only [hu,he,log_separation hb hl hlk hxy heq]⟩

end Consecutive.Final
