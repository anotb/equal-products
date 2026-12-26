module

public import Runs.FinalCubic

@[expose] public section

/-! # Reciprocal-prime frequencies for polynomial endpoints

Every fixed nonzero integer linear form in the two starting points
has magnitude at least the gap for large solutions. The gap is at
least k^(2-ε), for every fixed ε > 0. -/

namespace Consecutive.Final

open Ratio Real Filter

variable {a b x k y l : ℕ}

/-- The upper gap estimate forces y/x to tend to one. -/
theorem eventually_gap_relative (ha : 0 < a) (hb : 0 < b)
    (C U : ℝ) (hC : 0 < C) (hU : 0 < U) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a * P x k = b * P y l → log ↑(y+l) ≤ C * log k →
      U * (y - (x : ℝ)) < x := by
  obtain ⟨D,_,h⟩ := eventually_separation_upper ha hb C hC
  filter_upwards [h, eventually_loglog (D + log U) 1 zero_lt_one] with k hk he
  intro x y l hl hlk hxy heq hlog
  obtain ⟨hkx,hu⟩ := hk x y l hl hlk hxy heq hlog
  have hd : 0 < y-x := by omega
  have hx : 0 < x := by omega
  rw [← Nat.cast_sub (by omega : x ≤ y), ← log_lt_log_iff (by positivity) (by positivity),
    log_mul hU.ne' (by positivity)]
  linarith only [hu,he]

theorem eventually_gap_lower (ha : 0 < a) (hb : 0 < b)
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a * P x k = b * P y l → log ↑(y+l) ≤ C * log k →
      (k : ℝ) ^ (2-ε) < y - (x : ℝ) := by
  filter_upwards [eventually_low_log_cubic ha hb C ε hC hε, eventually_gt_atTop 0,
    log_k_tendsto.eventually (eventually_gt_atTop ((log b + 2 * (log 4 + 5))/ε))]
    with k hk hk' he
  intro x y l hl hlk hxy heq hlog
  have h := (hk x y l hl hlk hxy heq hlog).2
  have hd : 0 < y-x := by omega
  rw [← Nat.cast_sub (by omega : x ≤ y), ← log_lt_log_iff (by positivity) (by positivity),
    log_rpow (by positivity)]
  linarith only [h, (div_lt_iff₀ hε).mp he, log_separation hb hl hlk hxy heq]

/-- A fixed character is controlled from below once the gap is small
compared with the earlier endpoint. -/
theorem gap_le_linear {m n : ℤ} (hmn : m ≠ 0 ∨ n ≠ 0) (hxy : x ≤ y)
    (h : (1 + |(n : ℝ)|) * (y - (x : ℝ)) ≤ x) :
    y - (x : ℝ) ≤ |(m : ℝ)*x + (n : ℝ)*y| := by
  have hd : 0 ≤ y - (x : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hxy)
  by_cases hs : m+n = 0
  · have hn : n ≠ 0 := by omega
    have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hm : (m : ℝ) = -(n : ℝ) := by exact_mod_cast (show m = -n by omega)
    rw [hm, show -(n : ℝ)*x + (n : ℝ)*y = (n : ℝ)*(y-x) by ring,
      abs_mul, abs_of_nonneg hd]
    exact le_mul_of_one_le_left hd hn'
  have hs' : (1 : ℝ) ≤ |(m : ℝ)+n| := by exact_mod_cast Int.one_le_abs hs
  have hg := abs_sub_abs_le_abs_sub (((m : ℝ)+n)*x) ((n : ℝ)*(x-y))
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x), abs_mul, abs_sub_comm (x : ℝ),
    abs_of_nonneg hd, show ((m : ℝ)+n)*x - (n : ℝ)*(x-y) = m*x + n*y by ring] at hg
  linarith only [h,hg,mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg x)]


/-- A single exponent works for all fixed integer frequencies. The
threshold for k is allowed to depend on the frequency pair. -/
theorem frequency_bounds (ha : 0 < a) (hb : 0 < b) (C : ℝ) (hC : 0 < C)
    (h j : ℤ) (hne : h ≠ 0 ∨ j ≠ 0) :
    ∃ D : ℝ, 2 ≤ D ∧ ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → log ↑(y+l) ≤ C*log k → a*P x k = b*P y l →
      (k : ℝ)^((99 : ℝ)/50) ≤ |(h : ℝ)*x+(j : ℝ)*y| ∧
      |(h : ℝ)*x+(j : ℝ)*y| ≤ (k : ℝ)^D := by
  refine ⟨max 2 (C+1), le_max_left _ _, ?_⟩
  filter_upwards [eventually_gap_lower ha hb C (1/50) hC (by norm_num),
    eventually_gap_relative ha hb C (1+|(j : ℝ)|) hC (by positivity),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (|(h : ℝ)| + |(j : ℝ)|)),
    eventually_ge_atTop 1] with k hg hr hj hk
  intro x y l hl hlk hxy hlog heq
  have hxy' : (x : ℝ) ≤ y := Nat.cast_le.mpr (by omega)
  constructor
  · rw [show (99 : ℝ)/50 = 2-1/50 by norm_num]
    exact (hg x y l hl hlk hxy heq hlog).le.trans
      (gap_le_linear hne (by omega) (hr x y l hl hlk hxy heq hlog).le)
  have hx := Nat.cast_nonneg (α := ℝ) x
  have hy := Nat.cast_nonneg (α := ℝ) y
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hkp : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hk'
  have hy' : (y : ℝ) ≤ (k : ℝ)^C :=
    (Nat.cast_le.mpr (Nat.le_add_right y l)).trans
      ((Real.le_rpow_iff_log_le (by positivity) hkp).mpr hlog)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hx, abs_mul, abs_of_nonneg hy]
  calc
    _ ≤ (|(h : ℝ)| + |(j : ℝ)|) * y := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hxy' (abs_nonneg _)) le_rfl
    _ ≤ (k : ℝ)*(k : ℝ)^C := mul_le_mul hj hy' hy hkp.le
    _ = (k : ℝ)^(C+1) := by rw [Real.rpow_add_one hkp.ne', mul_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hk' (le_max_right _ _)

end Consecutive.Final
