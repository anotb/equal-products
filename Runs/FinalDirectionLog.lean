module

public import Runs.FinalDirection

@[expose] public section

/-! # Directional inequalities in logarithmic form -/

namespace Consecutive.Final

open Ratio Real Filter

variable {a b x k y l A B : ℕ}

theorem log_offsetProduct_le_uniform (hlk : l ≤ k) (hk : 0 < k) (A B x y : ℕ) :
    log (offsetProduct A B x k y l) ≤
      ↑(A+B+1) * (k : ℝ) * (log (apart (A*x) (B*y)) + (log ↑(A+B+1) + log k)) := by
  have h : A*k+B*l+1 ≤ (A+B+1)*k := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left B hlk)) hk
  have h₁ := log_mono_nat h
  rw [log_nat_mul (by omega) hk] at h₁
  have h₂ : (↑(A*k+B*l+1) : ℝ) ≤ ↑(A+B+1) * (k : ℝ) := by exact_mod_cast h
  exact (log_offsetProduct_le A B x k y l).trans (mul_le_mul h₂ (add_le_add le_rfl h₁)
    (add_nonneg (log_nat_nonneg _) (log_nat_nonneg _)) (by positivity))

theorem log_ratio_dvd (ha : 0 < a) (hB : 0 < B)
    (hlk : l ≤ k) (hl : 0 < l) (hxy : x+k ≤ y) (eq : a * P x k = b * P y l) (A : ℕ) :
    log ((y+l).choose l) ≤ log a + k * log k +
      (log (exceptions A B y l) + log (offsetProduct A B x k y l)) := by
  have hE := exceptions_pos A B y l
  have hO := offsetProduct_pos A B x k y l
  have hF := Nat.factorial_pos k
  have h := log_mono_nat (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha hF) (Nat.mul_pos hE hO))
    (ratio_dvd_exceptions_offset hB (hl.trans_le hlk) hl hxy eq A))
  rw [log_nat_mul (Nat.mul_pos ha hF) (Nat.mul_pos hE hO),
    log_nat_mul ha hF, log_nat_mul hE hO] at h
  exact h.trans (add_le_add (add_le_add le_rfl (log_factorial_le k)) le_rfl)

private theorem quarter_weight (ha : 0 < a) (hB : 0 < B) (hlk : l ≤ k) (hl : 2 ≤ l)
    (hxy : x+k ≤ y) (eq : a * P x k = b * P y l) (A : ℕ) :
    (l : ℝ) * log y ≤ 4 * log a + 8 * k * log k + 4 * k * log 2 +
      4 * log (offsetProduct A B x k y l) := by
  have hly : l ≤ y := by omega
  have h₁ := log_add_le_max y l (by omega)
  rw [max_eq_left (log_mono_nat hly)] at h₁
  have h₂ : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h₃ : (l : ℝ)+1 ≤ 2*k := by
    exact_mod_cast (show l+1 ≤ 2*k by omega)
  have h₄ := mul_le_mul (Nat.cast_le.mpr hlk) (log_mono_nat hlk) (log_nat_nonneg _)
    (Nat.cast_nonneg k)
  linarith only [log_ratio_dvd ha hB hlk (by omega) hxy eq A, log_choose_lower y l,
    log_exceptions_le hB A y l,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (l : ℝ) + 1 by positivity),
    mul_le_mul_of_nonneg_right h₂ (log_nat_nonneg y),
    mul_le_mul_of_nonneg_right h₃ (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)), h₄]

/-- Every solution satisfies a quantitative direction bound,
uniform in both lengths and both endpoints. -/
theorem log_direction (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (hlk : l ≤ k)
    (hl : 2 ≤ l) (hxy : x+k ≤ y) (eq : a * P x k = b * P y l) (A : ℕ) :
    log x ≤ 4 * log a + log b + 5 * log 2 + 8 * log k +
      4 * ↑(A+B+1) * (log (apart (A*x) (B*y)) + (log ↑(A+B+1) + log k)) := by
  have hk : 0 < k := by omega
  have h₁ := log_add_le_max y l (by omega)
  rw [max_eq_left (log_mono_nat (by omega : l ≤ y))] at h₁
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by positivity)
  linarith only [quarter_weight ha hB hlk hl hxy eq A, log_y_vs_log_x hb ha eq.symm,
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg l),
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlk) (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)),
    le_mul_of_one_le_left (log_nat_nonneg a) (Nat.one_le_cast.mpr hk),
    le_mul_of_one_le_left (log_nat_nonneg b) (Nat.one_le_cast.mpr hk),
    log_offsetProduct_le_uniform hlk hk A B x y]

end Consecutive.Final
