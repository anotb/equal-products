module

public import Runs.FibrePrimes

/-!
# A logarithmic lower bound for the surviving primes

The term from the square-root range is negligible. We get a fixed
positive lower bound for the sum of the log cost of the exclusions
and the number of surviving primes multiplied by the logarithm of
the lower endpoint.
-/

@[expose] public section

namespace Consecutive.Fibre

open Real Filter

theorem centralBinom_log_bound {n D : ℕ} (hn : 4 ≤ n) (hD : 0 < D) :
    (n : ℝ) * log 4 ≤
      (1 + √(2 * n)) * log (2 * n) + (2 * n / 3) * log 4 + log D +
        (simPrimes n D).card * log (2 * n) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hD₀ : (0 : ℝ) < D := by exact_mod_cast hD
  have hnat := (Nat.four_pow_lt_mul_centralBinom n hn).le.trans
    (Nat.mul_le_mul_left _ (centralBinom_le_simPrimes (by omega) hD))
  have hreal := (Nat.cast_le (α := ℝ)).mpr hnat
  push_cast at hreal
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_mul hn₀.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hD₀.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hs : ((2 * n).sqrt : ℝ) ≤ √(2 * n) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Real.nat_sqrt_le_real_sqrt (a := 2 * n))
  have hq : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * n / 3 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3))
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h₁ := Real.log_le_log hn₀ (show (n : ℝ) ≤ 2 * n by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hs
    (Real.log_nonneg (show (1 : ℝ) ≤ 2 * n by linarith))
  have h₃ := mul_le_mul_of_nonneg_right hq (Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num))
  linarith only [hlog, h₁, h₂, h₃]

lemma eventually_sqrt_log_small :
    ∀ᶠ n : ℕ in atTop, (1 + √(2 * n)) * log (2 * n) ≤ log 4 / 6 * n := by
  have h₄ := Real.log_pos (show (1 : ℝ) < 4 by norm_num)
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show 0 < log 4 / 24 by positivity)
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, ht.eventually h] with n hn hs
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (1 : ℝ) ≤ 2 * n := by linarith
  have hlog := Real.log_nonneg h₂
  change ‖log (2 * n)‖ ≤ log 4 / 24 * ‖(2 * (n : ℝ)) ^ (1 / 2 : ℝ)‖ at hs
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hs
  have h₁ := Real.one_le_sqrt.mpr h₂
  apply (mul_le_mul (show 1 + √(2 * n) ≤ 2 * √(2 * n) by linarith)
    hs hlog (by positivity)).trans
  apply le_of_eq
  calc
    _ = log 4 / 12 * (√(2 * n)) ^ 2 := by ring
    _ = log 4 / 6 * n := by rw [Real.sq_sqrt (by positivity)]; ring

/-- A positive proportion of the required logarithmic mass survives
whenever the exclusions have sufficiently small logarithm. -/
theorem eventually_log_simPrimes :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 0 < D →
      log 4 / 12 * n ≤ log D + (simPrimes n D).card * log n := by
  filter_upwards [eventually_ge_atTop 4, eventually_sqrt_log_small] with n hn hs
  intro D hD
  have h₁ := centralBinom_log_bound hn hD
  have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hlog := Real.log_le_log (show 0 < 2 * (n : ℝ) by linarith)
    (show 2 * (n : ℝ) ≤ n ^ 2 by nlinarith)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have h₃ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (simPrimes n D).card)
  linarith only [hs, h₁, h₃, Real.log_natCast_nonneg D]

end Consecutive.Fibre
