module

public import Runs.FibreDerivative
public import Runs.FibreSelection

/-!
# Excluding the divisors of the target, the endpoint, and the derivative

These finite bounds depend only on the inequalities `2 ≤ k ≤ x` and
`1 ≤ d ≤ k`. In particular the constant for the selection of the
simulation primes is independent of the degree exponent.
-/

@[expose] public section

namespace Consecutive.Fibre

open Real Polynomial Filter

/-- The target divisor after removing the fixed multiplier. -/
def targetDivisor (x k b : ℕ) : ℕ :=
  (x + k).choose k / ((x + k).choose k).gcd b

theorem targetDivisor_pos (x k b : ℕ) : 0 < targetDivisor x k b := by
  have hc := Nat.choose_pos (Nat.le_add_left k x)
  exact Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left b hc)

theorem targetDivisor_dvd (x k b : ℕ) : targetDivisor x k b ∣ (x + 1).ascFactorial k := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose]
  exact (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans (dvd_mul_left _ _)

theorem targetDivisor_le (x k b : ℕ) : targetDivisor x k b ≤ (x + k) ^ k := by
  have h : 0 < (x + 1).ascFactorial k := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (Nat.le_add_left _ _))
  exact (Nat.le_of_dvd h (targetDivisor_dvd x k b)).trans (Nat.ascFactorial_le_pow_add x k)

/-- The positive integer whose prime divisors are to be avoided. -/
noncomputable def excluded (D x d : ℕ) : ℕ :=
  D * x * ((rising (1 : ℤ) d).derivative.eval (x : ℤ)).natAbs

theorem excluded_pos {D x d : ℕ} (hD : 0 < D) (hx : 0 < x) (hd : 0 < d) :
    0 < excluded D x d := by
  have h := eval_derivative_rising_pos (Int.natCast_nonneg x) hd
  exact Nat.mul_pos (Nat.mul_pos hD hx) (Int.natAbs_pos.mpr h.ne')

theorem not_dvd_excluded {ℓ D x d : ℕ} (h : ¬ℓ ∣ excluded D x d) :
    (¬ℓ ∣ D) ∧ (¬ℓ ∣ x) ∧ ¬ (ℓ : ℤ) ∣ (rising (1 : ℤ) d).derivative.eval (x : ℤ) := by
  refine ⟨fun hD => h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hD _) _),
    fun hx => h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx _) _), ?_⟩
  intro hd
  exact h (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)) _)

lemma log_divisor_le {D x k : ℕ} (hk : 2 ≤ k) (hx : k ≤ x) (hD : 0 < D)
    (hD' : D ≤ (x + k) ^ k) :
    log D ≤ 2 * k * log x := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx' : (k : ℝ) ≤ x := by exact_mod_cast hx
  have h₁ := Real.log_le_log (show (0 : ℝ) < D by positivity)
    ((Nat.cast_le (α := ℝ)).mpr hD')
  push_cast at h₁
  rw [Real.log_pow] at h₁
  have h₂ := Real.log_le_log (show (0 : ℝ) < x + k by linarith)
    (show (x : ℝ) + k ≤ (x : ℝ) ^ 2 by nlinarith)
  rw [Real.log_pow, Nat.cast_ofNat] at h₂
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k)]

theorem log_excluded_le {D x k d : ℕ} (hk : 2 ≤ k) (hx : k ≤ x) (hd : 0 < d)
    (hdk : d ≤ k) (hD : 0 < D) (hD' : D ≤ (x + k) ^ k) :
    log (excluded D x d) ≤ 6 * k * log x := by
  have hx₀ : 0 < x := by omega
  have h₁ := log_divisor_le hk hx hD hD'
  have h₂ := log_eval_derivative_le_mul (show 2 ≤ (x : ℤ) by omega) hd (by omega)
  rw [Int.cast_natCast] at h₂
  have h₃ : (d : ℝ) ≤ k := by exact_mod_cast hdk
  have h₄ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h₅ := eval_derivative_rising_pos (Int.natCast_nonneg x) hd
  have he : (((rising (1 : ℤ) d).derivative.eval (x : ℤ)).natAbs : ℝ) =
      (((rising (1 : ℤ) d).derivative.eval (x : ℤ) : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos h₅]
  rw [excluded, Nat.cast_mul, Nat.cast_mul, he,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right h₃ (Real.log_natCast_nonneg x),
    mul_le_mul_of_nonneg_right h₄ (Real.log_natCast_nonneg x)]

/-- The endpoint growth makes the simulation scale exceed any prescribed
linear bound and any fixed constant. -/
theorem eventually_size_controls (U : ℕ) (B : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ (x : ℕ) (H : ℝ), k ≤ x → k * log x ≤ H →
      k * log k ≤ H ∧ (U : ℝ) * k ≤ H ∧ B ≤ H := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.eventually_ge_atTop U, ht.eventually_ge_atTop B]
    with k hk hu hb
  intro x H hx hH
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := Real.log_le_log (show (0 : ℝ) < k by linarith)
    ((Nat.cast_le (α := ℝ)).mpr hx)
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k)).trans hH
  refine ⟨h₂, ?_, ?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)).trans h₂
  · exact hb.trans ((le_mul_of_one_le_left (Real.log_natCast_nonneg k) hk').trans h₂)

end Consecutive.Fibre
