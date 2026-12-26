module

public import Runs.Fibre

/-!
# An elementary size bound for the common clearing factor

For `d ≤ N ≤ d²`, we compare the small-prime contribution to powers of
`lcmUpto d`. For the large primes, `N!` still supplies their entire
contribution after removing `⌊N/d⌋` copies of `d!`. This gives a finite
logarithmic estimate without partial summation.
-/

@[expose] public section

namespace Consecutive.Fibre

/-- The product of the factorials of equally sized blocks divides the
factorial of the total length. -/
lemma factorial_pow_dvd_factorial_mul (d q : ℕ) :
    d.factorial ^ q ∣ (q * d).factorial := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

/-- The base-`p` logarithm up to `N` costs at most three times that up to `d`. -/
lemma prime_log_le {p d N : ℕ} (hp : p.Prime) (hpd : p ≤ d)
    (hdN : d ≤ N) (hN : N ≤ d ^ 2) :
    Nat.log p N ≤ 3 * Nat.log p d := by
  have hpos := Nat.log_pos hp.one_lt hpd
  have hlt : N < p ^ ((Nat.log p d + 1) * 2) := by
    rw [pow_mul]
    exact hN.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self hp.one_lt d)
      (by decide))
  have h := Nat.log_lt_of_lt_pow ((hp.pos.trans_le hpd).trans_le hdN).ne' hlt
  omega

/-- A direct comparison with an integer whose logarithm can be estimated
using just Chebyshev's bound for `ψ(d)` and elementary factorial bounds. -/
theorem clearing_mul_factorial_dvd {d N : ℕ} (hdN : d ≤ N) (hN : N ≤ d ^ 2) :
    clearing d N * d.factorial ^ (N / d) ∣
      d.factorial * d.lcmUpto ^ (3 * (N / d)) * N.factorial := by
  have hd := Nat.factorial_ne_zero d
  have hNF := Nat.factorial_ne_zero N
  have hL := pow_ne_zero (3 * (N / d)) (Nat.lcmUpto_ne_zero d)
  have hF := pow_ne_zero (N / d) hd
  have hdiv : d.factorial ^ (N / d) ∣ N.factorial :=
    (factorial_pow_dvd_factorial_mul d _).trans
      (Nat.factorial_dvd_factorial (Nat.div_mul_le_self N d))
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero (clearing_ne_zero d N) hF)
    (mul_ne_zero (mul_ne_zero hd hL) hNF)).mp
  intro p hp
  rw [Nat.factorization_mul (clearing_ne_zero d N) hF,
    Nat.factorization_mul (mul_ne_zero hd hL) hNF,
    Nat.factorization_mul hd hL, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_pow d.lcmUpto, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_lcmUpto d hp]
  by_cases hpd : p ≤ d
  · apply Nat.add_le_add _ ((Nat.factorization_le_iff_dvd hF hNF).mpr hdiv p)
    rw [factorization_clearing hp (hpd.trans hdN) d, clearingExponent, ite_eq_left hpd]
    apply Nat.add_le_add_left
    rw [mul_assoc, mul_left_comm]
    exact Nat.mul_le_mul_left _ (prime_log_le hp hpd hdN hN)
  · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_factorial_eq_zero_of_lt (lt_of_not_ge hpd), mul_zero, add_zero]
    apply le_add_left
    by_cases hpN : p ≤ N
    · rw [factorization_clearing hp hpN d, clearingExponent, ite_eq_right hpd]
    · have hn := hp.coprime_iff_not_dvd.mp (coprime_clearing hp (lt_of_not_ge hpN) d)
      rw [Nat.factorization_eq_zero_of_not_dvd hn]
      exact Nat.zero_le _

open Real

lemma log_factorial_le (n : ℕ) :
    log (n.factorial : ℝ) ≤ n * log n := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
    (by exact_mod_cast Nat.factorial_le_pow n)

lemma le_log_factorial {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * log n - n ≤ log (n.factorial : ℝ) := by
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := Real.log_le_log (show 0 < (n : ℝ) ^ n / (n.factorial : ℝ) by positivity)
    (Real.pow_div_factorial_le_exp n (by positivity) n)
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp] at h
  linarith

lemma log_lcmUpto_le (d : ℕ) : log (d.lcmUpto : ℝ) ≤ 7 * d := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  apply (Chebyshev.psi_le_const_mul_self (by positivity)).trans
  have h₄ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- A uniform explicit estimate for the full clearing factor. The coefficient
of `N log(N/d)` is one. In particular it is independent of all auxiliary
parameters controlling the choice of the fibre degree. -/
theorem log_clearing_le {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) (hN : N ≤ d ^ 2) :
    log (clearing d N : ℝ) ≤
      2 * d * log d + 22 * N + N * log ((N : ℝ) / d) := by
  have hNpos := hd.trans_le hdN
  have hc : 0 < (clearing d N : ℝ) := by exact_mod_cast clearing_pos d N
  have hf : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hF : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hl : 0 < (d.lcmUpto : ℝ) := by exact_mod_cast Nat.lcmUpto_pos d
  have hu := Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos d) (Nat.pow_pos (Nat.lcmUpto_pos d)))
      (Nat.factorial_pos N)) (clearing_mul_factorial_dvd hdN hN)
  have hu' := (Nat.cast_le (α := ℝ)).mpr hu
  push_cast at hu'
  have hh := Real.log_le_log (by positivity) hu'
  rw [Real.log_mul hc.ne' (by positivity), Real.log_mul (by positivity) hF.ne',
    Real.log_mul hf.ne' (by positivity), Real.log_pow, Real.log_pow] at hh
  push_cast at hh
  have hq : ((N / d : ℕ) : ℝ) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have hq' : (N : ℝ) ≤ ((N / d : ℕ) : ℝ) * d + d := by
    exact_mod_cast (Nat.lt_div_mul_add (a := N) hd).le
  have h₁ := mul_le_mul_of_nonneg_left (le_log_factorial hd)
    (show (0 : ℝ) ≤ (N / d : ℕ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (log_lcmUpto_le d)
    (show (0 : ℝ) ≤ 3 * (↑(N / d : ℕ) : ℝ) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hq' (Real.log_natCast_nonneg d)
  rw [Real.log_div (by positivity) (by positivity)]
  linarith only [hh, hq, h₁, h₂, h₃, log_factorial_le d, log_factorial_le N]

end Consecutive.Fibre
