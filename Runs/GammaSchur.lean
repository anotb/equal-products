module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Infinite

/-! Schur's prime-divisor theorem for integer polynomials. -/

@[expose] public section
noncomputable section

namespace Consecutive.Gamma

open Polynomial

/-- A nonconstant integer polynomial takes a value divisible by a prime
larger than any prescribed threshold. The progression uses the factorial
of the threshold and a single nonzero constant term. -/
theorem schur (F : ℤ[X]) (hF : 0 < F.natDegree) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ ∃ x : ℤ, (p : ℤ) ∣ F.eval x := by
  let c := F.eval 0
  by_cases hc : c = 0
  · obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (N+1)
    exact ⟨p, hp, hp', 0, show (p : ℤ) ∣ c by rw [hc]; exact dvd_zero _⟩
  let a : ℤ := c * N.factorial
  have ha : a ≠ 0 := mul_ne_zero hc (by exact_mod_cast (Nat.factorial_pos N).ne')
  have h : ∃ k : ℤ, (F.eval (a*k))^2 ≠ c^2 := by
    by_contra! hn
    have hpoly : (F.comp (C a * X))^2 = C (c^2) := by
      apply Polynomial.funext
      intro x
      rw [eval_pow, eval_comp, eval_mul, eval_C, eval_X, eval_C, hn x]
    have he := congrArg natDegree hpoly
    rw [natDegree_pow, natDegree_comp, natDegree_C_mul ha, natDegree_X, natDegree_C] at he
    omega
  obtain ⟨k, hk⟩ := h
  have hd : a*k ∣ F.eval (a*k) - c := by
    simpa only [sub_zero] using sub_dvd_eval_sub (a*k) 0 F
  obtain ⟨w, hw⟩ := hd
  let u : ℤ := 1 + (N.factorial : ℤ) * k * w
  have he : F.eval (a*k) = c * u := by
    rw [sub_eq_iff_eq_add.mp hw]
    unfold a u
    ring
  have hu : u.natAbs ≠ 1 := by
    intro heq
    apply hk
    rw [he, mul_pow]
    rcases Int.natAbs_eq_iff.mp heq with h|h <;> simp [h]
  obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu
  have hdiv : (p : ℤ) ∣ u := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpu)
  refine ⟨p, ?_, hp, a*k, he.symm ▸ dvd_mul_of_dvd_right hdiv c⟩
  by_contra! hsmall
  have hd : (p : ℤ) ∣ N.factorial :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hsmall)
  have h1 : (p : ℤ) ∣ 1 := by
    simpa only [u, add_sub_cancel_right] using dvd_sub hdiv ((hd.mul_right k).mul_right w)
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using h1))

end Consecutive.Gamma
