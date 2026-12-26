module

public import Runs.FibreSeparate
public import Runs.FibreScale

/-!
# The primes excluded by the derivative

An integer estimate follows from the product recurrence and its
derivative. This gives a uniform negligible cost even when the ratio
of the logarithms of the endpoint and the interval length is unbounded.
-/

@[expose] public section

namespace Consecutive.Fibre

open Polynomial Real Filter

theorem eval_derivative_rising_succ (x : ℤ) (m : ℕ) :
    (rising (1 : ℤ) (m + 1)).derivative.eval x =
      (rising 1 m).eval x + (x + (1 + m)) * (rising 1 m).derivative.eval x := by
  rw [rising_succ, derivative_mul, derivative_add, derivative_X, derivative_C,
    add_zero, one_mul, eval_add, eval_mul, eval_add, eval_X, eval_C]

theorem eval_rising_pos {x : ℤ} (hx : 0 ≤ x) (m : ℕ) :
    0 < (rising 1 m).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rising_succ, eval_mul, eval_add, eval_X, eval_C]
    exact mul_pos (by positivity) ih

theorem eval_derivative_rising_pos {x : ℤ} {d : ℕ} (hx : 0 ≤ x) (hd : 0 < d) :
    0 < (rising 1 d).derivative.eval x := by
  induction d with
  | zero => exact False.elim ((lt_irrefl _) hd)
  | succ m ih =>
    rw [eval_derivative_rising_succ]
    apply add_pos_of_pos_of_nonneg (eval_rising_pos hx m)
    apply mul_nonneg (by positivity)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (ih hm).le

/-- A common bound `B` for all factors simultaneously controls the product
and its derivative. Multiplying the latter by `B` includes the case `m=0`. -/
theorem eval_rising_derivative_le_aux {x B : ℤ} {m : ℕ} (hx : 0 ≤ x) (hB : x + m ≤ B) :
    (rising 1 m).eval x ≤ B ^ m ∧
    (rising 1 m).derivative.eval x * B ≤ (m : ℤ) * B ^ m := by
  have hB₀ : 0 ≤ B := (show 0 ≤ x + (m : ℤ) by positivity).trans hB
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ : x + (1 + m) ≤ B := by omega
    have h₂ : 0 ≤ x + (1 + (m : ℤ)) := by positivity
    obtain ⟨hP, hD⟩ := ih (by omega)
    constructor
    · rw [rising_succ, eval_mul, eval_add, eval_X, eval_C, pow_succ']
      exact mul_le_mul h₁ hP (eval_rising_pos hx m).le hB₀
    · rw [eval_derivative_rising_succ, add_mul, mul_assoc]
      apply (add_le_add (mul_le_mul_of_nonneg_right hP hB₀)
        ((mul_le_mul_of_nonneg_left hD h₂).trans
          (mul_le_mul_of_nonneg_right h₁ (by positivity)))).trans
      rw [Nat.cast_succ, pow_succ]
      exact le_of_eq (by ring)

theorem eval_derivative_rising_le {x : ℤ} {d : ℕ} (hx : 0 ≤ x) (hd : 0 < d) :
    (rising 1 d).derivative.eval x ≤ (d : ℤ) * (x + d) ^ (d - 1) := by
  apply (mul_le_mul_iff_left₀ (show 0 < x + (d : ℤ) by positivity)).mp
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
  exact (eval_rising_derivative_le_aux hx le_rfl).2

theorem log_eval_derivative_le {x : ℤ} {d : ℕ} (hx : 0 ≤ x) (hd : 0 < d) :
    log (((rising 1 d).derivative.eval x : ℤ) : ℝ) ≤
      log d + ((d - 1 : ℕ) : ℝ) * log ((x : ℝ) + d) := by
  have h := Real.log_le_log (by exact_mod_cast eval_derivative_rising_pos hx hd)
    ((Int.cast_le (R := ℝ)).mpr (eval_derivative_rising_le hx hd))
  push_cast at h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
  exact h


/-- A simpler version suited to `d ≤ k ≤ x`. -/
theorem log_eval_derivative_le_mul {x : ℤ} {d : ℕ} (hx : 2 ≤ x) (hd : 0 < d)
    (hdx : (d : ℤ) ≤ x) :
    log (((rising 1 d).derivative.eval x : ℤ) : ℝ) ≤
      3 * d * log (x : ℝ) := by
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) < x := by linarith
  have hdx' : (d : ℝ) ≤ x := by exact_mod_cast hdx
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ := Real.log_le_log (by positivity) hdx'
  have h₂ := Real.log_le_log (show (0 : ℝ) < x + d by positivity)
    (show (x : ℝ) + d ≤ (x : ℝ) ^ 2 by nlinarith)
  rw [Real.log_pow, Nat.cast_ofNat] at h₂
  have h₃ := Real.log_nonneg (show (1 : ℝ) ≤ x by linarith)
  have h₄ : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  apply (log_eval_derivative_le (show 0 ≤ x by omega) hd).trans
  have h₅ := (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (d - 1))).trans
    (mul_le_mul_of_nonneg_right h₄ (by positivity))
  linarith [le_mul_of_one_le_left h₃ hd']

theorem eventually_log_eval_derivative_le {ε δ : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℤ, (k : ℤ) ≤ x →
      log (((rising 1 (fibreDegree ε k)).derivative.eval x : ℤ) : ℝ) ≤
        δ * k * log (x : ℝ) := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_fibreDegree_le hε (show 0 < δ / 3 by positivity)] with k hk hdδ
  intro x hx
  have hx' : 2 ≤ x := by omega
  obtain ⟨hd, hdk, _⟩ := fibreDegree_bounds hε.le hε'.le (show 1 ≤ k by omega)
  apply (log_eval_derivative_le_mul hx' hd (by omega)).trans
  apply mul_le_mul_of_nonneg_right (by linarith)
  exact Real.log_nonneg (by exact_mod_cast (show (1 : ℤ) ≤ x by omega))

end Consecutive.Fibre
