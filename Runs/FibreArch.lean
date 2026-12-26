module

public import Runs.FibreHeight
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Roots, Taylor polynomials and uniform logarithmic bounds on a fibre

The estimates for the integral representative, the Taylor polynomial at
each complex root and the value there all have the same upper bound.
-/

@[expose] public section

namespace Consecutive.Fibre

open Polynomial Real

lemma norm_ascPochhammer_ge {m : ℕ} {x : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i < m, r ≤ ‖x + i‖) :
    r ^ m ≤ ‖(ascPochhammer ℂ m).eval x‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ascPochhammer_succ_eval, norm_mul]
    exact mul_le_mul (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h m (Nat.lt_succ_self m)) hr (norm_nonneg _)

/-- A root of the factorial equation has norm at most `d + R` whenever
the norm of the right hand side is at most `R^d`. -/
theorem norm_root_le {d : ℕ} {a : ℤ} {β : ℂ} {R : ℝ} (hd : 0 < d)
    (hroot : (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ))
    (hR : 0 ≤ R) (ha : ‖(d.factorial : ℂ) * (a : ℂ)‖ ≤ R ^ d) :
    ‖β‖ ≤ d + R := by
  by_contra! h
  have hlt : R < ‖β‖ - d := by linarith
  have hpow := pow_lt_pow_left₀ hlt hR hd.ne'
  apply hpow.not_ge
  apply le_trans _ ha
  rw [← hroot]
  apply norm_ascPochhammer_ge (hR.trans hlt.le)
  intro i hi
  have hi' : 1 + (i : ℝ) ≤ d := by exact_mod_cast (show 1 + i ≤ d by omega)
  have h₁ := norm_sub_le (β + 1 + (i : ℂ)) (1 + i)
  rw [add_assoc, add_sub_cancel_right] at h₁
  have h₂ := norm_add_le (1 : ℂ) (i : ℂ)
  rw [norm_one, Complex.norm_natCast] at h₂
  rw [add_assoc]
  linarith

theorem norm_root_le_mul {d : ℕ} {a : ℤ} {β : ℂ} {A : ℝ} (hd : 0 < d)
    (hroot : (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ))
    (hA : 1 ≤ A) (ha : ‖a‖ ≤ A ^ d) :
    ‖β‖ ≤ 2 * d * A := by
  have hA₀ := zero_le_one.trans hA
  apply (norm_root_le hd hroot (by positivity) (factorial_mul_norm_le ha)).trans
  linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) d) hA]

/-- Sum of all absolute Taylor coefficients at a shifted complex root. -/
theorem coeffNorm_normalized_taylor_le {d : ℕ} {a : ℤ} {β : ℂ} {A : ℝ}
    (hd : 0 < d)
    (hroot : (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ))
    (hA : 1 ≤ A) (ha : ‖a‖ ≤ A ^ d) (N m : ℕ) (v : ℤ) :
    coeffNorm (normalized d N (C (β + v) + X) m) ≤
      (clearing d N : ℝ) * exp (2 * d + ‖v‖ + m) * A ^ m := by
  have hA₀ := zero_le_one.trans hA
  unfold normalized
  split
  next hm =>
    subst m
    rw [coeffNorm_one, pow_zero, mul_one]
    exact one_le_clearing_exp _ _ (by positivity)
  next =>
    apply factorial_bound_to_exp (by positivity) (by positivity) hA₀
    rw [← Complex.norm_natCast m.factorial, ← coeffNorm_C_mul, C_eq_natCast,
      mul_left_comm, add_comm (C _), factorial_mul_multichoose_poly,
      ← C_eq_natCast, coeffNorm_C_mul, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply coeffNorm_rising_le (by positivity)
    intro i hi
    have hi' : 1 + (i : ℝ) ≤ m := by exact_mod_cast (show 1 + i ≤ m by omega)
    have h₁ := norm_add_le (β + (v : ℂ)) (i : ℂ)
    have h₂ := norm_add_le β (v : ℂ)
    rw [Complex.norm_natCast] at h₁
    rw [Complex.norm_intCast, ← Int.norm_eq_abs] at h₂
    have h₃ := le_mul_of_one_le_right (show 0 ≤ ‖v‖ + m by positivity) hA
    linarith [norm_root_le_mul hd hroot hA ha]

theorem norm_coeff_le_coeffNorm {R : Type*} [NormedRing R] (p : R[X]) (h : ℕ) :
    ‖p.coeff h‖ ≤ coeffNorm p := by
  let n := max h p.natDegree + 1
  have hp : p.natDegree < n := Nat.lt_succ_of_le (le_max_right _ _)
  rw [coeffNorm_eq_sum hp]
  exact Finset.single_le_sum (f := fun i => ‖p.coeff i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr (show h < n from Nat.lt_succ_of_le (le_max_left _ _)))

theorem norm_normalized_le_coeffNorm (d N m : ℕ) (x : ℂ) :
    ‖normalized d N x m‖ ≤ coeffNorm (normalized d N (C x + X) m) := by
  have h := norm_coeff_le_coeffNorm (normalized d N (C x + X) m) 0
  rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, map_normalized, coe_evalRingHom,
    eval_add, eval_C, eval_X, add_zero] at h
  exact h

/-- A nonnegative real scale realizing the parameter `A` in both coefficient
bounds, including the case `a = 0`. -/
lemma exp_scale_spec {d : ℕ} (hd : 0 < d) (a : ℤ) :
    1 ≤ exp (log⁺ ‖a‖ / d) ∧ ‖a‖ ≤ exp (log⁺ ‖a‖ / d) ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · exact Real.one_le_exp (div_nonneg Real.posLog_nonneg hd'.le)
  · rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hd'.ne',
      Real.posLog_eq_log_max_one (norm_nonneg _), Real.exp_log (by positivity)]
    exact le_max_right _ _

/-- Convert the common exponential bound to the log-plus convention. -/
lemma log_bound_of_exp_bound {d N m : ℕ} {x Y : ℝ} {a : ℤ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (h : x ≤ (clearing d N : ℝ) * exp Y * exp (log⁺ ‖a‖ / d) ^ m) :
    log⁺ x ≤ log (clearing d N : ℝ) + Y + (m : ℝ) / d * log⁺ ‖a‖ := by
  have hc : 0 < (clearing d N : ℝ) := by exact_mod_cast clearing_pos d N
  have he : 1 ≤ exp (log⁺ ‖a‖ / d) := Real.one_le_exp (div_nonneg Real.posLog_nonneg
    (Nat.cast_nonneg d))
  have hu := one_le_mul_of_one_le_of_one_le (one_le_clearing_exp d N hY) (one_le_pow₀ he (n := m))
  rw [Real.posLog_eq_log_max_one hx]
  apply (Real.log_le_log (by positivity) (max_le hu h)).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hc.ne' (by positivity),
    Real.log_pow, Real.log_exp, Real.log_exp]
  exact le_of_eq (by ring)

/-- Common bound for the integral remainder and all Taylor coefficients,
uniform over all complex roots of the defining equation. -/
theorem simultaneous_log_bounds {d N m : ℕ} (hd : 0 < d) (hm : m ≤ N) (a v : ℤ) :
    let B := log (clearing d N : ℝ) + (2 * d + ‖v‖ + m) + (m : ℝ) / d * log⁺ ‖a‖
    (∃ r : ℤ[X], r.natDegree < d ∧
      r.map (algebraMap ℤ ℚ) =
        normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a ∧
      log⁺ (coeffNorm r) ≤ B) ∧
    ∀ β : ℂ, (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ) →
      log⁺ (coeffNorm (normalized d N (C (β + v) + X) m)) ≤ B ∧
      log⁺ ‖normalized d N (β + v) m‖ ≤ B := by
  obtain ⟨hA, ha⟩ := exp_scale_spec hd a
  obtain ⟨r, hr, he, hbound⟩ := integral_remainder_bound hd hm hA ha v
  refine ⟨⟨r, hr, he, log_bound_of_exp_bound (coeffNorm_nonneg _) (by positivity) hbound⟩, ?_⟩
  intro β hβ
  have ht := coeffNorm_normalized_taylor_le hd hβ hA ha N m v
  exact ⟨log_bound_of_exp_bound (coeffNorm_nonneg _) (by positivity) ht,
    log_bound_of_exp_bound (norm_nonneg _) (by positivity)
      ((norm_normalized_le_coeffNorm _ _ _ _).trans ht)⟩

end Consecutive.Fibre
