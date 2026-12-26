module

public import Runs.FibreNorm
public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# An elementary estimate for the reduced binomial polynomials

Let `P_j = (X+1)⋯(X+j)` and give it weight `T^j`. Multiplying by
`X+c` yields `P_{j+1} + (c−j−1) P_j`. At the top index replace
`P_d` by `d!a`. The hypotheses `d ≤ T` and `|d!a| ≤ T^d` ensure
the weights dominate the coefficient sums of the basis polynomials
and the cost of this last replacement. This avoids interpolation at
the roots, and works for repeated roots.
-/

@[expose] public section

namespace Consecutive.Fibre

open Polynomial

/-- Multiplication by one more shifted linear factor in the rising basis. -/
theorem rising_mul_step {R : Type*} [CommRing R] (x : R) (j m : ℕ) :
    rising 1 j * rising x (m + 1) =
      rising 1 (j + 1) * rising x m +
        C (x + m - (1 + j)) * (rising 1 j * rising x m) := by
  rw [rising_succ x m, rising_succ 1 j, map_sub]
  ring

theorem C_mul_modByMonic {R : Type*} [CommRing R] (c : R) (p q : R[X]) :
    (C c * p) %ₘ q = C c * (p %ₘ q) := by
  rw [← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]

theorem rising_top_modByMonic {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (hd : 0 < d) (a : ℤ) (p : R[X]) :
    (rising 1 d * p) %ₘ fibrePolynomial R d a =
      C ((d.factorial : R) * (a : R)) * (p %ₘ fibrePolynomial R d a) := by
  have h : rising (1 : R) d = fibrePolynomial R d a + C ((d.factorial : R) * (a : R)) := by
    rw [fibrePolynomial_eq_rising, sub_add_cancel]
  rw [h, add_mul, add_modByMonic, self_mul_modByMonic (monic_fibrePolynomial R hd a),
    zero_add, C_mul_modByMonic]

/-- Simultaneous bound for all starting indices in the rising basis. -/
theorem coeffNorm_rising_mul_modByMonic_le {d m : ℕ} {a : ℤ} {x : ℂ} {T H : ℝ}
    (hd : 0 < d) (hT : (d : ℝ) ≤ T) (hH : 0 ≤ H)
    (ha : ‖(d.factorial : ℂ) * (a : ℂ)‖ ≤ T ^ d)
    (hc : ∀ i < m, ∀ j < d, T + ‖x + i - (1 + j)‖ ≤ H)
    {j : ℕ} (hj : j < d) :
    coeffNorm ((rising 1 j * rising x m) %ₘ fibrePolynomial ℂ d a) ≤ T ^ j * H ^ m := by
  have hT₀ : 0 ≤ T := (Nat.cast_nonneg _).trans hT
  induction m generalizing j with
  | zero =>
    rw [rising_zero, mul_one, pow_zero, mul_one,
      (modByMonic_eq_self_iff (monic_fibrePolynomial ℂ hd a)).mpr]
    · apply coeffNorm_rising_le hT₀
      intro i hi
      apply (add_le_add_right (norm_add_le (1 : ℂ) (i : ℂ)) _).trans
      rw [norm_one, Complex.norm_natCast]
      have hi' : i + 2 ≤ d := by omega
      have hc' : (i : ℝ) + 2 ≤ d := by exact_mod_cast hi'
      linarith
    · apply degree_lt_degree
      rw [natDegree_rising, natDegree_fibrePolynomial]
      exact hj
  | succ m ih =>
    have ih' := @ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have hnext :
        coeffNorm ((rising 1 (j + 1) * rising x m) %ₘ fibrePolynomial ℂ d a) ≤
          T ^ (j + 1) * H ^ m := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with he | hlt
      · change j + 1 = d at he
        rw [he, rising_top_modByMonic hd, coeffNorm_C_mul]
        have h0 := ih' hd
        rw [rising_zero, one_mul, pow_zero, one_mul] at h0
        exact mul_le_mul ha h0 (coeffNorm_nonneg _) (pow_nonneg hT₀ _)
      · exact ih' hlt
    rw [rising_mul_step, add_modByMonic, C_mul_modByMonic]
    apply (coeffNorm_add_le _ _).trans
    rw [coeffNorm_C_mul]
    apply (add_le_add hnext (mul_le_mul_of_nonneg_left (ih' hj) (norm_nonneg _))).trans
    calc
      _ = (T + ‖x + m - (1 + j)‖) * (T ^ j * H ^ m) := by ring
      _ ≤ H * (T ^ j * H ^ m) :=
        mul_le_mul_of_nonneg_right (hc m (Nat.lt_succ_self m) j hj) (by positivity)
      _ = T ^ j * H ^ (m + 1) := by ring

/-- The wraparound factor `d!a` has the required bound at weight `d A`. -/
lemma factorial_mul_norm_le {d : ℕ} {a : ℤ} {A : ℝ} (ha : ‖a‖ ≤ A ^ d) :
    ‖(d.factorial : ℂ) * (a : ℂ)‖ ≤ ((d : ℝ) * A) ^ d := by
  rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast, mul_pow]
  rw [Int.norm_eq_abs] at ha
  exact mul_le_mul (by exact_mod_cast Nat.factorial_le_pow d) ha (abs_nonneg _) (by positivity)

/-- Finite bound for the unnormalized remainder. -/
theorem coeffNorm_rising_modByMonic_le {d : ℕ} {a : ℤ} {A : ℝ}
    (hd : 0 < d) (hA : 1 ≤ A) (ha : ‖a‖ ≤ A ^ d) (x : ℂ) (m : ℕ) :
    coeffNorm (rising x m %ₘ fibrePolynomial ℂ d a) ≤
      ((2 * d + ‖x‖ + m) * A) ^ m := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hT : (d : ℝ) ≤ d * A := le_mul_of_one_le_right (by positivity) hA
  have h :=
    coeffNorm_rising_mul_modByMonic_le (m := m) (x := x)
      (H := (2 * d + ‖x‖ + m) * A) hd hT (by positivity) (factorial_mul_norm_le ha)
  have hc : ∀ i < m, ∀ j < d,
      (d : ℝ) * A + ‖x + i - (1 + j)‖ ≤ (2 * d + ‖x‖ + m) * A := by
    intro i hi j hj
    have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi.le
    have hj' : 1 + (j : ℝ) ≤ d := by exact_mod_cast (show 1 + j ≤ d by omega)
    have h₁ := norm_sub_le (x + (i : ℂ)) (1 + (j : ℂ))
    have h₂ := norm_add_le (1 : ℂ) (j : ℂ)
    have h₃ := norm_add_le x (i : ℂ)
    rw [norm_one, Complex.norm_natCast] at h₂
    rw [Complex.norm_natCast] at h₃
    have h₄ := le_mul_of_one_le_right
      (show 0 ≤ (d : ℝ) + ‖x‖ + m by positivity) hA
    linarith
  simpa only [rising_zero, one_mul, pow_zero] using h hc hd


/-- Passing from a factorial-times bound to the corresponding exponential bound. -/
lemma factorial_bound_to_exp {m : ℕ} {x B Y A : ℝ}
    (hB : 0 ≤ B) (hY : 0 ≤ Y) (hA : 0 ≤ A)
    (h : (m.factorial : ℝ) * x ≤ B * (Y * A) ^ m) :
    x ≤ B * Real.exp Y * A ^ m := by
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have he := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp Y hY m)
  apply (mul_le_mul_iff_right₀ hf).mp
  apply h.trans
  rw [mul_pow]
  calc
    _ ≤ B * (Real.exp Y * m.factorial * A ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (pow_nonneg hA _)) hB
    _ = _ := by ring

theorem one_le_clearing_exp (d N : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    1 ≤ (clearing d N : ℝ) * Real.exp Y := by
  have h₁ : 1 ≤ (clearing d N : ℝ) := by exact_mod_cast clearing_pos d N
  exact one_le_mul_of_one_le_of_one_le h₁ (Real.one_le_exp hY)

/-- A bound for the degree-`<d` remainder at arbitrary complex shifts. -/
theorem coeffNorm_normalized_modByMonic_le {d : ℕ} {a : ℤ} {A : ℝ}
    (hd : 0 < d) (hA : 1 ≤ A) (ha : ‖a‖ ≤ A ^ d) (N : ℕ) (x : ℂ) (m : ℕ) :
    coeffNorm (normalized d N (X + C x) m %ₘ fibrePolynomial ℂ d a) ≤
      (clearing d N : ℝ) * Real.exp (2 * d + ‖x‖ + m) * A ^ m := by
  unfold normalized
  split
  next h =>
    subst m
    have hdeg : (1 : ℂ[X]).degree < (fibrePolynomial ℂ d a).degree := by
      apply degree_lt_degree
      rw [natDegree_one, natDegree_fibrePolynomial]
      exact hd
    rw [(modByMonic_eq_self_iff (monic_fibrePolynomial ℂ hd a)).mpr hdeg,
      coeffNorm_one, pow_zero, mul_one]
    exact one_le_clearing_exp _ _ (by positivity)
  next =>
    apply factorial_bound_to_exp (by positivity) (by positivity) (zero_le_one.trans hA)
    rw [← Complex.norm_natCast m.factorial, ← coeffNorm_C_mul, ← C_mul_modByMonic,
      C_eq_natCast, mul_left_comm, factorial_mul_multichoose_poly, ← C_eq_natCast,
      C_mul_modByMonic, coeffNorm_C_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (coeffNorm_rising_modByMonic_le hd hA ha x m)
      (by positivity)

/-- Simultaneous integrality, degree and coefficient-sum bounds for the
representative over `ℤ`. Set `A = exp(log⁺ |a| / d)` to recover the term
`(m/d) log⁺ |a|` in the logarithmic estimate. -/
theorem integral_remainder_bound {d N m : ℕ} {a : ℤ} {A : ℝ}
    (hd : 0 < d) (hm : m ≤ N) (hA : 1 ≤ A) (ha : ‖a‖ ≤ A ^ d) (v : ℤ) :
    ∃ r : ℤ[X], r.natDegree < d ∧
      r.map (algebraMap ℤ ℚ) =
        normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a ∧
      coeffNorm r ≤ (clearing d N : ℝ) * Real.exp (2 * d + ‖v‖ + m) * A ^ m := by
  obtain ⟨r, hr, he⟩ := integral_remainder hd hm a v
  refine ⟨r, hr, he, ?_⟩
  have h := congrArg (Polynomial.map (algebraMap ℚ ℂ)) he
  rw [map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ,
    map_modByMonic _ (monic_fibrePolynomial ℚ hd a), map_fibrePolynomial] at h
  have he' : (normalized d N (X + (v : ℚ[X])) m).map (algebraMap ℚ ℂ) =
      normalized d N (X + C (v : ℂ)) m := by
    change (mapRingHom (algebraMap ℚ ℂ)) _ = _
    rw [map_normalized, coe_mapRingHom, Polynomial.map_add, map_X, Polynomial.map_intCast,
      C_eq_intCast]
  rw [he'] at h
  rw [← coeffNorm_map_int, h]
  simpa only [Complex.norm_intCast, Int.norm_eq_abs] using
    coeffNorm_normalized_modByMonic_le hd hA ha N (v : ℂ) m

end Consecutive.Fibre
