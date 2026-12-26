module

public import Runs.FinalBasic

@[expose] public section

/-! # How close the two lengths must be

Equal products force a logarithmic bound on the length discrepancy.
Using just the prime 2 removes a dependence on the radical estimate
in the polynomial-height regime.
-/

namespace Consecutive.Final

open Ratio Filter Real Finset

variable {a b x k y l : ℕ}

/-- Factor out the factorial on each side. -/
theorem length_factorial_dvd (hlk : l ≤ k) (eq : a * P x k = b * P y l) :
    (k-l).factorial ∣ b * (y+l).choose l := by
  apply (Nat.mul_dvd_mul_iff_left (Nat.factorial_pos l)).mp
  have h₁ := (Nat.factorial_mul_factorial_dvd_factorial hlk).trans (factorial_dvd_P x k)
  have h₂ : l.factorial * (k-l).factorial ∣ b * P y l :=
    eq ▸ dvd_mul_of_dvd_right h₁ a
  rwa [P_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose, mul_left_comm] at h₂

/-- A possible mismatch of d terms requires exponential height in d. -/
theorem two_pow_length_gap (hb : 0 < b) (hl : 0 < l) (hlk : l ≤ k)
    (eq : a * P x k = b * P y l) :
    2 ^ ((k-l)/2) ≤ b * (y+l) := by
  have h := length_factorial_dvd hlk eq
  have hc := Nat.choose_pos (Nat.le_add_left l y)
  have hf := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.mul_pos hb hc).ne').mpr h 2
  rw [Nat.factorization_mul hb.ne' hc.ne', Finsupp.add_apply] at hf
  have hp := (div_le_factorization_factorial _ Nat.prime_two).trans hf
  have hb' : 2 ^ b.factorization 2 ≤ b := Nat.le_of_dvd hb
    ((Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mpr le_rfl)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hp).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hb' (Nat.pow_factorization_choose_le (by omega))

theorem log_length_gap (hb : 0 < b) (hl : 0 < l) (hlk : l ≤ k)
    (eq : a * P x k = b * P y l) :
    (k - (l : ℝ)) * log 2 ≤ 2 * (log b + log ↑(y+l)) + log 2 := by
  have h := log_mono_nat (two_pow_length_gap hb hl hlk eq)
  rw [log_nat_pow, Nat.cast_ofNat, log_nat_mul hb (by omega)] at h
  have h' : (k : ℝ) ≤ l + 2 * (((k-l)/2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show k ≤ l + 2 * ((k-l)/2) + 1 by omega)
  linarith only [h, mul_le_mul_of_nonneg_right h' (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

private theorem log_ratio_lower {z n N : ℕ} (hz : 0 < z) (hzn : z ≤ n) (hnN : n ≤ N) :
    (n : ℝ) - z ≤ N * (log n - log z) := by
  have hn : 0 < n := hz.trans_le hzn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have h := Real.log_le_sub_one_of_pos (div_pos hz' hn')
  rw [log_div hz'.ne' hn'.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_right h hn'.le
  rw [sub_mul _ 1, div_mul_cancel₀ _ hn'.ne', one_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnN)
    (sub_nonneg.mpr (log_mono_nat hzn))
  linarith only [h₁,h₂]

private theorem sum_Icc_doubled (l : ℕ) :
    (∑ i ∈ Icc 1 l, (i : ℝ))*2 = (l : ℝ)*(l+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_Icc_succ_top (by omega), add_mul, ih, Nat.cast_succ]
    ring

theorem log_P_lower_refined {z : ℕ} (hz : 0 < z) (hzy : z ≤ y) (l : ℕ) :
    (l : ℝ) * (y + (l : ℝ) - z) ≤ 2 * (y + (l : ℝ)) * (log (P y l) - l * log z) := by
  have h (i : ℕ) (hi : i ∈ Icc 1 l) :
      (y : ℝ) + i - z ≤ (y + (l : ℝ)) * (log ↑(y+i) - log z) := by
    have h₁ := log_ratio_lower (n := y+i) (N := y+l) hz (by omega)
      (Nat.add_le_add_left (mem_Icc.mp hi).2 _)
    simpa only [Nat.cast_add] using h₁
  have h₂ := sum_le_sum h
  have hc : #(Icc 1 l) = l := by simp
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const, sum_const,
    hc, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at h₂
  have hp : log ↑(P y l) = ∑ i ∈ Icc 1 l, log ↑(y+i) := by
    rw [P, Nat.cast_prod, log_prod]
    intro i hi
    have hi' := (mem_Icc.mp hi).1
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [hp]
  linarith only [h₂, sum_Icc_doubled l, Nat.cast_nonneg (α := ℝ) l,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hzy) (Nat.cast_nonneg (α := ℝ) l)]

/-- A lower bound for the endpoint gap, including adjacent blocks.
It gives l² ≤ 2 (y+l) ((k-l) log(x+k) + log a). -/
theorem endpoint_gap (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hxy : x+k ≤ y) (eq : a * P x k = b * P y l) :
    l * (y + (l : ℝ) - (x + (k : ℝ))) ≤
    2 * (y + (l : ℝ)) * ((k - (l : ℝ)) * log ↑(x+k) + log a) := by
  have h := log_P_lower_refined (by omega : 0 < x+k) hxy l
  have h' : log (P y l) - l * log ↑(x+k) ≤ (k - (l : ℝ)) * log ↑(x+k) + log a := by
    linarith only [log_P_gap ha hb eq, log_P_le x k, log_nat_nonneg b]
  rw [← Nat.cast_add (R := ℝ) x k]
  exact h.trans (mul_le_mul_of_nonneg_left h' (by positivity))

end Consecutive.Final
