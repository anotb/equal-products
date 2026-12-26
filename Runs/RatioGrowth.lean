module

public import Runs.RatioIntegral
public import Runs.RatioPair
public import Mathlib.Analysis.Polynomial.Basic

/-! # Heights and square divisors at integer points -/

@[expose] public section

namespace Consecutive.Ratio.Transfer

open Polynomial Filter Real UniqueFactorizationMonoid
open scoped Topology

theorem real_value (P : ℤ[X]) (x : ℕ) :
    (value P x : ℝ) = |(P.map (algebraMap ℤ ℝ)).eval (x : ℝ)| := by
  rw [value, Nat.cast_natAbs, Int.cast_abs, eval_natCast_map]
  rfl

theorem value_tendsto {P : ℤ[X]} (h : 0 < P.natDegree) :
    Tendsto (fun n : ℕ => (value P n : ℝ)) atTop atTop := by
  have hd : 0 < (P.map (algebraMap ℤ ℝ)).degree := by
    rw [← natDegree_pos_iff_degree_pos,
      natDegree_map_eq_of_injective (algebraMap ℤ ℝ).injective_int]
    exact h
  simp_rw [real_value]
  exact (abs_tendsto_atTop _ hd).comp tendsto_natCast_atTop_atTop

theorem log_value_bounds {P : ℤ[X]} (hp : P ≠ 0) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, 0 < value P n ∧
      P.natDegree * log n - K ≤ log (value P n) ∧
      log (value P n) ≤ P.natDegree * log n + K := by
  let F := P.map (algebraMap ℤ ℝ)
  have h₁ : F.natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℤ ℝ).injective_int P
  have h₂ : F.leadingCoeff ≠ 0 := by
    rw [show F = _ from rfl, leadingCoeff_map_of_injective (algebraMap ℤ ℝ).injective_int]
    exact (map_ne_zero_iff _ (algebraMap ℤ ℝ).injective_int).mpr (leadingCoeff_ne_zero.mpr hp)
  have h₃ : F.degree = ((X : ℝ[X]) ^ P.natDegree).degree := by
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp h₂), h₁, degree_X_pow]
  have ht : Tendsto (fun n : ℕ => F.eval (n : ℝ) / (n : ℝ) ^ P.natDegree)
      atTop (𝓝 F.leadingCoeff) := by
    simpa only [Function.comp_def, leadingCoeff_X_pow, div_one, eval_pow, eval_X] using
      (div_tendsto_atTop_leadingCoeff_div_of_degree_eq F _ h₃).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  let K := |log F.leadingCoeff| + 1
  have hlow : -K < log F.leadingCoeff := by unfold K; linarith [neg_abs_le (log F.leadingCoeff)]
  have hhigh : log F.leadingCoeff < K := by unfold K; linarith [le_abs_self (log F.leadingCoeff)]
  refine ⟨K, ?_⟩
  filter_upwards [ht.eventually_ne h₂, (ht.log h₂).eventually_const_lt hlow,
    (ht.log h₂).eventually_lt_const hhigh, eventually_gt_atTop 0] with n hn hl hu hn'
  have he : F.eval (n : ℝ) ≠ 0 := fun h => hn (by rw [h, zero_div])
  have hd : (n : ℝ) ^ P.natDegree ≠ 0 := by positivity
  rw [log_div he hd, log_pow] at hl hu
  have he' : log (value P n) = log (F.eval (n : ℝ)) := by rw [real_value, log_abs]
  have hpos : 0 < value P n := Nat.cast_pos.mp (by rw [real_value]; exact abs_pos.mpr he)
  exact ⟨hpos, by linarith, by linarith⟩

private theorem lcm_sq_dvd {u v z : ℕ} (hu : 0 < u) (hv : 0 < v) (hz : 0 < z)
    (h₁ : u^2 ∣ z) (h₂ : v^2 ∣ z) : (Nat.lcm u v)^2 ∣ z := by
  have hu' := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hu.ne') hz.ne').mpr h₁
  have hv' := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hv.ne') hz.ne').mpr h₂
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (Nat.lcm_pos hu hv).ne') hz.ne').mp
  intro p
  specialize hu' p
  specialize hv' p
  rw [Nat.factorization_pow, Finsupp.smul_apply] at hu' hv' ⊢
  rw [Nat.factorization_lcm hu.ne' hv.ne', Finsupp.sup_apply]
  rcases le_total (u.factorization p) (v.factorization p) with h | h
  · rw [sup_eq_right.mpr h]
    exact hv'
  · rw [sup_eq_left.mpr h]
    exact hu'

/-- Two square divisors with bounded gcd give a lower bound on the excess
prime powers of z. Constants from clearing denominators are allowed. -/
theorem square_defect_lower {u v z c d D : ℕ} (hu : 0 < u) (hv : 0 < v) (hz : 0 < z)
    (hc : 0 < c) (hd : 0 < d) (h₁ : u^2 ∣ c*z) (h₂ : v^2 ∣ d*z) (hg : Nat.gcd u v ≤ D) :
    log u + log v ≤ defect z + log c + log d + log D := by
  have hn := Nat.mul_pos (Nat.mul_pos hc hd) hz
  have hl := Nat.lcm_pos hu hv
  have hl₂ := lcm_sq_dvd hu hv hn
    (h₁.trans (by rw [mul_comm c d, mul_assoc]; exact dvd_mul_left (c*z) d))
    (h₂.trans (by rw [mul_assoc]; exact dvd_mul_left (d*z) c))
  have h₃ := defect_mono hl₂ hn
  have h₄ : log (Nat.lcm u v) ≤ defect ((Nat.lcm u v)^2) := by
    rw [defect, log_nat_pow, radical_pow _ (by decide : (2:ℕ) ≠ 0), Nat.cast_ofNat]
    linarith [log_radical_le (Nat.lcm u v)]
  have h₅ := log_mono_nat (Nat.le_of_dvd (Nat.radical_pos _)
    (radical_dvd_radical (dvd_mul_left z (c*d)) hn.ne'))
  have h₆ := congrArg (fun n : ℕ => log n) (Nat.gcd_mul_lcm u v)
  change log ↑(u.gcd v * u.lcm v) = log ↑(u*v) at h₆
  rw [log_nat_mul (Nat.gcd_pos_of_pos_left _ hu) hl, log_nat_mul hu hv] at h₆
  unfold defect at h₃ h₄ ⊢
  rw [log_nat_mul (Nat.mul_pos hc hd) hz, log_nat_mul hc hd] at h₃
  linarith [log_mono_nat hg]

end Consecutive.Ratio.Transfer
