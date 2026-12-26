module

public import Runs.RatioCircle
public import Mathlib.NumberTheory.Chebyshev

/-! # Passing from von Mangoldt weights to primes

Chebyshev's elementary bounds suffice for the total weight in (4k,16k].
The contribution of powers of exponent at least two is negligible. -/

@[expose] public section

namespace Consecutive.Ratio.Circle

open Filter Finset Real Chebyshev
open ArithmeticFunction (vonMangoldt)
open Consecutive.Endpoint

def window (k : ℕ) : Finset ℕ := (Ioc (4*k) (16*k)).filter Nat.Prime

theorem window_mass (k : ℕ) :
    (∑ p ∈ window k, log p) = theta ↑(16*k : ℕ) - theta ↑(4*k : ℕ) := by
  rw [theta,theta,Nat.floor_natCast,Nat.floor_natCast,window,sum_filter,sum_filter,sum_filter,
    ← sum_Ioc_consecutive _ (show 0 ≤ 4*k by omega) (show 4*k ≤ 16*k by omega)]
  ring

theorem prime_power_error (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, psi ↑(16*k : ℕ) - theta ↑(16*k : ℕ) ≤ ε*k := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (16*C^2 / ε^2))] with k hk
  refine (hC _).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < ε^2)).mp hk)
    (Nat.cast_nonneg k)
  have h₂ : (C * √(16*k : ℝ))^2 ≤ (ε*k)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [h₁]
  exact le_of_sq_le_sq h₂ (by positivity)

theorem window_mass_lower : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ ∑ p ∈ window k, log p := by
  filter_upwards [prime_power_error 1 zero_lt_one,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (log 16))] with k he hk
  have h₁ := psi_ge (16*k)
  have h₂ := theta_le_log4_mul_x (Nat.cast_nonneg (4*k) : (0:ℝ) ≤ ↑(4*k : ℕ))
  have h₃ : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₄ : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat]
  have h₅ : log (16*(k:ℝ)+1) ≤ 2*k := by
    have hu := log_le_log (show 0 < 16*(k:ℝ)+1 by positivity)
      (show 16*(k:ℝ)+1 ≤ 16*(k+1:ℝ) by linarith)
    rw [log_mul (by positivity) (by positivity)] at hu
    linarith [log_le_sub_one_of_pos (show 0 < (k:ℝ)+1 by positivity)]
  rw [window_mass]
  rw [h₄] at h₂
  simp only [Nat.cast_mul,Nat.cast_ofNat] at he h₁ h₂ ⊢
  linarith only [he,h₁,h₂,h₅,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg k)]

theorem phase_div (ξ : ℝ) (n : ℕ) :
    phase (ξ/n) = Complex.exp (2 * Real.pi * Complex.I * ξ / n) := by
  rw [phase_exp]
  congr 1
  push_cast
  ring

private theorem prime_power_norm (k : ℕ) (ξ : ℝ) :
    ‖∑ n ∈ Ioc (4*k) (16*k) with ¬n.Prime, (vonMangoldt n : ℂ) * phase (ξ/n)‖ ≤
      psi ↑(16*k : ℕ) - theta ↑(16*k : ℕ) := by
  rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,phase_norm,mul_one,Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_left (by omega)))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem window_cancel (law : MangoldtLaw) (C : ℝ) (hC : 2 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ ξ : ℝ, (k:ℝ)^((99:ℝ)/50) ≤ |ξ| → |ξ| ≤ (k:ℝ)^C →
      ‖∑ p ∈ window k, (log p : ℂ) * phase (ξ/p)‖ ≤ ε*k := by
  filter_upwards [law C hC (ε/2) (by positivity), prime_power_error (ε/2) (by positivity)]
    with k hk he
  intro ξ hlo hhi
  have h₁ := hk ξ hlo hhi
  have h₂ := (prime_power_norm k ξ).trans he
  simp_rw [← phase_div] at h₁
  let F (n : ℕ) : ℂ := (vonMangoldt n : ℂ) * phase (ξ/n)
  have h₃ : (∑ p ∈ window k, (log p : ℂ) * phase (ξ/p)) =
      (∑ p ∈ Ioc (4*k) (16*k), F p) - ∑ p ∈ Ioc (4*k) (16*k) with ¬p.Prime, F p := by
    rw [← sum_filter_add_sum_filter_not (Ioc (4*k) (16*k)) Nat.Prime F, add_sub_cancel_right]
    apply sum_congr rfl
    intro p hp
    unfold F
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [h₃]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Consecutive.Ratio.Circle
