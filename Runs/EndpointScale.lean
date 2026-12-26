module

public import Runs.EndpointRange
public import Runs.EndpointDivisors
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

/-- Parameters sufficient for the finite Vaughan estimate. -/
structure Good (k U : ℕ) (H ξ : ℝ) : Prop where
  hk : 0 < k
  hH : 1 ≤ H
  hcut : H^12 ≤ (U:ℝ)
  hshort : (U:ℝ)*H^2 ≤ k
  hlog : 1 + Real.log ((16*k:ℕ):ℝ) ≤ H
  htau : ∀ d ∈ Ioc 0 (16*k), (d.divisors.card:ℝ) ≤ H
  hI : ∀ t : ℕ, 0 < t → t ≤ U*U → ShellBound k t H (ξ / t)
  hII : ∀ i j : ℕ, U < i → U < j → i ≠ j → (U+1) * max i j ≤ 16*k →
    ShellBound k (max i j) H (ξ / i - ξ / j)

variable {k U t i j : ℕ} {C A T δ H ξ Z : ℝ}

theorem lower_frequency (hk : 1 ≤ (k:ℝ)) (ht : 0 < t)
    (hξ : (k:ℝ)^((99:ℝ)/50) ≤ |ξ|)
    (hZ : |ξ|/((t:ℝ)^2) ≤ |Z|)
    (hW : (k:ℝ)^((1:ℝ)/8) ≤ (k:ℝ)/t)
    (hpow : (8:ℝ)^((3:ℝ)/2) ≤ (k:ℝ)^((1:ℝ)/16-1/50)) :
    (8 * ((k:ℝ)/t)) ^ ((3:ℝ)/2) ≤ |Z| := by
  have hk₁ : 0 < (k:ℝ) := by linarith
  have hk₂ : 0 < (k:ℝ) / t := by positivity
  have h := Real.rpow_le_rpow (by positivity) hW (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← Real.rpow_mul hk₁.le, show (1:ℝ)/8*(1/2) = 1/16 by norm_num] at h
  rw [Real.rpow_sub hk₁] at hpow
  have hc := (le_div_iff₀ (by positivity : 0 < (k:ℝ)^((1:ℝ)/50))).mp hpow
  have hc' := (mul_le_mul_of_nonneg_right (hc.trans h)
    (Real.rpow_nonneg hk₂.le ((3:ℝ)/2)))
  rw [← Real.rpow_add hk₂, show (1:ℝ)/2 + 3/2 = 2 by norm_num,
    Real.rpow_two] at hc'
  rw [Real.mul_rpow (by norm_num) hk₂.le]
  refine le_trans ?_ ((div_le_div_of_nonneg_right hξ (by positivity : 0 ≤ (t:ℝ)^2)).trans hZ)
  rw [show (99:ℝ)/50 = 2 - 1/50 by norm_num, Real.rpow_sub hk₁, Real.rpow_two]
  rw [div_pow] at hc'
  field_simp at hc' ⊢
  exact hc'

theorem pair_frequency (hi : 0 < i) (hj : 0 < j) (hne : i ≠ j) (ξ : ℝ) :
    |ξ|/((max i j:ℕ):ℝ)^2 ≤ |ξ/i - ξ/j| ∧ |ξ/i - ξ/j| ≤ |ξ| := by
  have h₁ : 1 ≤ |(j:ℝ)-i| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      exact (by linarith : 1 ≤ (j:ℝ)-i).trans (le_abs_self _)
    · have : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      exact (by linarith : 1 ≤ -((j:ℝ)-i)).trans (neg_le_abs _)
  have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have h₂ : |(j:ℝ)-i| ≤ (i:ℝ)*j := by
    rw [abs_le]
    constructor <;> nlinarith
  have h₃ : (i:ℝ) * j ≤ ((max i j:ℕ):ℝ)^2 := by
    rw [sq]
    gcongr <;> omega
  rw [show ξ/i - ξ/j = ξ*((j:ℝ)-i)/(i*j) by field_simp, abs_div, abs_mul,
    abs_of_pos (by positivity : 0 < (i:ℝ)*j)]
  exact ⟨(div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h₃).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) h₁) (by positivity)),
    (div_le_iff₀ (by positivity : 0 < (i:ℝ)*j)).mpr
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))⟩

theorem fit_shell (hd : OnDyad A δ T (8*C)) (hc : 2 ≤ C) (hδ : 0 < δ)
    (hk : 1 ≤ (k:ℝ)) (ht : 0 < t) (hh : 0 < H)
    (hT : T ≤ (k:ℝ)^((1:ℝ)/8)) (hA : A * H^12 ≤ ((k:ℝ)^((1:ℝ)/8))^δ)
    (hW : (k:ℝ)^((1:ℝ)/8) ≤ (k:ℝ)/t)
    (hpow : (8:ℝ)^((3:ℝ)/2) ≤ (k:ℝ)^((1:ℝ)/16-1/50))
    (hξ : (k:ℝ)^((99:ℝ)/50) ≤ |ξ|) (hξ' : |ξ| ≤ (k:ℝ)^C)
    (hZ : |ξ|/((t:ℝ)^2) ≤ |Z|) (hZ' : |Z| ≤ |ξ|) : ShellBound k t H Z := by
  have hk₀ : 0 < k := by exact_mod_cast (by linarith : 0 < (k:ℝ))
  refine shell_estimate hd (by linarith) hδ hk₀ ht hh (hT.trans hW)
    (hA.trans (Real.rpow_le_rpow (by positivity) hW hδ.le))
    (lower_frequency hk ht hξ hZ hW hpow) ?_
  refine (hZ'.trans hξ').trans ?_
  have h := Real.rpow_le_rpow (by positivity) hW (by linarith : 0 ≤ 8*C)
  rw [← Real.rpow_mul (Nat.cast_nonneg k), show (1:ℝ)/8*(8*C) = C by ring] at h
  exact h

theorem lower_typeI (hk : 1 ≤ (k:ℝ)) (hu : (U:ℝ) ≤ (k:ℝ)^((1:ℝ)/4))
    (ht : 0 < t) (ht' : t ≤ U*U) : (k:ℝ)^((1:ℝ)/8) ≤ (k:ℝ)/t := by
  rw [le_div_iff₀ (by positivity : 0 < (t:ℝ))]
  have h₁ : (t:ℝ) ≤ (U:ℝ)*U := by exact_mod_cast ht'
  have h₂ := mul_le_mul hu hu (Nat.cast_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity)).trans ?_
  have hk' : 0 < (k:ℝ) := by linarith
  rw [← Real.rpow_add hk', ← Real.rpow_add hk']
  exact Real.rpow_le_self_of_one_le hk (by norm_num)

theorem lower_typeII (hk : 1 ≤ (k:ℝ)) (hu : (k:ℝ)^((1:ℝ)/4) ≤ (U:ℝ)+1)
    (hb : 16 ≤ (k:ℝ)^((1:ℝ)/8)) (ht : 0 < t) (ht' : (U+1)*t ≤ 16*k) :
    (k:ℝ)^((1:ℝ)/8) ≤ (k:ℝ)/t := by
  rw [le_div_iff₀ (by positivity : 0 < (t:ℝ))]
  have hk' : 0 < (k:ℝ) := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ (k:ℝ)^((1:ℝ)/8))
  rw [← Real.rpow_add hk', show (1:ℝ)/8+1/8 = 1/4 by norm_num] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (h₁.trans hu) (Nat.cast_nonneg t)
  have h₃ : ((U:ℝ)+1)*t ≤ 16*k := by exact_mod_cast ht'
  linarith [h₂.trans h₃]

end Consecutive.Endpoint

end
