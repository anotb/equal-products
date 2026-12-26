module

public import Runs.EndpointScale

@[expose] public section

noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

variable {k U t i j : ℕ} {C A T δ H ξ Z β : ℝ}

theorem cost_calibration (hk : 1 ≤ (k:ℝ)) (hβ : 0 < β)
    (hlo : 1 + Real.log 16 + 2/β ≤ (k:ℝ)^(β/2)) :
    1 + Real.log ((16*k:ℕ):ℝ) ≤ (k:ℝ)^β := by
  have hk₀ : 0 < (k:ℝ) := by linarith
  have ht : 1 ≤ (k:ℝ)^(β/2) := Real.one_le_rpow hk (by positivity)
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk₀ (β/2))
  rw [Real.log_rpow hk₀] at h
  have hh : Real.log k ≤ (2/β)*(k:ℝ)^(β/2) := by
    field_simp
    linarith
  have hr : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have h' := mul_le_mul_of_nonneg_right hlo (by positivity : 0 ≤ (k:ℝ)^(β/2))
  rw [← Real.rpow_add hk₀, show β/2+β/2 = β by ring] at h'
  push_cast
  rw [Real.log_mul (by norm_num) hk₀.ne']
  nlinarith only [hh, h', mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 1 + Real.log 16)]

theorem tau_calibration (hk : 1 ≤ (k:ℝ)) (hβ : 0 < β) {D : ℝ} (hD : 1 ≤ D)
    (hd : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ D * (n:ℝ)^(β/2))
    (hlo : D * (16:ℝ)^(β/2) ≤ (k:ℝ)^(β/2)) :
    ∀ d ∈ Ioc 0 (16*k), (d.divisors.card:ℝ) ≤ (k:ℝ)^β := by
  have hk₀ : 0 < (k:ℝ) := by linarith
  intro d hd'
  obtain ⟨hd₀,hd₁⟩ := mem_Ioc.mp hd'
  have h : (d:ℝ) ≤ 16*k := by exact_mod_cast hd₁
  refine (hd d hd₀).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h
    (by positivity : 0 ≤ β/2)) (by linarith : 0 ≤ D)).trans ?_
  rw [Real.mul_rpow (by norm_num) hk₀.le, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hlo (by positivity)).trans ?_
  rw [← Real.rpow_add hk₀, show β/2+β/2 = β by ring]

theorem cut_calibration (hk : 1 ≤ (k:ℝ)) (hβ : β ≤ 1/128)
    (hl : (U:ℝ) ≤ (k:ℝ)^((1:ℝ)/4)) (hu : (k:ℝ)^((1:ℝ)/4) ≤ (U:ℝ)+1)
    (hb : 16 ≤ (k:ℝ)^((1:ℝ)/8)) :
    ((k:ℝ)^β)^12 ≤ U ∧ (U:ℝ) * ((k:ℝ)^β)^2 ≤ k := by
  have hk₀ : 0 < (k:ℝ) := by linarith
  constructor
  · rw [← Real.rpow_mul_natCast hk₀.le]
    have h : ((k:ℝ)^((1:ℝ)/8))^2 = (k:ℝ)^((1:ℝ)/4) := by
      rw [← Real.rpow_mul_natCast hk₀.le]
      norm_num
    refine (Real.rpow_le_rpow_of_exponent_le hk (by norm_num; linarith :
      β * ((12:ℕ):ℝ) ≤ 1/8)).trans ?_
    nlinarith only [h, hu, hb]
  · refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ ((k:ℝ)^β)^2)).trans ?_
    rw [← Real.rpow_mul_natCast hk₀.le, ← Real.rpow_add hk₀]
    exact Real.rpow_le_self_of_one_le hk (by norm_num; linarith)

theorem absorb_calibration (hδ : 0 < δ) (hk : 1 ≤ (k:ℝ)) (hβ : β ≤ δ/128) (ha : A ≤ (k:ℝ)^β) :
    A * ((k:ℝ)^β)^12 ≤ ((k:ℝ)^((1:ℝ)/8))^δ := by
  have hk₀ : 0 < (k:ℝ) := by linarith
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast hk₀.le, ← Real.rpow_add hk₀, ← Real.rpow_mul hk₀.le]
  exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num; linarith)

theorem eventually_pow (r : ℝ) (hr : 0 < r) (A : ℝ) :
    ∀ᶠ k : ℕ in atTop, A ≤ (k:ℝ)^r :=
  ((tendsto_rpow_atTop hr).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop A)

/-- For all large k there is a single cutoff and a growing savings parameter,
uniform in both convolution sums and in the original frequency. -/
theorem ready (hin : IntegerLaw) (hc : 2 ≤ C) (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∃ U : ℕ, ∃ H : ℝ, M ≤ H ∧
      ∀ ξ : ℝ, (k:ℝ)^((99:ℝ)/50) ≤ |ξ| → |ξ| ≤ (k:ℝ)^C → Good k U H ξ := by
  obtain ⟨A, δ, _, hδ, h⟩ := hin (8*C) (by linarith)
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  let β := min ((1:ℝ)/128) (δ/128)
  have hb : 0 < β := by unfold β; positivity
  obtain ⟨D,hD,hd⟩ := divisor_cost (β/2) (by positivity)
  filter_upwards [eventually_ge_atTop 1,
    eventually_pow β hb M, eventually_pow β hb A,
    eventually_pow (β/2) (by positivity) (1 + Real.log 16 + 2/β),
    eventually_pow (β/2) (by positivity) (D * (16:ℝ)^(β/2)),
    eventually_pow (1/8) (by norm_num) T, eventually_pow (1/8) (by norm_num) 16,
    eventually_pow (1/16-1/50) (by norm_num) ((8:ℝ)^((3:ℝ)/2))] with
      k hk hM hA hlog htau hT' hm hpow
  let U := Nat.floor ((k:ℝ)^((1:ℝ)/4))
  have hU₁ : (U:ℝ) ≤ (k:ℝ)^((1:ℝ)/4) := Nat.floor_le (by positivity)
  have hU₂ : (k:ℝ)^((1:ℝ)/4) ≤ (U:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hh : 1 ≤ (k:ℝ)^β := Real.one_le_rpow hk' hb.le
  have hcut := cut_calibration hk' (show β ≤ 1/128 from min_le_left _ _) hU₁ hU₂ hm
  have hA' := absorb_calibration hδ hk' (min_le_right _ _) hA
  refine ⟨U, (k:ℝ)^β, hM, ?_⟩
  intro ξ hξ hξ'
  refine ⟨hk, hh, hcut.1, hcut.2, cost_calibration hk' hb hlog,
    tau_calibration hk' hb hD hd htau, ?_, ?_⟩
  · intro t ht ht'
    have ht₁ : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    refine fit_shell hT hc hδ hk' ht (by linarith) hT' hA'
      (lower_typeI hk' hU₁ ht ht') hpow hξ hξ' ?_ ?_
    · rw [abs_div, abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
    · rw [abs_div, abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
      exact div_le_self (abs_nonneg _) ht₁
  · intro i j hi hj hn ht
    have hff := pair_frequency (by omega : 0 < i) (by omega : 0 < j) hn ξ
    have ht' : 0 < max i j := by omega
    exact fit_shell hT hc hδ hk' ht' (by linarith) hT' hA'
      (lower_typeII hk' hU₂ hm ht' ht) hpow hξ hξ' hff.1 hff.2

end Consecutive.Endpoint

end
