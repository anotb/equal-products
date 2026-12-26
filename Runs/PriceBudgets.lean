module

public import Runs.PriceScale

/-! Arithmetic limits at fixed transport scale. Only the full raw
dimension enters the price comparison. Polynomial growth in the
probe degree is enough regardless of its fixed exponent. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport Readout Filter

namespace Numeric

variable (P : ProbeParameters) (T : ℕ)

def Adequate (P : ProbeParameters) (T d : ℕ) : Prop :=
  16 + 8 * log (positions P.X) + 8 * positions P.X * log d ≤ P.σ.zeta * weight P T

theorem enough_eventually (d : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ D : ℕ, D ≤ T^d → Adequate P T D := by
  have hp := H_pos P
  have hz := P.σ.zeta_pos
  let k := positions P.X
  have hk : 0 < k := Nat.ceil_pos.mpr (Real.exp_pos _)
  change ∀ᶠ T : ℕ in atTop, ∀ D : ℕ, D ≤ T^d →
    16 + 8 * log k + 8 * k * log D ≤ P.σ.zeta * ((T : ℝ) * P.H)
  scl only [hp, hz, hk]

theorem large_X : 0 < P.X := mul_pos (by exact_mod_cast P.σ.n_pos) P.σ.B_pos

theorem nonneg_weight : 0 ≤ weight P T :=
  mul_nonneg (Nat.cast_nonneg _) (H_pos P).le

theorem helper_nonneg : 0 ≤ helperCost P T :=
  add_nonneg (div_nonneg (mul_nonneg P.σ.zeta_pos.le
    (mul_nonneg (Real.exp_pos _).le (nonneg_weight P T))) (by norm_num))
    (mul_nonneg (Real.exp_pos _).le (nonneg_weight P T))

theorem helper_total : positions P.X * helperCost P T ≤ P.σ.zeta * weight P T / 4 := by
  have h : (positions P.X : ℝ) *
      (P.σ.zeta * exp (-210 * P.X) / 4 + exp (-140 * P.X)) ≤ P.σ.zeta / 4 := by
    scl unfold [positions, ProbeParameters.X, OAI.NumberTheory.ABC.Scale.B,
      OAI.NumberTheory.ABC.Scale.zeta] only [P.σ.hS, P.σ.hn]
  unfold helperCost
  linarith only [mul_le_mul_of_nonneg_right h (nonneg_weight P T)]

theorem helper_limit : helperCost P T ≤ 5 * weight P T := by
  have hk : 1 ≤ (positions P.X : ℝ) := by
    have : 2 ≤ positions P.X := positions_ge (large_X P)
    exact_mod_cast this.trans' (by decide : 1 ≤ 2)
  linarith only [mul_le_mul_of_nonneg_left hk (helper_nonneg P T), helper_total P T,
    mul_le_mul_of_nonneg_right P.σ.zeta_le_one (nonneg_weight P T), nonneg_weight P T]

theorem target_limit : targetCost P T (4 * weight P T) ≤ 5 * weight P T := by
  unfold targetCost
  linarith only [mul_le_mul_of_nonneg_right P.σ.zeta_le_one (nonneg_weight P T), nonneg_weight P T]

theorem total_cost {a : ℝ} (ha : a ≤ 3 * weight P T) :
    targetCost P T a + positions P.X * helperCost P T ≤ 10 * (5 * weight P T) := by
  unfold targetCost
  linarith only [ha, helper_total P T, nonneg_weight P T,
    mul_le_mul_of_nonneg_right P.σ.zeta_le_one (nonneg_weight P T)]

theorem total_gain {a : ℝ} {d : ℤ} (hd : a + P.σ.zeta * weight P T ≤ log |(d : ℝ)|) :
    targetCost P T a + positions P.X * helperCost P T +
      P.σ.zeta / 5 * (5 * weight P T) / 2 ≤ log |(d : ℝ)| := by
  unfold targetCost
  linarith only [hd, helper_total P T]

theorem mass_cost {d : ℤ} (hd : exp (500 * P.X) * weight P T ≤ log |(d : ℝ)|) :
    2 * (exponent P.X * (5 * weight P T)) ≤ log |(d : ℝ)| := by
  have h : 10 * exponent P.X ≤ exp (500 * P.X) := mass_budget P.σ
  linarith only [mul_le_mul_of_nonneg_right h (nonneg_weight P T), hd]

variable {P T} {d : ℕ}

theorem Adequate.scale (h : Adequate P T d) :
    16 ≤ P.σ.zeta / 5 * (5 * weight P T) := by
  unfold Adequate at h
  linarith only [h, Real.log_natCast_nonneg (positions P.X),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (positions P.X)) (Real.log_natCast_nonneg d)]

theorem Adequate.card (h : Adequate P T d) : 8 * log d ≤ 5 * weight P T := by
  have hk : 1 ≤ (positions P.X : ℝ) :=
    by exact_mod_cast (show 1 ≤ positions P.X from by
      have := positions_ge (large_X P)
      omega)
  unfold Adequate at h
  linarith only [h, Real.log_natCast_nonneg (positions P.X), nonneg_weight P T,
    mul_le_mul_of_nonneg_right hk (Real.log_natCast_nonneg d),
    mul_le_mul_of_nonneg_right P.σ.zeta_le_one (nonneg_weight P T)]

theorem Adequate.marked {Z : Type} [Finite Z] (h : Adequate P T (Nat.card Z))
    (r : ℕ) (hr : r ≤ positions P.X) :
    8 * log (Nat.card (Fin r × (Fin r → Z))) ≤ P.σ.zeta / 5 * (5 * weight P T) := by
  have hs := h.scale
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.cast_mul, Nat.cast_pow]
  by_cases hr0 : r = 0
  · rw [hr0, Nat.cast_zero, zero_mul, Real.log_zero]
    linarith only [hs]
  by_cases hd0 : Nat.card Z = 0
  · rw [hd0, Nat.cast_zero, zero_pow hr0, mul_zero, Real.log_zero]
    linarith only [hs]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc : (r : ℝ) ≤ positions P.X := by exact_mod_cast hr
  unfold Adequate at h
  linarith only [h, Real.log_le_log (show 0 < (r : ℝ) by positivity) hc,
    mul_le_mul_of_nonneg_right hc (Real.log_natCast_nonneg (Nat.card Z))]

theorem modulus_log {primes : Finset ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    (P : ProbeParameters) (T : ℕ) :
    log |(modulus P T primes : ℝ)| = (P.prec T : ℝ) * ∑ p ∈ primes, log p := by
  simp only [modulus, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
  rw [abs_of_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)),
    Real.log_prod (fun p hp' => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hp p hp').ne_zero)),
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Real.log_pow ..)

end Numeric

end Consecutive.Price
