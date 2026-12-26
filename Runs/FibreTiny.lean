module

public import Runs.FibreHelpers
public import Runs.FibreData

/-! # Uniform cost of every algebraic helper as the length grows -/

@[expose] public section
noncomputable section

namespace Consecutive.Fibre

open Real Filter

variable {U k d b m ℓ s B₀ : ℕ} {a : ℤ} {D R ω ξ χ H A B ε δ : ℝ}

theorem main_le_charge (B₀ U k d : ℕ) (a : ℤ) :
    (U : ℝ) * k ≤ helperCharge B₀ U k d a := by
  have ht : 0 ≤ U * (k : ℝ) * (log⁺ ‖a‖ / d) :=
    mul_nonneg (by positivity) (div_nonneg Real.posLog_nonneg (Nat.cast_nonneg _))
  rw [helperCharge, targetCharge]
  linarith only [ht, Real.log_natCast_nonneg B₀, Nat.cast_nonneg (α := ℝ) k]

theorem helperBudget_le (hχ : 0 ≤ χ) (hH : 0 ≤ H) (hξ : 0 ≤ ξ)
    (hw : helperWeight D R ω b m ≤ exp (350 * χ))
    (hcharge : helperCharge B₀ U k d a ≤ exp (-500 * χ) / 50 * H)
    (hslots : ξ ≤ exp (-500 * χ) / 25 * H) :
    helperBudget D R ω b m U k ξ (helperCharge B₀ U k d a) ≤ exp (-140 * χ) * H := by
  have h₁ := mul_le_mul hw hslots hξ (exp_pos _).le
  have h₂ := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show -500 * χ ≤ -140 * χ by linarith only [hχ])) hH
  have h₃ := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show 350 * χ + -500 * χ ≤ -140 * χ by linarith only [hχ])) hH
  rw [exp_add] at h₃
  rw [helperBudget]
  linarith only [h₁, h₂, h₃, hcharge, main_le_charge B₀ U k d a,
    mul_nonneg (exp_pos (-140 * χ)).le hH]

theorem helperSlots_le {c : ℕ} (hA : 1 ≤ A) (hH : 2 * A ≤ H)
    (hℓ : 0 < ℓ) (hℓ' : (ℓ : ℝ) ≤ 2 * A * H) (hd : 0 < d) (hc : c ≤ d)
    (hB : B ≤ exp (-500 * χ) / 50 * H)
    (hdH : (d : ℝ) * log H ≤ exp (-500 * χ) / 300 * H) :
    B + ((c : ℝ) + 2) * log ℓ ≤ exp (-500 * χ) / 25 * H := by
  have hH₁ : 1 ≤ H := by linarith only [hA, hH]
  have hH₀ := zero_lt_one.trans_le hH₁
  have h₁ := Real.log_le_log (Nat.cast_pos.mpr hℓ)
    (hℓ'.trans (mul_le_mul_of_nonneg_right hH hH₀.le))
  rw [Real.log_mul hH₀.ne' hH₀.ne'] at h₁
  have h₂ : (c : ℝ) + 2 ≤ 3 * d := by
    have h₃ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [h₃, (Nat.cast_le (α := ℝ)).mpr hc]
  linarith only [hB, hdH, mul_le_mul h₂ h₁ (Real.log_natCast_nonneg _) (by positivity)]

/-- Uniform bounds independent of the chosen simulation prime, root,
and derivative order. The same bounds hold for all shifts. -/
structure HelperScale (k U d s : ℕ) (χ A H B : ℝ) : Prop where
  degree_le : d ≤ k
  slots : ∀ {ℓ c : ℕ}, d < ℓ → (ℓ : ℝ) ≤ 2 * A * H → c ≤ d →
    B + ((c : ℝ) + 2) * log ℓ ≤ exp (-500 * χ) / 25 * H
  charge : ∀ {ℓ : ℕ} {a : ℤ}, d < ℓ → (ℓ : ℝ) ≤ 2 * A * H →
    1 ≤ a → a ≤ d * (ℓ : ℤ) ^ (2 * s) →
    helperCharge (clearing d (U * k)) U k d a ≤ exp (-500 * χ) / 50 * H

theorem eventually_helperScale (hA : 1 ≤ A) (hU : 0 < U) (s : ℕ)
    (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ)
    (ht : U * ε + δ ≤ exp (-500 * χ) / 50) :
    ∀ᶠ k : ℕ in atTop, ∀ H : ℝ, 2 * A ≤ H → k * log k ≤ H →
      HelperScale k U (fibreDegree ε k) s χ A H ((U * ε + δ) * H) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_degree_cost hε (by linarith only [hε'] : ε < 1)
      (show 0 < exp (-500 * χ) / 300 by positivity),
    eventually_log_expression_le (C₁ := 5) hU hε hε' hδ
      (show (0 : ℝ) ≤ 4 * s + 2 by positivity)] with k hk hc he
  intro H hH hkH
  have hH₀ : 0 < H := by linarith only [hA,hH]
  have hB := mul_le_mul_of_nonneg_right ht hH₀.le
  obtain ⟨hd,hdk,_⟩ := fibreDegree_bounds hε.le (by linarith only [hε']) hk
  refine ⟨hdk, ?_, ?_⟩
  · intro ℓ c hl hℓ hc'
    exact helperSlots_le hA hH (hd.trans hl) hℓ hd hc' hB
      (hc 1 H le_rfl hH₀ hkH).2.1
  · intro ℓ a hl hℓ ha ha'
    have hv : ‖(5 * k : ℤ)‖ = 5 * (k : ℝ) := by
      rw [Int.norm_eq_abs,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,abs_of_nonneg (by positivity)]
    have h₁ := he H a (5 * k) (U * k) hH₀ hkH hv.le
      (parameter_log_bound hA hH hℓ hl ha ha') le_rfl
    rw [hv, Nat.cast_mul] at h₁
    rw [helperCharge, targetCharge]
    simp only [div_eq_mul_inv] at h₁ ⊢
    linarith only [h₁, hB, Nat.cast_nonneg (α := ℝ) (fibreDegree ε k)]

end Consecutive.Fibre
