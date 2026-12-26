module

public import Runs.FinalCost

@[expose] public section

/-! # Detector margin for two growing lengths -/

namespace Consecutive.Final

open Detect

theorem moving_window {A b k l e Bx By : ℕ} {g Δ τ δ δ₀ γ U : ℝ}
    {wx wy Dw rw ω : ℝ}
    (hA : 2*b = A) (hb : 0 < b)
    (hg : 0 < g) (hγ : 32*g ≤ γ) (hδ : 0 < δ) (hδ' : 8*δ*U ≤ γ)
    (hδ₀ : 16*g ≤ δ₀) (hω : 6*(b:ℝ)*ω ≤ g)
    (hxx : k*wx ≤ U) (hyy : l*wy ≤ U)
    (hd : b * Dw ≤ Δ + 3*b*ω) (hΔ : b*γ ≤ Δ)
    (hr : rw ≤ τ+g) (he : e*max wx wy ≤ g)
    (hBx : Bx*wx ≤ g) (hBy : By*wy ≤ g) :
    Window g (Δ+τ) 0 (b*Dw) τ (τ-δ₀)
      ((Bx*wx + By*wy + e*max wx wy) + rw)
      ((δ*k*A)*wx + (δ*l*A)*wy) := by
  refine window_of_bounds hg.le hg.le (by linarith only [hω,hd])
    (by linarith only [hg]) (by linarith only [hδ₀])
    (by linarith only [hr,hBx,hBy,he]) ?_
  have h₁ := mul_le_mul_of_nonneg_left hxx
    (show (0:ℝ) ≤ δ*b by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hyy
    (show (0:ℝ) ≤ δ*b by positivity)
  have h₃ := le_mul_of_one_le_left (show 0 ≤ γ by linarith only [hg,hγ])
    (Nat.one_le_cast.mpr hb)
  rw [← hA, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [h₁,h₂,h₃,hγ,hg,hΔ,mul_le_mul_of_nonneg_left hδ' (Nat.cast_nonneg b)]

/-- A choice of grid width independent of the particular instance. -/
theorem exists_moving_degree {U γ : ℝ} (hU : 1 ≤ U) (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ 8*δ*U ≤ γ := by
  have hU' : 0 < U := zero_lt_one.trans_le hU
  refine ⟨γ/(8*U),by positivity,?_⟩
  linarith only [div_mul_cancel₀ γ (show 8*U ≠ 0 by positivity)]

end Consecutive.Final
