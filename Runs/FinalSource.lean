module

public import Runs.FinalCore

/-! # The unbounded input for one fixed length -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

/-- The normalization in Proposition 10.1. -/
structure Source (b₀ l : ℕ) (x k y : ℕ → ℕ) : Prop where
  mult : 0 < b₀
  length : 2 < l
  grows : Tendsto k atTop atTop
  positive : ∀ᶠ i in atTop, 0 < x i ∧ 0 < y i
  lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (l : ℝ)-ε < log (x i)/log (k i)
  size : Balanced (fun i => k i * log (x i)) (fun i => l * log (y i))
  divides : ∀ i, binom (x i) (k i) ∣ b₀ * P (y i) l

def gap (l : ℕ) : ℝ := 1/(64*l)

def mass (x k : ℕ) : ℝ := k * log x

def parameter (x k y l b₀ B b z : ℕ) (ω : ℝ) : Params :=
  ⟨x,y,k,l,b₀,B,b,leadingScale z*k,z,⌊gap l*k⌋₊,⌊gap l/ω⌋₊,radix ω (mass x k)⟩

theorem leadingScale_pos (z : ℕ) : 0 < leadingScale z := Nat.succ_pos _

theorem gap_pos {l : ℕ} (hl : 0 < l) : 0 < gap l := by unfold gap; positivity

theorem gap_mul {l : ℕ} (hl : 0 < l) : gap l * l = 1/64 := by
  have h : (0:ℝ) < l := by exact_mod_cast hl
  unfold gap
  field_simp

theorem gap_upper {l : ℕ} (hl : 2 < l) : gap l ≤ 1/192 := by
  have h : (3:ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l by omega)
  unfold gap
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem xWeight_mass {x k : ℕ} (hM : 0 < mass x k) :
    (log x - log k)/mass x k * mass x k = log x - log k :=
  div_mul_cancel₀ _ hM.ne'

variable {b₀ l : ℕ} {x k y : ℕ → ℕ}

namespace Source

variable (h : Source b₀ l x k y)
include h

theorem large_x : ∀ᶠ i in atTop, 3*k i+1 ≤ x i ∧ 2 ≤ log (x i) ∧
    2.9 * log (k i) ≤ log (x i) := by
  have hl : (3:ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l from h.length)
  filter_upwards [h.lower (1/10) (by norm_num),
    (log_k_tendsto.comp h.grows).eventually (eventually_ge_atTop 1),
    (log_k_tendsto.comp h.grows).eventually (eventually_ge_atTop (log ↑(4:ℕ))),
    h.grows.eventually (eventually_gt_atTop 0)] with i hlo hk hk' hk₀
  change 1 ≤ log (k i) at hk
  change log ↑(4:ℕ) ≤ log (k i) at hk'
  have h₁ := (lt_div_iff₀ (by linarith : 0 < log (k i))).mp hlo
  have h₂ : 2.9 * log (k i) ≤ log (x i) := by
    linarith only [h₁,mul_le_mul_of_nonneg_right hl (log_nat_nonneg (k i))]
  have h₃ : 4*k i < x i := by
    apply lt_of_not_ge
    intro hlt
    have h₄ := log_mono_nat hlt
    rw [log_nat_mul (by decide) hk₀] at h₄
    linarith only [h₂,hk,hk',h₄]
  exact ⟨by omega,by linarith only [hk,h₂],h₂⟩

theorem x_tendsto : Tendsto (fun i => log (x i)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro U
  filter_upwards [h.large_x, (log_k_tendsto.comp h.grows).eventually
    (eventually_ge_atTop U)] with i hi hk
  exact hk.trans (log_mono_nat (by have := hi.1; omega))

theorem mass_ge : ∀ᶠ i in atTop, (k i : ℝ) ≤ mass (x i) (k i) := by
  filter_upwards [h.large_x] with i hi
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hi.2.1])

theorem mass_tendsto : Tendsto (fun i => mass (x i) (k i)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro U
  filter_upwards [h.mass_ge, (tendsto_natCast_atTop_atTop.comp h.grows).eventually
    (eventually_ge_atTop U)] with i hi hk
  exact hk.trans hi

theorem y_bounds :
    ∀ᶠ i in atTop, l ≤ y i ∧ 0.99*mass (x i) (k i) ≤ l*log (y i) ∧
      l*log (y i) ≤ 1.01*mass (x i) (k i) := by
  filter_upwards [h.size (1/100) (by norm_num), h.mass_tendsto.eventually
    (eventually_gt_atTop (2*l*log l))] with i hi hm
  obtain ⟨h₁,h₂⟩ := abs_le.mp hi
  have h₃ : (l:ℝ)*log l < l*log (y i) := by
    change 2*l*log l < mass (x i) (k i) at hm
    unfold mass at hm
    linarith only [h₁,h₂,hm,mul_nonneg (Nat.cast_nonneg l) (log_nat_nonneg l)]
  refine ⟨?_,?_,?_⟩
  · exact le_of_not_gt fun h' =>
      h₃.not_ge (mul_le_mul_of_nonneg_left (log_mono_nat h'.le) (Nat.cast_nonneg _))
  · unfold mass; linarith only [h₁,h₂]
  · unfold mass; linarith only [h₁,h₂]

theorem small_linear (U ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, U*k i ≤ ε*mass (x i) (k i) := by
  filter_upwards [h.x_tendsto.eventually (eventually_ge_atTop (U/ε))] with i hi
  have h₁ := (div_le_iff₀ hε).mp hi
  unfold mass
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (k i))]

end Source

end Consecutive.Final.Fixed
