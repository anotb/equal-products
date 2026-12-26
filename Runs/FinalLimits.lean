module

public import Runs.FinalSource

/-! # Simultaneous bounds on the normalized weights -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

variable {b₀ l x k y : ℕ}

theorem left_bounds (hk : 0 < k) (hb : 0 < b₀)
    (hx : k ≤ x) (hlarge : 2 ≤ log x) (hlo : 2.9 * log k ≤ log x)
    (herr : 20 * log b₀ ≤ mass x k) :
    let M := mass x k
    let wx := (log x-log k)/M
    let d := log (centerDiv x k b₀)/M
    0.65 ≤ k*wx ∧ k*wx ≤ 1 ∧ 0.6 ≤ d ∧ d ≤ 2 := by
  have hM : 0 < mass x k := mul_pos (Nat.cast_pos.mpr hk) (by linarith)
  have h₁ : k*(log x-log k) ≥ 0.65*mass x k := by
    unfold mass
    linarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg k),
      mul_nonneg (Nat.cast_nonneg k) (log_nat_nonneg x)]
  have h₂ := log_D hk hx hb
  intro M wx d
  unfold wx d M
  rw [← mul_div_assoc, le_div_iff₀ hM, div_le_iff₀ hM, le_div_iff₀ hM, div_le_iff₀ hM]
  refine ⟨h₁,?_,?_,?_⟩
  · rw [one_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (log_nat_nonneg k)) (Nat.cast_nonneg k)
  · unfold centerDiv
    linarith only [h₂.1,h₁,herr]
  · unfold mass centerDiv
    have h₃ := mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg k)
    linarith only [h₂.2,h₃,mul_nonneg (Nat.cast_nonneg k) (log_nat_nonneg k)]

theorem right_bounds {M ω : ℝ} (hl : 2 < l) (hM : 0 < M) (hω : 2*ω ≤ gap l)
    (hlo : 0.99*M ≤ l*log y) (hhi : l*log y ≤ 1.01*M) :
    32*gap l ≤ log y/M ∧ log y/M + 3*ω ≤ 0.35 := by
  have hl' : (3:ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l from hl)
  have hl₀ : (0:ℝ) < l := by positivity
  have hgap := gap_mul (show 0 < l by omega)
  have he : 3*ω ≤ 1/100 := by linarith only [hω,gap_upper hl]
  constructor
  · rw [le_div_iff₀ hM]
    apply le_of_mul_le_mul_left _ hl₀
    linarith only [hlo,congrArg (fun z : ℝ => z*M) hgap,hM]
  · have h₁ := mul_le_mul_of_nonneg_right hl' (log_nat_nonneg y)
    have h₂ : log y/M ≤ 0.34 := by
      rw [div_le_iff₀ hM]
      linarith only [h₁,hhi,hM]
    linarith only [h₂,he]

theorem precision_small {ω : ℝ} {W m z b : ℕ}
    (hω : 0 < ω) (h : 6*((denExp m W : ℝ)+b+z+1)*ω ≤ gap l) : 2*ω ≤ gap l := by
  linarith only [h,hω,mul_nonneg (Nat.cast_nonneg (denExp m W)) hω.le,
    mul_nonneg (Nat.cast_nonneg b) hω.le,mul_nonneg (Nat.cast_nonneg z) hω.le]

theorem choose_precision {l m W b z : ℕ} (hl : 0 < l) (ε : ℝ) (hε : 0 < ε) :
    ∃ ω : ℝ, 0 < ω ∧ ω ≤ ε ∧ 6*((denExp m W : ℝ)+b+z+1)*ω ≤ gap l := by
  let U := 6*((denExp m W : ℝ)+b+z+1)
  have hu : 0 < U := by unfold U; positivity
  have hg := gap_pos hl
  exact ⟨min ε (gap l/U),by positivity,min_le_left _ _,
    (le_div_iff₀' hu).mp (min_le_right _ _)⟩

end Consecutive.Final.Fixed
