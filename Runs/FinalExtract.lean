module

public import Runs.FinalLimits

/-! # Supplying all finite hypotheses along a fixed-length sequence -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

variable {b₀ l : ℕ} {x k y : ℕ → ℕ} {ω : ℝ}

namespace Source

variable (h : Source b₀ l x k y)
include h

theorem eventually_regime (b z : ℕ) (hω : 0 < ω) (hs : 2*ω ≤ gap l) :
    ∀ᶠ i in atTop, ∀ B : ℕ, 0 < B → log B ≤ ω * mass (x i) (k i) / 4 →
      Regime (parameter (x i) (k i) (y i) l b₀ B b z ω)
        (leadingScale z) ω (gap l) (mass (x i) (k i)) := by
  let N := leadingScale z
  have hl : 0 < l := lt_trans (by decide) h.length
  have hg := gap_pos hl
  have hk := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp h.grows
  filter_upwards [h.large_x, h.y_bounds, h.positive, h.mass_ge,
    h.grows.eventually (eventually_gt_atTop 0),
    hk.eventually (eventually_ge_atTop (2 / gap l)),
    hk.eventually (eventually_ge_atTop (1 / ω)),
    h.mass_tendsto.eventually (eventually_ge_atTop (20*log b₀)),
    h.mass_tendsto.eventually (eventually_ge_atTop (log 2 / ω)),
    h.small_linear (N * (log ↑(2*N+1)+1)) (ω/2) (by positivity),
    h.small_linear (N * (log N+14)) (gap l/2) (by positivity)]
    with i hxl hy hp hm hk₀ hk₁ hk₂ herr hθ ht hc
  intro B hB hBc
  have hM : 0 < mass (x i) (k i) := (Nat.cast_pos.mpr hk₀).trans_le hm
  have hkx : k i ≤ x i := by have := hxl.1; omega
  have h₁ := left_bounds hk₀ h.mult hkx hxl.2.1 hxl.2.2 herr
  have h₂ := right_bounds h.length hM hs hy.2.1 hy.2.2
  have h₃ : 2 ≤ gap l * k i := (div_le_iff₀' hg).mp hk₁
  have h₄ : 1 ≤ ω * k i := (div_le_iff₀' hω).mp hk₂
  have h₅ : log 2 ≤ ω * mass (x i) (k i) := (div_le_iff₀' hω).mp hθ
  have h₆ : (log (x i)-log (k i))/mass (x i) (k i) ≤ ω := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk₀ : (0:ℝ)<k i)
    exact h₁.2.1.trans (h₄.trans_eq (mul_comm ..))
  have hg' := gap_upper h.length
  constructor
  · exact ⟨hxl.1,h.divides i,hp.2,Nat.mul_pos (leadingScale_pos z) hk₀,hB,radix_pos _ _⟩
  · exact hk₀
  · exact hy.1
  · exact hl
  · exact (by norm_num : (1:ℝ) ≤ 2).trans hxl.2.1
  · exact rfl
  · exact hg
  · linarith only [hg']
  · exact hω
  · exact hs
  · exact h₃
  · exact rfl
  · exact rfl
  · exact leadingScale_pos z
  · exact rfl
  · exact radix_lower _ _
  · exact radix_upper h₅
  · exact hBc
  · change (↑(N*k i) : ℝ)*(log ↑(2*N+1)+1) ≤ _
    rw [Nat.cast_mul]
    linarith only [ht]
  · change (↑(N*k i) : ℝ)*(log N+14) ≤ _
    rw [Nat.cast_mul]
    linarith only [hc]
  · exact h₆
  · exact (by linarith only [hg'] : 32*gap l ≤ 0.65).trans h₁.1
  · exact h₂.1
  · exact h₂.2
  · exact h₁.2.2.1
  · exact h₁.2.2.2

end Source

end Consecutive.Final.Fixed
