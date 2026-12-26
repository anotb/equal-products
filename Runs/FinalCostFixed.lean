module

public import Runs.FinalCost

@[expose] public section

/-! # Detector margin when the second length is fixed -/

namespace Consecutive.Final

open Detect

variable {g Δ τ j d t v r q f L e ef eL s : ℝ}

/-- The ordinary first degree is n. The second degree and energy
bound are z. Real variables record the normalized slot weights,
including the costs of the encoded entries. -/
theorem fixed_window {A b k n z W Bx Bθ : ℕ}
    {wx wy Yw Dw rw wu wθ ω : ℝ}
    (hA : 100 ≤ A) (hn : k ≤ n) (hz : 1 ≤ z)
    (hg : 0 < g) (hg' : g ≤ 1/64)
    (hω : 6 * ((W : ℝ) + b + z + 1)*ω ≤ g)
    (hx : 0 ≤ wx) (hxs : wx ≤ ω) (hts : wθ ≤ ω)
    (hwu : wu ≤ ω)
    (hx₁ : 32*g ≤ k*wx) (hx₂ : k*wx ≤ 1) (hy₁ : 32*g ≤ wy)
    (hY₁ : Yw ≤ wy+3*ω) (hY₂ : Yw ≤ 0.35)
    (hd : b * Dw ≤ Δ + 3*b*ω) (hΔ : (A : ℝ)/2 ≤ Δ)
    (hr : rw ≤ n*wx + z*wy + 3*ω)
    (hBx : Bx*wx ≤ g) (hBθ : Bθ*wθ ≤ g) :
    Window g (Δ+(n*wx+z*wy)) (W*wu) (b*Dw) (n*wx+z*Yw)
      (max (↑(n-k : ℕ)*wx + z*Yw) (n*wx + ↑(z-1 : ℕ)*Yw))
      ((Bx*wx + Bθ*wθ + ↑(z+z : ℕ)*ω + z*max wx wθ) + rw)
      ((0.03*k*A)*wx + (1.20*A)*Yw) := by
  have hω' : 0 ≤ ω := hx.trans hxs
  have hW := mul_nonneg (Nat.cast_nonneg W) hω'
  have hb := mul_nonneg (Nat.cast_nonneg b) hω'
  have hm := mul_nonneg (Nat.cast_nonneg z) hω'
  have h₁ : 3 * b * ω ≤ g/2 := by linarith only [hω,hW,hm,hω']
  have h₂ : 3 * z * ω ≤ g/2 := by linarith only [hω,hW,hb,hω']
  have h₃ : W * ω ≤ g := by linarith only [hω,hb,hm,hW,hω']
  have h₄ : 3 * ω ≤ g/2 := by linarith only [hω,hW,hb,hm]
  have hY := mul_le_mul_of_nonneg_left hY₁ (Nat.cast_nonneg z)
  refine window_of_bounds hg.le
    ((mul_le_mul_of_nonneg_left hwu (Nat.cast_nonneg W)).trans h₃)
    (hd.trans (add_le_add le_rfl h₁)) ?_ ?_ ?_ ?_
  · linarith only [hY,h₂]
  · apply max_le
    · rw [Nat.cast_sub hn]
      linarith only [hY,h₂,hx₁,hg]
    · have hs := mul_le_mul_of_nonneg_left hY₁
        (show 0 ≤ (z : ℝ)-1 from sub_nonneg.mpr (Nat.one_le_cast.mpr hz))
      rw [Nat.cast_sub hz, Nat.cast_one]
      linarith only [hs,h₂,hy₁,hg,hω']
  · rw [Nat.cast_add]
    have hm' := mul_le_mul_of_nonneg_left (max_le hxs hts) (Nat.cast_nonneg z)
    linarith only [hr,hBx,hBθ,hm',h₂,h₄,hg]
  · have hA' : (100 : ℝ) ≤ A := by exact_mod_cast hA
    linarith only [hΔ,hA',hg',mul_le_mul_of_nonneg_left hx₂ (Nat.cast_nonneg A),
      mul_le_mul_of_nonneg_left hY₂ (Nat.cast_nonneg A)]

end Consecutive.Final
