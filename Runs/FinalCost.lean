module

public import Runs.DetectOutput

@[expose] public section

/-! # Common cost estimates for both forms of the detector

The estimates precede the choice of the digit precision. In particular
the uniform bound for the second representative remains valid as the
number of digits grows. -/

namespace Consecutive.Final

open Detect

/-- Strict degree saving for the smaller representative and upper
degree bound for the common factor. All costs are normalized by the
Witt scale unless a scaling theorem is used. -/
structure Window (g Γ j d t v r f : ℝ) : Prop where
  left : leftCost j d t v r f ≤ Γ - 8*g
  factor : d+t ≤ Γ+g

variable {g Γ Δ τ j d t v r q f L e ef eL s : ℝ}

theorem window_of_bounds (hg : 0 ≤ g) (hj : j ≤ g)
    (hd : d ≤ Δ+g/2) (ht : t ≤ τ+g/2)
    (hv : v ≤ τ-16*g) (hr : r ≤ τ+4*g) (hf : f ≤ Δ-16*g) :
    Window g (Δ+τ) j d t v r f := by
  constructor
  · unfold leftCost
    rw [← le_sub_iff_add_le', max_le_iff, max_le_iff]
    exact ⟨by linarith,by linarith,by linarith⟩
  · linarith

theorem Window.scale (h : Window g Γ j d t v r f) (hs : 0 ≤ s) :
    Window (g*s) (Γ*s) (j*s) (d*s) (t*s) (v*s) (r*s) (f*s) := by
  constructor
  · rw [← Detect.leftCost_mul _ _ _ _ _ _ _ hs]
    linarith only [mul_le_mul_of_nonneg_right h.left hs]
  · rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right h.factor hs

theorem Window.bounded_right (h : Window g Γ j d t v r f)
    {Q H : ℝ} (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hj : j ≤ g)
    (hq : q ≤ Q) (hL : L ≤ H) (hg : 0 ≤ g) :
    rightCost j d t q L ≤ Γ+2*g+Q+H := by
  unfold rightCost
  rw [← le_sub_iff_add_le', max_le_iff, max_le_iff]
  have := h.factor
  exact ⟨by linarith,by linarith,by linarith⟩

theorem leftCost_energy (he : 0 ≤ e) (hf : 0 ≤ ef) :
    leftCost 0 0 0 0 e ef = e+ef := by
  simp [leftCost, le_add_of_nonneg_left he, add_nonneg he hf]

theorem rightCost_energy (he : 0 ≤ e) (hL : 0 ≤ eL) :
    rightCost 0 0 0 e eL = e+eL := by
  simp [rightCost, le_add_of_nonneg_left he, add_nonneg he hL]

end Consecutive.Final
