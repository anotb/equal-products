module

public import Runs.RealizeSchema
public import Runs.WittSix

/-!
# Reading the normalized center equations from the digit code
-/

@[expose] public section
noncomputable section

namespace Consecutive.Realize

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Detect

variable {K : Type} [Field K] {p m k l b n a B Bx Bθ L J : ℕ} [Fact p.Prime]
  {len : Entry L J → ℕ} {w : Six → W p (m+1) K} {θ tx : W p (m+1) K}
  {r q A : Cell L J → W p (m+1) K}

theorem readAt_Q (u : Slot len → W p (m+1) K) : readAt (Q len) u = decode u := by
  funext i
  rw [readAt,liftPoly,eval_map]
  exact eval_Q u i

variable [CharP K p]

theorem Equations.normalized
    (h : Equations k l b n a B Bx Bθ w θ r q tx A)
    (hu : W.base (w .unit) ≠ 0) (hB : (B:K) ≠ 0)
    {κ : Bool → W p (m+1) K} (hκ : κ false * B = (4*k+1).factorial) (hκ' : κ true = 1) :
    Normalized (WittGrid.inner k) (positive l) κ w := by
  have hunit : IsUnit (B : W p (m+1) K) := by
    rw [W.isUnit_iff,map_natCast]
    exact isUnit_iff_ne_zero.mpr hB
  refine ⟨hu,?_,?_⟩
  · apply hunit.mul_left_cancel
    calc
      _ = w .unit * B * block (WittGrid.inner k) (w (.five (.coord false))) := by ring
      _ = _ := by rw [h.centerX,← hκ]; ring
  · rw [hκ',one_mul,h.centerY]

theorem Equations.normalized_readAt {u : Slot len → W p (m+1) K}
    (h : Equations k l b n a B Bx Bθ (decode u) θ r q tx A)
    (hu : W.base (u .unit) ≠ 0) (hB : (B:K) ≠ 0)
    {κ : Bool → W p (m+1) K} (hκ : κ false * B = (4*k+1).factorial) (hκ' : κ true = 1) :
    Normalized (WittGrid.inner k) (positive l) κ (readAt (Q len) u) := by
  rw [readAt_Q]
  exact h.normalized hu hB hκ hκ'

end Consecutive.Realize
