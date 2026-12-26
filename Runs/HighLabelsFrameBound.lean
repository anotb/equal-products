module

public import Runs.HighLabelsFrame
public import Runs.ProjDegree

/-!
# One coefficient and cost bound before the channel count is fixed
-/

@[expose] public section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Ratio MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

def labelCap (P : Plan U γ) (ω : ℝ) :=
  max 1 (max U (max (P.b + ((P.L:ℝ)+P.J)*P.g) (max P.G (P.lenCap ω:ℝ))))

lemma labelCap_one (P : Plan U γ) (ω : ℝ) : 1 ≤ P.labelCap ω := le_max_left ..

namespace Frame

variable (h : Frame P x k y l M ω E)
include h

theorem table_weight_bound (i : Index P.L P.J) :
    ((P.table k l).b:ℝ) +
      (P.table k l).e i false * axisCost x y M false +
      (P.table k l).e i true * axisCost x y M true ≤
        P.b + ((P.L:ℝ)+P.J)*P.g := by
  have hi : (i.1.val:ℝ) ≤ P.L := Nat.cast_le.mpr (Nat.le_of_lt_succ i.1.isLt)
  have hj : (i.2.val:ℝ) ≤ P.J := Nat.cast_le.mpr (Nat.le_of_lt_succ i.2.isLt)
  have hx := (mul_le_mul_of_nonneg_left h.budget.xb (Nat.cast_nonneg i.1.val)).trans
    (mul_le_mul_of_nonneg_right hi P.saving.le)
  have hy := (mul_le_mul_of_nonneg_left h.budget.yb (Nat.cast_nonneg i.2.val)).trans
    (mul_le_mul_of_nonneg_right hj P.saving.le)
  simp only [table,grid,exponent,Bool.false_eq_true,↓reduceIte,Nat.cast_mul]
  linarith only [hx,hy]

theorem label_bound :
    Bound (P.table k l) (P.Digits x k y l M ω) (axisCost x y M) (P.labelCap ω) := by
  refine ⟨P.labelCap_one _, h.grid_pos, fun i => (h.axis i).1, ?_,?_,?_,?_⟩
  · intro i
    refine le_trans (b:=U) ?_ (le_max_of_le_right (le_max_left ..))
    cases i
    · exact h.upperX'
    · exact h.upperY'
  · exact fun i => (h.table_weight_bound i).trans <|
      le_max_of_le_right (le_max_of_le_right (le_max_left ..))
  · exact (leading_deg (fun i => (h.axis i).1.le)).mono (h.τ_upper.trans <|
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left ..))))
  · exact fun i => (Nat.cast_le.mpr (h.len_bound i)).trans <|
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right ..)))

theorem shared_pos : 0 < |P.shared x k y l| :=
  abs_pos.mpr (h.targets (fun _ => 0) (by simp)).2.1

theorem shared_mass :
    (P.Δ x k y l M + P.τ x k y l M - P.g)*M ≤ log |((|P.shared x k y l|:ℤ):ℝ)| := by
  rw [Int.cast_abs, abs_abs, log_abs]
  exact (h.targets (fun _ => 0) (by simp)).2.2.2.2

theorem weights_pos : ∀ i, 0 < weights (P.Digits x k y l M ω) (axisCost x y M) ω i :=
  HighLabels.weights_pos (fun i => (h.axis i).1) h.digits

theorem weights_le : ∀ i, weights (P.Digits x k y l M ω) (axisCost x y M) ω i ≤ 1 :=
  HighLabels.weights_le (fun i => (h.axis i).2) h.width_cost.2.2

theorem axes_cost :
    IntegerProbe.spanCost (weights (P.Digits x k y l M ω) (axisCost x y M) ω)
      HighLabels.axis (boxes (endpoints x y) (P.widths k l)) ≤ 6*U := by
  rw [spanCost_boxes]
  have hx := mul_le_mul_of_nonneg_right
    (show (P.widths k l false:ℝ) ≤ k from Nat.cast_le.mpr (P.widths_le k l false))
    (h.axis false).1.le
  have hy := mul_le_mul_of_nonneg_right
    (show (P.widths k l true:ℝ) ≤ l from Nat.cast_le.mpr (P.widths_le k l true))
    (h.axis true).1.le
  linarith only [hx,hy,h.upperX',h.upperY',(h.axis false).2,(h.axis true).2,P.size]

theorem gcd_log_le : log (gcdNat x k y l) ≤ (U+1)*M := (div_le_iff₀ h.mass).mp h.div_high

theorem lower_axis_log (i : Bool) : U⁻¹*M ≤ (max k l:ℕ)*log (endpoints x y i) := by
  have h1 : U⁻¹ ≤ ((P.table k l).k i:ℝ) * (log (endpoints x y i) / M) := by
    cases i
    · exact h.lowerX
    · exact h.lowerY
  rw [← mul_div_assoc, le_div_iff₀ h.mass] at h1
  have hx : 1 ≤ (endpoints x y i : ℝ) := Nat.one_le_cast.mpr (by have := h.size_grid i; omega)
  refine h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (log_nonneg hx))
  cases i
  · exact le_max_left ..
  · exact le_max_right ..

end Frame

end Consecutive.Elim.Plan
