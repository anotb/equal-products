module

public import Runs.ElimFrame
public import Runs.HighLabelsFrame

/-!
# Number of raw and encoded coordinates

Both bounds are uniform along the sequence. The weighted count also
stays bounded as the digit width decreases.
-/

@[expose] public section
noncomputable section
namespace Consecutive.Elim.Plan
open HighLabels

variable {U γ M ω E : ℝ} {x k y l : ℕ} (P : Plan U γ)

/-- The total number of symbols can depend on ω. -/
def colCap (ω : ℝ) : ℕ := 3 + Fintype.card (Entry (Index P.L P.J)) * P.lenCap ω

/-- The product of symbol count and width stays bounded independently of ω. -/
def colCost : ℝ := 3 + Fintype.card (Entry (Index P.L P.J)) * P.R

lemma colCap_weight (hω : 0 < ω) (hw : ω ≤ 1) : P.colCap ω * ω ≤ P.colCost := by
  have h : P.lenCap ω * ω ≤ P.R :=
    (length_cost hω P.R₀_nonneg).2.le.trans (by unfold R; linarith)
  rw [colCap,colCost,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc]
  exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

namespace Frame
variable {P} (h : Frame P x k y l M ω E)
include h

lemma Γ_lower : 8*P.g ≤ P.Δ x k y l M + P.τ x k y l M := by
  have h₁ : γ ≤ P.b * dNorm x k y l M :=
    h.div_low.trans (le_mul_of_one_le_left h.d_nonneg (Nat.one_le_cast.mpr P.b_pos))
  exact (show 8*P.g ≤ γ by linarith only [P.saving,P.scale]).trans
    (h₁.trans (le_add_of_nonneg_right h.τ_nonneg))

lemma col_count : Fintype.card (Col (P.Digits x k y l M ω)) ≤ P.colCap ω := by
  rw [card_col,colCap]
  apply Nat.add_le_add_left
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h.len_bound i)
  simpa using ht

lemma col_cost : Fintype.card (Col (P.Digits x k y l M ω)) * ω ≤ P.colCost :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.col_count) h.digits.le).trans
    (P.colCap_weight h.digits h.width_cost.2.2)

end Frame
end Consecutive.Elim.Plan
