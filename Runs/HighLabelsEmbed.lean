module

public import Runs.HighLabelsAsymptotic

/-!
# Fitting a family of varying digit lengths into one fixed alphabet
-/

@[expose] public section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Ratio MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

abbrev maxDigits (P : Plan U γ) (ω : ℝ) : Entry (Index P.L P.J) → ℕ :=
  fun _ => P.lenCap ω

/-- A fixed upper bound on the number of digit positions lets the
channel count and sign matrix be selected before the instance. -/
theorem Frame.card_le (h : Frame P x k y l M ω E) :
    Fintype.card (Col (P.Digits x k y l M ω)) ≤ Fintype.card (Col (P.maxDigits ω)) := by
  rw [card_col,card_col]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => h.len_bound i) _

def Frame.embed (h : Frame P x k y l M ω E) :
    Col (P.Digits x k y l M ω) ↪ Col (P.maxDigits ω) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le h.card_le)

theorem Frame.target_small {H K : ℝ} (h : Frame P x k y l M ω E)
    {z} (F : P.Labels x k y l M ω z)
    (hH : M ≤ H) (hK : 0 < K)
    (hc : ∀ i, axisCost x y M i ≤ K⁻¹) (hw : ω ≤ K⁻¹) :
    ∀ l i, |(z l i : ℝ)| ≤ exp (2*H/K) := by
  have h1 : (M+E) ≤ 2*H := by linarith only [h.tilt_le,hH]
  have hb (w : ℝ) (hwu : w ≤ K⁻¹) : w*(M+E) ≤ 2*H/K := by
    rw [div_eq_mul_inv, mul_comm (2*H)]
    exact mul_le_mul hwu h1 (add_nonneg h.mass.le h.tilt) (inv_nonneg.mpr hK.le)
  apply F.target_small h.digits.le h.mass.le h.tilt_log _ (fun i => hb _ (hc i)) (hb _ hw)
  intro r i
  simpa only [node,Int.cast_add] using h.axes _ (offset_bound (P.widths k l) r) i

end Consecutive.Elim.Plan
