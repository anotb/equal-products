module

public import Runs.HighLabelsCenters
public import Runs.HighLabelsHeight
public import Runs.ElimAdmissible

/-!
# Integer labels for one admissible pair with the detector and prime field independent
-/

@[expose] public section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Ratio MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

abbrev Digits (P : Plan U γ) (x k y l : ℕ) (M ω : ℝ) :=
  P.len (dNorm x k y l M) (P.τ x k y l M) ω

abbrev Labels (P : Plan U γ) (x k y l : ℕ) (M ω : ℝ)
    (z : Rectangle (P.widths k l) → Col (P.Digits x k y l M ω) → ℤ) :=
  Family (P.table k l) (P.Digits x k y l M ω) (gcdNat x k y l) (endpoints x y)
    (offset (P.widths k l)) (HighLabels.base ω M) z

abbrev f (P : Plan U γ) (x k y l : ℕ) (M ω : ℝ) :=
  mZero (P.Digits x k y l M ω) P.b (movingLeading P.e k l P.N)

theorem node_eq (u : Bool → ℤ) :
    (fun i => (endpoints x y i:ℤ)+u i) = Direction.point x y + u := by
  funext i
  cases i <;> rfl

theorem eval_node (P : Plan U γ) (r : Rectangle (P.widths k l)) :
    eval (node (endpoints x y) (offset (P.widths k l)) r) (P.table k l).t =
      P.shifted x k y l (offset (P.widths k l) r) := by
  rw [shifted,← node_eq]
  rfl

namespace Frame

variable (h : Frame P x k y l M ω E)
include h

theorem grid_pos (i : Bool) : 0 < (P.table k l).k i := by
  cases i
  · exact h.kpos
  · exact h.lpos

theorem size_grid (i : Bool) : 3 * (P.table k l).k i + 1 ≤ endpoints x y i := by
  cases i
  · exact h.sizeX
  · exact h.sizeY

theorem log_grid (i : Bool) : ((P.table k l).k i:ℝ)*log (endpoints x y i) ≤ U*M := by
  cases i
  · exact h.upperX
  · exact h.upperY

theorem not_zero (j : Rectangle (P.widths k l)) :
    eval (node (endpoints x y) (offset (P.widths k l)) j) (P.table k l).t ≠ 0 := by
  rw [eval_node]
  exact (h.targets _ (offset_bound _ j)).2.2.1

theorem exists_labels : ∃ z, P.Labels x k y l M ω z := by
  let d := dNorm x k y l M
  let t := P.τ x k y l M
  let R := P.slotHeight d t
  have hd : 0 ≤ d := P.gain.le.trans h.div_low
  have hR := P.slot_nonneg hd h.leading.1
  have hq : ∀ i, P.b*R divSlot + 2*((P.L:ℝ)+P.J)*P.g ≤ R (quoSlot i) :=
    fun _ => P.R₀_quo h.div_high
  have ht : log (gcdNat x k y l) ≤ R divSlot*M := by
    change _ ≤ log (gcdNat x k y l) / M * M
    rw [div_mul_cancel₀ _ h.mass.ne']
  refine exists_grid_family (R:=R) h.digits h.mass hR (P.gcdNat_dvd x k y l) ht
    h.grid_pos h.size_grid (fun j i => (offset_bound _ j i).trans
      (Int.ofNat_le.mpr (P.widths_le k l i))) h.log_grid (fun _ => P.R₀_aux)
        P.saving.le h.xb h.yb hq h.not_zero ?_
  intro r _
  change |(eval (node (endpoints x y) (offset (P.widths k l)) r) (P.table k l).t:ℝ)| ≤ _
  rw [eval_node]
  exact (h.targets _ (offset_bound _ r)).2.2.2.1

variable {z : Rectangle (P.widths k l) → Col (P.Digits x k y l M ω) → ℤ}
  (F : P.Labels x k y l M ω z)

include F

theorem integer_centers (S : Finset ℕ) (s : ℕ) :
    IntegerCenters k l P.b (k/P.D) (l/P.D) P.e P.N (P.Digits x k y l M ω)
      (group (P.table k l) z S s) z :=
  F.centers S s (gcdNat_pos ..) h.not_zero

theorem target_height (r : Rectangle (P.widths k l)) (i : Col (P.Digits x k y l M ω)) :
    |(z r i:ℝ)|+1 ≤ exp (weights (P.Digits x k y l M ω) (axisCost x y M) ω i * (M+E)) := by
  apply F.target_height h.digits.le h.mass.le h.tilt_log _ r i
  intro r i
  simpa only [node,Int.cast_add] using h.axes _ (offset_bound (P.widths k l) r) i

omit h in
theorem multiplier (r : Rectangle (P.widths k l)) :
    eval (z r) (P.f x k y l M ω) =
      (gcdNat x k y l:ℤ)^P.b * P.shifted x k y l (offset (P.widths k l) r) := by
  have hv := F.mZero_eq r
  rw [eval_node] at hv
  exact hv

theorem common_dvd (r : Rectangle (P.widths k l)) :
    |P.shared x k y l| ∣ eval (z r) (P.f x k y l M ω) := by
  rw [multiplier F]
  have hd := (h.targets _ (offset_bound _ r)).1
  rcases le_total 0 (P.shared x k y l) with h1 | h1
  · rw [abs_of_nonneg h1]; exact hd
  · rw [abs_of_nonpos h1,neg_dvd]; exact hd

end Frame

end Consecutive.Elim.Plan
