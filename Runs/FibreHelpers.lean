module

public import Runs.FibreSlots

/-! # A uniform bound for the entire helper array -/

@[expose] public section
noncomputable section

namespace Consecutive.Fibre

open Realize Detect Final.Fixed IntegerProbe Real MvPolynomial
open OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-- All the non-moving coordinates are charged at the same height. -/
def helperWeight (D R ω : ℝ) (b m : ℕ) : ℝ :=
  (max D R + 10 * ((b : ℝ) + m)) / ω

def helperBudget (D R ω : ℝ) (b m U k : ℕ) (ξ E : ℝ) : ℝ :=
  helperWeight D R ω b m * ξ + 4 * E + 7 * (U : ℝ) * k

theorem helperCharge_nonneg (B U k d : ℕ) (a : ℤ) : 0 ≤ helperCharge B U k d a :=
  add_nonneg (add_nonneg (Real.log_natCast_nonneg _) (by positivity))
    (mul_nonneg (by positivity) (div_nonneg Real.posLog_nonneg (Nat.cast_nonneg _)))

namespace Margins

variable {p : Params} {T J N U j L R : ℕ} {P : Prices T J} {ω ξ E : ℝ}
    {x : Slot (code p ω P.M L R) → ℂ}
    {I : Bool → Finset (Slot (code p ω P.M L R) →₀ ℕ)}
    (h : Margins p P N U j ω)
include h

theorem helper_weight_nonneg : 0 ≤ helperWeight P.D P.R ω p.b p.m :=
  div_nonneg (add_nonneg (P.price_pos.le.trans (le_max_left _ _)) (by positivity))
    h.regime.ωpos.le

theorem helper_digit {n : ℕ} (hn : n * ω ≤ 5) (hξ : 1 ≤ ξ) :
    n * ξ + log n ≤ 10 * (ξ / ω) := by
  have hd := mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_one] at hd
  rw [← mul_div_assoc, le_div_iff₀ h.regime.ωpos]
  have hl := mul_le_mul_of_nonneg_right ((log_length n).trans hd) h.regime.ωpos.le
  linarith only [hl, mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ ξ)]

theorem helper_multiplier (hξ : 1 ≤ ξ)
    (hx : TranslationCost .x p.B₀ (U * p.k) x (slotWeight _ 0 ξ) E) :
    Cost (MvPolynomial.translate x (ordinaryMultiplier ℂ p (code p ω P.M L R)))
      (10 * ((p.b : ℝ) + p.m) * (ξ / ω) + E) := by
  have hv : 0 ≤ ξ := by linarith
  have hcoord : ∀ i, i ≠ .x → ‖x i‖ + 1 ≤ exp ξ := by
    intro i hi
    cases i <;> first | exact (hi rfl).elim | exact hx.other _ hi
  have hd := slot_digit_cost (x := x) hv hcoord .D
  have hy := slot_digit_cost (x := x) hv hcoord .Y
  apply (hx.multiplier_cost h.n_le hd hy p.b p.m).mono
  rw [slotWeight]
  linarith only [
    mul_le_mul_of_nonneg_left (h.helper_digit (h.code_bound L R).1 hξ) (Nat.cast_nonneg p.b),
    mul_le_mul_of_nonneg_left (h.helper_digit (h.code_bound L R).2 hξ) (Nat.cast_nonneg p.m)]

theorem helper_rows (hξ : 1 ≤ ξ)
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight (code p ω P.M L R) (xWeight p P.M) ω) i ≤ P.budget t) :
    ∀ t, ∀ i ∈ I t, Finsupp.weight (slotWeight _ 0 ξ) i ≤
      max P.D P.R * T * (ξ / ω) := by
  have hratio := div_nonneg (by linarith : 0 ≤ ξ) h.regime.ωpos.le
  intro t i hi
  have ht : P.budget t ≤ max P.D P.R * T := by
    rw [Prices.budget]
    split
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        ((sub_le_self _ (by linarith only [P.slack_pos])).trans
          (P.price_le.trans (le_max_left _ _))) (Nat.cast_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right ((hI t i hi).trans ht) hratio)
  apply weight_mono_scaled
  intro i
  cases i with
  | x => exact mul_nonneg h.regime.x_nonneg hratio
  | _ => exact (mul_div_cancel₀ ξ h.regime.ωpos.ne').symm.le

theorem helper_bound (hξ : 1 ≤ ξ) (hE : 0 ≤ E)
    (hx : TranslationCost .x p.B₀ (U * p.k) x (slotWeight _ 0 ξ) E)
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight (code p ω P.M L R) (xWeight p P.M) ω) i ≤ P.budget t)
    (alt : Bool) (a c : Fin (registerWidth p P.g j)) (r : Decode.Row I)
    (v : Mon (Slot (code p ω P.M L R)) J) :
    ‖coupledProbe .x p.B₀ (U * p.k) T J J I (ordinaryMultiplier ℂ p (code p ω P.M L R))
        x alt a.val c.val r v‖ ≤
      exp (T * helperBudget P.D P.R ω p.b p.m U p.k ξ E) := by
  have hv : 0 ≤ 10 * ((p.b : ℝ) + p.m) * (ξ / ω) :=
    mul_nonneg (by positivity) (div_nonneg (by linarith only [hξ]) h.regime.ωpos.le)
  apply (coupledProbe_bound hx h.t_pos h.orders.2.2 (h.index_slot hI)
    (a.isLt.trans_le h.width_le) (c.isLt.trans_le h.width_le) hv hE
    (h.helper_multiplier hξ hx) (R := fun _ => max P.D P.R * T * (ξ / ω))
    (h.helper_rows hξ hI) (G := 0) (by simp [slotWeight]) alt r v).trans
  apply Real.exp_le_exp.mpr
  rw [probeBudget, helperBudget, helperWeight, Nat.cast_mul]
  have hu := mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hv
  simp only [div_eq_mul_inv] at hu ⊢
  split <;> linarith only [hu]

end Margins

end Consecutive.Fibre
