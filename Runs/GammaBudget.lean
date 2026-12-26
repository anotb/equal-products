module

public import Runs.GammaIntegral

@[expose] public section

/-! Explicit scales and size bounds for the common lists and both layers. -/

noncomputable section

namespace Consecutive.Gamma

open Real Correction
open OAI.NumberTheory.ABC.Decoder (Root)
open OAI.NumberTheory.ABC.Transport (Box)
open OAI.NumberTheory.ABC.Transport.BoxAux (ceil_exp_le)

variable {s N A m ν r b B ℓ : ℕ} {L : ℝ}

/-- Minimal integral choice among the ratio bounds used in the proof. -/
def boxRatio (A N m : ℕ) := max 1 (ratioBound A N m)

/-- A sufficient log scale of the integer mask box. -/
def boxScale (s A N B r m : ℕ) : ℝ :=
  log (1 + (A : ℝ) * (s : ℝ)^2 * 2 * (s+2) * maskBound s N B r m)

theorem widths_of_scale (hA : 0 < A) (hr : 0 < r) (hr' : ratioBound A N m ≤ r)
    (hL : boxScale s A N B r m ≤ L) : Widths s L N B r m A := by
  have hnn : 0 ≤ boxScale s A N B r m :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  refine ⟨hnn.trans hL, hA, hr, hr', ?_⟩
  apply le_trans _ (Real.exp_le_exp.mpr hL)
  rw [boxScale, Real.exp_log (by positivity)]
  exact le_add_of_nonneg_left zero_le_one

theorem widths_canonical (s N B m : ℕ) (hA : 0 < A) :
    Widths s (boxScale s A N B (boxRatio A N m) m) N B (boxRatio A N m) m A :=
  widths_of_scale hA (Nat.one_pos.trans_le (le_max_left _ _)) (le_max_right _ _) le_rfl

theorem log_mask_card (s : ℕ) (hL : 0 ≤ L) :
    log (Fintype.card (Box s L)) ≤ (s : ℝ)^2 * (1 + s * L) := by
  apply (Real.log_le_iff_le_exp (by exact_mod_cast Fintype.card_pos)).mpr
  rw [Fintype.card_congr Box.equivCoord, Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∏ _u : Root s, exp (1 + (s : ℝ) * L) := by
      apply Finset.prod_le_prod₀ (by intros; positivity)
      intro u _
      exact (ceil_exp_le (mul_nonneg (Nat.cast_nonneg _) hL)).trans
        (exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr u.step_le) hL) _))
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, exp_le_exp]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Root.card_le s) (by positivity)

theorem log_coeff_card (N B : ℕ) (hr : 0 < r) :
    log (Fintype.card (CoeffBox N B r)) ≤
      ((N : ℝ)+1) * (log (2 * (B : ℝ) + 1) + N * log r) := by
  have hp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h1 : (1 : ℝ) ≤ (r : ℝ)^N := one_le_pow₀ (by exact_mod_cast hr)
  apply (log_le_log (by exact_mod_cast Fintype.card_pos)
    (Nat.cast_le.mpr (coeffBox_card_le hr))).trans
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_add_one, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [add_mul, one_mul, mul_assoc]
  exact add_le_add_right h1 _

/-- An additive log dimension bound for the full expanded list. -/
theorem log_length_le (w : Widths s L N B r m A) (hm : 0 < m) (hν : 0 < ν) :
    log (length s L N B r m ν) ≤
      (s : ℝ)^2 * (1 + s * L) +
      ((N : ℝ)+1) * (log (2 * (B : ℝ) + 1) + N * log r) + (log m + log ν) := by
  have hc : 0 < Fintype.card (CoeffBox N B r) := Fintype.card_pos
  have hb : 0 < Fintype.card (Box s L) := Fintype.card_pos
  rw [length_eq, ← coeffBox_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  exact add_le_add (add_le_add (log_mask_card s w.scale) (log_coeff_card N B w.ratio_pos)) le_rfl

/-- Each of the lifted local matrices costs only one copy of the local precision. -/
theorem mixingCost_le (m ν b : ℕ) (hℓ : 0 < ℓ) :
    mixingCost m ν (ℓ^b) ≤ log (1 + (m : ℝ)*ν) + b * log ℓ := by
  have he : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have h1 : (1 : ℝ) ≤ (ℓ : ℝ)^b := one_le_pow₀ (by exact_mod_cast hℓ)
  rw [mixingCost, Nat.cast_pow, ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [add_mul, one_mul]
  exact add_le_add_left h1 _

theorem layerCost_le (m ν b : ℕ) (H : ℝ) (hℓ : 0 < ℓ) :
    layerCost m ν (ℓ^b) H ≤
      10 * m * ν * (log (2 + m) + H) + 2 * (log (1 + (m : ℝ)*ν) + b * log ℓ) :=
  add_le_add_right (mul_le_mul_of_nonneg_left (mixingCost_le m ν b hℓ) (by norm_num)) _

end Consecutive.Gamma
