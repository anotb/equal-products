module

public import Runs.GammaCorrect
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteMatrix
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost

@[expose] public section

/-! Archimedean costs for the integral correction. -/

noncomputable section

namespace Consecutive.Gamma.Correction

open NumberField Real OAI.NumberTheory.ABC.Transport.Hermite
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

variable {m ν b M : ℕ} {K : Type} [Field K] {H : ℝ}

/-- Cost of one lifted mixing of the Taylor orders. -/
def mixingCost (m ν M : ℕ) : ℝ := log (1 + (m : ℝ) * ν * M)

theorem mixingCost_nonneg (m ν M : ℕ) : 0 ≤ mixingCost m ν M :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity))

theorem lift_cost [NeZero M] (U : Matrix (Slot m ν) (Slot m ν) (ZMod M)) :
    RowCost K (liftMatrix (𝓞 K) U) (mixingCost m ν M) := by
  intro v i
  have h (j : Slot m ν) : v (liftMatrix (𝓞 K) U i j) ≤ (M : ℝ) := by
    simp only [liftMatrix, Matrix.map_apply, map_natCast, InfinitePlace.map_natCast]
    exact Nat.cast_le.mpr (ZMod.val_lt _).le
  apply (Finset.sum_le_sum (fun j _ => h j)).trans
  rw [mixingCost, Real.exp_log (by positivity), Finset.sum_const, Finset.card_univ,
    show Fintype.card (Slot m ν) = m*ν by simp [Slot], nsmul_eq_mul, Nat.cast_mul]
  exact le_add_of_nonneg_left zero_le_one

theorem patch_cost (b : ℕ) {U : Matrix (Slot m ν) (Slot m ν) (𝓞 K)}
    (hU : RowCost K U H) (hH : 0 ≤ H) : RowCost K (patch b U) H := by
  intro v i
  by_cases hi : i.2.val + b ≤ ν
  · simpa only [patch, Matrix.of_apply, hi, ite_true] using hU v i
  · have h1 : RowCost K (1 : Matrix (Slot m ν) (Slot m ν) (𝓞 K)) H := RowCost.one.mono hH
    simpa only [patch, Matrix.of_apply, hi, ite_false] using h1 v i

/-- Cost of a corrected layer, including its two local basis changes. -/
def layerCost (m ν M : ℕ) (H : ℝ) : ℝ :=
  10 * m * ν * (log (2 + m) + H) + 2 * mixingCost m ν M

theorem layerCost_nonneg (m ν M : ℕ) (hH : 0 ≤ H) : 0 ≤ layerCost m ν M H := by
  have h := mixingCost_nonneg m ν M
  have hlog : 0 ≤ log (2 + (m : ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  unfold layerCost
  positivity

theorem corrected_cost [NeZero M] (φ : 𝓞 K →+* ZMod M) (x : 𝓞 K)
    (hH : 0 ≤ H) (hx : ∀ v : InfinitePlace K, v x ≤ exp H) :
    RowCost K (corrected m ν b φ x) (layerCost m ν M H) := by
  have h0 : RowCost K (matrix (m := m) (ν := ν) x)
      (10 * m * ν * (log (2 + m) + H)) := by
    have hr := Hermite.row_cleared (m := m) (ν := ν) x 1 hH (fun v =>
      ⟨hx v, by simpa only [map_one] using (one_le_exp hH)⟩)
    rwa [Hermite.cleared_eq (one_mul x), one_pow, one_smul] at hr
  apply patch_cost b _ (layerCost_nonneg _ _ _ hH)
  unfold mixed normalize
  exact ((RowCost.mul (lift_cost _) h0).mul (lift_cost _)).mono
    (le_of_eq (by unfold layerCost; ring))

end Consecutive.Gamma.Correction
