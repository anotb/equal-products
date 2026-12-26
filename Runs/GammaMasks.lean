module

public import Runs.GammaStrips
public import OAI.NumberTheory.ABC.Transport.BoxBoundary

@[expose] public section

/-! Entry bounds and uniform matching in the integer mask box.
The direct displacement argument applies also to small values of s. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial Finset Real OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Transport (Match Box boxWidth)

variable {s A N B r m j T : ℕ} {L : ℝ}

theorem entry_init_bound (a : CoeffBox N B r) (hr : 0 < r) (u : Root s) :
    (entry (mask s (poly a) 0) u).natAbs ≤ s.factorial ^ s * (B * r ^ N) := by
  rw [mask_zero, entry_column]
  split
  · have hi : u.i.val < s := by have := u.lt; omega
    rw [jet, eval_iterate_derivative, taylor_zero, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, ← mul_assoc]
    refine Nat.mul_le_mul ?_ ((poly_bound a _).trans (radius_le hr _))
    calc
      _ ≤ s.factorial ^ (s-1-u.i.val) * s.factorial :=
        Nat.mul_le_mul_left _ (Nat.factorial_le hi.le)
      _ ≤ _ := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega)
  · simp

theorem entry_block_bound (hj : j ≤ m) (hm : 0 < m) (u : Root s) :
    (entry (block s (j : ℤ)) u).natAbs ≤ s.factorial ^ s * m ^ s := by
  rw [entry_block]
  split
  · simp
  · rw [expTerm, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans
        (Nat.pow_le_pow_right (Nat.factorial_pos _) u.step_le))
      ((Nat.pow_le_pow_left hj _).trans (Nat.pow_le_pow_right hm u.step_le))

/-- Common entry bound for the initial masks and all node offsets. -/
def maskBound (s N B r m : ℕ) := s.factorial ^ s * max (B * r ^ N) (m ^ s)

theorem box_injective : Function.Injective (Box.val : Box s L → G s ℤ) := by
  intro x y h
  apply Box.equivCoord.injective
  change x.coord = y.coord
  funext u
  apply Fin.ext
  have he := congrArg (fun g : G s ℤ => entry g u) h
  simpa only [Box.entry_val, Int.natCast_inj] using he

theorem box_exists {g : G s ℤ} (h : ∀ u, 0 ≤ entry g u ∧ entry g u < boxWidth L u) :
    ∃ a : Box s L, a.val = g := by
  let a : Box s L := ⟨fun u => ⟨(entry g u).toNat, by have := h u; omega⟩⟩
  refine ⟨a, entry_ext fun u => ?_⟩
  rw [Box.entry_val]
  exact Int.toNat_of_nonneg (h u).1

def maskMargin (L : ℝ) (T : ℕ) (u : Root s) : ℕ :=
  ⌊((s : ℝ)+2) * T * exp (((u.step : ℝ)-1) * L)⌋₊

theorem mask_displacement (hL : 0 ≤ L) (x : Box s L) {z : G s ℤ}
    (hz : ∀ u, (entry z u).natAbs ≤ T) (u : Root s) :
    (entry (x.val * z) u - entry x.val u).natAbs ≤ maskMargin L T u := by
  let E := exp (((u.step : ℝ)-1) * L)
  have he : 1 ≤ E := one_le_exp (mul_nonneg (sub_nonneg.mpr
    (by exact_mod_cast u.step_pos)) hL)
  have hz' (v : Root s) : |((entry z v : ℤ) : ℝ)| ≤ T := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le]
    exact hz v
  have hsum : ∑ k : u.Mid, |((entry x.val (u.left k) : ℤ) : ℝ) * (entry z (u.right k) : ℤ)| ≤
      ((s : ℝ)+1) * (E * T) := by
    calc
      _ ≤ ∑ _k : u.Mid, E * T := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        apply mul_le_mul _ (hz' _) (abs_nonneg _) (by unfold E; positivity)
        rw [Box.entry_val, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        apply (Box.coord_lt x _).le.trans
        apply exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ hL
        rw [le_sub_iff_add_le]
        exact_mod_cast u.step_left_lt k
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast u.card_mid_le)
          (by unfold E; positivity)
  apply Nat.le_floor
  rw [Nat.cast_natAbs, Int.cast_abs, entry_mul, Int.cast_sub, Int.cast_add, Int.cast_add,
    Int.cast_sum, add_assoc, add_sub_cancel_left]
  simp only [Int.cast_mul]
  apply (abs_add_le _ _).trans
  apply (add_le_add (hz' u) ((Finset.abs_sum_le_sum_abs _ _).trans hsum)).trans
  change (T : ℝ) + _ ≤ ((s : ℝ) + 2) * T * E
  nlinarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) T)]

/-- A width test explicitly in terms of the entry bound and the integer loss scale. -/
theorem match_mask (hA : 0 < A) (hL : 0 ≤ L) {z : G s ℤ}
    (hz : ∀ u, (entry z u).natAbs ≤ T)
    (hw : (A : ℝ) * (s : ℝ)^2 * 2 * (s+2) * T ≤ exp L) :
    Match (fun x : Box s L => x.val * z) Box.val (1 / (A : ℝ)) := by
  apply match_of_width (fun u : Root s => boxWidth L u) (maskMargin L T) Box.equivCoord
    ((mul_left_injective z).comp box_injective) hA
  · intro u
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ (A : ℝ) * (s : ℝ)^2 * 2 * ((s+2) * T * exp (((u.step : ℝ)-1) * L)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Root.card_le s) (by positivity))
          (by positivity)) (Nat.floor_le (by positivity)) (by positivity) (by positivity)
      _ = ((A : ℝ) * (s : ℝ)^2 * 2 * (s+2) * T) * exp (((u.step : ℝ)-1) * L) := by ring
      _ ≤ exp L * exp (((u.step : ℝ)-1) * L) :=
        mul_le_mul_of_nonneg_right hw (exp_pos _).le
      _ = exp (u.step * L) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := Nat.le_ceil _
  · intro x hx
    apply box_exists
    intro u
    have h := mask_displacement hL x hz u
    rw [Box.entry_val] at h
    have hu : maskMargin L T u ≤ (x.coord u).val ∧
        (x.coord u).val + maskMargin L T u < boxWidth L u := hx u
    simp only [Function.comp_apply]
    omega

end Consecutive.Gamma
