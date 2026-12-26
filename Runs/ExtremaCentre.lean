module

public import Runs.ExtremaCounting

@[expose] public section

noncomputable section

namespace Consecutive.Extrema

open Polynomial Finset

variable {a b k l i j : ℕ}

/-- For even degree, remove the rational midpoint from the derivative.
Every remaining critical value then comes from a pair of critical points. -/
theorem omit_centre (hb : 0 < b) (hl : 2 ≤ l) (he : l % 2 = 0) :
    ∃ B : ℚ[X], B ∣ (poly b l).derivative ∧ B.natDegree = l-2 ∧
      (values (poly b l) B).ncard ≤ l/2-1 := by
  let m : ℚ := (-(l:ℚ)-1)/2
  have hc : node l (l/2) = algebraMap ℚ ℝ m := by
    rw [even_center hl he]
    simp [m]
  have hm : (X-C m) ∣ (poly b l).derivative := by
    have hn := node_critical hb (mem_Ico.mpr (by omega : 1 ≤ l/2 ∧ l/2 < l))
    rw [hc, mem_rootSet, aeval_def, eval₂_at_apply] at hn
    rw [dvd_iff_isRoot, IsRoot]
    exact (algebraMap ℚ ℝ).injective (hn.2.trans (map_zero _).symm)
  obtain ⟨B, eq⟩ := hm
  have hd := deriv_nonzero hb (by omega : 0 < l)
  have hn : B ≠ 0 := by
    intro e
    rw [e, mul_zero] at eq
    exact hd eq
  have hn' : ∀ v ∈ B.rootSet ℝ, v ≠ node l (l/2) := by
    intro v hv hv'
    have hp := (separable_def _).mp (critical_sep hb (by omega : 0 < l))
    have hor := (hp.map (aeval v).toRingHom).ne_zero_or_ne_zero
    have heB := (mem_rootSet.mp hv).2
    have heC : aeval v (X-C m) = 0 := by simp [hv', hc]
    change aeval v _ ≠ 0 ∨ aeval v _ ≠ 0 at hor
    rw [eq, derivative_mul, map_add, map_mul, map_mul, map_mul, heB, heC] at hor
    simp at hor
  refine ⟨B, ⟨_, eq.trans (mul_comm ..)⟩, ?_, ?_⟩
  · have hd' := deriv_degree hb l
    rw [eq, natDegree_mul (X_sub_C_ne_zero m) hn, natDegree_X_sub_C] at hd'
    omega
  · have hs : values (poly b l) B ⊆ value b l '' (↑(Ico 1 (l/2)) : Set ℕ) := by
      rintro _ ⟨v, hv, rfl⟩
      have hcrit : v ∈ (poly b l).derivative.rootSet ℝ := by
        rw [mem_rootSet_of_ne hd, eq, map_mul, (mem_rootSet.mp hv).2, mul_zero]
      rw [critical_eq hb] at hcrit
      obtain ⟨j, hj, rfl⟩ := hcrit
      have hne : j ≠ l/2 := by
        intro e
        exact hn' _ hv (by rw [e])
      have hj₁ : j ∈ Ico 1 l := hj
      rw [mem_Ico] at hj₁
      have hm : fold l j ∈ Ico 1 (l/2) := by
        rw [fold, mem_Ico]
        omega
      refine ⟨fold l j, hm, ?_⟩
      change value b l (fold l j) = value b l j
      rcases le_total j (l-j) with h | h
      · rw [fold, min_eq_left h]
      · rw [fold, min_eq_right h, even_reflect b he hj]
    refine (Set.ncard_le_ncard hs).trans
      ((Set.ncard_image_le (Finset.finite_toSet _)).trans ?_)
    rw [Set.ncard_coe_finset, Nat.card_Ico]

end Consecutive.Extrema

end
