module

public import Runs.ProjDivide

/-!
# Energy bounds on the residual monomials

After removing the two zeroth-slot powers, every remaining slot in the
two rows has ordinary weight at most its energy. The other coordinates
may have any additional weight.
-/

@[expose] public section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ K : Type*} [DecidableEq σ] [Field K] {p m : ℕ}
  {w : σ → ℝ} {x y : σ} {d e : ℝ}

/-- The part of the degree outside the two distinguished coordinates. -/
def outside (x y : σ) (w : σ → ℝ) (i : σ) : ℝ :=
  if i = x ∨ i = y then 0 else w i

theorem outside_nonneg (x y : σ) (hw : ∀ i, 0 ≤ w i) :
    ∀ i, 0 ≤ outside x y w i := by
  intro i
  unfold outside
  split
  · exact le_rfl
  · exact hw _

/-- Residual exponents off the two zeroth slots. -/
def residual (x y : σ) (t : σ × Fin (m+1) →₀ ℕ) :=
  (t.erase (x,0)).erase (y,0)

theorem residual_le (x y : σ) (t : σ × Fin (m+1) →₀ ℕ) :
    residual x y t ≤ t := by
  intro i
  simp only [residual, Finsupp.erase_apply]
  split_ifs <;> simp

omit [DecidableEq σ] in
theorem monomial_residual (h : x ≠ y) (t : σ × Fin (m+1) →₀ ℕ) (c : K) :
    monomial t c =
      (X (x,(0 : Fin (m+1))) ^ (t (x,0)) * X (y,(0 : Fin (m+1))) ^ (t (y,0))) *
      monomial (residual x y t) c := by
  have hyx : (y,(0 : Fin (m+1))) ≠ (x,0) := by simp [Ne.symm h]
  rw [mul_assoc, ← monomial_single_add, ← monomial_single_add, residual,
    ← Finsupp.erase_ne (f := t) hyx, Finsupp.single_add_erase, Finsupp.single_add_erase]

theorem residual_cost (hw : ∀ i, 0 ≤ w i) {t : σ × Fin (m+1) →₀ ℕ}
    (hn : Finsupp.weight (energy p) t ≤ e)
    (hd : Finsupp.weight (scaledWt p (outside x y w)) t ≤ d) :
    Finsupp.weight (scaledWt p w) (residual x y t) ≤ d + e * max (w x) (w y) := by
  let M := max (w x) (w y)
  have hM : 0 ≤ M := le_trans (hw x) (le_max_left ..)
  let v : σ × Fin (m+1) → ℝ := scaledWt p (outside x y w) + M • energy p
  have he : Finsupp.weight (scaledWt p w) (residual x y t) ≤ Finsupp.weight v (residual x y t) := by
    apply Finset.sum_le_sum
    rintro ⟨i,j⟩ h
    apply nsmul_le_nsmul_right
    change w i * wt p (i,j) ≤ outside x y w i * wt p (i,j) + M * (j.val * wt p (i,j))
    unfold outside
    split
    next hi =>
      have hj : 1 ≤ j.val := by
        by_contra! h'
        have hz : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h'))
        subst j
        rcases hi with rfl|rfl <;> simp [residual] at h
      have hi' : w i ≤ M := by
        rcases hi with rfl|rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      rw [zero_mul, zero_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hi'.trans (le_mul_of_one_le_right hM (Nat.one_le_cast.mpr hj))) (wt_nonneg _ _)
    · exact le_add_of_nonneg_right (mul_nonneg hM
        (mul_nonneg (Nat.cast_nonneg _) (wt_nonneg _ _)))
  refine he.trans ?_
  unfold v
  rw [weight_add, weight_smul, mul_comm e]
  have ht := residual_le x y t
  exact add_le_add ((weight_monotone (scaledWt_nonneg p (outside_nonneg x y hw)) ht).trans hd)
    (mul_le_mul_of_nonneg_left ((weight_monotone (energy_nonneg p) ht).trans hn) hM)

end Consecutive.Detect
