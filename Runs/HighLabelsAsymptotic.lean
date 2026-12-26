module

public import Runs.HighLabelsLifts

/-!
# Simultaneous height bounds for any fixed dyadic prime scale
-/

@[expose] public section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Ratio MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

open Real Filter Final

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ} {η B : ℝ}

/-- Uniformity in the finite set of primes. The chosen set can depend
on the individual pair of endpoints. -/
theorem lifts_eventually (P : Plan U γ) (hs : PairShape x k y l M)
    (hω : 0 < ω) (hη : 0 < η) (hB : 0 < B) {s : ℕ} (hs' : 0 < s) :
    ∀ᶠ n in atTop, ∀ E, Frame P (x n) (k n) (y n) (l n) (M n) ω E →
      ∀ S : Finset ℕ, (∀ p ∈ S, M n < p ∧ (p:ℝ) ≤ B*M n) →
        P.Lifts (x n) (k n) (y n) (l n) (M n) ω η s S := by
  let C := 5*P.labelCap ω+3
  have hC : 0 < C := by
    unfold C
    linarith only [P.labelCap_one ω]
  let α := min η (ω*η/C)
  have hα : 0 < α := lt_min hη (div_pos (mul_pos hω hη) hC)
  have hαω : (5*P.labelCap ω+3)*α ≤ ω*η := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right ..)
  have hαU := mul_pos hα (inv_pos.mpr P.U_pos)
  filter_upwards [hs.prime_log_small s hB hαU, hs.small_const 2 1 zero_lt_one,
    (hs.mass_large.const_mul_atTop hα).eventually (eventually_ge_atTop 1),
    P.leading_eventually hs hα, P.multiplier_eventually hs ω hη] with n hl hk hM ht hf
  intro E h S hS
  rw [one_mul,mul_comm] at hk
  refine h.lifts hα (min_le_left ..) hαω hM hs' ?_ ?_ ht (hf E h)
  · intro p hp
    exact_mod_cast hk.trans (hS p hp).1
  · intro p hp
    exact hl p (Nat.cast_pos.mp (h.mass.trans (hS p hp).1)) (hS p hp).2

theorem axis_eventually (P : Plan U γ) (hs : PairShape x k y l M)
    {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n in atTop, ∀ E, Frame P (x n) (k n) (y n) (l n) (M n) ω E →
      ∀ i, axisCost (x n) (y n) (M n) i ≤ K⁻¹ := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hs.fst).eventually
      (eventually_ge_atTop (K*U)),
    (tendsto_natCast_atTop_atTop.comp hs.snd).eventually
      (eventually_ge_atTop (K*U))] with n hk hl
  intro E h i
  have hu : ((P.table (k n) (l n)).k i:ℝ) * axisCost (x n) (y n) (M n) i ≤ U :=
    by cases i; exact h.upperX'; exact h.upperY'
  have hc : K*U ≤ ((P.table (k n) (l n)).k i:ℝ) := by cases i; exact hk; exact hl
  have hr := (mul_le_mul_of_nonneg_right hc (h.axis i).1.le).trans hu
  rw [mul_right_comm] at hr
  rw [← one_div, le_div_iff₀ hK, mul_comm]
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact hr) P.U_pos

end Consecutive.Elim.Plan
