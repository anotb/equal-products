module

public import Runs.CRTHomogeneous

/-!
# Splitting off the common divisor

Every low-weight remainder term has the prescribed power of the base
of the common divisor. The remaining terms have negligible jets.
-/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

open CSym
variable {p s B : ℕ} [NeZero s] {K : Type} [Field K]

/-- The cost splits into the ordinary order in the base divisor and
the inflated slot weight of the two formal remainders. -/
theorem charge_weight (m : CSym × Fin s →₀ ℕ) :
    weight (charge p) m = m (divisor, 0) + ((s:ℝ) + 2) * weight (remWeight p) m := by
  have hw : (charge p : CSym × Fin s → ℝ) =
      Pi.single (divisor, 0) 1 + ((s:ℝ) + 2) • remWeight p := by
    ext ⟨i,j⟩
    have he : j.val = 0 ↔ j = 0 := ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩
    cases i <;> simp [charge, Pi.single_apply, remWeight, scaledWt, wt, he]
  rw [hw, weight_add, weight_smul, Finsupp.weight_single_index, nsmul_eq_mul, mul_one]

section Monomial
variable {σ : Type} {x : σ} {g : MvPolynomial σ K} {w : σ → ℝ} {d : ℝ}

/-- Componentwise divisibility implies divisibility of the polynomial. -/
theorem slot_pow_dvd (h : ∀ m ∈ g.support, B ≤ m x) : X x ^ B ∣ g := by
  rw [g.as_sum]
  refine dvd_sum fun m hm => ⟨monomial (m - Finsupp.single x B) (g.coeff m), ?_⟩
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (h m hm))]

/-- Removing a variable power of nonnegative weight preserves upper
bounds. No degree-of-product equality is needed. -/
theorem deg_remove_power (h : Deg w d (X x ^ B * g)) (hw : 0 ≤ w x) : Deg w d g := by
  intro m hm
  rw [X_pow_eq_monomial] at h
  have hs : Finsupp.single x B + m ∈ (monomial (Finsupp.single x B) 1 * g).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp hm
  have hl : weight w (Finsupp.single x B + m) ≤ d := h _ hs
  rw [map_add, Finsupp.weight_single] at hl
  exact (le_add_of_nonneg_left (nsmul_nonneg hw B)).trans hl

end Monomial

theorem split_divisor {F : WP CSym s K} {P D : ℝ}
    (hF : Low (charge p) (B + ((s:ℝ) + 2) * P) F)
    (hD : Deg (wt p) D F) :
    ∃ L : WP CSym s K, Deg (wt p) D L ∧
      High (remWeight p) P (F - X (divisor, 0) ^ B * L) := by
  let c := fun m : CSym × Fin s →₀ ℕ => B ≤ m (divisor, 0)
  obtain ⟨L,hL⟩ := slot_pow_dvd (g := keep c F) (B := B) (x := (divisor,0)) (onSupp_keep _ _)
  refine ⟨L, deg_remove_power (x := (divisor,0)) (B := B) (hL ▸ hD.keep c)
    (wt_nonneg p _), ?_⟩
  rw [← hL]
  intro m hm
  have he : m (divisor,0) < B := lt_of_not_ge (onSupp_sub_keep c F _ hm)
  have hlow : (B : ℝ) + ((s:ℝ) + 2) * P ≤ weight (charge p) m := (hF.sub (hF.keep c)) m hm
  rw [charge_weight] at hlow
  have hdeg : (m (divisor,0) : ℝ) < B := Nat.cast_lt.mpr he
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (s:ℝ) + 2)
  linarith

end Consecutive.WittGrid.CRT
