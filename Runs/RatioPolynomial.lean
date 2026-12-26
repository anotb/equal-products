module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Reducing the number of shifts by one

For three shifts m < t < M map X to (X-m)^a (X-M)^b, where
a = 2(t-m) and b = 2(M-t). The images of the two endpoints agree
and t is a critical point. Even exponents keep all images nonnegative.

The product over the image set has the old linear factors and a further
a+b-1 factors supported on the same three shifts. We prove the divisibility
over the integers, so that it survives evaluation at every integer. -/

@[expose] public section

namespace Consecutive.Ratio

open Polynomial Finset

namespace Cover

variable {S T : Finset ℕ} {m t M a b n : ℕ}

noncomputable def rootsPoly (S : Finset ℕ) : ℤ[X] :=
  ∏ i ∈ S, (X - C (i : ℤ))

theorem rootsPoly_erase (hm : m ∈ S) :
    rootsPoly S = (X - C (m : ℤ)) * rootsPoly (S.erase m) :=
  (mul_prod_erase _ _ hm).symm

theorem eval_rootsPoly (hm : m ∈ S) : (rootsPoly S).eval (m : ℤ) = 0 := by
  rw [rootsPoly_erase hm]
  simp

private theorem rootsPoly_dvd {Q : ℤ[X]} (h : ∀ i ∈ S, Q.eval (i : ℤ) = 0) : rootsPoly S ∣ Q := by
  induction S using Finset.induction_on generalizing Q with
  | empty => simp [rootsPoly]
  | @insert i S hi ih =>
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot (i : ℤ) from h i (mem_insert_self _ _))
    have hr : rootsPoly S ∣ R := by
      apply ih
      intro j hj
      have hj' := h j (mem_insert_of_mem hj)
      rw [hR, eval_mul, eval_sub, eval_X, eval_C] at hj'
      exact (mul_eq_zero.mp hj').resolve_left (by
        have : j ≠ i := ne_of_mem_of_not_mem hj hi
        omega)
    rw [hR, rootsPoly_erase (mem_insert_self _ _), erase_insert hi]
    exact mul_dvd_mul_left _ hr

private theorem repeated_dvd {Q : ℤ[X]} (ht : t ∈ S)
    (h : ∀ i ∈ S, Q.eval (i : ℤ) = 0) (h' : Q.derivative.eval (t : ℤ) = 0) :
    (X - C (t : ℤ)) * rootsPoly S ∣ Q := by
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot (t : ℤ) from h t ht)
  rw [hR]
  apply mul_dvd_mul_left
  refine rootsPoly_dvd ?_
  intro j hj
  by_cases he : j = t
  · subst j
    rw [hR, derivative_mul, derivative_X_sub_C] at h'
    simpa using h'
  · have hj' := h j hj
    rw [hR, eval_mul, eval_sub, eval_X, eval_C] at hj'
    exact (mul_eq_zero.mp hj').resolve_left (by omega)

noncomputable def branch (m M a b : ℕ) : ℤ[X] :=
  (X - C (m : ℤ)) ^ a * (X - C (M : ℤ)) ^ b

noncomputable def imagePoint (m M a b i : ℕ) : ℕ :=
  ((branch m M a b).eval (i : ℤ)).toNat

theorem cast_imagePoint (ha : Even a) (hb : Even b) (i : ℕ) :
    (imagePoint m M a b i : ℤ) = (branch m M a b).eval (i : ℤ) := by
  apply Int.toNat_of_nonneg
  simp only [branch, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  exact mul_nonneg (ha.pow_nonneg _) (hb.pow_nonneg _)

theorem imagePoint_eq (hm : m ≤ n) (hM : M ≤ n) :
    imagePoint m M a b n = (n-m)^a * (n-M)^b := by
  unfold imagePoint
  simp only [branch, eval_mul, eval_pow, eval_sub, eval_X, eval_C, ← Int.natCast_sub hm,
    ← Int.natCast_sub hM, ← Int.natCast_pow, ← Int.natCast_mul, Int.toNat_natCast]

theorem imagePoint_left (ha : 0 < a) : imagePoint m M a b m = 0 := by
  simp [imagePoint, branch, zero_pow ha.ne']

theorem imagePoint_right (hb : 0 < b) : imagePoint m M a b M = 0 := by
  simp [imagePoint, branch, zero_pow hb.ne']

theorem card_image_lt (hm : m ∈ S) (hM : M ∈ S) (h : m < M)
    (ha : 0 < a) (hb : 0 < b) : #(S.image (imagePoint m M a b)) < #S := by
  apply lt_of_le_of_ne Finset.card_image_le
  intro he
  exact h.ne (injOn_of_card_image_eq he hm hM
    ((imagePoint_left ha).trans (imagePoint_right hb).symm))

theorem imagePoint_bounds (h : m < M) (ha : 0 < a) (hn : M < n) :
    n - M ≤ imagePoint m M a b n ∧ imagePoint m M a b n ≤ n ^ (a+b) := by
  rw [imagePoint_eq (by omega) hn.le, pow_add]
  exact ⟨(show n-M ≤ n-m by omega).trans ((Nat.le_self_pow ha.ne' _).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))),
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le _ _) _) (Nat.pow_le_pow_left (Nat.sub_le _ _) _)⟩

theorem critical (h₁ : m < t) (h₂ : t < M) (ha : a = 2*(t-m)) (hb : b = 2*(M-t)) :
    (branch m M a b).derivative.eval (t : ℤ) = 0 := by
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have he : (a : ℤ) * (t-M : ℤ) + (b : ℤ) * (t-m : ℤ) = 0 := by
    rw [ha, hb]
    push_cast [Int.natCast_sub h₁.le, Int.natCast_sub h₂.le]
    ring
  simp only [branch, derivative_mul, derivative_pow, derivative_X_sub_C, mul_one,
    eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  rw [← pow_sub_one_mul ha'.ne' (t-m : ℤ), ← pow_sub_one_mul hb'.ne' (t-M : ℤ)]
  linear_combination ((t-m : ℤ)^(a-1) * (t-M : ℤ)^(b-1)) * he

noncomputable def extraPoly (m t M a b : ℕ) : ℤ[X] :=
  (X - C (m : ℤ)) ^ (a-1) * (X - C (M : ℤ)) ^ (b-1) * (X - C (t : ℤ))

theorem poly_dvd (hm : m ∈ S) (ht : t ∈ S) (hM : M ∈ S) (h₁ : m < t) (h₂ : t < M)
    (ha : a = 2*(t-m)) (hb : b = 2*(M-t)) (hT : T = S.image (imagePoint m M a b)) :
    rootsPoly S * extraPoly m t M a b ∣ (rootsPoly T).comp (branch m M a b) := by
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have hv (i : ℕ) := cast_imagePoint (m := m) (M := M)
    (show Even a from ⟨t-m, by omega⟩) (show Even b from ⟨M-t, by omega⟩) i
  let R := (S.erase m).erase M
  have ht' : t ∈ R := mem_erase.mpr ⟨h₂.ne, mem_erase.mpr ⟨h₁.ne', ht⟩⟩
  have hz : 0 ∈ T := by
    rw [hT]
    exact mem_image.mpr ⟨m, hm, imagePoint_left ha'⟩
  have hr : (X - C (t : ℤ)) * rootsPoly R ∣
      (rootsPoly (T.erase 0)).comp (branch m M a b) := by
    apply repeated_dvd ht'
    · intro j hj
      obtain ⟨hjM, hj'⟩ := mem_erase.mp hj
      obtain ⟨hjm, hjs⟩ := mem_erase.mp hj'
      rw [eval_comp, ← hv]
      apply eval_rootsPoly
      refine mem_erase.mpr ⟨?_, hT.symm ▸ mem_image_of_mem _ hjs⟩
      intro hz'
      have hn := hv j
      rw [hz'] at hn
      have h₃ : (j : ℤ) - m ≠ 0 := by omega
      have h₄ : (j : ℤ) - M ≠ 0 := by omega
      simp only [branch, eval_mul, eval_pow, eval_sub, eval_X, eval_C, Nat.cast_zero] at hn
      exact mul_ne_zero (pow_ne_zero _ h₃) (pow_ne_zero _ h₄) hn.symm
    · rw [derivative_comp, eval_mul, critical h₁ h₂ ha hb, zero_mul]
  have hM' : M ∈ S.erase m := mem_erase.mpr ⟨by omega, hM⟩
  rw [rootsPoly_erase hz, mul_comp, sub_comp, X_comp, C_comp, Nat.cast_zero, C_0, sub_zero]
  have he : rootsPoly S * extraPoly m t M a b =
      branch m M a b * ((X - C (t : ℤ)) * rootsPoly R) := by
    rw [rootsPoly_erase hm, rootsPoly_erase hM', extraPoly, branch,
      ← pow_sub_one_mul ha'.ne', ← pow_sub_one_mul hb'.ne']
    dsimp only [R]
    ring
  rw [he]
  exact mul_dvd_mul_left _ hr

end Cover

end Consecutive.Ratio
