module

public import Runs.CRTProbeNorm

/-!
# Taylor transport modulo an arbitrary prime power

If two centers agree modulo ℓ, moving a Taylor coefficient of order
at most j from one to the other with precision ℓ^b needs only the
coefficients through order j+b-1. The statement works over any
commutative ring and for an arbitrary common factor in place of ℓ.
-/

@[expose] public section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ R : Type} [CommRing R] {j J b : ℕ}
variable {x y : σ → R} {ℓ : R}

/-- The column matrix is independent of the row polynomial. -/
def columnShift (J j : ℕ) (x y : σ → R) : Matrix (Mon σ J) (Mon σ j) R :=
  Matrix.of fun r m => coeff m.val (translate (x-y) (monomial r.val 1))

theorem shift_term_dvd {δ : σ → R} (hd : ∀ i, ℓ ∣ δ i)
    {r m : σ →₀ ℕ} (ht : m.degree + b ≤ r.degree) (a : R) :
    ℓ^b ∣ coeff m (translate δ (monomial r a)) := by
  rw [coeff_translate_monomial]
  by_cases hm : m ≤ r
  · have hw : (r-m).degree + m.degree = r.degree := by
      rw [← map_add, tsub_add_cancel_of_le hm]
    apply dvd_mul_of_dvd_right
    apply (pow_dvd_pow ℓ (show b ≤ (r-m).degree by omega)).trans
    rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow_of_dvd (hd i) _)
  · simp [Finsupp.choose_eq_zero_iff.mpr hm]

theorem shift_tail_dvd {δ : σ → R} (hd : ∀ i, ℓ ∣ δ i)
    {P : MvPolynomial σ R} (hP : ∀ r, r.degree ≤ J → P.coeff r = 0)
    (ht : j+b ≤ J+1) (m : Mon σ j) :
    ℓ^b ∣ coeff m.val (translate δ P) := by
  rw [P.as_sum, map_sum, coeff_sum_apply]
  refine dvd_sum fun r hr => shift_term_dvd hd ?_ _
  have hbig : J < r.degree :=
    lt_of_not_ge fun h => mem_support_iff.mp hr (hP r h)
  have hm := m.le
  omega

variable [Fintype σ]

def keepThrough (J : ℕ) (P : MvPolynomial σ R) :=
  ∑ r : Mon σ J, C (P.coeff r.val) * monomial r.val 1

theorem keepThrough_coeff (J : ℕ) (P : MvPolynomial σ R)
    (r : σ →₀ ℕ) (hr : r.degree ≤ J) : coeff r (P - keepThrough J P) = 0 := by
  classical
  rw [coeff_sub_apply, keepThrough, coeff_sum_apply, Finset.sum_eq_single (⟨r,hr⟩ : Mon σ J)]
  · simp
  · intro q _ hq
    have hne : q.val ≠ r := fun e => hq (Mon.ext e)
    simp [hne]
  · simp

/-- The entire displacement is made after truncating the product. -/
theorem shift_dvd (hx : ∀ i, ℓ ∣ x i - y i) (ht : j+b ≤ J+1)
    (P : MvPolynomial σ R) (m : Mon σ j) :
    ℓ^b ∣ coeff m.val (translate x P) -
      ∑ r : Mon σ J, coeff r.val (translate y P) * columnShift J j x y r m := by
  have h := shift_tail_dvd (δ := x-y) hx (keepThrough_coeff J (translate y P)) ht m
  simpa only [map_sub, translate_translate, sub_add_cancel, coeff_sub_apply,
    keepThrough, map_sum, map_mul, translate_C, coeff_sum_apply, coeff_C_mul_apply,
    columnShift, Matrix.of_apply] using h

theorem shift_matrix_dvd {ι : Type} (hx : ∀ i, ℓ ∣ x i - y i)
    (ht : j+b ≤ J+1) (P : ι → MvPolynomial σ R) (r : ι) (m : Mon σ j) :
    ℓ^b ∣ coeff m.val (translate x (P r)) -
      (Matrix.of (fun q (n : Mon σ J) => coeff n.val (translate y (P q))) *
        columnShift J j x y) r m := by
  rw [Matrix.mul_apply]
  exact shift_dvd hx ht _ _

end Consecutive.IntegerProbe
