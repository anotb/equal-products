module

public import OAI.NumberTheory.ABC.Transport.HermiteMatrix
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! Local normalization of the integral Hermite basis.
The row correction is performed in a finite quotient first. Its coefficients
can therefore be lifted through uniformly small nonnegative integers. -/

noncomputable section

namespace Consecutive.Gamma.Correction

open Polynomial Finset OAI.NumberTheory.ABC.Transport.Hermite

variable {m ν b M ℓ : ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- Recover a Taylor coefficient from the first ν coefficients after a nilpotent shift. -/
theorem finite_taylor (Q : R[X]) {z : R} (hz : z ^ b = 0) {i : ℕ} (hi : i+b ≤ ν) :
    (∑ k : Fin ν, z ^ (k.val-i) * (k.val.choose i : R) * Q.coeff k.val) =
       (taylor z Q).coeff i := by
  have hd : Q.natDegree < ν + (Q.natDegree + 1) := by omega
  conv_rhs => rw [Q.as_sum_range_C_mul_X_pow' hd]
  simp only [map_sum, taylor_mul, taylor_C, taylor_X_pow, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_C_pow]
  rw [sum_range_add, sum_eq_zero (s := range (Q.natDegree + 1)), add_zero]
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro k _
    rw [show ν + k - i = b + (ν + k - i - b) by omega, pow_add, hz]
    simp

/-- Mixing the Taylor orders within a node, translated by the opposite shift. -/
def mix (z : R) : Matrix (Slot m ν) (Slot m ν) R :=
  Matrix.of fun i j => if i.1 = j.1 then
    (-z) ^ (j.2.val-i.2.val) * (j.2.val.choose i.2.val : R) else 0

theorem mix_off (z : R) (i j : Slot m ν) (h : i.1 ≠ j.1) : mix z i j = 0 := by
  simp [mix, h]

theorem mix_low {z : R} (hz : z ^ b = 0) (i j : Slot m ν) (hi : i.2.val + b ≤ ν) :
    (mix (m := m) (ν := ν) z * matrix (m := m) (ν := ν) z) i j = matrix (0 : R) i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem i.1 (mem_univ _) ?_]
  · have hn : (-z) ^ b = 0 := by rw [neg_pow, hz, mul_zero]
    simp only [mix, Matrix.of_apply, ite_true, matrix, sample_apply]
    rw [finite_taylor _ hn hi, taylor_taylor, neg_add_cancel_left, zero_add]
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro n _
    simp [mix, hk.symm]

/-- The basis change at the original nodes is invertible modulo every power of
a prime as soon as the nodes are distinct modulo that prime. -/
theorem basis_unit [Fact ℓ.Prime] (hl : m ≤ ℓ) (hb : 0 < b) :
    IsUnit (matrix (m := m) (ν := ν) (0 : ZMod (ℓ ^ b))).det := by
  let φ := ZMod.castHom (dvd_pow_self ℓ hb.ne') (ZMod ℓ)
  let d := (matrix (m := m) (ν := ν) (0 : ZMod (ℓ^b))).det
  have hn : φ d ≠ 0 := by
    unfold d
    rw [φ.map_det]
    change ((matrix (m := m) (ν := ν) (0 : ZMod (ℓ^b))).map φ).det ≠ 0
    rw [matrix_map, map_zero]
    have hinj : Function.Injective (fun i : Fin m => (i.val : ZMod ℓ)) :=
      fun i j e => Fin.ext
        (CharP.natCast_injOn_Iio _ ℓ (i.isLt.trans_le hl) (j.isLt.trans_le hl) e)
    exact det_ne_zero hinj 0
  have hd : (d.val : ZMod (ℓ^b)) = d := ZMod.natCast_zmod_val _
  change IsUnit d
  rw [← hd, ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : ℓ.Prime) hb]
  intro h
  apply hn
  rw [← hd, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr h

/-- Matrices mixing only orders in the same node retain that property under inversion. -/
theorem inv_off {U : Matrix (Slot m ν) (Slot m ν) R} (hU : IsUnit U.det)
    (hoff : ∀ i j : Slot m ν, i.1 ≠ j.1 → U i j = 0)
    (i j : Slot m ν) (h : i.1 ≠ j.1) : U⁻¹ i j = 0 := by
  let d : Slot m ν → R := fun k => if i.1 = k.1 then 1 else 0
  let D := Matrix.diagonal d
  have hc : D * U = U * D := by
    ext k l
    rw [show D = _ from rfl, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases he : k.1 = l.1
    · simp only [d, he, mul_comm]
    · rw [hoff _ _ he, zero_mul, mul_zero]
  have hc' : D * U⁻¹ = U⁻¹ * D := by
    calc
      _ = (U⁻¹ * U) * (D * U⁻¹) := by rw [Matrix.nonsing_inv_mul _ hU, one_mul]
      _ = U⁻¹ * ((U * D) * U⁻¹) := by simp only [mul_assoc]
      _ = U⁻¹ * D := by rw [← hc, mul_assoc D, Matrix.mul_nonsing_inv _ hU, mul_one]
  have he := congrArg (fun A : Matrix (Slot m ν) (Slot m ν) R => A i j) hc'
  simpa [D, Matrix.diagonal_mul, Matrix.mul_diagonal, d, h] using he

end Consecutive.Gamma.Correction
