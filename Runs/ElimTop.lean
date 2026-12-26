module

public import Runs.ElimSyz
public import Runs.DetectLaurent

/-!
# Isolating the highest coefficient with small translates

The leading coefficient in Y can be extracted from d+1 vertical
translates whenever the degree d is smaller than the characteristic.
-/

@[expose] public section
namespace Consecutive.Elim
open MvPolynomial Finset
open scoped Polynomial

variable {F : Type*} [Field F]

lemma as_sum_Y (B : MvPolynomial Bool F) {n : ℕ} (hb : degreeOf true B < n) :
    B = ∑ j ∈ range n, atX ((tower B).coeff j) * X true ^ j := by
  apply tower_injective
  simp only [map_sum, map_mul, map_pow, tower_atX, tower_Y]
  exact Polynomial.as_sum_range_C_mul_X_pow' (tower B) (by rwa [tower_Y_degree])

lemma move_atX (v : F) (P : F[X]) : move 0 v (atX P) = atX P := by
  apply tower_injective
  simp

lemma move_atY (v : F) (P : F[X]) :
    move 0 v (atY P) = atY (Polynomial.taylor v P) := by
  apply tower_injective
  simp only [tower_move_Y, tower_atY, Polynomial.taylor_apply, Polynomial.map_comp,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]

lemma weight_top {n : ℕ} {v : Fin n → F} (hv : Function.Injective v)
    {a : ℕ} (ha : a < n) :
    (∑ i, C (Consecutive.Detect.weight univ v i) * (X true + C (v i)) ^ a) =
      if n - 1 = a then 1 else 0 := by
  have h := congrArg (atY (F := F)) (Consecutive.Detect.weight_shifted_moment
    (s := univ) (a := a) hv.injOn (by simpa using ha))
  simpa [atY, algebraMap_eq, apply_ite] using h

/-- Exact coefficient identity, with arbitrary distinct nodes. -/
theorem top_coeff {n : ℕ} (B : MvPolynomial Bool F)
    (hd : B.degreeOf true = n) {v : Fin (n+1) → F} (hv : Function.Injective v) :
    (∑ i, C (Consecutive.Detect.weight univ v i) * move 0 (v i) B) =
      atX ((tower B).coeff n) := by
  conv_lhs => rw [as_sum_Y B (n := n+1) (by omega)]
  simp only [map_sum, map_mul, map_pow, move_atX, move_X, ite_true, mul_sum]
  rw [sum_comm]
  have H (a : ℕ) (ha : a ∈ range (n+1)) :
      (∑ i, C (Consecutive.Detect.weight univ v i) *
        (atX ((tower B).coeff a) * (X true + C (v i)) ^ a)) =
      if n = a then atX ((tower B).coeff a) else 0 := by
    simp_rw [mul_left_comm (C _) (atX _) _, ← mul_sum, weight_top hv (mem_range.mp ha)]
    split <;> simp_all
  rw [sum_congr rfl H]
  simp

lemma weights_pad {l r : ℕ} (h : r ≤ l) (u : Fin r → F) :
    ∃ c : Fin l → F, ∀ B : MvPolynomial Bool F,
      (∑ i, C (c i) * move 0 (i.val : F) B) =
        ∑ j, C (u j) * move 0 (j.val : F) B := by
  refine ⟨fun i => ∑ j, if Fin.castLE h j = i then u j else 0, fun B => ?_⟩
  simp only [map_sum, Finset.sum_mul, apply_ite, map_zero, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- Eliminate Y at no additional degree cost in X. -/
theorem isolate_X {d l : ℕ} {B : MvPolynomial Bool F} (hB : B ≠ 0)
    (hX : degreeOf false B ≤ d) (hY : degreeOf true B < l)
    (hchar : Function.Injective (fun i : Fin l => (i.val : F))) :
    ∃ R : F[X], ∃ c : Fin l → F, R.Monic ∧ R.natDegree ≤ d ∧
      atX R = ∑ i, C (c i) * move 0 (i.val : F) B := by
  let n := B.degreeOf true
  let h : n+1 ≤ l := hY
  let v (i : Fin (n+1)) := (i.val : F)
  have hv : Function.Injective v := by
    intro i j e
    exact Fin.ext (congrArg (@Fin.val l) (hchar (a₁ := Fin.castLE h i) (a₂ := Fin.castLE h j) e))
  let P := (tower B).coeff n
  have hp : P ≠ 0 := by
    have ne : tower B ≠ 0 := fun hz => hB (tower_injective (hz.trans (map_zero _).symm))
    simpa only [Polynomial.leadingCoeff, tower_Y_degree] using
      Polynomial.leadingCoeff_ne_zero.mpr ne
  let b := P.leadingCoeff⁻¹
  obtain ⟨w,hw⟩ := weights_pad h (Consecutive.Detect.weight univ v)
  refine ⟨P * Polynomial.C b, fun i => b * w i, Polynomial.monic_mul_leadingCoeff_inv hp,
    Polynomial.natDegree_mul_le.trans ?_, ?_⟩
  · rw [Polynomial.natDegree_C, add_zero]
    exact (tower_X_le B).mpr hX _
  · have e : (∑ i, C (w i) * move 0 (i.val : F) B) = atX P :=
      (hw B).trans (top_coeff B rfl hv)
    have eb : atX (Polynomial.C b) = (C b : MvPolynomial Bool F) := by
      simp [atX, algebraMap_eq]
    rw [map_mul, eb, ← e, mul_comm, mul_sum]
    simp only [map_mul, mul_assoc]

end Consecutive.Elim
