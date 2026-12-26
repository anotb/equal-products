module

public import Runs.ElimLine

/-!
# Rigidity of associates under translation
-/

public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {P Q : MvPolynomial Bool F}

lemma eq_C_of_bideg_zero (h : bideg P = 0) : ∃ c : F, P = C c := by
  unfold bideg at h
  have hY : (tower P).natDegree = 0 := by rw [tower_Y_degree]; omega
  have hX : degreeOf false P ≤ 0 := by omega
  have h0 := (tower_X_le P).mpr hX 0
  refine ⟨((tower P).coeff 0).coeff 0, tower_injective ?_⟩
  rw [tower_C]
  exact (Polynomial.eq_C_of_natDegree_eq_zero hY).trans
    (congrArg Polynomial.C (Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)))

lemma move_dvd_scalar (u v : F) (hp : P ≠ 0) (h : P ∣ move u v P) :
    ∃ c : F, move u v P = C c * P := by
  obtain ⟨Q,hQ⟩ := h
  have hne : Q ≠ 0 := right_ne_zero_of_mul (by rwa [← hQ, ne_eq, move_eq_zero])
  have hdeg : bideg (move u v P) = bideg P := by simp [bideg]
  rw [hQ,bideg_mul hp hne] at hdeg
  obtain ⟨c,hc⟩ := eq_C_of_bideg_zero (show bideg Q = 0 by omega)
  exact ⟨c,by rw [hQ,hc,mul_comm]⟩

lemma move_dvd_eq (u v : F) (h : P ∣ move u v P) : move u v P = P := by
  by_cases hp : P = 0
  · simp [hp]
  obtain ⟨c,hc⟩ := move_dvd_scalar u v hp h
  have ne : tower P ≠ 0 := fun e => hp (tower_injective (e.trans (map_zero _).symm))
  have hdeg : (shiftX u (tower P)).natDegree = (tower P).natDegree := by
    rw [← tower_move_X, tower_Y_degree, move_degree, tower_Y_degree]
  have hh := congrArg (fun B => (tower B).coeff (shiftX u (tower P)).natDegree) hc
  simp only [tower_move, Polynomial.coeff_taylor_natDegree, map_mul, tower_C,
    Polynomial.coeff_C_mul] at hh
  rw [Polynomial.leadingCoeff, hdeg, coeff_shiftX] at hh
  let p := (tower P).leadingCoeff
  have hpn : p ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ne
  change Polynomial.taylor u p = Polynomial.C c * p at hh
  have e := congrArg (fun f : F[X] => f.coeff p.natDegree) hh
  simp only [Polynomial.coeff_taylor_natDegree, Polynomial.coeff_C_mul] at e
  have hd : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpn
  have hone : c = 1 := mul_right_cancel₀ hd (e.symm.trans (one_mul _).symm)
  rw [hc, hone, map_one, one_mul]

lemma associated_move_sub (u v w z : F)
    (h : Associated (move u v P) (move w z P)) : move (w-u) (z-v) P = P := by
  apply move_dvd_eq
  have he := map_dvd (move (-u) (-v)) h.dvd
  simpa [move_move,sub_eq_add_neg,add_comm] using he

end Consecutive.Elim
