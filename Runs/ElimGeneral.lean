module

public import Runs.ElimJoin

/-!
# Separation of a bivariate polynomial by bounded shifts

Both lengths can vary. The normal directions, translation grid and
every degree budget below are determined before the field and the
polynomial are chosen.
-/

public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {A k l : ℕ}

/-- General elimination. It suffices to work with the single product
obtained here, because Euclidean division supplies the leading terms. -/
theorem general (hA : 1 ≤ A) (hak : A < k) (hal : A < l)
    (B : MvPolynomial Bool F) (hB : B ≠ 0)
    (hX : B.degreeOf false ≤ A*k) (hY : B.degreeOf true ≤ A*l)
    (hchar : Function.Injective
      (fun i : Fin (2*k*l + A*k + A*l + k + l + 1) => (i.val : F))) :
    ∃ P : Direction A k l → F[X], ∃ Q : Grid k l → MvPolynomial Bool F,
      (∀ ν, (P ν).Monic) ∧ (∀ ν, (P ν).natDegree ≤ (2*A*A+A)*ν.length) ∧
      (∀ j, (Q j).degreeOf false ≤ (2*A*A+2*A)*k) ∧
      (∀ j, (Q j).degreeOf true ≤ (2*A+1)*l) ∧
      (∏ ν, Polynomial.aeval (Direction.form F ν) (P ν)) =
        ∑ j, Q j * move (gridShift j false : F) (gridShift j true : F) B := by
  let N := 2*k*l + A*k + A*l + k + l + 1
  have hk : 0 < k := by omega
  have hl : 0 < l := by omega
  have hnk : k ≤ N := by unfold N; omega
  have hnl : l ≤ N := by unfold N; omega
  have hdet : 2*k*l < N := by unfold N; omega
  have hcard : A*k + A*l < N := by unfold N; omega
  obtain ⟨g,G,D,hD,hcop,hg,hG⟩ := clear_grid hB hk hl
  obtain ⟨U,hU,hd,he⟩ := split_directions hA hak hal hB hX hY hnk hnl hdet hcard hchar hG
  have hGb : G ∣ B := by simpa using hG ⟨0,hk⟩ ⟨0,hl⟩
  obtain ⟨R,Q,hR,hRd,hQx,hQy,hrep⟩ :=
    residual_grid hB hX hY hk hl hnl hcard hchar hD hcop
      (he.symm.dvd.trans hGb) (fun v => (hg v).trans he.dvd)
  obtain ⟨P,hP,hPd,hprod⟩ := insert_residual hA U hU hd R hR hRd
  exact ⟨P,Q,hP,hPd,hQx,hQy,hprod.trans hrep⟩

end Consecutive.Elim
