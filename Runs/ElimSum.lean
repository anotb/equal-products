module

public import Runs.ElimBool
public import Runs.DetectFixedSum

/-!
# The leading terms on the projected polynomial

This combines the univariate Casoratian and detector with the
two-variable output of the Witt projection.
-/

public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {m D n k : ℕ}

/-- Extract the two leading terms with k nearby integer translates. -/
theorem fixed_sum_mv (B : MvPolynomial Bool F) (hB : B ≠ 0)
    (hX : B.degreeOf false ≤ D) (hY : B.degreeOf true ≤ m)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : F)))
    (hk : 0 < k) (hinj : Function.Injective (fun i : Fin k => (i.val : F)))
    (hn : (m+1)*D + k ≤ n) (t : F[X]) (ht : t.natDegree ≤ n) :
    ∃ VX VY : F[X], ∃ d : ℕ, ∃ R : Fin (k+m) → F[X],
      VX.natDegree ≤ n-k ∧ VY.natDegree ≤ m-1 ∧ (m = 0 → VY = 0) ∧ d ≤ m ∧
      (∀ j, (R j).natDegree ≤ n+k + m*D) ∧
      atX (t+VX) * atY (Polynomial.X^m + VY) =
        ∑ j, atX (R j) * X true ^ d * move (j.val : F) 0 B := by
  have hne : tower B ≠ 0 := by
    intro hz
    exact hB (tower_injective (hz.trans (map_zero tower).symm))
  obtain ⟨VX,VY,d,R,hdx,hdy,h0,hd,hR,h⟩ :=
    Consecutive.Detect.fixed_sum (tower B) hne ((tower_X_le B).mpr hX)
      ((tower_Y_le B).mpr hY) hchar hk hinj hn t ht
  refine ⟨VX,VY,d,R,hdx,hdy,h0,hd,hR,?_⟩
  apply tower_injective
  simpa only [map_mul, tower_atX, tower_atY, map_sum, tower_move_X, map_pow, tower_Y] using h

end Consecutive.Elim
