module

public import Runs.ElimBool
public import Runs.DetectSingle
public import Runs.DetectFixedSum

/-!
# Fixed-length leading terms by ordinary division

The multiplier can depend on the extracted polynomial, so a single
elimination identity suffices at the certificate prime.
-/

public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {m D n k : ℕ}

/-- Isolate both leading terms with only the m+1 Casoratian shifts. -/
theorem fixed_euclidean (B : MvPolynomial Bool F) (hB : B ≠ 0)
    (hX : B.degreeOf false ≤ D) (hY : B.degreeOf true ≤ m)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : F)))
    (hn : (m+1)*D + k ≤ n) (t : F[X]) (ht : t.natDegree ≤ n) :
    ∃ VX VY : F[X], ∃ d : ℕ, ∃ R : Fin (m+1) → F[X],
      VX.natDegree ≤ n-k ∧ VY.natDegree ≤ m-1 ∧ (m = 0 → VY = 0) ∧ d ≤ m ∧
      (∀ j, (R j).natDegree ≤ n + m*D) ∧
      atX (t+VX) * atY (Polynomial.X^m + VY) =
        ∑ j, atX (R j) * X true ^ d * move (j.val : F) 0 B := by
  obtain ⟨PX,PY,Q,hPX,hPY,hdx,hdy,hQ,heq⟩ := fixed_mv B hB hX hY hchar
  obtain ⟨VX,u,hVX,hu,he⟩ := Consecutive.Detect.euclidean (r:=k) hPX (by omega) ht
  obtain ⟨VY,hVY,h0,hp⟩ := Consecutive.Detect.monic_pad hPY hdy
  let d := m - PY.natDegree
  have hx : atY (Polynomial.X : F[X]) = X true := by simp [atY]
  refine ⟨VX,VY,d,fun j => u * Q j,hVX,hVY,h0,Nat.sub_le ..,
    fun j => Polynomial.natDegree_mul_le_of_le hu (hQ j),?_⟩
  rw [he, hp, map_mul, map_mul, map_pow, hx]
  calc
    _ = atX u * X true ^ d * (atX PX * atY PY) := by dsimp [d]; ring
    _ = _ := by
      rw [heq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul]
      ring

end Consecutive.Elim
