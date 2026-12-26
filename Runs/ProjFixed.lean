module

public import Runs.ProjLift

/-! The projected detector when the second length remains bounded. -/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.Elim
open Finsupp (weight)
open scoped Polynomial

variable {K : Type} [Field K] {p m D z e k n b C₀ : ℕ}
  {f : WP Bool (m+1) K} {B : MvPolynomial Bool K} {dx dy : ℝ}

def fixedShift (j : ℕ) (i : Bool) : ℤ := if i then 0 else j

@[simp] theorem fixedShift_x (j : ℕ) : fixedShift j false = j := rfl
@[simp] theorem fixedShift_y (j : ℕ) : fixedShift j true = 0 := rfl

variable [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
theorem cast_fin_injective (h : k ≤ p) :
    Function.Injective (fun i : Fin k => (i.val : K)) := by
  intro i j he
  exact Fin.ext (CharP.natCast_injOn_Iio K p (i.isLt.trans_le h) (j.isLt.trans_le h) he)

/-- Lifting the leading product and the two losses through U_X and U_Y. -/
theorem Projected.fixed_sum (hB : Projected p D z e f B)
    (hp : D < p) (hk : 0 < k) (hkp : k ≤ p)
    (hn : (z+1)*D + k ≤ n) (t : K[X]) (ht : t.natDegree ≤ n) :
    ∃ VX VY : K[X], ∃ S : Finset (Bool × Fin (m+1) →₀ ℕ),
      ∃ R : (Fin (k+z) × ↥S) → WP Bool (m+1) K,
      VX.natDegree ≤ n-k ∧ VY.natDegree ≤ z-1 ∧ (z = 0 → VY = 0) ∧
      (∀ v : Bool → ℝ, (∀ i, 0 ≤ v i) →
        Deg v (max (↑(n-k : ℕ) * v false + z * v true)
          (n * v false + ↑(z-1 : ℕ) * v true)) (fixedError t VX VY z)) ∧
      (∀ a ∈ S, weight (wt p) a ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p : ℝ)^m) ∧
      (∀ i, TwoBounds p (↑(n+k+z*D+D : ℕ)) (↑(z+z : ℕ)) e (R i)) ∧
      toBases p m (atX t * X true ^ z + fixedError t VX VY z) =
        ∑ i, R i * atShift p (fixedShift i.1.val) (invDeriv p i.2.val f) := by
  obtain ⟨VX,VY,d,u,hx,hy,h0,hd,hu,he⟩ := fixed_sum_mv B hB.ne hB.degX hB.degY
    (cast_fin_injective hp) hk (cast_fin_injective hkp) hn t ht
  let Q := fun j => atX (u j) * X true ^ d
  have hQ (j) : (Q j).degreeOf false ≤ n+k+z*D ∧ (Q j).degreeOf true ≤ z := by
    obtain ⟨h1,h2⟩ := atXY_degrees (d:=d) (hu j)
    exact ⟨h1, h2.trans hd⟩
  have hT : atX t * X true ^ z + fixedError t VX VY z =
      ∑ j : Fin (k+z), Q j *
        Elim.move (fixedShift j.val false : K) (fixedShift j.val true : K) B := by
    simpa [Q, fixedError] using he
  obtain ⟨S,R,ht',hR,he'⟩ := hB.lift (fun j : Fin (k+z) => fixedShift j.val) hT
    (fun j => (hQ j).1) (fun j => (hQ j).2)
  exact ⟨VX,VY,S,R,hx,hy,h0,fun _ => fixedError_deg ht hx hy,ht',hR,he'⟩

end Consecutive.WittGrid
