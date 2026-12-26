module

public import Runs.ElimSplit
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# A common divisor on a reflected grid

The second grid dimension is doubled so that extracting a coefficient
by vertical translation leaves another full rectangle of divisibility.
-/

@[expose] public section
namespace Consecutive.Elim
open MvPolynomial

variable {F : Type*} [Field F] {B G : MvPolynomial Bool F} {k l : ℕ}

abbrev Core (k l : ℕ) := Fin k × Fin (2*l)

noncomputable def reflected (B : MvPolynomial Bool F) (j : Core k l) : MvPolynomial Bool F :=
  move (-(j.1.val : F)) (-(j.2.val : F)) B

lemma reflected_ne (hB : B ≠ 0) (j : Core k l) : reflected B j ≠ 0 := by
  simp [reflected,hB]

/-- Strip off the common divisor and retain a second polynomial absorbing
all of the translates needed to reconstruct the identity. -/
theorem clear_grid (hB : B ≠ 0) (hk : 0 < k) (hl : 0 < l) :
    ∃ g G : MvPolynomial Bool F, ∃ D : Core k l → MvPolynomial Bool F,
      (∀ j, reflected B j = g * D j) ∧
      (∀ u, (∀ j, u ∣ D j) → IsUnit u) ∧
      (∀ v : Fin l, move 0 (v.val:F) g ∣ G) ∧
      (∀ i : Fin k, ∀ j : Fin l, move (i.val:F) (j.val:F) G ∣ B) := by
  classical
  let := Classical.arbitrary (NormalizedGCDMonoid (MvPolynomial Bool F))
  let g := Finset.univ.gcd (reflected (k:=k) (l:=l) B)
  let G := Finset.univ.lcm (fun v : Fin l => move 0 (v.val:F) g)
  have hg (j : Core k l) : g ∣ reflected B j := Finset.gcd_dvd (Finset.mem_univ _)
  choose D hD using hg
  have hne : g ≠ 0 := by
    let j : Core k l := (⟨0,hk⟩,⟨0,by omega⟩)
    exact left_ne_zero_of_mul (show g * D j ≠ 0 by rw [← hD]; exact reflected_ne hB _)
  refine ⟨g,G,D,hD,?_,fun v => Finset.dvd_lcm (Finset.mem_univ _),?_⟩
  · intro u hd
    have h : g*u ∣ g := by
      refine Finset.dvd_gcd ?_
      intro j _
      rw [hD]
      exact mul_dvd_mul_left _ (hd j)
    exact isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left hne).mp (by simpa using h))
  · intro i j
    have h : G ∣ move (-(i.val:F)) (-(j.val:F)) B := by
      apply Finset.lcm_dvd
      intro v _
      let t : Core k l := (i,⟨j.val+v.val,by omega⟩)
      have ht := map_dvd (move (0:F) (v.val:F)) (show g ∣ reflected B t from ⟨D t,hD t⟩)
      simp only [t,reflected,move_move,Nat.cast_add,zero_add] at ht
      rwa [show (v.val:F) + -(j.val + (v.val:F)) = -(j.val:F) by ring] at ht
    simpa [move_move] using map_dvd (move (i.val:F) (j.val:F)) h

/-- All residual factors have the same two degrees. -/
lemma core_degree {g : MvPolynomial Bool F} {D : Core k l → MvPolynomial Bool F}
    (hB : B ≠ 0) (hD : ∀ j, reflected B j = g * D j) (i : Bool) (j : Core k l) :
    (D j).degreeOf i = B.degreeOf i - g.degreeOf i := by
  have hn : g * D j ≠ 0 := by rw [← hD]; exact reflected_ne hB _
  have e := degreeOf_mul_eq (n:=i) (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  rw [← hD,reflected, move_degree] at e
  omega

lemma core_ne {g : MvPolynomial Bool F} {D : Core k l → MvPolynomial Bool F}
    (hB : B ≠ 0) (hD : ∀ j, reflected B j = g * D j) (j : Core k l) : D j ≠ 0 :=
  right_ne_zero_of_mul (show g * D j ≠ 0 by rw [← hD]; exact reflected_ne hB _)

lemma shifted_core (B : MvPolynomial Bool F) (v : Fin l) (j : Core k l) :
    move 0 (v.val:F) (reflected B j) =
      move (gridShift (v,j) false : F) (gridShift (v,j) true : F) B := by
  simp [reflected,move_move,gridShift,sub_eq_add_neg]

end Consecutive.Elim
