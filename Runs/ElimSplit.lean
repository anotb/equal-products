module

public import Runs.ElimProduct

/-!
# Degree control for the directions
-/

public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {B G : MvPolynomial Bool F} {A k l N : ℕ}

namespace Direction

lemma degree_le (ν : Direction A k l) (q : F[X])
    (hB : B ≠ 0) (hX : B.degreeOf false ≤ A*k) (hY : B.degreeOf true ≤ A*l)
    (hd : Polynomial.aeval (form F ν) q ∣ B)
    (hA : A < N) (hchar : Function.Injective (fun i : Fin N => (i.val : F))) :
    q.natDegree ≤ A * ν.length := by
  have hx (he : ν.val.1 ≠ 0) : q.natDegree ≤ A*k := by
    have ha : (ν.val.1:F) ≠ 0 :=
      fun hz => he (cast_short (ν.property.1.trans_lt hA) hchar hz)
    rw [← degree_line (ν.val.1:F) (ν.val.2:F) false ha]
    exact (degree_le_of_dvd false hd hB).trans hX
  have hy (he : ν.val.2 ≠ 0) : q.natDegree ≤ A*l := by
    have hb : (ν.val.2:F) ≠ 0 :=
      fun hz => he (cast_short (ν.property.2.1.trans_lt hA) hchar hz)
    rw [← degree_line (ν.val.1:F) (ν.val.2:F) true hb]
    exact (degree_le_of_dvd true hd hB).trans hY
  unfold length
  split
  · apply hy
    have := ν.property.2.2.2.1
    omega
  · next h =>
    split
    · exact hx h
    · next h' =>
      rw [← Nat.mul_min_mul_left]
      exact le_min (hx h) (hy h')

@[simp] lemma length_axisX (hA : 1 ≤ A) :
    (axisX (k:=k) (l:=l) hA).length = k := by simp [length,axisX]

@[simp] lemma length_axisY (hA : 1 ≤ A) :
    (axisY (k:=k) (l:=l) hA).length = l := by simp [length,axisY]

@[simp] lemma form_axisX (hA : 1 ≤ A) :
    form F (axisX (k:=k) (l:=l) hA) = X false := by simp [form,axisX]

@[simp] lemma form_axisY (hA : 1 ≤ A) :
    form F (axisY (k:=k) (l:=l) hA) = X true := by simp [form,axisY]

end Direction

theorem split_directions (hA : 1 ≤ A) (hak : A < k) (hal : A < l)
    (hB : B ≠ 0) (hX : B.degreeOf false ≤ A*k) (hY : B.degreeOf true ≤ A*l)
    (hk : k ≤ N) (hl : l ≤ N) (hdet : 2*k*l < N) (hd : A*k + A*l < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F)))
    (h : ∀ i : Fin k, ∀ j : Fin l, move (i.val:F) (j.val:F) G ∣ B) :
    ∃ Q : Direction A k l → F[X], (∀ ν, (Q ν).Monic) ∧
      (∀ ν, (Q ν).natDegree ≤ A*ν.length) ∧
      Associated G (∏ ν, Polynomial.aeval (Direction.form F ν) (Q ν)) := by
  have hg : G ∣ B := by simpa using h ⟨0,by omega⟩ ⟨0,by omega⟩
  have hn : G ≠ 0 := by intro hz; rw [hz, zero_dvd_iff] at hg; exact hB hg
  obtain ⟨Q,hQ,he⟩ := decompose (Direction.form (A:=A) (k:=k) (l:=l) F) hn
    (fun p hp hp' => prime_form hA hak hal hB hX hY hk hl hdet hd hchar hp
      (fun i j => (map_dvd (move (i.val:F) (j.val:F)) hp').trans (h i j)))
  refine ⟨Q,hQ,fun ν => ?_,he⟩
  apply Direction.degree_le ν _ hB hX hY _ (hak.trans_le hk) hchar
  exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ ν)).trans (he.symm.dvd.trans hg)

/-- Insert the residual polynomial in the X-direction. -/
theorem insert_residual (hA : 1 ≤ A) (Q : Direction A k l → F[X])
    (hQ : ∀ ν, (Q ν).Monic) (hd : ∀ ν, (Q ν).natDegree ≤ A*ν.length)
    (R : F[X]) (hr : R.Monic) (hrd : R.natDegree ≤ 2*A*A*k) :
    ∃ P : Direction A k l → F[X], (∀ ν, (P ν).Monic) ∧
      (∀ ν, (P ν).natDegree ≤ (2*A*A + A)*ν.length) ∧
      (∏ ν, Polynomial.aeval (Direction.form F ν) (P ν)) =
        atX R * ∏ ν, Polynomial.aeval (Direction.form F ν) (Q ν) := by
  obtain ⟨P,hP,hx,he,hprod⟩ := insert_factor (Direction.form F) Q hQ (Direction.axisX hA) R hr
  refine ⟨P,hP,fun ν => ?_,by simpa [atX] using hprod⟩
  by_cases hv : ν = Direction.axisX hA
  · subst ν
    rw [hx,add_mul,Direction.length_axisX]
    exact Polynomial.natDegree_mul_le_of_le hrd (by simpa using hd (Direction.axisX hA))
  · rw [he ν hv]
    exact (hd ν).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

end Consecutive.Elim
