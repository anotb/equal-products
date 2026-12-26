module

public import Runs.ElimStrip

/-!
# Classification of factors of the translated common divisor
-/

public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {P B : MvPolynomial Bool F} {A k l N : ℕ}

lemma axis_form (i : Bool) (h : P.degreeOf (!i) = 0) :
    P = Polynomial.aeval (X i) (cut i P) := by
  rw [P.as_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have h0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support (!i) hd).trans h.le)
  rw [cut,aeval_monomial,Finsupp.prod_fintype, Fintype.prod_bool,
    Polynomial.algebraMap_eq,monomial_eq]
  · rw [Finsupp.prod_fintype,Fintype.prod_bool]
    · cases i <;> simp_all [algebraMap_eq]
    · simp
  · simp

/-- A prime factor all of whose rectangular translates divide B is
univariate along one of the predetermined directions. -/
theorem prime_form (hA : 1 ≤ A) (hak : A < k) (hal : A < l)
    (hB : B ≠ 0) (hX : B.degreeOf false ≤ A*k) (hY : B.degreeOf true ≤ A*l)
    (hk : k ≤ N) (hl : l ≤ N) (hdet : 2*k*l < N) (hd : A*k + A*l < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F)))
    (hp : Prime P) (h : ∀ i : Fin k, ∀ j : Fin l, move (i.val:F) (j.val:F) P ∣ B) :
    ∃ ν : Direction A k l, ∃ q : F[X], P = Polynomial.aeval (Direction.form F ν) q := by
  by_cases hx : degreeOf false P = 0
  · refine ⟨Direction.axisY hA,cut true P,?_⟩
    simpa [Direction.form,Direction.axisY] using axis_form true (P := P) hx
  by_cases hy : degreeOf true P = 0
  · refine ⟨Direction.axisX hA,cut false P,?_⟩
    simpa [Direction.form,Direction.axisX] using axis_form false (P := P) hy
  have hm : mixed P := ⟨Nat.pos_of_ne_zero hx, Nat.pos_of_ne_zero hy⟩
  have hdiv : P ∣ B := by simpa using h ⟨0,by omega⟩ ⟨0,by omega⟩
  have hb : bideg P < N := (bideg_le_of_dvd hdiv hB).trans_lt
    ((Nat.add_le_add hX hY).trans_lt hd)
  obtain ⟨f,hf⟩ := orbit_labels hB hX hY hp hm h
  exact mixed_form hm hak hal hb hk hl hdet hchar f hf

end Consecutive.Elim
