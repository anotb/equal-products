module

public import Runs.ElimTop

/-!
# The residual estimate for a relatively prime pair

Intersecting rectangles and then translating in Y eliminates the second
variable. The shifts in X are unnecessary in this part of the argument.
-/

public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {a b d e : ℕ} {P Q : MvPolynomial Bool F}

/-- A pair of coprime inputs yields a monic relation of degree d in X
when (d+1)(e+1)>2ab. The translations are 0 through e in Y. -/
theorem residual_pair (h : IsRelPrime P Q) (hp : P ≠ 0)
    (hx : degreeOf false P = a) (hy : degreeOf true P = b)
    (hQ : Q ∈ rect F a b) (hsize : 2*a*b < (d+1)*(e+1))
    (hchar : Function.Injective (fun i : Fin (e+1) => (i.val : F))) :
    ∃ R : F[X], ∃ U V : Fin (e+1) → MvPolynomial Bool F, R.Monic ∧ R.natDegree ≤ d ∧
      (∀ i, U i ∈ rect F (a+d) (b+e)) ∧ (∀ i, V i ∈ rect F (a+d) (b+e)) ∧
      atX R = ∑ i, (U i * move 0 (i.val : F) P + V i * move 0 (i.val : F) Q) := by
  obtain ⟨U,V,hU,hV,hne,hrect⟩ := small_relation h hp hx hy hQ hsize
  obtain ⟨R,c,hR,hd,h⟩ := isolate_X hne (mem_rect.mp hrect).1
    (Nat.lt_succ_of_le (mem_rect.mp hrect).2) hchar
  refine ⟨R, fun i => C (c i) * move 0 (i.val : F) U,
    fun i => C (c i) * move 0 (i.val : F) V, hR, hd, ?_, ?_, ?_⟩
  · intro i
    simpa only [Algebra.smul_def, algebraMap_eq] using
      (rect F _ _).smul_mem (c i) (rect_move hU 0 (i.val : F))
  · intro i
    simpa only [Algebra.smul_def, algebraMap_eq] using
      (rect F _ _).smul_mem (c i) (rect_move hV 0 (i.val : F))
  · rw [h]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul,map_add]
    ring

end Consecutive.Elim
