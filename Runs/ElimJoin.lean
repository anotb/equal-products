module

public import Runs.ElimGCD

/-!
# Reassembling the translated identity
-/

public section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {A k l a b d : ℕ} {B G g : MvPolynomial Bool F}

/-- Multiply a residual identity by any common multiple of the translated
gcd which divides B. The quotient in each summand is automatically bounded. -/
theorem clear_residual {D : Core k l → MvPolynomial Bool F}
    (hB : B ≠ 0) (hX : B.degreeOf false ≤ A*k) (hY : B.degreeOf true ≤ A*l)
    (hD : ∀ j, reflected B j = g*D j) (hG : G ∣ B)
    (h : ∀ v : Fin l, move 0 (v.val:F) g ∣ G)
    (R : F[X]) (U : Fin l → Core k l → MvPolynomial Bool F)
    (hU : ∀ i j, U i j ∈ rect F a b)
    (he : atX R = ∑ i, ∑ j, U i j * move 0 (i.val : F) (D j)) :
    ∃ Q : Grid k l → MvPolynomial Bool F, (∀ j, Q j ∈ rect F (a+A*k) (b+A*l)) ∧
      atX R * G =
        ∑ j, Q j * move (gridShift j false : F) (gridShift j true : F) B := by
  choose T hT using h
  have htd (v : Fin l) : T v ∣ B := by
    apply dvd_trans _ hG
    rw [hT v]
    exact dvd_mul_left _ _
  have ht (v : Fin l) : T v ∈ rect F (A*k) (A*l) :=
    mem_rect.mpr ⟨(degree_le_of_dvd false (htd v) hB).trans hX,
      (degree_le_of_dvd true (htd v) hB).trans hY⟩
  refine ⟨fun j => U j.1 j.2 * T j.1, fun j => rect_mul (hU _ _) (ht _), ?_⟩
  rw [he, Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← shifted_core,hD,map_mul,hT i]
  ring

lemma residual_degree (ha : a ≤ A*k) (hb : b ≤ A*l) :
    2*a*b/l ≤ 2*A*A*k := by
  apply Nat.div_le_of_le_mul
  calc
    _ ≤ 2*(A*k)*(A*l) := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
    _ = _ := by ring

/-- Package the bounds in terms of the original rectangle. -/
theorem residual_grid {N : ℕ} {D : Core k l → MvPolynomial Bool F}
    (hB : B ≠ 0) (hX : B.degreeOf false ≤ A*k) (hY : B.degreeOf true ≤ A*l)
    (hk : 0 < k) (hl : 0 < l) (hln : l ≤ N) (hcard : A*k + A*l < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F)))
    (hD : ∀ j, reflected B j = g*D j) (hcop : ∀ u, (∀ j, u ∣ D j) → IsUnit u)
    (hG : G ∣ B) (h : ∀ v : Fin l, move 0 (v.val:F) g ∣ G) :
    ∃ R : F[X], ∃ Q : Grid k l → MvPolynomial Bool F,
      R.Monic ∧ R.natDegree ≤ 2*A*A*k ∧
      (∀ j, (Q j).degreeOf false ≤ (2*A*A + 2*A)*k) ∧
      (∀ j, (Q j).degreeOf true ≤ (2*A+1)*l) ∧
      atX R * G = ∑ j, Q j * move (gridShift j false : F) (gridShift j true : F) B := by
  let j₀ : Core k l := (⟨0,hk⟩,⟨0,by omega⟩)
  let a := B.degreeOf false - g.degreeOf false
  let b := B.degreeOf true - g.degreeOf true
  have ha : a ≤ A*k := (Nat.sub_le _ _).trans hX
  have hb : b ≤ A*l := (Nat.sub_le _ _).trans hY
  obtain ⟨R,U,hR,hd,hU,he⟩ := residual D j₀ (core_ne hB hD j₀) (core_degree hB hD false)
    (core_degree hB hD true) hcop hl (nodes_mono hln hchar)
    ((Nat.add_le_add ha hb).trans_lt hcard) hchar
  obtain ⟨Q,hQ,heq⟩ := clear_residual hB hX hY hD hG h R U hU he
  have hres := residual_degree ha hb
  refine ⟨R,Q,hR,hd.trans hres,fun j => ?_,fun j => ?_,heq⟩
  · apply (mem_rect.mp (hQ j)).1.trans
    change a + 2*a*b/l + A*k ≤ _
    rw [add_mul, mul_assoc 2 A k, two_mul (A*k)]
    omega
  · apply (mem_rect.mp (hQ j)).2.trans
    change b + (l-1) + A*l ≤ _
    rw [add_mul,one_mul,mul_assoc 2 A l,two_mul]
    omega

end Consecutive.Elim
