module

public import Runs.ElimBounds

/-!
# Extracting a common factor in the first variable

From a bounded-degree nonzero vector of polynomials form a nonzero
constant vector times one polynomial by combining the first translates.
-/

@[expose] public section
namespace Consecutive.Elim
open Matrix Polynomial

variable {F : Type*} [Field F] {m D : ℕ}

/-- A nonempty independent subfamily spanning all coefficients. -/
theorem basis_columns (v : Fin (m+1) → F[X]) (hv : ∃ i, v i ≠ 0) :
    ∃ r ≤ m, ∃ a : Fin (r+1) → Fin (m+1), LinearIndependent F (v ∘ a) ∧
      ∀ i, ∃ c : Fin (r+1) → F, (∑ j, c j • v (a j)) = v i := by
  classical
  obtain ⟨κ, a, ha, hspan, hlin⟩ := exists_linearIndependent' F v
  let := Fintype.ofInjective a ha
  have hbound := Fintype.card_le_of_injective a ha
  rw [Fintype.card_fin] at hbound
  have pos : 0 < Fintype.card κ := by
    obtain ⟨i, hi⟩ := hv
    have hmem : v i ∈ Submodule.span F (Set.range (v ∘ a)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
    by_contra! h
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by omega)
    exact hi (by rw [← hc]; simp)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let e := (Fintype.equivFinOfCardEq hr).symm
  refine ⟨r, by omega, a ∘ e, hlin.comp e e.injective, fun i => ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun F (v := (v ∘ a) ∘ e)).mp
  rw [e.surjective.range_comp, hspan]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The same row extracts all coefficients. The vector of scalar
multiples contains a 1 at one of the selected columns. -/
theorem vector_extraction (v : Fin (m+1) → F[X]) (hv : ∃ i, v i ≠ 0)
    (hdeg : ∀ j, (v j).natDegree ≤ D)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : F))) :
    ∃ P : F[X], ∃ c : Fin (m+1) → F, ∃ Q : Fin (m+1) → F[X],
      P ≠ 0 ∧ (∃ i, c i ≠ 0) ∧ P.natDegree ≤ (m+1)*D ∧
      (∀ i, (Q i).natDegree ≤ m*D) ∧
      ∀ i, (∑ j, Q j * taylor (j.val : F) (v i)) = c i • P := by
  classical
  obtain ⟨r, hr, a, hlin, hb⟩ := basis_columns v hv
  choose c hc using hb
  let w := v ∘ a
  let M := casoratian w
  have hM : M.det ≠ 0 := casoratian_ne_zero w hlin (fun i => hdeg _) hchar
  have hMd (i j) : (M i j).natDegree ≤ D := by
    change (taylor (i.val : F) (w j)).natDegree ≤ D
    rw [natDegree_taylor]
    exact hdeg _
  let Q := pad (Nat.succ_le_succ hr) (M.adjugate 0)
  have extract (i) : (∑ j, Q j * taylor (j.val : F) (v i)) = c i 0 • M.det := by
    rw [← hc i]
    unfold Q
    rw [pad_apply]
    exact extract_coeff w 0 (c i)
  refine ⟨M.det, fun i => c i 0, Q, hM, ⟨a 0, ?_⟩, ?_, ?_, extract⟩
  · intro he
    change c (a 0) 0 = 0 at he
    have e := extract (a 0)
    rw [he, zero_smul] at e
    unfold Q at e
    rw [pad_apply] at e
    apply hM
    change (∑ j, M.adjugate 0 j * M j 0) = 0 at e
    rw [← Matrix.mul_apply, adjugate_mul] at e
    simpa using e
  · apply (det_degree M hMd).trans
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hr)
  · exact pad_degree _ _ (fun i => (adjugate_degree M hMd 0 i).trans (Nat.mul_le_mul_right _ hr))

end Consecutive.Elim
