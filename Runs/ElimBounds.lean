module

public import Runs.ElimCas
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Polynomial degree bounds for extraction by the adjugate
-/

@[expose] public section
namespace Consecutive.Elim
open Matrix Polynomial

variable {R : Type*} [CommRing R]

lemma det_degree {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}
    (M : Matrix ι ι R[X]) (hM : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro g _
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ => hM (g i) i)

lemma adjugate_degree {r D : ℕ} (M : Matrix (Fin (r+1)) (Fin (r+1)) R[X])
    (hM : ∀ i j, (M i j).natDegree ≤ D) (i j) :
    (M.adjugate i j).natDegree ≤ r * D := by
  rw [adjugate_fin_succ_eq_det_submatrix]
  apply (natDegree_mul_le).trans
  have b := det_degree (M.submatrix j.succAbove i.succAbove) (fun u v => hM _ _)
  simp only [Fintype.card_fin] at b
  exact (Nat.add_le_add natDegree_pow_le b).trans (by simp)

variable {F : Type*} [Field F] {r m D : ℕ}

/-- Action of one row of the adjugate on polynomial translates. -/
theorem extract_coeff (v : Fin (r+1) → F[X]) (i : Fin (r+1))
    (c : Fin (r+1) → F) :
    (∑ j : Fin (r+1), (casoratian v).adjugate i j *
      taylor (j.val : F) (∑ k, c k • v k)) = c i • (casoratian v).det := by
  let M := casoratian v
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  have e (k : Fin (r+1)) :
      (∑ j : Fin (r+1), M.adjugate i j * taylor (j.val : F) (v k)) =
        if i = k then M.det else 0 := by
    change (∑ j, M.adjugate i j * M j k) = _
    rw [← Matrix.mul_apply, adjugate_mul]
    simp [Matrix.one_apply]
  change (∑ k, ∑ j : Fin (r+1), c k • (M.adjugate i j * taylor (j.val : F) (v k))) = _
  simp only [← Finset.smul_sum, e, smul_ite, smul_zero, Fintype.sum_ite_eq]
  rfl

/-- Pad a short row with zeroes to put every certificate on the same
shift set. -/
noncomputable def pad (h : r ≤ m) (u : Fin r → F[X]) (j : Fin m) : F[X] :=
  ∑ i : Fin r, if Fin.castLE h i = j then u i else 0

lemma pad_degree (h : r ≤ m) (u : Fin r → F[X]) (hu : ∀ i, (u i).natDegree ≤ D)
    (j : Fin m) : (pad h u j).natDegree ≤ D := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  split
  · exact hu i
  · simp

lemma pad_apply (h : r ≤ m) (u : Fin r → F[X]) (b : F[X]) :
    (∑ j : Fin m, pad h u j * taylor (j.val : F) b) =
      ∑ i : Fin r, u i * taylor (i.val : F) b := by
  simp only [pad, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

end Consecutive.Elim
