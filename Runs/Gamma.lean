module

public import Runs.GammaGroup
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Curves

@[expose] public section

/-! Polynomial curves for central translation. The construction works over ℤ
and any coefficient ring obtained by reduction or scalar extension. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

variable {s t : ℕ} {R A : Type} [CommRing R] [CommRing A]

/-- The polynomial matrix Γ_P, before evaluation. -/
def curve (s : ℕ) (P : R[X]) : G s (Polynomial R) :=
  mask s (P.map C) X

theorem eval₂_curve (s : ℕ) (P : R[X]) (f : R →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (curve s P) = mask s (P.map f) x := by
  rw [curve, mask_map, Polynomial.map_map]
  have he : (eval₂RingHom f x).comp C = f := by ext; simp
  rw [he, coe_eval₂RingHom, eval₂_X]

theorem eval_curve (s : ℕ) (P : R[X]) (x : R) :
    Unitriangular.map (evalRingHom x) (curve s P) = mask s P x := by
  rw [curve, mask_map, Polynomial.map_map]
  have he : (evalRingHom x).comp C = RingHom.id R := by ext; simp
  rw [he, map_id, coe_evalRingHom, eval_X]

theorem curve_map (s : ℕ) (P : R[X]) (f : R →+* A) :
    Unitriangular.map (mapRingHom f) (curve s P) = curve s (P.map f) := by
  simp only [curve, mask_map, Polynomial.map_map]
  have he : (mapRingHom f).comp C = C.comp f := by ext; simp
  rw [he, coe_mapRingHom, map_X]

theorem jet_X (s i : ℕ) (P : R[X]) :
    jet s i (P.map C) X =
      C ((-(s.factorial : R)) ^ (s-1-i)) * derivative^[i] P := by
  simp [jet, iterate_derivative_map, eval_map, eval₂_C_X]

theorem block_degree (r : Root s) :
    (entry (block s (X : R[X])) r).natDegree ≤ r.step := by
  rw [entry_block]
  split
  · simp
  · rw [expTerm, ← C_eq_natCast]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)

theorem column_degree (P : R[X]) (r : Root s) :
    (entry (column s (P.map C) X) r).natDegree ≤ P.natDegree := by
  rw [entry_column]
  split
  · rw [jet_X]
    exact (natDegree_C_mul_le _ _).trans
      ((natDegree_iterate_derivative P _).trans (Nat.sub_le ..))
  · simp

theorem curve_degree (P : R[X]) (r : Root s) :
    (entry (curve s P) r).natDegree ≤ P.natDegree + s := by
  rw [curve, mask, entry_mul]
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact (block_degree r).trans (r.step_le.trans (Nat.le_add_left ..))
    · exact (column_degree P r).trans (Nat.le_add_right ..)
  · apply natDegree_sum_le_of_forall_le
    intro k _
    apply natDegree_mul_le.trans
    rw [add_comm P.natDegree]
    exact Nat.add_le_add ((block_degree (r.left k)).trans (r.left k).step_le)
      (column_degree P (r.right k))

theorem jump_le_step (S : Shape s t) (r : Root s) : S.jump r ≤ r.step := by
  have hr := r.lt
  have hi : r.i.val < s := by omega
  let i : Fin s := ⟨r.i.val, hi⟩
  by_cases hs : r.j.val = r.i.val + 1
  · have heq : r = Root.simple i := Root.ext (Fin.ext rfl) (Fin.ext hs)
    rw [heq, Root.step_simple]
    exact S.jump_simple i
  · let k : r.Mid := ⟨i.succ, by simp only [Fin.lt_def, i, Fin.val_succ]; omega⟩
    rw [← S.jump_add r k, ← r.step_add k]
    exact Nat.add_le_add (jump_le_step S (r.left k)) (jump_le_step S (r.right k))
termination_by r.step
decreasing_by
  · exact r.step_left_lt k
  · exact r.step_right_lt k

/-- Γ_P is horizontal for the full flag and for every coarser contiguous flag. -/
theorem horizontal (S : Shape s t) (P : R[X]) {D : ℕ}
    (hD : 0 < D) (hdeg : P.natDegree + s ≤ D) :
    Horizontal S (curve s P) D where
  pos := hD
  deg r := (curve_degree P r).trans hdeg
  dvd f x z r := by
    rw [eval₂_curve, eval₂_curve]
    exact (pow_dvd_pow z (jump_le_step S r)).trans (dvd_mask_increment _ x z r)

theorem horizontal_of_degree [NeZero s] (S : Shape s t) (P : R[X]) {N : ℕ}
    (hP : P.natDegree ≤ N) : Horizontal S (curve s P) (N + s) :=
  horizontal S P ((NeZero.pos s).trans_le (Nat.le_add_left ..)) (Nat.add_le_add_right hP s)

end Consecutive.Gamma
