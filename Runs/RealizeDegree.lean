module

public import Runs.RealizeLabel

@[expose] public section

/-!
# Degree control for every helper digit and signed sum

Only the large normalized binomial, the leading term and one block
representative occur nonlinearly in the root. Each occurs to first power.
-/

noncomputable section

namespace Consecutive.Realize

open Polynomial
open Consecutive.Flat (atRoot)

variable {L J ℓ s d N M : ℕ} {a u : ℤ} {p : Params} {B : ℝ}
  {len : Entry L J → ℕ} {z : Slot len → ℤ}

theorem initial_read (M : ℕ) (z : Slot len → ℤ) (e : Entry L J) (θ : ℤ) :
    read (C θ) (initial M z e) =
      C (read θ (fun i => (small M (z (.digit e i) : ZMod M) : ℤ))) :=
  (map_read C θ _).symm

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

theorem entry_degree (e : Entry L J) : (h.entries e).natDegree < d := by
  have hd := h.degree
  cases e with
  | Y | D | S | quo => rw [entries, natDegree_C]; exact hd
  | R =>
    rw [entries]
    exact (natDegree_C_mul_le _ _).trans_lt h.large_spec.degree_lt
  | rem i =>
    rw [entries]
    exact (natDegree_sub_le _ _).trans_lt (max_lt
      ((natDegree_C_mul_le _ _).trans_lt (h.rows_spec i).degree_lt)
      ((natDegree_C_mul_le _ _).trans_lt h.lead_spec.degree_lt))

theorem digit_degree (e : Entry L J) (i : Fin (len e)) : (h.digits z e i).natDegree < d := by
  have hd := h.degree
  rw [digits, correct]
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · rw [initial, natDegree_C]
    exact hd
  split
  · refine (natDegree_sub_le _ _).trans_lt (max_lt (h.entry_degree _) ?_)
    rw [initial_read, natDegree_C]
    exact hd
  · rw [natDegree_zero]
    exact hd

theorem degree_le (j : Slot len) : (h.label z j).natDegree ≤ d := by
  have hd := h.degree
  cases j with
  | x => rw [label, pack, natDegree_add_C, natDegree_X]; exact hd
  | unit | radix => rw [label, pack, natDegree_C]; exact Nat.zero_le _
  | digit e i => exact (h.digit_degree e i).le

theorem degree_lt (hd : 1 < d) (j : Slot len) : (h.label z j).natDegree < d := by
  cases j with
  | x => rw [label, pack, natDegree_add_C, natDegree_X]; exact hd
  | unit | radix => rw [label, pack, natDegree_C]; omega
  | digit e i => exact h.digit_degree e i

/-- Integer polynomial for the signed homogeneous functional. -/
def signed (z : Slot len → ℤ) (w : Slot len → ℤ) (c : ℤ) : ℤ[X] :=
  C c + ∑ j, C (w j) * h.label z j

theorem signed_degree (w : Slot len → ℤ) (c : ℤ) : (h.signed z w c).natDegree ≤ d := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (h.degree_le _)

theorem signed_degree_lt (hd : 1 < d) (w : Slot len → ℤ) (c : ℤ) :
    (h.signed z w c).natDegree < d := by
  apply Nat.lt_of_le_pred (by omega : 0 < d)
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (Nat.le_pred_of_lt (h.degree_lt hd j))

end Lift

end Consecutive.Realize
