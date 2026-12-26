module

public import Runs.GammaTaylor
public import OAI.NumberTheory.ABC.Decoder.Group

@[expose] public section

/-! The scaled exponential block and the additive last column.
All entries are integral polynomials, with no restrictions on the coefficient ring. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial Finset OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder

variable {s : ℕ} {R A : Type*} [CommRing R] [CommRing A]

theorem sum_range_step (r : Root s) (f : ℕ → R) :
    (∑ k ∈ range r.step, f k) = f 0 + ∑ k : r.Mid, f (r.left k).step := by
  have h := r.lt
  have hs : r.step = r.step - 1 + 1 := by have := r.step_pos; omega
  conv_lhs => rw [hs, sum_range_succ', add_comm]
  congr 1
  symm
  refine Finset.sum_bij (fun k _ => (r.left k).step - 1) ?_ ?_ ?_ ?_
  · intro k _
    have := r.step_left_lt k
    have := (r.left k).step_pos
    rw [mem_range]
    omega
  · intro k _ l _ hkl
    apply Subtype.ext
    apply Fin.ext
    have := k.property
    have := l.property
    simp only [Root.step, Root.left_i, Root.left_j] at hkl
    omega
  · intro k hk
    rw [mem_range, Root.step] at hk
    let j : Fin (s+1) := ⟨r.i.val + (k+1), by omega⟩
    refine ⟨⟨j, by simp only [j, Fin.lt_def]; omega⟩, mem_univ _, ?_⟩
    simp [Root.step, j]
  · intro k _
    have := (r.left k).step_pos
    rw [show (r.left k).step - 1 + 1 = (r.left k).step by omega]

/-- The matrix B(x), with scaled exponential in its leading block. -/
def block (s : ℕ) (x : R) : G s R :=
  G.ofEntry fun r => if r.j.val = s then 0 else expTerm s r.step x

/-- The unitriangular matrix whose last column above the diagonal is J_P(x). -/
def column (s : ℕ) (P : R[X]) (x : R) : G s R :=
  G.ofEntry fun r => if r.j.val = s then jet s r.i.val P x else 0

theorem entry_block (x : R) (r : Root s) :
    entry (block s x) r = if r.j.val = s then 0 else expTerm s r.step x :=
  entry_ofEntry _ _

theorem entry_column (P : R[X]) (x : R) (r : Root s) :
    entry (column s P x) r = if r.j.val = s then jet s r.i.val P x else 0 :=
  entry_ofEntry _ _

theorem block_map (f : R →+* A) (s : ℕ) (x : R) :
    Unitriangular.map f (block s x) = block s (f x) := by
  apply entry_ext
  intro r
  simp only [entry_map, entry_block, apply_ite f, map_zero, expTerm, map_mul, map_pow, map_natCast]

theorem column_map (f : R →+* A) (s : ℕ) (P : R[X]) (x : R) :
    Unitriangular.map f (column s P x) = column s (P.map f) (f x) := by
  apply entry_ext
  intro r
  simp only [entry_map, entry_column, apply_ite f, map_zero, jet_map]

theorem mid_ne_last (r : Root s) (k : r.Mid) : k.val.val ≠ s := by
  have := k.property
  omega

@[simp] theorem block_zero (s : ℕ) : block s (0 : R) = 1 := by
  apply entry_ext
  intro r
  simp [entry_block, expTerm, zero_pow r.step_pos.ne']

theorem block_add (s : ℕ) (x z : R) : block s (x + z) = block s x * block s z := by
  apply entry_ext
  intro r
  rw [entry_mul]
  by_cases hj : r.j.val = s
  · simp [entry_block, hj]
  simp only [entry_block, hj, ite_false, Root.left_j, Root.right_j, mid_ne_last]
  rw [expTerm_add r.step_le, sum_range_succ, sum_range_step r, Nat.sub_zero,
    Nat.sub_self, expTerm_zero, expTerm_zero, one_mul, mul_one]
  rw [add_comm _ (expTerm s r.step x), ← add_assoc]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro k _
  rw [show r.step - (r.left k).step = (r.right k).step by
    have := r.step_add k
    omega]

theorem entry_column_mul (P : R[X]) (x : R) (g : G s R) (r : Root s) :
    entry (column s P x * g) r = entry (column s P x) r + entry g r := by
  rw [entry_mul, add_eq_left]
  exact Finset.sum_eq_zero fun k _ => by simp [entry_column, mid_ne_last]

@[simp] theorem column_zero (s : ℕ) (x : R) : column s (0 : R[X]) x = 1 := by
  apply entry_ext
  intro r
  simp [entry_column, jet]

theorem column_add (s : ℕ) (P Q : R[X]) (x : R) :
    column s (P + Q) x = column s P x * column s Q x := by
  apply entry_ext
  intro r
  rw [entry_column_mul]
  by_cases hj : r.j.val = s <;> simp [entry_column, hj, jet_add]

theorem column_neg (s : ℕ) (P : R[X]) (x : R) : column s (-P) x = (column s P x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← column_add, neg_add_cancel, column_zero]

theorem column_taylor (s : ℕ) (P : R[X]) (t x : R) :
    column s (taylor t P) x = column s P (x + t) := by
  apply entry_ext
  intro r
  simp only [entry_column, jet_taylor]

theorem entry_inv_column_mul (P : R[X]) (x : R) (g : G s R) (r : Root s) :
    entry ((column s P x)⁻¹ * g) r = entry g r - entry (column s P x) r := by
  rw [← column_neg, entry_column_mul, sub_eq_neg_add]
  by_cases hj : r.j.val = s <;> simp [entry_column, hj, jet]

theorem entry_block_column_of_lt (P : R[X]) (x z : R) (r : Root s) (hj : r.j.val ≠ s) :
    entry (block s z * column s P x) r = expTerm s r.step z := by
  simp [entry_mul, entry_block, entry_column, hj]

theorem entry_block_column_last (P : R[X]) (x z : R) (r : Root s) (hj : r.j.val = s) :
    entry (block s z * column s P x) r =
      ∑ k ∈ range r.step, expTerm s k z * jet s (r.i.val + k) P x := by
  rw [entry_mul, sum_range_step r]
  simp only [entry_block, entry_column, hj, ite_true, Root.left_j, Root.right_j,
    mid_ne_last, ite_false, zero_add, expTerm_zero, Nat.add_zero, one_mul, Root.right_i]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro k _
  rw [Root.step, Root.left_i, Root.left_j, Nat.add_sub_of_le (show r.i.val ≤ k.val.val
    from k.property.1.le)]

/-- Γ_P(x) = B(x) times the unitriangular matrix with last column J_P(x). -/
def mask (s : ℕ) (P : R[X]) (x : R) : G s R := block s x * column s P x

theorem mask_map (f : R →+* A) (s : ℕ) (P : R[X]) (x : R) :
    Unitriangular.map f (mask s P x) = mask s (P.map f) (f x) := by
  rw [mask, map_mul, column_map, block_map, mask]

@[simp] theorem mask_zero (s : ℕ) (P : R[X]) : mask s P 0 = column s P 0 := by
  rw [mask, block_zero, one_mul]

theorem mask_shift (s : ℕ) (P : R[X]) (x t : R) :
    mask s P (x + t) = block s t * mask s (taylor t P) x := by
  rw [mask, mask, column_taylor, ← mul_assoc, ← block_add, add_comm t x]

theorem mask_increment (s : ℕ) (P : R[X]) (x z : R) :
    (mask s P x)⁻¹ * mask s P (x + z) = (column s P x)⁻¹ *
      (block s z * column s P (x + z)) := by
  rw [mask, mask, mul_inv_rev, block_add, mul_assoc, mul_assoc (block s x),
    inv_mul_cancel_left]

/-- The full horizontal divisibility, including at primes ≤ s. -/
theorem dvd_mask_increment (P : R[X]) (x z : R) (r : Root s) :
    z ^ r.step ∣ entry ((mask s P x)⁻¹ * mask s P (x + z)) r := by
  rw [mask_increment, entry_inv_column_mul, entry_column]
  by_cases hj : r.j.val = s
  · rw [ite_eq_left hj, entry_block_column_last P (x + z) z r hj,
      show r.step = s - r.i.val by rw [Root.step, hj]]
    exact jet_increment s r.i.val P x z
  · rw [ite_eq_right hj, sub_zero, entry_block_column_of_lt P (x + z) z r hj]
    exact dvd_mul_left _ _

section Endpoints

variable [NeZero s] {Q : R[X]} {x b : R}

theorem column_of_flat (h : ∀ i < s, (derivative^[i] Q).eval x = if i = 0 then b else 0) :
    column s Q x = central s ((-(s.factorial : R)) ^ (s-1) * b) := by
  apply entry_ext
  intro r
  have hlt : r.i.val < s := by have := r.lt; omega
  have htop : Root.top s = r ↔ r.i.val = 0 ∧ r.j.val = s := by
    simp only [Root.ext_iff, Root.top_i, Root.top_j, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    exact and_congr eq_comm eq_comm
  simp only [entry_column, entry_central, htop, jet, h _ hlt]
  by_cases hj : r.j.val = s
  · by_cases hi : r.i.val = 0 <;> simp [hj, hi]
  · simp [hj]

/-- Adding a polynomial with a constant jet yields a central translation. -/
theorem mask_add_of_flat (P : R[X])
    (h : ∀ i < s, (derivative^[i] Q).eval x = if i = 0 then b else 0) :
    mask s (P + Q) x = central s ((-(s.factorial : R)) ^ (s-1) * b) * mask s P x := by
  rw [mask, column_add, ← mul_assoc, column_of_flat h, ← central_comm, mask]

omit [NeZero s] in
theorem flat_of_dvd (h : (X - C x) ^ s ∣ Q - C b) (i : ℕ) (hi : i < s) :
    (derivative^[i] Q).eval x = if i = 0 then b else 0 := by
  have hd := pow_sub_dvd_iterate_derivative_of_pow_dvd i h
  obtain ⟨u, hu⟩ := hd
  have heval := congrArg (Polynomial.eval x) hu
  rw [iterate_derivative_sub, eval_sub, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
    sub_self, zero_pow (Nat.sub_pos_of_lt hi).ne', zero_mul, sub_eq_zero] at heval
  rw [heval]
  by_cases hi0 : i = 0
  · simp [hi0]
  · simp [hi0, iterate_derivative_C (Nat.pos_of_ne_zero hi0)]

theorem mask_add_of_dvd (P : R[X]) (h : (X - C x) ^ s ∣ Q - C b) :
    mask s (P + Q) x = central s ((-(s.factorial : R)) ^ (s-1) * b) * mask s P x :=
  mask_add_of_flat P (flat_of_dvd h)

theorem mask_add_zero_of_dvd (P : R[X]) (h : X ^ s ∣ Q) :
    mask s (P + Q) 0 = mask s P 0 := by
  have h0 : (X - C (0 : R)) ^ s ∣ Q - C 0 := by simpa using h
  simpa using mask_add_of_dvd P h0

theorem mask_endpoints (P : R[X]) (h0 : X ^ s ∣ Q)
    (hx : (X - C x) ^ s ∣ Q - C b) :
    mask s (P + Q) 0 = mask s P 0 ∧
    mask s (P + Q) x = central s ((-(s.factorial : R)) ^ (s-1) * b) * mask s P x :=
  ⟨mask_add_zero_of_dvd P h0, mask_add_of_dvd P hx⟩

end Endpoints

end Consecutive.Gamma
