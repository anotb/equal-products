module

public import Runs.Gamma

@[expose] public section

/-! The integer parameter box is acted on by affine Taylor translation.
The node permutation is independent of which endpoint is being matched. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder

variable {s : ℕ} {R A : Type} [CommRing R] [CommRing A]

/-- The change of the polynomial label accompanying an offset t. -/
def offset (Q : R[X]) (t : R) (P : R[X]) : R[X] := taylor t (P + Q) - Q

@[simp] theorem offset_add (Q : R[X]) (t : R) (P : R[X]) :
    offset Q t P + Q = taylor t (P + Q) := sub_add_cancel _ _

@[simp] theorem offset_zero (Q P : R[X]) : offset Q 0 P = P := by
  simp [offset]

theorem offset_comp (Q P : R[X]) (u t : R) :
    offset Q u (offset Q t P) = offset Q (u + t) P := by
  simp [offset, taylor_taylor]

theorem offset_degree {P Q : R[X]} {N : ℕ} (t : R) (hP : P.natDegree ≤ N)
    (hQ : Q.natDegree ≤ N) : (offset Q t P).natDegree ≤ N := by
  unfold offset
  apply (natDegree_sub_le _ _).trans
  apply max_le _ hQ
  rw [natDegree_taylor]
  exact natDegree_add_le_of_degree_le hP hQ

theorem offset_map (Q P : R[X]) (t : R) (f : R →+* A) :
    (offset Q t P).map f = offset (Q.map f) (f t) (P.map f) := by
  simp [offset]

/-- The affine bijection of the full parameter lattice. -/
def offsetEquiv (Q : R[X]) (t : R) : R[X] ≃ R[X] where
  toFun := offset Q t
  invFun := offset Q (-t)
  left_inv P := by simp [offset_comp]
  right_inv P := by simp [offset_comp]

/-- A change of labels on the entire product of mask and polynomial lattices. -/
def nodeEquiv (s : ℕ) (Q : R[X]) (t : R) : G s R × R[X] ≃ G s R × R[X] :=
  (Equiv.mulRight (block s t)).prodCongr (offsetEquiv Q t)

/-- The same node operation matches at every point, including 0 and η. -/
theorem node_identity (h : G s R) (Q P : R[X]) (t x : R) :
    h * mask s (P + Q) (x + t) =
      (h * block s t) * mask s (offset Q t P + Q) x := by
  rw [mask_shift, offset_add, mul_assoc]

theorem node_map_identity (f : R →+* A) (h : G s R) (Q P : R[X]) (t : R) (x : A) :
    Unitriangular.map f h * mask s ((P + Q).map f) (x + f t) =
      Unitriangular.map f (h * block s t) *
        mask s ((offset Q t P + Q).map f) x := by
  rw [Polynomial.map_add, Polynomial.map_add, offset_map, map_mul, block_map, node_identity]

/-- A constant jet with the signed projective multiplier from the flat construction. -/
theorem signed_endpoints [NeZero s] (f : ℤ →+* R) (P : ℤ[X]) {Q : ℤ[X]}
    {x Y y : R} {D₀ : ℕ} (h0 : X ^ s ∣ Q)
    (hx : (X - C x) ^ s ∣ Q.map f - C ((-1 : R) ^ (s-1) * D₀ * (Y - y))) :
    mask s ((P + Q).map f) 0 = mask s (P.map f) 0 ∧
    mask s ((P + Q).map f) x =
      central s ((D₀ : R) * (s.factorial : R) ^ (s-1) * (Y-y)) * mask s (P.map f) x := by
  have h0' : (X : R[X]) ^ s ∣ Q.map f := by
    simpa using map_dvd (mapRingHom f) h0
  have heq : (-(s.factorial : R)) ^ (s-1) * ((-1 : R) ^ (s-1) * D₀ * (Y-y)) =
      D₀ * (s.factorial : R) ^ (s-1) * (Y-y) := by
    calc
      _ = ((-(s.factorial : R)) ^ (s-1) * (-1 : R) ^ (s-1)) * D₀ * (Y-y) := by ring
      _ = _ := by rw [← mul_pow, neg_mul_neg, mul_one]; ring
  rw [Polynomial.map_add, ← heq]
  exact mask_endpoints (P.map f) h0' hx

/-- Differential cancellation in each row before the last row of J. -/
theorem derivative_jet_cancel {i : ℕ} (h : i+1 < s) (P : R[X]) :
    derivative (jet s i (P.map C) X) +
      C (s.factorial : R) * jet s (i+1) (P.map C) X = 0 := by
  rw [jet_X, derivative_C_mul, jet_X, Function.iterate_succ_apply',
    show s - 1 - i = s - 1 - (i+1) + 1 by omega, pow_succ, map_mul, map_neg]
  ring

theorem derivative_jet_last [NeZero s] (P : R[X]) :
    derivative (jet s (s-1) (P.map C) X) = derivative^[s] P := by
  rw [jet_X, Nat.sub_self, pow_zero, C_1, one_mul,
    ← Function.iterate_succ_apply' (derivative : R[X] → R[X]) (s-1) P]
  rw [show (s - 1).succ = s by have := NeZero.pos s; omega]

end Consecutive.Gamma
