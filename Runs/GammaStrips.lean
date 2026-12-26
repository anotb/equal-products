module

public import Runs.GammaBox

@[expose] public section

/-! Displacement under affine Taylor translation. The ratio between consecutive
radii absorbs every nonconstant term with one factor left for the union bound. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial Finset
open OAI.NumberTheory.ABC.Transport (Match)
open Consecutive.Flat (mass coeff_le_mass)

variable {A B N r m j : ℕ} {Q : ℤ[X]}

/-- Integral contribution to a lower coefficient from a coefficient k places higher. -/
def shiftTerm (P : ℤ[X]) (j i k : ℕ) : ℤ :=
  ((k+i).choose i : ℤ) * P.coeff (k+i) * (j : ℤ) ^ k

theorem offset_delta {P : ℤ[X]} (hd : (P + Q).natDegree ≤ N) (i j : ℕ) :
    (offset Q (j : ℤ) P).coeff i - P.coeff i =
      ∑ k ∈ range N, shiftTerm (P + Q) j i (k+1) := by
  have hl : (hasseDeriv i (P + Q)).natDegree < N + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans hd))
  rw [offset, coeff_sub, taylor_coeff, eval_eq_sum_range' hl, sum_range_succ']
  simp only [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
    mul_one, shiftTerm, coeff_add]
  ring

theorem radius_step {i k : ℕ} (hk : k+i ≤ N) :
    r ^ k * radius N B r (k+i) = radius N B r i := by
  rw [radius, radius, mul_left_comm, ← pow_add, show k + (N-(k+i)) = N-i by omega]

theorem shifted_coeff_le (a : CoeffBox N B r) (hQ : mass Q ≤ B) (hr : 0 < r) (n : ℕ) :
    ((poly a + Q).coeff n).natAbs ≤ 2 * radius N B r n := by
  have hB : B ≤ radius N B r n := Nat.le_mul_of_pos_right _ (pow_pos hr _)
  rw [coeff_add, two_mul]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (poly_bound a n)
    ((coeff_le_mass Q n).trans (hQ.trans hB)))

/-- A sufficient ratio for the radii. An extra power of N+1 pays for summing
over all higher monomials without requiring a geometric series estimate. -/
def ratioBound (A N m : ℕ) := 2 * A * (N+1)^2 * (N*m)

theorem term_bound (hA : 0 < A) (hr : 0 < r) (hratio : ratioBound A N m ≤ r)
    (hj : j ≤ m) (hd : Q.natDegree ≤ N) (hQ : mass Q ≤ B)
    (a : CoeffBox N B r) (i : ℕ) {k : ℕ} (hk : 0 < k) :
    A * (N+1)^2 * (shiftTerm (poly a + Q) j i k).natAbs ≤ radius N B r i := by
  by_cases hn : k+i ≤ N
  · have hc : (k+i).choose i ≤ N ^ k := by
      rw [← Nat.choose_symm_add]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hn _)
    have hp : 2 * A * (N+1)^2 * (N*m)^k ≤ r ^ k := by
      calc
        _ ≤ (2 * A * (N+1)^2)^k * (N*m)^k := by
          apply Nat.mul_le_mul_right
          simpa using Nat.pow_le_pow_right (show 0 < 2 * A * (N+1)^2 by positivity)
            (show 1 ≤ k from hk)
        _ ≤ r ^ k := by rw [← mul_pow]; exact Nat.pow_le_pow_left hratio _
    rw [shiftTerm, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
      Int.natAbs_pow, Int.natAbs_natCast]
    calc
      _ ≤ A * (N+1)^2 * (N^k * (2 * radius N B r (k+i)) * m^k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hc (shifted_coeff_le a hQ hr _))
          (Nat.pow_le_pow_left hj _))
      _ = (2 * A * (N+1)^2 * (N*m)^k) * radius N B r (k+i) := by rw [mul_pow]; ring
      _ ≤ r^k * radius N B r (k+i) := Nat.mul_le_mul_right _ hp
      _ = _ := radius_step hn
  · have hp := natDegree_add_le_of_degree_le (poly_degree a) hd
    simp [shiftTerm, coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hn))]

theorem offset_bound (hA : 0 < A) (hr : 0 < r) (hratio : ratioBound A N m ≤ r)
    (hj : j ≤ m) (hd : Q.natDegree ≤ N) (hQ : mass Q ≤ B)
    (a : CoeffBox N B r) (i : ℕ) :
    ((offset Q (j : ℤ) (poly a)).coeff i - (poly a).coeff i).natAbs ≤
      radius N B r i / (A * (N+1)) := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [mul_comm, offset_delta (natDegree_add_le_of_degree_le (poly_degree a) hd)]
  apply (Nat.mul_le_mul_left _ (Int.natAbs_sum_le _ _)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _k ∈ range N, radius N B r i / (N+1) := by
      refine Finset.sum_le_sum fun k _ => (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr ?_
      rw [mul_right_comm, mul_assoc A, ← sq]
      exact term_bound hA hr hratio hj hd hQ a i (Nat.succ_pos k)
    _ ≤ radius N B r i := by
      rw [sum_const, card_range, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ (Nat.le_succ N)).trans (Nat.mul_div_le _ _)

theorem match_offset (hA : 0 < A) (hr : 0 < r) (hratio : ratioBound A N m ≤ r)
    (hj : j ≤ m) (hd : Q.natDegree ≤ N) (hQ : mass Q ≤ B) :
    Match (fun a : CoeffBox N B r => offset Q (j : ℤ) (poly a)) poly (1 / (A : ℝ)) := by
  let d (i : Fin (N+1)) := radius N B r i.val / (A * (N+1))
  refine match_of_width (width N B r) d (Equiv.refl _) ((offsetEquiv Q (j : ℤ)).injective.comp
    poly_injective) hA ?_ ?_
  · intro i
    rw [Fintype.card_fin, mul_right_comm, mul_comm _ 2]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_div_le _ _)).trans (Nat.le_succ _)
  · intro a ha
    exact exists_poly (offset_degree _ (poly_degree a) hd) (fun i => by
      have hp := offset_bound hA hr hratio hj hd hQ a i.val
      rw [poly_coeff] at hp
      have hi : d i ≤ (a i).val ∧ (a i).val + d i < width N B r i := ha i
      simp only [width, d] at hi
      omega)

end Consecutive.Gamma
