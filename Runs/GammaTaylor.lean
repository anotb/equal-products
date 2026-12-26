module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Consecutive.Gamma

open Polynomial Finset

/-- The coefficient of the scaled exponential. Division takes place in ℕ. -/
def expCoeff (s k : ℕ) : ℕ := s.factorial ^ k / k.factorial

@[simp] theorem expCoeff_zero (s : ℕ) : expCoeff s 0 = 1 := by
  simp [expCoeff]

theorem expCoeff_mul_factorial {s k : ℕ} (h : k ≤ s) :
    expCoeff s k * k.factorial = s.factorial ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    exact Nat.div_mul_cancel ((Nat.factorial_dvd_factorial h).trans
      (dvd_pow_self _ (Nat.succ_ne_zero k)))

theorem expCoeff_choose {s n k : ℕ} (h : n ≤ s) (hk : k ≤ n) :
    expCoeff s n * n.choose k = expCoeff s k * expCoeff s (n - k) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k)
    (Nat.factorial_pos (n - k)))
  calc
    _ = expCoeff s n * (n.choose k * k.factorial * (n - k).factorial) := by ring
    _ = s.factorial ^ n := by
      rw [Nat.choose_mul_factorial_mul_factorial hk, expCoeff_mul_factorial h]
    _ = s.factorial ^ k * s.factorial ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
    _ = _ := by
      rw [← expCoeff_mul_factorial (hk.trans h),
        ← expCoeff_mul_factorial ((Nat.sub_le n k).trans h)]
      ring

variable {R : Type*} [CommRing R]

/-- Upper-left entry at distance k on the scaled exponential curve. -/
def expTerm (s k : ℕ) (x : R) : R := expCoeff s k * x ^ k

@[simp] theorem expTerm_zero (s : ℕ) (x : R) : expTerm s 0 x = 1 := by
  simp [expTerm]

theorem expTerm_add {s n : ℕ} (h : n ≤ s) (x z : R) :
    expTerm s n (x + z) =
      ∑ k ∈ range (n + 1), expTerm s k x * expTerm s (n-k) z := by
  simp only [expTerm, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hc := congrArg (fun m : ℕ => (m : R))
    (expCoeff_choose h (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp only [Nat.cast_mul] at hc
  calc
    _ = (expCoeff s n * (n.choose k : R)) * x ^ k * z ^ (n-k) := by ring
    _ = _ := by rw [hc]; ring

/-- The ith row of the auxiliary last column, with rows numbered from zero. -/
def jet (s i : ℕ) (P : R[X]) (x : R) : R :=
  (-(s.factorial : R)) ^ (s - 1 - i) * (derivative^[i] P).eval x

theorem jet_map {A : Type*} [CommRing A] (f : R →+* A) (s i : ℕ) (P : R[X]) (x : R) :
    f (jet s i P x) = jet s i (P.map f) (f x) := by
  simp [jet, iterate_derivative_map]

theorem jet_add (s i : ℕ) (P Q : R[X]) (x : R) :
    jet s i (P + Q) x = jet s i P x + jet s i Q x := by
  have hd : derivative^[i] (P + Q) = derivative^[i] P + derivative^[i] Q := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply', ih, map_add]
  simp only [jet, hd, eval_add, mul_add]

theorem derivative_iterate_taylor (i : ℕ) (P : R[X]) (t : R) :
    derivative^[i] (taylor t P) = taylor t (derivative^[i] P) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply', ih]
    simp only [taylor_apply, derivative_comp,
      map_add, derivative_X, derivative_C, add_zero, one_mul]

theorem jet_taylor (s i : ℕ) (P : R[X]) (t x : R) :
    jet s i (taylor t P) x = jet s i P (x + t) := by
  simp only [jet, derivative_iterate_taylor, taylor_eval]

/-- Recover the ordinary derivative as an integral multiple of a Taylor coefficient. -/
theorem eval_iterate_derivative (P : R[X]) (x : R) (k : ℕ) :
    (derivative^[k] P).eval x = (k.factorial : R) * (taylor x P).coeff k := by
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, nsmul_eq_mul,
    eval_mul, eval_natCast, taylor_coeff]

/-- Taylor expansion about x + z, evaluated backwards. No nonzero integer
is required to be cancellable in the coefficient ring. -/
theorem taylor_remainder (P : R[X]) (x z : R) (n : ℕ) :
    z ^ n ∣ (∑ k ∈ range n, (taylor (x + z) P).coeff k * (-z) ^ k) - P.eval x := by
  let Q := taylor (x + z) P
  have heval : Q.eval (-z) = P.eval x := by
    rw [show Q = _ from rfl, taylor_eval, show -z + (x + z) = x by ring]
  have hd : Q.natDegree < n + (Q.natDegree + 1) := by omega
  rw [← heval, eval_eq_sum_range' hd, sum_range_add]
  change z ^ n ∣ (∑ k ∈ range n, Q.coeff k * (-z) ^ k) - _
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, dvd_neg]
  apply Finset.dvd_sum
  intro k _
  rw [pow_add, neg_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

theorem expTerm_mul_jet {s i k : ℕ} (h : i + k < s) (P : R[X]) (x z : R) :
    expTerm s k z * jet s (i + k) P x =
      (-(s.factorial : R)) ^ (s - 1 - i) *
        ((taylor x (derivative^[i] P)).coeff k * (-z) ^ k) := by
  have hc : (expCoeff s k : R) * k.factorial = (s.factorial : R) ^ k := by
    rw [← Nat.cast_mul, expCoeff_mul_factorial (show k ≤ s by omega), Nat.cast_pow]
  have hd : derivative^[i+k] P = derivative^[k] (derivative^[i] P) := by
    rw [Nat.add_comm, Function.iterate_add_apply]
  unfold expTerm jet
  rw [hd, eval_iterate_derivative _ _ k]
  generalize (taylor x (derivative^[i] P)).coeff k = b
  calc
    _ = (expCoeff s k * (k.factorial : R)) * z ^ k *
        (-(s.factorial : R)) ^ (s - 1 - (i + k)) * b := by ring
    _ = ((-(s.factorial : R)) ^ k * (-z) ^ k) *
        (-(s.factorial : R)) ^ (s - 1 - (i + k)) * b := by
      rw [hc, ← mul_pow, ← mul_pow, neg_mul_neg]
    _ = _ := by
      rw [show s - 1 - i = (s - 1 - (i + k)) + k by omega, pow_add]
      ring

/-- The complete last-column cancellation at step s-i. -/
theorem jet_increment (s i : ℕ) (P : R[X]) (x z : R) :
    z ^ (s - i) ∣
      (∑ k ∈ range (s - i), expTerm s k z * jet s (i + k) P (x + z)) -
        jet s i P x := by
  have heq :
      (∑ k ∈ range (s - i), expTerm s k z * jet s (i + k) P (x + z)) =
        (-(s.factorial : R)) ^ (s - 1 - i) *
          ∑ k ∈ range (s - i), (taylor (x + z) (derivative^[i] P)).coeff k * (-z) ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => expTerm_mul_jet (by
      have := mem_range.mp hk
      omega) P (x + z) z
  rw [heq, jet, ← mul_sub]
  exact dvd_mul_of_dvd_right (taylor_remainder _ _ _ _) _

end Consecutive.Gamma
