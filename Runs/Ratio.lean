module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Primorial
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Arithmetic of two blocks in Erdős problem 388

Products are written with exactly the indices in the formal statement.
All bounds in this file hold for each solution, without any asymptotic
hypotheses or appeal to abc. -/

@[expose] public section

namespace Consecutive.Ratio

open Finset UniqueFactorizationMonoid

/-- The block with lower endpoint excluded and upper endpoint included. -/
def P (x k : ℕ) : ℕ := ∏ i ∈ Icc 1 k, (x + i)

theorem P_eq_ascFactorial (x k : ℕ) : P x k = (x + 1).ascFactorial k := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P, prod_Icc_succ_top (by omega), ← P, ih, Nat.ascFactorial_succ, mul_comm]
    congr 1
    omega

theorem pow_le_P (x k : ℕ) : (x + 1) ^ k ≤ P x k := by
  rw [P_eq_ascFactorial]
  exact Nat.pow_succ_le_ascFactorial _ _

theorem P_le_pow (x k : ℕ) : P x k ≤ (x + k) ^ k := by
  rw [P_eq_ascFactorial]
  exact Nat.ascFactorial_le_pow_add _ _

theorem P_pos (x k : ℕ) : 0 < P x k :=
  lt_of_lt_of_le (by positivity) (pow_le_P x k)

theorem factorial_dvd_P (x k : ℕ) : k.factorial ∣ P x k := by
  rw [P_eq_ascFactorial]
  exact Nat.factorial_dvd_ascFactorial _ _

variable {a b x k y l : ℕ}

/-- Separated blocks, with the lower block no longer than the upper one. -/
theorem P_mul_pow_lt (hk : 0 < k) (hxy : x + k ≤ y) (hkl : k ≤ l) :
    P x k * (y + 1) ^ (l - k) < P y l := by
  have hx : P x k < (y + 1) ^ k :=
    (P_le_pow x k).trans_lt (Nat.pow_lt_pow_left (by omega) hk.ne')
  calc
    _ < (y + 1) ^ k * (y + 1) ^ (l - k) :=
      Nat.mul_lt_mul_of_pos_right hx (by positivity)
    _ = (y + 1) ^ l := by rw [← pow_add, Nat.add_sub_of_le hkl]
    _ ≤ _ := pow_le_P y l

theorem length_ratio_lt (hb : 0 < b) (hk : 0 < k) (hxy : x + k ≤ y)
    (hkl : k ≤ l) (eq : a * P x k = b * P y l) : b * (y + 1) ^ (l - k) < a := by
  apply Nat.lt_of_mul_lt_mul_right (a := P x k)
  rw [eq, mul_assoc, mul_comm _ (P x k)]
  exact Nat.mul_lt_mul_of_pos_left (P_mul_pow_lt hk hxy hkl) hb

theorem length_lt_of_multiplier_le (hab : a ≤ b) (hb : 0 < b) (hk : 0 < k)
    (hxy : x + k ≤ y) (eq : a * P x k = b * P y l) : l < k := by
  by_contra! hkl
  have h := length_ratio_lt hb hk hxy hkl eq
  have : b ≤ b * (y + 1) ^ (l - k) := Nat.le_mul_of_pos_right b (by positivity)
  omega

theorem finite_k_lt_l (a b : ℕ) (hb : 0 < b) :
    {(x,k,y,l) : ℕ × ℕ × ℕ × ℕ | 0 < k ∧ x + k ≤ y ∧ k < l ∧
      a * P x k = b * P y l}.Finite := by
  refine (Set.finite_Iic (a, a, a, 2 * a)).subset ?_
  rintro ⟨x, k, y, l⟩ ⟨hk, hxy, hkl, eq⟩
  have h := length_ratio_lt hb hk hxy hkl.le eq
  have hw : (y + 1) ^ (l - k) < a := (Nat.le_mul_of_pos_left _ hb).trans_lt h
  have hy : y + 1 ≤ (y + 1) ^ (l - k) := Nat.le_self_pow (by omega) _
  have hl : l - k < (y + 1) ^ (l - k) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) _)
  exact ⟨show x ≤ a by omega, show k ≤ a by omega, show y ≤ a by omega,
    show l ≤ 2 * a by omega⟩

/-- Both common-divisor bounds hold before taking logarithms. -/
theorem P_dvd_mul_gcd (eq : a * P x k = b * P y l) :
    P x k ∣ b * Nat.gcd (P x k) (P y l) ∧
    P y l ∣ a * Nat.gcd (P x k) (P y l) := by
  rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
  exact ⟨Nat.dvd_gcd (dvd_mul_left _ _) (eq ▸ dvd_mul_left _ _),
    Nat.dvd_gcd (eq.symm ▸ dvd_mul_left _ _) (dvd_mul_left _ _)⟩

theorem P_le_mul_gcd (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    P x k ≤ b * Nat.gcd (P x k) (P y l) ∧
    P y l ≤ a * Nat.gcd (P x k) (P y l) := by
  have hg := Nat.gcd_pos_of_pos_left (P y l) (P_pos x k)
  exact ⟨Nat.le_of_dvd (Nat.mul_pos hb hg) (P_dvd_mul_gcd eq).1,
    Nat.le_of_dvd (Nat.mul_pos ha hg) (P_dvd_mul_gcd eq).2⟩

/-- A prime of total multiplicity one is paid for by a multiplier. -/
theorem prime_dvd_multiplier {p : ℕ} (hp : p.Prime) (eq : a * P x k = b * P y l)
    (hm : (P x k * P y l).factorization p = 1) : p ∣ a * b := by
  have hn := (Nat.mul_pos (P_pos x k) (P_pos y l)).ne'
  have hd := (hp.dvd_iff_one_le_factorization hn).mpr hm.ge
  have hn₂ : ¬ p ^ 2 ∣ P x k * P y l := by
    rw [hp.pow_dvd_iff_le_factorization hn, hm]
    decide
  rw [sq] at hn₂
  rcases hp.dvd_mul.mp hd with h | h
  · have h' : p ∣ b * P y l := eq ▸ dvd_mul_of_dvd_right h _
    exact hp.dvd_mul.mpr (Or.inr ((hp.dvd_mul.mp h').resolve_right
      fun hy => hn₂ (mul_dvd_mul h hy)))
  · have h' : p ∣ a * P x k := eq.symm ▸ dvd_mul_of_dvd_right h _
    exact hp.dvd_mul.mpr (Or.inl ((hp.dvd_mul.mp h').resolve_right
      fun hx => hn₂ (mul_dvd_mul hx h)))

def simplePrimes (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => n.factorization p = 1

theorem simplePrimes_subset (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    simplePrimes (P x k * P y l) ⊆ (a * b).primeFactors := by
  intro p hp
  obtain ⟨hd, hm⟩ := mem_filter.mp hp
  have hp' := Nat.prime_of_mem_primeFactors hd
  exact Nat.mem_primeFactors.mpr ⟨hp', prime_dvd_multiplier hp' eq hm, (Nat.mul_pos ha hb).ne'⟩

theorem radical_factorial (k : ℕ) : radical k.factorial = primorial k := by
  rw [Nat.radical_eq_prod_primeFactors, primorial_eq_prod_primesLE]
  refine prod_congr ?_ fun _ _ => rfl
  ext p
  rw [Nat.mem_primeFactors, Nat.mem_primesLE]
  constructor
  · exact fun ⟨hp, hd, _⟩ => ⟨hp.dvd_factorial.mp hd, hp⟩
  · exact fun ⟨hle, hp⟩ => ⟨hp, hp.dvd_factorial.mpr hle, Nat.factorial_ne_zero _⟩

/-- Remove a whole factorial before counting distinct primes. -/
theorem radical_P_dvd (ha : 0 < a) (eq : a * P x k = b * P y l) :
    radical (P y l) ∣ a * primorial k * (P x k / k.factorial) := by
  have hd : P y l ∣ a * P x k := eq.symm ▸ dvd_mul_left _ _
  have h := radical_dvd_radical hd (Nat.mul_pos ha (P_pos x k)).ne'
  have he : a * P x k = (a * k.factorial) * (P x k / k.factorial) := by
    rw [mul_assoc, Nat.mul_div_cancel' (factorial_dvd_P x k)]
  rw [he] at h
  refine h.trans (radical_mul_dvd.trans (mul_dvd_mul ?_ radical_dvd_self))
  rw [← radical_factorial]
  exact radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self dvd_rfl)

/-- The radical budget after clearing the factorial. -/
theorem factorial_mul_radical_le (ha : 0 < a) (hb : 0 < b)
    (eq : a * P x k = b * P y l) :
    k.factorial * radical (P y l) ≤ b * P y l * 4 ^ k := by
  have hd := mul_dvd_mul_left k.factorial (radical_P_dvd ha eq)
  rw [mul_left_comm, Nat.mul_div_cancel' (factorial_dvd_P x k), mul_right_comm, eq] at hd
  have hn := Nat.mul_pos (Nat.mul_pos hb (P_pos y l)) (primorial_pos k)
  exact (Nat.le_of_dvd hn hd).trans (Nat.mul_le_mul_left _ (primorial_le_four_pow k))

end Consecutive.Ratio
