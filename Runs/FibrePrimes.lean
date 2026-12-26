module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Many simulation primes after deleting the divisors of an integer

A central-binomial estimate gives the required lower bound directly
in a dyadic interval. Small prime powers cost at most
`(2n)^⌊√(2n)⌋` and the primes below `2n/3` cost at most `4^(2n/3)`.
The divisors removed from the large-prime interval are charged to a
single integer `D`.
-/

@[expose] public section

namespace Consecutive.Fibre

open Finset Real Filter

/-- All dyadic primes surviving the exclusions. -/
def simPrimes (n D : ℕ) : Finset ℕ :=
  (Nat.primesLE (2 * n)).filter (fun p => n < p ∧ ¬ p ∣ D)

theorem mem_simPrimes {p n D : ℕ} :
    p ∈ simPrimes n D ↔ p.Prime ∧ n < p ∧ p ≤ 2 * n ∧ ¬ p ∣ D := by
  rw [simPrimes, Finset.mem_filter, Nat.mem_primesLE]
  tauto

private lemma centralBinom_factor_bound {n p : ℕ} (hn : 2 < n)
    (hp : p ∈ Nat.primesLE (2 * n)) (D : ℕ) :
    p ^ n.centralBinom.factorization p ≤
      (if p ≤ (2 * n).sqrt then 2 * n else 1) *
      (if p ≤ 2 * n / 3 then p else 1) *
      (if p ∣ D then p else 1) *
      (if n < p ∧ ¬ p ∣ D then 2 * n else 1) := by
  have hp₁ := (Nat.prime_of_mem_primesLE hp).one_le
  have hp₂ := Nat.le_of_mem_primesLE hp
  have h₁ : 1 ≤ (if p ≤ (2 * n).sqrt then 2 * n else 1) := by split <;> omega
  have h₂ : 1 ≤ (if p ≤ 2 * n / 3 then p else 1) := by split <;> omega
  have h₃ : 1 ≤ (if p ∣ D then p else 1) := by split <;> omega
  have h₄ : 1 ≤ (if n < p ∧ ¬ p ∣ D then 2 * n else 1) := by split <;> omega
  by_cases hsmall : p ≤ (2 * n).sqrt
  · have h : p ^ n.centralBinom.factorization p ≤ 2 * n :=
      Nat.pow_factorization_choose_le (by omega)
    rw [ite_eq_left hsmall]
    simpa only [mul_one] using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h h₂) h₃) h₄
  have hpow : p ^ n.centralBinom.factorization p ≤ p := by
    apply le_trans _ (pow_one p).le
    exact pow_right_mono₀ hp₁ (Nat.factorization_choose_le_one
      (Nat.sqrt_lt'.mp (lt_of_not_ge hsmall)))
  by_cases hmid : p ≤ 2 * n / 3
  · rw [ite_eq_left hmid]
    simpa only [one_mul, mul_one] using
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ hpow) h₃) h₄
  by_cases hlow : p ≤ n
  · rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hlow (by omega),
      pow_zero]
    simpa only [one_mul] using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃) h₄
  by_cases hD : p ∣ D
  · rw [ite_eq_left hD]
    simpa only [one_mul, mul_one] using
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) hpow) h₄
  · rw [ite_eq_left (show n < p ∧ ¬p ∣ D from ⟨lt_of_not_ge hlow, hD⟩)]
    simpa only [one_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃) (hpow.trans hp₂)

/-- Upper bound for the central binomial coefficient after keeping the
contribution of the surviving large primes. -/
theorem centralBinom_le_simPrimes {n D : ℕ} (hn : 2 < n) (hD : 0 < D) :
    n.centralBinom ≤
      (2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3) * D * (2 * n) ^ (simPrimes n D).card := by
  have he : n.centralBinom = ∏ p ∈ Nat.primesLE (2 * n), p ^ n.centralBinom.factorization p := by
    rw [Nat.primesLE_eq_filter_range]
    apply Eq.trans n.prod_pow_factorization_centralBinom.symm
    symm
    apply prod_filter_of_ne
    intro p _ h
    by_contra hnp
    exact h (by rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero])
  apply he.le.trans
  apply (Finset.prod_le_prod (fun p hp => centralBinom_factor_bound hn hp D)).trans
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib,
    ← prod_filter, ← prod_filter, ← prod_filter, ← prod_filter, prod_const, prod_const]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) le_rfl
  · apply pow_right_mono₀ (by omega : 1 ≤ 2 * n)
    have hcard : (Finset.Icc 1 (2 * n).sqrt).card = (2 * n).sqrt := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    apply le_trans _ hcard.le
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, hp'⟩
  · apply le_trans _ (primorial_le_four_pow _)
    rw [primorial_eq_prod_primesLE]
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hp', Nat.prime_of_mem_primesLE hp⟩
    · exact fun _ hp _ => (Nat.prime_of_mem_primesLE hp).one_le
  · apply le_trans _ (Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D))
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp, hp', hD.ne'⟩
    · exact fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_le

end Consecutive.Fibre
