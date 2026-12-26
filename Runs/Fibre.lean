module

public import Runs.FibreBasic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.Adjoin.Basic

/-!
# The common factor for algebraic fibres

For `d ≤ N`, `clearing d N` is the integer `B₀` in the factorial-clearing
lemma. It depends on neither the right-hand side of the fibre equation
nor its root. We first compare the gcd from the algebraic induction to
the explicit product one prime at a time.
-/

@[expose] public section

namespace Consecutive.Fibre

open Finset Polynomial

/-- The exponent at a prime in the common clearing factor. -/
def clearingExponent (d N p : ℕ) : ℕ :=
  if p ≤ d then d.factorial.factorization p + N / d * Nat.log p N
  else N.factorial.factorization p

/-- The common positive integer used for all roots, indices, and shifts. -/
def clearing (d N : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE N, p ^ clearingExponent d N p

theorem clearing_ne_zero (d N : ℕ) : clearing d N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero

theorem clearing_pos (d N : ℕ) : 0 < clearing d N :=
  Nat.pos_of_ne_zero (clearing_ne_zero d N)

/-- A prime above the full index range is a unit for the clearing factor. -/
theorem coprime_clearing {ℓ N : ℕ} (hℓ : ℓ.Prime) (hN : N < ℓ) (d : ℕ) :
    ℓ.Coprime (clearing d N) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  have hlt := (Nat.le_of_mem_primesLE hp).trans_lt hN
  simpa using Nat.coprime_pow_primes 1 (clearingExponent d N p) hℓ
    (Nat.prime_of_mem_primesLE hp) hlt.ne'

theorem factorization_clearing {p N : ℕ} (hp : p.Prime) (hpN : p ≤ N) (d : ℕ) :
    (clearing d N).factorization p = clearingExponent d N p := by
  rw [clearing, Nat.factorization_prod_apply
    (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primesLE hq).ne_zero)]
  rw [Finset.sum_eq_single_of_mem p (Nat.mem_primesLE.mpr ⟨hpN, hp⟩)]
  · rw [hp.factorization_pow, Finsupp.single_eq_same]
  · intro q hq hqp
    rw [(Nat.prime_of_mem_primesLE hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm]

/-- Kummer's logarithmic bound supplies a uniform multiple of the
binomial coefficients that occur during the induction. -/
theorem choose_dvd_lcmUpto {d j N : ℕ} (hd : d ≤ j) (hj : j ≤ N) :
    j.choose d ∣ N.lcmUpto := by
  apply (Nat.factorization_prime_le_iff_dvd (Nat.choose_pos hd).ne'
    (Nat.lcmUpto_ne_zero N)).mp
  intro p hp
  rw [Nat.factorization_lcmUpto N hp]
  exact Nat.factorization_choose_le_log.trans (Nat.log_mono_right hj)

theorem gcd_stage_dvd_clearing (d N : ℕ) :
    N.factorial.gcd (stage d N.lcmUpto N) ∣ clearing d N := by
  have hfac := Nat.factorial_ne_zero N
  have hpow := pow_ne_zero (N / d) (Nat.lcmUpto_ne_zero N)
  apply (Nat.factorization_prime_le_iff_dvd (Nat.gcd_ne_zero_left hfac)
    (clearing_ne_zero d N)).mp
  intro p hp
  rw [stage, Nat.factorization_gcd hfac (mul_ne_zero (Nat.factorial_ne_zero d) hpow),
    Finsupp.inf_apply]
  by_cases hpN : p ≤ N
  · rw [factorization_clearing hp hpN d, clearingExponent]
    split
    · apply inf_le_of_right_le
      rw [Nat.factorization_mul (Nat.factorial_ne_zero d) hpow, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_lcmUpto N hp]
    · exact inf_le_left
  · apply inf_le_of_left_le
    rw [Nat.factorization_factorial_eq_zero_of_lt (lt_of_not_ge hpN)]
    exact Nat.zero_le _

section Values

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- Uniform clearing for arbitrary integer translates in any subring
containing the root and the integral value on the defining fibre. -/
theorem clearing_mul_multichoose_mem {S : Subring R} {α : R} {d N m : ℕ}
    (hd : 0 < d) (hα : α ∈ S) (ha : Ring.multichoose (α + 1) d ∈ S)
    (hm : m ≤ N) (v : ℤ) :
    (clearing d N : R) * Ring.multichoose (α + v) m ∈ S := by
  have h := gcd_mul_multichoose_mem hd (S.add_mem hα S.one_mem) ha
    (fun _ hj hjN => choose_dvd_lcmUpto hj hjN) hm (v - 1)
  rw [Int.cast_sub, Int.cast_one, add_add_sub_cancel] at h
  exact mul_mem_of_dvd h (gcd_stage_dvd_clearing d N)

/-- The factorial-clearing assertion on the monogenic order `ℤ[α]`.
Here the ascending Pochhammer polynomial evaluated at `α + 1` is
`(α + 1) ··· (α + d)`. -/
theorem clearing_mul_multichoose_mem_adjoin {α : R} {a : ℤ} {d N m : ℕ}
    (hd : 0 < d)
    (hroot : (ascPochhammer R d).eval (α + 1) = (d.factorial : R) * (a : R))
    (hm : m ≤ N) (v : ℤ) :
    (clearing d N : R) * Ring.multichoose (α + v) m ∈ Algebra.adjoin ℤ ({α} : Set R) := by
  apply Subalgebra.mem_toSubring.mp
  apply clearing_mul_multichoose_mem hd _ _ hm
  · exact Algebra.subset_adjoin (Set.mem_singleton α)
  · rw [multichoose_of_root hroot]
    exact intCast_mem _ _

/-- The normalization of the constant basis term is one. -/
noncomputable def normalized (d N : ℕ) (x : R) (m : ℕ) : R :=
  if m = 0 then 1 else (clearing d N : R) * Ring.multichoose x m

theorem normalized_mem_adjoin {α : R} {a : ℤ} {d N m : ℕ}
    (hd : 0 < d)
    (hroot : (ascPochhammer R d).eval (α + 1) = (d.factorial : R) * (a : R))
    (hm : m ≤ N) (v : ℤ) :
    normalized d N (α + v) m ∈ Algebra.adjoin ℤ ({α} : Set R) := by
  unfold normalized
  split
  · exact one_mem _
  · exact clearing_mul_multichoose_mem_adjoin hd hroot hm v

end Values

theorem map_normalized {R T : Type*} [CommRing R] [CommRing T] [BinomialRing R]
    [BinomialRing T] (f : R →+* T) (d N : ℕ) (x : R) (m : ℕ) :
    f (normalized d N x m) = normalized d N (f x) m := by
  unfold normalized
  split <;> simp [Ring.map_multichoose]

end Consecutive.Fibre
