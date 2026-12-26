module

public import Mathlib.RingTheory.Binomial
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Prime.Factorial

/-!
# Balanced binomial basis

An exponent `a=eT+j` is represented by `T-j` copies of the normalized
rising binomial of order `e` and `j` copies of order `e+1`. The
polynomials are defined over any field. To see the triangular change
of basis, only nonvanishing of the scalars `B` and `N!` is required.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Fibre

open Polynomial

/-- No scaling on the constant basis term. -/
def basisFactor (B m : ℕ) : ℕ := if m = 0 then 1 else B

/-- The polynomial `𝒩_m(X)` over a field, including fields of
sufficiently large positive characteristic. -/
def binomialPoly (K : Type*) [Field K] (B m : ℕ) : K[X] :=
  C ((basisFactor B m : K) / (m.factorial : K)) * ascPochhammer K m

/-- The univariate polynomial replacing `X^a` in each register. -/
def basisPoly (K : Type*) [Field K] (B T a : ℕ) : K[X] :=
  binomialPoly K B (a / T) ^ (T - a % T) *
    binomialPoly K B (a / T + 1) ^ (a % T)

variable {K L : Type*} [Field K] [Field L]
  {B T N a m : ℕ}

@[simp] theorem binomialPoly_zero (K : Type*) [Field K] (B : ℕ) :
    binomialPoly K B 0 = 1 := by
  simp [binomialPoly, basisFactor]

@[simp] theorem basisPoly_zero (K : Type*) [Field K] (B T : ℕ) :
    basisPoly K B T 0 = 1 := by
  simp [basisPoly]

theorem map_binomialPoly (f : K →+* L) (B m : ℕ) :
    (binomialPoly K B m).map f = binomialPoly L B m := by
  simp [binomialPoly]

theorem map_basisPoly (f : K →+* L) (B T a : ℕ) :
    (basisPoly K B T a).map f = basisPoly L B T a := by
  simp [basisPoly, map_binomialPoly]

theorem cast_ne_zero_of_dvd {m n : ℕ} (hn : (n : K) ≠ 0) (hd : m ∣ n) :
    (m : K) ≠ 0 := by
  rintro h
  obtain ⟨k, hk⟩ := hd
  apply hn
  rw [hk, Nat.cast_mul, h, zero_mul]

theorem basis_nonzero_of_prime (K : Type*) [Field K] {p : ℕ} [CharP K p]
    (hp : p.Prime) (hpN : N < p) (hpB : ¬p ∣ B) :
    (B : K) ≠ 0 ∧ (N.factorial : K) ≠ 0 := by
  rw [ne_eq, ne_eq, CharP.cast_eq_zero_iff K p, CharP.cast_eq_zero_iff K p,
    hp.dvd_factorial]
  exact ⟨hpB, hpN.not_ge⟩

theorem basisFactor_ne_zero (hB : (B : K) ≠ 0) (m : ℕ) :
    (basisFactor B m : K) ≠ 0 := by
  unfold basisFactor
  split
  · simp
  · exact hB

theorem binomialPoly_ne_zero (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hm : m ≤ N) : binomialPoly K B m ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr (div_ne_zero (basisFactor_ne_zero hB m)
    (cast_ne_zero_of_dvd hN (Nat.factorial_dvd_factorial hm))))
    (monic_ascPochhammer K m).ne_zero

theorem natDegree_binomialPoly (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hm : m ≤ N) : (binomialPoly K B m).natDegree = m := by
  rw [binomialPoly, natDegree_C_mul (div_ne_zero (basisFactor_ne_zero hB m)
    (cast_ne_zero_of_dvd hN (Nat.factorial_dvd_factorial hm))), ascPochhammer_natDegree]

theorem basis_exponent_eq (hT : 0 < T) (a : ℕ) :
    (T - a % T) * (a / T) + a % T * (a / T + 1) = a := by
  calc
    _ = a % T + (T - a % T + a % T) * (a / T) := by ring
    _ = a := by rw [Nat.sub_add_cancel (Nat.mod_lt a hT).le, Nat.mod_add_div]

theorem basisPoly_ne_zero (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (ha : a < N * T) : basisPoly K B T a ≠ 0 := by
  have he := (Nat.div_lt_iff_lt_mul hT).mpr ha
  exact mul_ne_zero (pow_ne_zero _ (binomialPoly_ne_zero hB hN he.le))
    (pow_ne_zero _ (binomialPoly_ne_zero hB hN (Nat.succ_le_of_lt he)))

theorem natDegree_basisPoly (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (ha : a < N * T) : (basisPoly K B T a).natDegree = a := by
  have he := (Nat.div_lt_iff_lt_mul hT).mpr ha
  rw [basisPoly, natDegree_mul (pow_ne_zero _ (binomialPoly_ne_zero hB hN he.le))
    (pow_ne_zero _ (binomialPoly_ne_zero hB hN (Nat.succ_le_of_lt he))),
    natDegree_pow, natDegree_pow, natDegree_binomialPoly hB hN he.le,
    natDegree_binomialPoly hB hN (Nat.succ_le_of_lt he), basis_exponent_eq hT]

theorem coeff_basisPoly_ne_zero (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (ha : a < N * T) : (basisPoly K B T a).coeff a ≠ 0 := by
  have h := leadingCoeff_ne_zero.mpr (basisPoly_ne_zero hB hN hT ha)
  rwa [← coeff_natDegree, natDegree_basisPoly hB hN hT ha] at h

end Consecutive.Fibre
