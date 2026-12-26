module

public import Runs.WittTarget
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Factorially normalized polynomials at the certificate prime

The polynomials in the division table have the same leading coefficients
as the shifted polynomial in the detector. A length of zero uses the
unscaled constant one. All statements work in positive characteristic.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid
open Polynomial
open Consecutive.Detect

variable {K : Type} [Field K] {p B j n : ℕ}

def normalScale (K : Type) [Field K] (B n : ℕ) : K :=
  if n = 0 then 1 else (B : K) / n.factorial

def scaledN (K : Type) [Field K] (B n : ℕ) : K[X] :=
  C (normalScale K B n) * ascPochhammer K n

def scaledT (K : Type) [Field K] (B n : ℕ) : K[X] :=
  taylor 1 (scaledN K B n)

@[simp] theorem scaledN_zero (K : Type) [Field K] (B : ℕ) : scaledN K B 0 = 1 := by
  simp [scaledN,normalScale]

@[simp] theorem scaledT_zero (K : Type) [Field K] (B : ℕ) : scaledT K B 0 = 1 := by
  simp [scaledT]

variable [Fact p.Prime] [CharP K p]

theorem factorial_nonzero (K : Type) [Field K] [CharP K p] (hn : n < p) :
    (n.factorial : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p, (Fact.out : p.Prime).dvd_factorial]
  exact hn.not_ge

theorem normalScale_ne (hB : (B : K) ≠ 0) (hn : n < p) :
    normalScale K B n ≠ 0 := by
  unfold normalScale
  split
  · exact one_ne_zero
  · exact div_ne_zero hB (factorial_nonzero K hn)

theorem scaledN_degree (hB : (B : K) ≠ 0) (hn : n < p) :
    (scaledN K B n).degree = n := by
  rw [scaledN,degree_C_mul (normalScale_ne hB hn),
    degree_eq_natDegree (monic_ascPochhammer K n).ne_zero,ascPochhammer_natDegree]

theorem scaledT_degree (hB : (B : K) ≠ 0) (hn : n < p) :
    (scaledT K B n).degree = n := by
  rw [scaledT,degree_taylor,scaledN_degree hB hn]

theorem scaledN_natDegree (hB : (B : K) ≠ 0) (hn : n < p) :
    (scaledN K B n).natDegree = n := natDegree_eq_of_degree_eq_some (scaledN_degree hB hn)

theorem scaledT_natDegree (hB : (B : K) ≠ 0) (hn : n < p) :
    (scaledT K B n).natDegree = n := natDegree_eq_of_degree_eq_some (scaledT_degree hB hn)

theorem scaledN_eval_add_one (K : Type) [Field K] [CharP K p] (B x : ℕ)
    (hj : j < p) (hj' : 0 < j) :
    (scaledN K B j).eval (x+1 : K) = B * (binom x j : K) := by
  rw [scaledN,eval_mul,eval_C,normalScale,ite_eq_right hj'.ne',← Nat.cast_add_one,
    ascPochhammer_nat_eq_natCast_ascFactorial,← factorial_mul_binom,Nat.cast_mul,
    ← mul_assoc,div_mul_cancel₀ _ (factorial_nonzero K hj)]

theorem scaledN_eval (K : Type) [Field K] [CharP K p] (B : ℕ)
    {x : ℕ} (hx : 0 < x) (hj : j < p) (hj' : 0 < j) :
    (scaledN K B j).eval (x:K) = B * (binom (x-1) j : K) := by
  simpa only [← Nat.cast_add_one, Nat.sub_add_cancel hx] using
    scaledN_eval_add_one K B (x-1) hj hj'

theorem scaledT_eval (K : Type) [Field K] [CharP K p] (B x : ℕ)
    (hn : n < p) (hn' : 0 < n) :
    (scaledT K B n).eval (x:K) = B * (binom x n : K) := by
  rw [scaledT,taylor_eval,scaledN_eval_add_one K B x hn hn']

/-- Separate a prescribed leading block of a normalized polynomial. -/
theorem scaledN_split (hB : (B : K) ≠ 0) (hj : j < p) (n : ℕ) :
    ∃ q : K[X], q.natDegree ≤ n ∧ scaledN K B (j+n) = scaledN K B j * q := by
  refine ⟨C (normalScale K B (j+n) / normalScale K B j) *
    taylor (j:K) (ascPochhammer K n), ?_,?_⟩
  · exact (natDegree_C_mul_le ..).trans (by simp)
  rw [scaledN,scaledN,← ascPochhammer_mul,taylor_apply, C_eq_natCast]
  have h : C (normalScale K B (j+n)) = C (normalScale K B j) *
      C (normalScale K B (j+n) / normalScale K B j) := by
    rw [← map_mul,mul_div_cancel₀ _ (normalScale_ne hB hj)]
  rw [h]
  ring

end Consecutive.WittGrid
