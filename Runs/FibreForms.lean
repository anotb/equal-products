module

public import Runs.FibreDilate

/-!
# The ordinary and coupled probe entries

The free row monomial and the two evaluation registers are changed
independently. Taylor extraction is done on their full product with
the multiplier, and the common diagonal appears exactly once.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Fibre

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {σ K : Type*} [Field K]

/-- A shifted individual normalized binomial. -/
def shiftedFactor (K : Type*) [Field K] (q : σ) (B n : ℕ) (v : ℤ) : MvPolynomial σ K :=
  liftUniv q ((binomialPoly K B n).comp (Polynomial.X + Polynomial.C (v : K)))

/-- The ordinary polynomial `D^b 𝒩_n(X+1) Y^m` in the decoded coordinates. -/
def multiplier (K : Type*) [Field K] (q : σ) (B n b m : ℕ) (D Y : MvPolynomial σ ℤ) :
    MvPolynomial σ K :=
  MvPolynomial.map (Int.castRingHom K) D ^ b *
    (shiftedFactor K q B n 1 * MvPolynomial.map (Int.castRingHom K) Y ^ m)

/-- One of the evaluation coordinates in the normalized basis. -/
def tag (K : Type*) [Field K] (q : σ) (B T a : ℕ) : MvPolynomial σ K :=
  liftUniv q (basisPoly K B T a)

/-- The free row and both evaluation coordinates before Taylor expansion. -/
def freeProduct (K : Type*) [Field K] (q : σ) (B T : ℕ) (i : σ →₀ ℕ) (a c : ℕ) :
    MvPolynomial σ K :=
  basisMonomial K q B T i * (tag K q B T a * tag K q B T c)

/-- A single scaled Taylor coefficient, for an arbitrary multiplier. -/
def probeEntry (q : σ) (B N T J : ℕ) (z : σ → K) (u : σ →₀ ℕ)
    (P : MvPolynomial σ K) (i : σ →₀ ℕ) (a c : ℕ) : K :=
  (N.lcmUpto : K) ^ J * coeff u (translate z (P * freeProduct K q B T i a c))

/-- The two multiplier powers. The first block has multiplier one. -/
def blockExponent (T J : ℕ) (b : Bool) : ℕ := if b then T - 2 * J else 0

/-- Two disjoint row blocks with the associated evaluation registers. -/
def coupledProbe (q : σ) (B N T J j : ℕ)
    (I : Bool → Finset (σ →₀ ℕ)) (P : MvPolynomial σ K)
    (z : σ → K) (b : Bool) (a c : ℕ) : Matrix (Decode.Row I) (Mon σ j) K :=
  Matrix.of fun r u => if r.1 = b then
    probeEntry q B N T J z u.val (P ^ blockExponent T J b) r.2.val a c else 0

@[simp] theorem tag_zero (K : Type*) [Field K] (q : σ) (B T : ℕ) : tag K q B T 0 = 1 := by
  rw [tag, liftUniv, basisPoly_zero, map_one]

@[simp] theorem freeProduct_zero (K : Type*) [Field K] (q : σ) (B T : ℕ) (i : σ →₀ ℕ) :
    freeProduct K q B T i 0 0 = basisMonomial K q B T i := by
  rw [freeProduct, tag_zero, one_mul, mul_one]

/-- The constant evaluation coordinates recover exactly the ordinary rows. -/
theorem coupledProbe_zero (q : σ) (B N T J j : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (P : MvPolynomial σ K) (z : σ → K) (b : Bool) :
    coupledProbe q B N T J j I P z b 0 0 =
      binomialProbe q B N T J j I (fun t => P ^ blockExponent T J t) z b := by
  ext r u
  simp only [coupledProbe, Matrix.of_apply, binomialProbe, probeEntry, freeProduct_zero]

theorem translate_liftUniv (z : σ → K) (q : σ) (p : Polynomial K) :
    translate z (liftUniv q p) =
      liftUniv q (p.comp (Polynomial.C (z q) + Polynomial.X)) := by
  have he : (translate z).comp (Polynomial.aeval (X q)) = Polynomial.aeval (C (z q) + X q) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, Polynomial.aeval_X, translate_X, Polynomial.aeval_X]
  rw [liftUniv, liftUniv, ← AlgHom.comp_apply, he, Polynomial.aeval_comp, map_add,
    Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]

theorem translate_shiftedFactor (z : σ → K) (q : σ) (B n : ℕ) (v : ℤ) :
    translate z (shiftedFactor K q B n v) =
      liftUniv q ((binomialPoly K B n).comp (Polynomial.C (z q + v) + Polynomial.X)) := by
  rw [shiftedFactor, translate_liftUniv, Polynomial.comp_assoc, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp, map_add, add_right_comm]

theorem liftUniv_mul (q : σ) (p r : Polynomial K) :
    liftUniv q (p * r) = liftUniv q p * liftUniv q r := map_mul _ _ _

theorem liftUniv_pow (q : σ) (p : Polynomial K) (a : ℕ) :
    liftUniv q (p ^ a) = liftUniv q p ^ a := map_pow _ _ _

theorem tag_eq (K : Type*) [Field K] (q : σ) (B T a : ℕ) :
    tag K q B T a =
      shiftedFactor K q B (a / T) 0 ^ (T - a % T) *
      shiftedFactor K q B (a / T + 1) 0 ^ (a % T) := by
  unfold tag shiftedFactor
  rw [basisPoly, liftUniv_mul, liftUniv_pow, liftUniv_pow, Int.cast_zero, Polynomial.C_0,
    add_zero, Polynomial.comp_X, Polynomial.comp_X]

theorem basisMonomial_eq (K : Type*) [Field K] (q : σ) (B T : ℕ) (i : σ →₀ ℕ) :
    basisMonomial K q B T i = tag K q B T (i q) * monomial (i.erase q) 1 := rfl

end Consecutive.Fibre
