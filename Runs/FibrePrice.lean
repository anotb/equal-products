module

public import Runs.FibreDivisor
public import Runs.FibreArch
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# Archimedean cost of the normalized rows

All multivariate norms below are coefficient ℓ¹ norms. The cost of a
balanced power is its degree times the distinguished weight plus at
most `T` times the cost of a single factorial normalization.
-/

@[expose] public section

namespace Consecutive.Fibre

open MvPolynomial Real Finset
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type*}

/-- A norm bound with a logarithmic budget. -/
def Cost (P : MvPolynomial σ ℂ) (b : ℝ) : Prop := ‖P‖ ≤ exp b

namespace Cost

variable {P Q : MvPolynomial σ ℂ} {a b : ℝ}

theorem mono (hp : Cost P a) (hab : a ≤ b) : Cost P b :=
  le_trans hp (Real.exp_le_exp.mpr hab)

theorem mul (hp : Cost P a) (hq : Cost Q b) : Cost (P * Q) (a + b) := by
  rw [Cost, Real.exp_add]
  exact (norm_mul_le _ _).trans (mul_le_mul hp hq (norm_nonneg _) (Real.exp_nonneg _))

theorem pow (hp : Cost P a) (n : ℕ) : Cost (P ^ n) (n * a) := by
  rw [Cost, Real.exp_nat_mul]
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hp n)

theorem prod {ι : Type*} {I : Finset ι} {P : ι → MvPolynomial σ ℂ} {a : ι → ℝ}
    (hp : ∀ i ∈ I, Cost (P i) (a i)) : Cost (∏ i ∈ I, P i) (∑ i ∈ I, a i) := by
  rw [Cost, Real.exp_sum]
  exact (Finset.norm_prod_le I P).trans
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hp)

theorem coeff_le (hp : Cost P a) (u : σ →₀ ℕ) : ‖coeff u P‖ ≤ exp a :=
  (MvPolynomial.norm_coeff_le _ _).trans hp

theorem scaled_coeff_le (hp : Cost P a) (N J : ℕ) (u : σ →₀ ℕ) :
    ‖(N.lcmUpto : ℂ) ^ J * coeff u P‖ ≤ exp (J * log N.lcmUpto + a) := by
  rw [norm_mul, norm_pow, Complex.norm_natCast, Real.exp_add, Real.exp_nat_mul,
    Real.exp_log (by exact_mod_cast Nat.lcmUpto_pos N)]
  exact mul_le_mul_of_nonneg_left (hp.coeff_le u) (by positivity)

end Cost

theorem norm_liftUniv_le (q : σ) (p : Polynomial ℂ) :
    ‖liftUniv q p‖ ≤ coeffNorm p := by
  rw [liftUniv_eq_sum, coeffNorm, Polynomial.sum_def]
  exact norm_sum_le_of_le _ fun i _ => (MvPolynomial.norm_monomial _ _).le

/-- Bound a translated normalized binomial by assigning a common budget
`Y exp g` to each of its translated linear factors. -/
theorem shiftedFactor_cost {B n : ℕ} {Y g : ℝ} (z : σ → ℂ) (q : σ) (v : ℤ)
    (hB : 0 < B) (hY : 0 ≤ Y) (h :
      ∀ i < n, 1 + ‖z q + (v : ℂ) + i‖ ≤ Y * exp g) :
    Cost (MvPolynomial.translate z (shiftedFactor ℂ q B n v))
      (n * g + (log B + Y)) := by
  rw [Cost, translate_shiftedFactor, binomialPoly_comp]
  apply (norm_liftUniv_le _ _).trans
  rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity), mul_comm (exp g ^ n)]
  apply factorial_bound_to_exp (by positivity) hY (Real.exp_nonneg _)
  rw [← Complex.norm_natCast n.factorial, ← coeffNorm_C_mul, Polynomial.C_eq_natCast,
    mul_left_comm, add_comm (Polynomial.C _), factorial_mul_multichoose_poly,
    ← Polynomial.C_eq_natCast, coeffNorm_C_mul, Complex.norm_natCast]
  have hfac : (basisFactor B n : ℝ) ≤ B := by
    apply Nat.cast_le.mpr
    unfold basisFactor
    split
    · exact hB
    · exact le_rfl
  exact mul_le_mul hfac (coeffNorm_rising_le (by positivity) h)
    (coeffNorm_nonneg _) (Nat.cast_nonneg _)

/-- Actual translated-coordinate budgets. The distinguished variable
may have a much smaller normalized weight than its raw point size. -/
structure TranslationCost (q : σ) (B N : ℕ) (z : σ → ℂ) (w : σ → ℝ) (E : ℝ) : Prop where
  binomial : ∀ n ≤ N, ∀ v : ℤ, ‖v‖ ≤ 1 →
    Cost (MvPolynomial.translate z (shiftedFactor ℂ q B n v)) (n * w q + E)
  other : ∀ i, i ≠ q → ‖z i‖ + 1 ≤ exp (w i)

namespace TranslationCost

variable {q : σ} {B N T a c : ℕ} {z : σ → ℂ} {w : σ → ℝ} {E : ℝ}

theorem tag_cost (hz : TranslationCost q B N z w E) (hT : 0 < T) (ha : a < N * T) :
    Cost (MvPolynomial.translate z (tag ℂ q B T a)) (a * w q + T * E) := by
  have he := (Nat.div_lt_iff_lt_mul hT).mpr ha
  rw [tag_eq, map_mul, map_pow, map_pow]
  apply Cost.mono (((hz.binomial _ he.le 0 (by simp)).pow _).mul
    ((hz.binomial _ (Nat.succ_le_of_lt he) 0 (by simp)).pow _))
  have h₁ := congrArg (fun x : ℕ => (x : ℝ)) (basis_exponent_eq hT a)
  have h₂ := congrArg (fun x : ℕ => (x : ℝ)) (Nat.sub_add_cancel (Nat.mod_lt a hT).le)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_succ] at h₁ h₂ ⊢
  linarith only [congrArg (fun x : ℝ => x * w q) h₁, congrArg (fun x : ℝ => x * E) h₂]

theorem other_cost (hz : TranslationCost q B N z w E) {i : σ} (hi : i ≠ q) :
    Cost (MvPolynomial.translate z (X i)) (w i) := by
  rw [Cost, translate_X]
  apply (norm_add_le _ _).trans
  rw [norm_C, norm_X]
  exact hz.other i hi

theorem residual_cost (hz : TranslationCost q B N z w E) (i : σ →₀ ℕ) :
    Cost (MvPolynomial.translate z (monomial (i.erase q) 1))
      (Finsupp.weight w (i.erase q)) := by
  rw [monic_monomial_eq, Finsupp.prod, map_prod, Finsupp.weight_apply, Finsupp.sum]
  apply Cost.prod
  intro j hj
  have hne : j ≠ q := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hj) Finsupp.erase_same
  rw [map_pow, nsmul_eq_mul]
  exact (hz.other_cost hne).pow _

theorem row_cost (hz : TranslationCost q B N z w E)
    {i : σ →₀ ℕ} (hT : 0 < T) (hi : i q < N * T) :
    Cost (MvPolynomial.translate z (basisMonomial ℂ q B T i))
      (Finsupp.weight w i + T * E) := by
  rw [basisMonomial_eq, map_mul, weight_decompose w i q, add_right_comm]
  exact (hz.tag_cost hT hi).mul (hz.residual_cost i)

theorem free_cost (hz : TranslationCost q B N z w E)
    {i : σ →₀ ℕ} (hT : 0 < T) (hi : i q < N * T) (ha : a < N * T) (hc : c < N * T) :
    Cost (MvPolynomial.translate z (freeProduct ℂ q B T i a c))
      (Finsupp.weight w i + ((a : ℝ) + c) * w q + 3 * T * E) := by
  rw [freeProduct, map_mul, map_mul]
  apply Cost.mono ((hz.row_cost hT hi).mul ((hz.tag_cost hT ha).mul (hz.tag_cost hT hc)))
  exact le_of_eq (by ring)

end TranslationCost

end Consecutive.Fibre
