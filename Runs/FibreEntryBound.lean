module

public import Runs.FibreCharge
public import Runs.FibreBounds

/-!
# Full archimedean probe entry bound

The multiplier contributes at most one additional factorial charge per
copy. The free row and two evaluation registers together contribute
three such charges per unit of the construction parameter.
-/

@[expose] public section

namespace Consecutive.Fibre

open MvPolynomial Real Finset OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type*} {q : σ} {z : σ → ℂ} {w : σ → ℝ} {B N T J j a c : ℕ}
  {E : ℝ}

theorem weight_mono_scaled {w v : σ → ℝ} {M : ℝ}
    (h : ∀ i, w i ≤ v i * M) (m : σ →₀ ℕ) :
    Finsupp.weight w m ≤ Finsupp.weight v m * M := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [nsmul_eq_mul, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

namespace TranslationCost

theorem multiplier_cost (hz : TranslationCost q B N z w E) {n : ℕ}
    (hn : n ≤ N) {D Y : MvPolynomial σ ℤ} {V W : ℝ}
    (hD : Cost (MvPolynomial.translate z (MvPolynomial.map (Int.castRingHom ℂ) D)) V)
    (hY : Cost (MvPolynomial.translate z (MvPolynomial.map (Int.castRingHom ℂ) Y)) W)
    (b m : ℕ) :
    Cost (MvPolynomial.translate z (multiplier ℂ q B n b m D Y))
      (b * V + (n * w q + E + m * W)) := by
  rw [multiplier, map_mul, map_pow, map_mul, map_pow]
  exact (hD.pow b).mul ((hz.binomial _ hn 1 (by simp)).mul (hY.pow m))

theorem probeEntry_le (hz : TranslationCost q B N z w E) {i : σ →₀ ℕ}
    (hT : 0 < T) (hi : i q < N * T) (ha : a < N * T) (hc : c < N * T)
    {P : MvPolynomial σ ℂ} {V : ℝ}
    (hP : Cost (MvPolynomial.translate z P) V) (J : ℕ) (u : σ →₀ ℕ) :
    ‖probeEntry q B N T J z u P i a c‖ ≤
      exp (J * log N.lcmUpto +
        (V + (Finsupp.weight w i + ((a : ℝ) + c) * w q + 3 * T * E))) := by
  rw [probeEntry, map_mul]
  exact (hP.mul (hz.free_cost hT hi ha hc)).scaled_coeff_le N J u

/-- Each nonzero row uses the budget of its own block. The common
diagonal and the three free basis products appear explicitly. -/
theorem weighted_probe_le (hz : TranslationCost q B N z w E)
    {I : Bool → Finset (σ →₀ ℕ)}
    (hT : 0 < T) (hi : ∀ b, ∀ i ∈ I b, i q < N * T)
    (ha : a < N * T) (hc : c < N * T)
    {P : MvPolynomial σ ℂ} {V : ℝ} (hP : Cost (MvPolynomial.translate z P) V)
    {R : Bool → ℝ} (hrow : ∀ b, ∀ i ∈ I b, Finsupp.weight w i ≤ R b)
    {G : ℝ} (hTag : ((a : ℝ) + c) * w q ≤ G)
    (J : ℕ) (alt : Bool) (row : Decode.Row I) (u : Mon σ j) :
    ‖coupledProbe q B N T J j I P z alt a c row u‖ ≤
      exp (J * log N.lcmUpto + ((blockExponent T J alt : ℝ) * V +
        (R alt + G + 3 * T * E))) := by
  rw [coupledProbe, Matrix.of_apply]
  split
  next hr =>
    have h := hP.pow (blockExponent T J alt)
    rw [← map_pow] at h
    apply (hz.probeEntry_le hT (hi _ _ row.2.property) ha hc h J u.val).trans
    apply Real.exp_le_exp.mpr
    have hh := (hrow _ _ row.2.property).trans_eq (congrArg R hr)
    linarith only [hh, hTag]
  next =>
    rw [norm_zero]
    exact Real.exp_nonneg _

end TranslationCost

/-- A closed-form budget for an arbitrary choice of point and row
bounds. The four copies of the normalization cost cover both tags,
the free row and the multiplier. -/
noncomputable def probeBudget (N T : ℕ) (R : Bool → ℝ) (G V E : ℝ) (alt : Bool) : ℝ :=
  R alt + G + (if alt then T * V else 0) + 4 * T * E + 7 * T * N

theorem coarse_budget_le {R : Bool → ℝ} {G V : ℝ}
    (hJ : J ≤ T) (hV : 0 ≤ V) (hE : 0 ≤ E) (alt : Bool) :
    J * log N.lcmUpto + ((blockExponent T J alt : ℝ) * (V + E) +
      (R alt + G + 3 * T * E)) ≤ probeBudget N T R G V E alt := by
  have h₁ := mul_le_mul_of_nonneg_left (log_lcmUpto_le N) (Nat.cast_nonneg J)
  have h₂ := mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α := ℝ)).mpr hJ) (Nat.cast_nonneg (α := ℝ) N)
  have h₃ : ((T - 2 * J : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T (2 * J)
  have h₄ := mul_le_mul_of_nonneg_right h₃ (add_nonneg hV hE)
  have h₅ := mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hE
  cases alt <;> simp only [probeBudget, blockExponent, Bool.false_eq_true,
    ite_false, ite_true, Nat.cast_zero, zero_mul] <;> linarith only [h₁, h₂, h₄, h₅]

theorem coupledProbe_bound (hz : TranslationCost q B N z w E)
    {I : Bool → Finset (σ →₀ ℕ)}
    (hT : 0 < T) (hJ : J ≤ T) (hi : ∀ b, ∀ i ∈ I b, i q < N * T)
    (ha : a < N * T) (hc : c < N * T)
    {P : MvPolynomial σ ℂ} {V : ℝ} (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hP : Cost (MvPolynomial.translate z P) (V + E))
    {R : Bool → ℝ} (hrow : ∀ b, ∀ i ∈ I b, Finsupp.weight w i ≤ R b)
    {G : ℝ} (hTag : ((a : ℝ) + c) * w q ≤ G)
    (alt : Bool) (row : Decode.Row I) (u : Mon σ j) :
    ‖coupledProbe q B N T J j I P z alt a c row u‖ ≤ exp (probeBudget N T R G V E alt) :=
  (hz.weighted_probe_le hT hi ha hc hP hrow hTag J alt row u).trans
    (Real.exp_le_exp.mpr (coarse_budget_le hJ hV hE alt))

end Consecutive.Fibre
