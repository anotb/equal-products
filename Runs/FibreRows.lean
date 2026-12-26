module

public import Runs.FibreMono
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Invertible change of ordinary rows

Both blocks use the same diagonal `L^J₀`. The weighted rows are closed
under expansion of the changed monomials and every off-diagonal term
strictly lowers the distinguished exponent. The formulas are uniform in
the block multipliers, point and order of differentiation.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Fibre

open MvPolynomial Finset OAI.NumberTheory.Transcendence.PolyAction

variable {K σ τ : Type*} [Field K]

/-- A triangular determinant argument which does not require a chosen
ordering of rows, or even distinct weights for distinct rows. -/
theorem det_of_strict_drop {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (w : ι → ℕ)
    (h : ∀ i j, A i j ≠ 0 → i = j ∨ w j < w i) :
    A.det = ∏ i, A i i := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro e _ he
    suffices hz : ∃ i, A (e i) i = 0 by
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (f := fun j => A (e j) j) (Finset.mem_univ i) hi, smul_zero]
    by_contra! hn
    have hle : ∀ i, w i ≤ w (e i) := by
      intro i
      rcases h _ _ (hn i) with hi | hi
      · rw [hi]
      · exact hi.le
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ i := by
      by_contra! hh
      exact he (Equiv.ext hh)
    have hlt : ∑ i, w i < ∑ i, w (e i) :=
      Finset.sum_lt_sum (fun i _ => hle i)
        ⟨i, Finset.mem_univ _, (h _ _ (hn i)).resolve_left hi⟩
    rw [Equiv.sum_comp e w] at hlt
    exact lt_irrefl _ hlt
  · simp

variable [DecidableEq τ]

/-- A change of the row registers, including the common clearing factor. -/
def rowChange (K : Type*) [Field K] (q : σ) (B N T J₀ : ℕ)
    (I : τ → Finset (σ →₀ ℕ)) : Matrix (Decode.Row I) (Decode.Row I) K :=
  Matrix.of fun r c => (N.lcmUpto : K) ^ J₀ *
    coeff c.2.val (if r.1 = c.1 then basisMonomial K q B T r.2.val else 0)

/-- The normalized ordinary probe. The jet cutoff `J` may be smaller
than the exponent `J₀` of the common denominator. -/
def binomialProbe (q : σ) (B N T J₀ J : ℕ) (I : τ → Finset (σ →₀ ℕ))
    (h : τ → MvPolynomial σ K) (x : σ → K) (b : τ) :
    Matrix (Decode.Row I) (Mon σ J) K :=
  Matrix.of fun r j => if r.1 = b then
    (N.lcmUpto : K) ^ J₀ *
      coeff j.val (translate x (h b * basisMonomial K q B T r.2.val)) else 0

variable [Fintype τ] {I : τ → Finset (σ →₀ ℕ)} {q : σ} {B N T : ℕ}

omit [Fintype τ] in
theorem rowChange_strict_drop (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hm : ∀ b, ∀ m ∈ I b, m q < N * T) (J₀ : ℕ)
    (r c : Decode.Row I) (h : rowChange K q B N T J₀ I r c ≠ 0) :
    r = c ∨ c.2.val q < r.2.val q := by
  obtain ⟨b, m⟩ := r
  obtain ⟨u, n⟩ := c
  by_cases hu : b = u
  · subst u
    simp only [rowChange, Matrix.of_apply] at h
    have hn : n.val ∈ (basisMonomial K q B T m.val).support :=
      MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h)
    rcases strict_drop_basisMonomial hB hN hT (hm b m.val m.property) hn with he | he
    · exact Or.inl (congrArg (Sigma.mk b) (Subtype.ext he))
    · exact Or.inr he
  · simp [rowChange, hu] at h

theorem rowChange_det_ne_zero [DecidableEq σ]
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hm : ∀ b, ∀ m ∈ I b, m q < N * T) (J₀ : ℕ) :
    (rowChange K q B N T J₀ I).det ≠ 0 := by
  rw [det_of_strict_drop _ (fun r : Decode.Row I => r.2.val q)
    (rowChange_strict_drop hB hN hT hm J₀)]
  apply Finset.prod_ne_zero_iff.mpr
  intro r _
  rw [rowChange, Matrix.of_apply, ite_eq_left rfl, coeff_basisMonomial_self]
  exact mul_ne_zero
    (pow_ne_zero _ (cast_ne_zero_of_dvd hN (Nat.lcmUpto_dvd_factorial _)))
    (coeff_basisPoly_ne_zero hB hN hT (hm _ _ r.2.property))

theorem rowChange_inv_mul [DecidableEq σ]
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hm : ∀ b, ∀ m ∈ I b, m q < N * T) (J₀ : ℕ) :
    (rowChange K q B N T J₀ I)⁻¹ * rowChange K q B N T J₀ I = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (rowChange_det_ne_zero hB hN hT hm J₀))

theorem rowChange_mul_probe_of_support
    (hs : ∀ b, ∀ m ∈ I b, (basisMonomial K q B T m).support ⊆ I b)
    (N J₀ J : ℕ) (h : τ → MvPolynomial σ K) (x : σ → K) (b : τ) :
    rowChange K q B N T J₀ I * Decode.probe J I h x b =
      binomialProbe q B N T J₀ J I h x b := by
  ext r j
  let P : τ → MvPolynomial σ K :=
    fun t => if r.1 = t then basisMonomial K q B T r.2.val else 0
  have hp : ∀ t, (P t).support ⊆ I t := by
    intro t
    unfold P
    split
    next he =>
      subst t
      exact hs _ _ r.2.property
    next => simp
  rw [Matrix.mul_apply]
  change (∑ c : Decode.Row I, ((N.lcmUpto : K) ^ J₀ *
    coeff c.2.val (P c.1)) * Decode.probe J I h x b c j) = _
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [Decode.blockPair hp x h b j]
  by_cases he : r.1 = b <;> simp [P, binomialProbe, he]

/-- The exact row-change identity for the detector's weighted row sets. -/
theorem rowChange_mul_probe [Finite σ] {w : σ → ℝ}
    (hw : ∀ i, 0 < w i) (L : τ → ℝ)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0) (hT : 0 < T)
    (hm : ∀ b, ∀ m ∈ Decode.rowset hw (L b), m q < N * T)
    (J₀ J : ℕ) (h : τ → MvPolynomial σ K) (x : σ → K) (b : τ) :
    rowChange K q B N T J₀ (fun t => Decode.rowset hw (L t)) *
      Decode.probe J (fun t => Decode.rowset hw (L t)) h x b =
    binomialProbe q B N T J₀ J (fun t => Decode.rowset hw (L t)) h x b :=
  rowChange_mul_probe_of_support
    (fun t m htm => basisMonomial_support_rowset hw hB hN hT (hm t m htm) htm) _ _ _ _ _ _

end Consecutive.Fibre
