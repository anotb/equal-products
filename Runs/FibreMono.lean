module

public import Runs.FibreBasis
public import Runs.DecodeSelector

/-!
# A genuinely triangular change on weighted row sets

Only the exponent of the distinguished variable can decrease. Thus
every changed row remains supported on the original weighted row set.
The off-diagonal support drops strictly in that exponent.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Fibre

open MvPolynomial Finset

variable {σ K : Type*} [Field K]

/-- Insert a univariate polynomial in a distinguished variable. -/
def liftUniv (q : σ) (p : Polynomial K) : MvPolynomial σ K := Polynomial.aeval (X q) p

/-- The monomial with its `q`-power changed to the balanced basis. -/
def basisMonomial (K : Type*) [Field K] (q : σ) (B T : ℕ) (m : σ →₀ ℕ) :
    MvPolynomial σ K :=
  liftUniv q (basisPoly K B T (m q)) * monomial (m.erase q) 1

theorem liftUniv_eq_sum (q : σ) (p : Polynomial K) :
    liftUniv q p = ∑ i ∈ p.support, monomial (Finsupp.single q i) (p.coeff i) := by
  rw [liftUniv, Polynomial.aeval_def, MvPolynomial.algebraMap_eq,
    Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp only [C_mul_X_pow_eq_monomial]

theorem liftUniv_mul_eq_sum (q : σ) (p : Polynomial K) (m : σ →₀ ℕ) :
    liftUniv q p * monomial m 1 =
      ∑ i ∈ p.support, monomial (Finsupp.single q i + m) (p.coeff i) := by
  rw [liftUniv_eq_sum, Finset.sum_mul]
  simp only [monomial_mul_monomial, mul_one]

theorem coeff_basisMonomial [DecidableEq σ] (K : Type*) [Field K] (q : σ) (B T : ℕ)
    (m n : σ →₀ ℕ) :
    coeff n (basisMonomial K q B T m) =
      if Finsupp.single q (n q) + m.erase q = n then
        (basisPoly K B T (m q)).coeff (n q) else 0 := by
  rw [basisMonomial, liftUniv_mul_eq_sum, coeff_sum_apply]
  simp only [coeff_monomial]
  rw [sum_eq_single (n q)]
  · intro i _ hi
    apply ite_eq_right
    intro he
    have hx := congrArg (fun s : σ →₀ ℕ => s q) he
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.erase_same, add_zero] at hx
    exact hi hx
  · intro hn
    rw [Polynomial.mem_support_iff, not_ne_iff] at hn
    rw [hn, ite_self]

theorem coeff_basisMonomial_self (K : Type*) [Field K] (q : σ) (B T : ℕ)
    (m : σ →₀ ℕ) :
    coeff m (basisMonomial K q B T m) = (basisPoly K B T (m q)).coeff (m q) := by
  classical
  rw [coeff_basisMonomial, ite_eq_left (Finsupp.single_add_erase _ _)]

variable {B N T : ℕ} {q : σ} {m n : σ →₀ ℕ}

theorem support_basisMonomial (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hm : m q < N * T)
    (hn : n ∈ (basisMonomial K q B T m).support) :
    Finsupp.single q (n q) + m.erase q = n ∧ n q ≤ m q := by
  classical
  have hn : coeff n (basisMonomial K q B T m) ≠ 0 := MvPolynomial.mem_support_iff.mp hn
  rw [coeff_basisMonomial] at hn
  split at hn
  next he =>
    have hn' := Polynomial.le_natDegree_of_mem_supp _ (Polynomial.mem_support_iff.mpr hn)
    rw [natDegree_basisPoly hB hN hT hm] at hn'
    exact ⟨he, hn'⟩
  next => exact False.elim (hn rfl)

theorem strict_drop_basisMonomial (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hm : m q < N * T)
    (hn : n ∈ (basisMonomial K q B T m).support) :
    m = n ∨ n q < m q := by
  obtain ⟨he, hle⟩ := support_basisMonomial hB hN hT hm hn
  rcases eq_or_lt_of_le hle with h | h
  · left
    rwa [h, Finsupp.single_add_erase] at he
  · exact Or.inr h

theorem weight_basisMonomial {w : σ → ℝ} (hw : 0 ≤ w q)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hm : m q < N * T)
    (hn : n ∈ (basisMonomial K q B T m).support) :
    Finsupp.weight w n ≤ Finsupp.weight w m := by
  obtain ⟨he, hle⟩ := support_basisMonomial hB hN hT hm hn
  calc
    _ = Finsupp.weight w (Finsupp.single q (n q) + m.erase q) := by rw [he]
    _ ≤ Finsupp.weight w (Finsupp.single q (m q) + m.erase q) := by
      rw [map_add, map_add, Finsupp.weight_single, Finsupp.weight_single,
        nsmul_eq_mul, nsmul_eq_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hw) _
    _ = _ := by rw [Finsupp.single_add_erase]

theorem basisMonomial_support_rowset [Finite σ] {w : σ → ℝ} (hw : ∀ i, 0 < w i)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0) (hT : 0 < T)
    (hm : m q < N * T) {L : ℝ} (hmL : m ∈ Decode.rowset hw L) :
    (basisMonomial K q B T m).support ⊆ Decode.rowset hw L := by
  intro n hn
  exact (Decode.mem_rowset hw).mpr ((weight_basisMonomial (hw q).le hB hN hT hm hn).trans
    ((Decode.mem_rowset hw).mp hmL))

end Consecutive.Fibre
