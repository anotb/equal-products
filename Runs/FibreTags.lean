module

public import Runs.FibreRows

/-!
# The two evaluation registers and weighted index bounds

Each register uses the same invertible univariate coefficient matrix.
The lower bound on `k w_X` controls every individual factorial index in
the weighted rows.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Fibre

open Polynomial Finset

variable {K : Type*} [Field K] {B N T L : ℕ}

def tagChange (K : Type*) [Field K] (B T L : ℕ) : Matrix (Fin L) (Fin L) K :=
  Matrix.of fun i j => (basisPoly K B T i.val).coeff j.val

theorem tagChange_det_ne_zero (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hL : L ≤ N * T) : (tagChange K B T L).det ≠ 0 := by
  rw [det_of_strict_drop _ Fin.val]
  · apply Finset.prod_ne_zero_iff.mpr
    exact fun i _ => coeff_basisPoly_ne_zero hB hN hT (i.isLt.trans_le hL)
  · intro i j hij
    have hj : j.val ∈ (basisPoly K B T i.val).support := Polynomial.mem_support_iff.mpr hij
    have h := Polynomial.le_natDegree_of_mem_supp _ hj
    rw [natDegree_basisPoly hB hN hT (i.isLt.trans_le hL)] at h
    exact (eq_or_lt_of_le h).imp_left (fun he => Fin.ext he.symm)

theorem tagChange_inv_mul (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hL : L ≤ N * T) :
    (tagChange K B T L)⁻¹ * tagChange K B T L = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (tagChange_det_ne_zero hB hN hT hL))

theorem tagChange_eval₂ {R : Type*} [CommRing R] (f : K →+* R) (x : R)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hL : L ≤ N * T) (i : Fin L) :
    ∑ j : Fin L, f (tagChange K B T L i j) * x ^ j.val =
      (basisPoly K B T i.val).eval₂ f x := by
  have hdeg : (basisPoly K B T i.val).natDegree < L :=
    (natDegree_basisPoly hB hN hT (i.isLt.trans_le hL)).trans_lt i.isLt
  rw [eval₂_eq_sum, Polynomial.sum_over_range' _ (by simp) _ hdeg,
    ← Fin.sum_univ_eq_sum_range]
  rfl

variable {σ : Type*} {w : σ → ℝ}

theorem weight_nonneg (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) : 0 ≤ Finsupp.weight w m := by
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun i _ => nsmul_nonneg (hw i) _

theorem weight_decompose (w : σ → ℝ) (m : σ →₀ ℕ) (q : σ) :
    Finsupp.weight w m = (m q : ℝ) * w q + Finsupp.weight w (m.erase q) := by
  simpa only [map_add, Finsupp.weight_single, nsmul_eq_mul] using
    congrArg (Finsupp.weight w) (Finsupp.single_add_erase q m).symm

theorem index_of_budget {k U : ℕ} {c C : ℝ} (hw : ∀ i, 0 ≤ w i)
    {q : σ} (hq : c ≤ k * w q) (hU : C < U * c) (hT : 0 < T)
    {m : σ →₀ ℕ} (hm : Finsupp.weight w m ≤ C * T) : m q < U * k * T := by
  rw [weight_decompose w m q] at hm
  by_contra! h
  have h' : (U : ℝ) * k * T ≤ m q := by exact_mod_cast h
  have h₁ := mul_lt_mul_of_pos_right hU (show (0 : ℝ) < T by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hq (show 0 ≤ (U : ℝ) * T by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h' (hw q)
  linarith only [h₁, h₂, h₃, hm, weight_nonneg hw (m.erase q)]

theorem rowset_index_lt [Finite σ] {τ : Type*} {k U : ℕ} {c C : ℝ}
    (hw : ∀ i, 0 < w i) {q : σ} (hq : c ≤ k * w q) (hU : C < U * c) (hT : 0 < T)
    {L : τ → ℝ} (hL : ∀ b, L b ≤ C * T) :
    ∀ b, ∀ m ∈ Decode.rowset hw (L b), m q < U * k * T :=
  fun b _ hm => index_of_budget (fun i => (hw i).le) hq hU hT
    (((Decode.mem_rowset hw).mp hm).trans (hL b))

end Consecutive.Fibre
