module

public import Runs.DetectDirection

/-!
# Leading factors with ordinary division

When the multipliers may depend on the elimination polynomial, a single
unshifted product suffices. The degree loss follows from Euclidean
division in each direction. This avoids the distinct-shift hypotheses of
the uniform leading-coefficient detector.
-/

@[expose] public section

namespace Consecutive.Detect

open MvPolynomial Finset OAI.NumberTheory.ABC.Witt
open scoped Polynomial

variable {ι σ κ F : Type*} [Field F]

theorem euclidean {n r : ℕ} {P t : F[X]} (hp : P.Monic) (hn : P.natDegree + r ≤ n)
    (ht : t.natDegree ≤ n) :
    ∃ E Q : F[X], E.natDegree ≤ n-r ∧ Q.natDegree ≤ n ∧ t + E = Q * P := by
  refine ⟨-(t %ₘ P),t /ₘ P,?_,?_,?_⟩
  · rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_modByMonic_le t hp).trans (by omega)
  · rw [Polynomial.natDegree_divByMonic _ hp]
    omega
  · rw [← sub_eq_add_neg, sub_eq_iff_eq_add, mul_comm, add_comm]
    exact (Polynomial.modByMonic_add_div ..).symm

variable [Fintype ι] [Fintype κ]

theorem single_directions {r n : ι → ℕ} (L : ι → MvPolynomial σ F)
    (P t : ι → F[X]) (Q φ : κ → MvPolynomial σ F)
    (hp : (∏ i, Polynomial.aeval (L i) (P i)) = ∑ j, Q j * φ j)
    (hmonic : ∀ i, (P i).Monic) (ht : ∀ i, (t i).natDegree ≤ n i)
    (hn : ∀ i, (P i).natDegree + r i ≤ n i) :
    ∃ E : MvPolynomial σ F, ∃ R : κ → MvPolynomial σ F,
      ((∏ i, Polynomial.aeval (L i) (t i)) + E = ∑ j, R j * φ j) ∧
      (∀ j z D, degreeOf z (Q j) ≤ D →
        degreeOf z (R j) ≤ (∑ i, n i * degreeOf z (L i)) + D) ∧
      (∀ (w : σ → ℝ) (a : ι → ℝ) (δ : ℝ), (∀ i, 0 ≤ a i) → (∀ i, Deg w (a i) (L i)) →
        0 ≤ δ → (∀ i, δ ≤ r i * a i) →
        Deg w (∑ i, n i * a i) (∏ i, Polynomial.aeval (L i) (t i)) ∧
          Deg w ((∑ i, n i * a i) - δ) E) := by
  choose V u hv hu he using fun i => euclidean (hmonic i) (hn i) (ht i)
  let U := ∏ i, Polynomial.aeval (L i) (u i)
  refine ⟨(∏ i, Polynomial.aeval (L i) (t i + V i)) - ∏ i, Polynomial.aeval (L i) (t i),
    fun j => U * Q j, ?_, ?_, ?_⟩
  · rw [add_sub_cancel]
    simp_rw [he, map_mul, Finset.prod_mul_distrib, hp, Finset.mul_sum, mul_assoc]
    rfl
  · intro j z D hd
    exact (degreeOf_mul_le ..).trans (Nat.add_le_add ((degreeOf_prod_le ..).trans
      (sum_le_sum fun i _ => degreeOf_aeval_le z (L i) (hu i))) hd)
  · intro w a δ ha hL hδ hl
    exact direction_loss t V ht hv (fun i => (Nat.le_add_left ..).trans (hn i)) L ha hL hδ hl

end Consecutive.Detect
