module

public import Runs.DetectLaurent
public import OAI.NumberTheory.ABC.Witt.WeightsBasic

/-!
# Independent directions and the strict drop in weighted degree

All shifts are combined before any digit decomposition. The directions
may be oblique, and their weights may be arbitrary nonnegative reals.
-/

@[expose] public section

namespace Consecutive.Detect

open MvPolynomial Finset OAI.NumberTheory.ABC.Witt
open scoped Polynomial

variable {ι σ κ F : Type*} [Field F]

theorem deg_aeval {L : MvPolynomial σ F} {z : σ → ℝ} {w : ℝ}
    (hw : 0 ≤ w) (hL : Deg z w L) {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    Deg z (n*w) (Polynomial.aeval L f) := by
  nth_rw 1 [f.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  apply Deg.sum
  intro i hi
  apply Deg.C_mul
  exact (hL.pow i).mono (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hn)) hw)

theorem degreeOf_aeval_le (i : σ) (L : MvPolynomial σ F) {f : F[X]} {n : ℕ}
    (hn : f.natDegree ≤ n) :
    degreeOf i (Polynomial.aeval L f) ≤ n * degreeOf i L := by
  nth_rw 1 [f.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro j hj
  apply (degreeOf_mul_le ..).trans
  rw [degreeOf_C, zero_add]
  exact (degreeOf_pow_le ..).trans
    (Nat.mul_le_mul_right _ ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hn))

/-- The difference of products loses the smallest individual degree saving,
independently of the number of factors. -/
theorem deg_product_loss {w : σ → ℝ} {d : ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (s : Finset ι) (T V : ι → MvPolynomial σ F)
    (hT : ∀ i, Deg w (d i) (T i)) (hV : ∀ i, Deg w (d i - δ) (V i)) :
    Deg w ((∑ i ∈ s, d i) - δ) ((∏ i ∈ s, (T i + V i)) - ∏ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty, sub_self]; exact Deg.zero
  | @insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    have hall : Deg w (∑ i ∈ s, d i) (∏ i ∈ s, T i) := Deg.prod (fun i _ => hT i)
    have htv := (hT j).add ((hV j).mono (sub_le_self _ hδ))
    rw [show (T j + V j) * (∏ i ∈ s, (T i + V i)) - T j * (∏ i ∈ s, T i) =
      (T j + V j) * ((∏ i ∈ s, (T i + V i)) - ∏ i ∈ s, T i) +
      V j * (∏ i ∈ s, T i) by ring]
    exact ((htv.mul ih).mono (by linarith)).add (((hV j).mul hall).mono (by linarith))

theorem direction_loss [Fintype ι] {r n : ι → ℕ} (t v : ι → F[X])
    (ht : ∀ i, (t i).natDegree ≤ n i) (hv : ∀ i, (v i).natDegree ≤ n i - r i)
    (hn : ∀ i, r i ≤ n i) {w : σ → ℝ} {a : ι → ℝ}
    (L : ι → MvPolynomial σ F) (ha : ∀ i, 0 ≤ a i) (hL : ∀ i, Deg w (a i) (L i))
    {δ : ℝ} (hδ : 0 ≤ δ) (hdrop : ∀ i, δ ≤ r i * a i) :
    Deg w (∑ i, n i * a i) (∏ i, Polynomial.aeval (L i) (t i)) ∧
      Deg w ((∑ i, n i * a i) - δ)
        ((∏ i, Polynomial.aeval (L i) (t i + v i)) - ∏ i, Polynomial.aeval (L i) (t i)) := by
  have hT (i : ι) := deg_aeval (ha i) (hL i) (ht i)
  refine ⟨Deg.prod (fun i _ => hT i), ?_⟩
  simp only [map_add]
  apply deg_product_loss hδ _ _ _ hT
  intro i
  apply (deg_aeval (ha i) (hL i) (hv i)).mono
  rw [Nat.cast_sub (hn i), sub_mul]
  exact sub_le_sub_left (hdrop i) _

/-- One univariate identity, transported to the prescribed form. -/
theorem one_direction {n r : ℕ} {t P : F[X]} (hr : 0 < r)
    (hinj : Function.Injective (fun i : Fin r => (i.val : F)))
    (hn : P.natDegree + r ≤ n) (ht : t.natDegree ≤ n) (hP : P.Monic)
    (L : MvPolynomial σ F) :
    ∃ V : F[X], ∃ u : Fin r → F[X], V.natDegree ≤ n-r ∧
      (∀ i, (u i).natDegree ≤ n+r) ∧
      Polynomial.aeval L (t + V) = ∑ i, Polynomial.aeval L (u i) *
        Polynomial.aeval (L + C (i.val : F)) P := by
  obtain ⟨u,hu,h⟩ := laurent hr hn ht hinj
  refine ⟨(∑ i, u i * Polynomial.taylor (i.val : F) P) - t, u, h P hP rfl, hu, ?_⟩
  rw [add_sub_cancel, map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul, Polynomial.taylor_apply, Polynomial.aeval_comp, map_add,
    Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq]

section Assembly

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Assemble all independent univariate multipliers after evaluating at L. -/
noncomputable def combine (r : ι → ℕ) (L : ι → MvPolynomial σ F)
    (u : ∀ i, Fin (r i) → F[X])
    (Q : (∀ i, Fin (r i)) → κ → MvPolynomial σ F) (j : κ) : MvPolynomial σ F :=
  ∑ h : ∀ i, Fin (r i), (∏ i, Polynomial.aeval (L i) (u i (h i))) * Q h j

omit [Fintype κ] in
theorem combine_deg {r n : ι → ℕ} {L : ι → MvPolynomial σ F}
    {u : ∀ i, Fin (r i) → F[X]} {Q : (∀ i, Fin (r i)) → κ → MvPolynomial σ F}
    (hu : ∀ i j, (u i j).natDegree ≤ n i + r i) (j : κ) {z : σ} {D : ℕ}
    (hQ : ∀ h, degreeOf z (Q h j) ≤ D) :
    degreeOf z (combine r L u Q j) ≤
      (∑ i, (n i + r i) * degreeOf z (L i)) + D := by
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro h _
  apply (degreeOf_mul_le ..).trans
  apply Nat.add_le_add _ (hQ h)
  apply (degreeOf_prod_le ..).trans
  exact sum_le_sum fun i _ => degreeOf_aeval_le _ _ (hu i (h i))

theorem combine_sum {r : ι → ℕ} (L : ι → MvPolynomial σ F)
    (P t V : ι → F[X]) (u : ∀ i, Fin (r i) → F[X])
    (Q : (∀ i, Fin (r i)) → κ → MvPolynomial σ F) (φ : κ → MvPolynomial σ F)
    (hp : ∀ h : ∀ i, Fin (r i), (∏ i, Polynomial.aeval (L i + C ((h i).val : F)) (P i)) =
      ∑ j, Q h j * φ j)
    (hv : ∀ i, Polynomial.aeval (L i) (t i + V i) =
      ∑ j, Polynomial.aeval (L i) (u i j) * Polynomial.aeval (L i + C (j.val : F)) (P i)) :
    (∏ i, Polynomial.aeval (L i) (t i + V i)) = ∑ j, combine r L u Q j * φ j := by
  simp_rw [hv]
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib, hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  rw [combine, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc ..).symm

/-- A polynomial identity on the independent shifts, with degree bounds
simultaneously valid in every coordinate and for every permitted choice of
weights. Neither the error polynomial nor the multipliers use the weights. -/
theorem directions {r n : ι → ℕ} (L : ι → MvPolynomial σ F)
    (P t : ι → F[X]) (Q : (∀ i, Fin (r i)) → κ → MvPolynomial σ F)
    (φ : κ → MvPolynomial σ F)
    (hp : ∀ h : ∀ i, Fin (r i), (∏ i, Polynomial.aeval (L i + C ((h i).val : F)) (P i)) =
      ∑ j, Q h j * φ j)
    (hmonic : ∀ i, (P i).Monic) (ht : ∀ i, (t i).natDegree ≤ n i)
    (hn : ∀ i, (P i).natDegree + r i ≤ n i) (hr : ∀ i, 0 < r i)
    (hinj : ∀ i, Function.Injective (fun j : Fin (r i) => (j.val : F))) :
    ∃ E : MvPolynomial σ F, ∃ R : κ → MvPolynomial σ F,
      ((∏ i, Polynomial.aeval (L i) (t i)) + E = ∑ j, R j * φ j) ∧
      (∀ j z D, (∀ h, degreeOf z (Q h j) ≤ D) →
        degreeOf z (R j) ≤ (∑ i, (n i + r i) * degreeOf z (L i)) + D) ∧
      (∀ (w : σ → ℝ) (a : ι → ℝ) (δ : ℝ), (∀ i, 0 ≤ a i) → (∀ i, Deg w (a i) (L i)) →
        0 ≤ δ → (∀ i, δ ≤ r i * a i) →
        Deg w (∑ i, n i * a i) (∏ i, Polynomial.aeval (L i) (t i)) ∧
          Deg w ((∑ i, n i * a i) - δ) E) := by
  choose V u hv hu he using fun i =>
    one_direction (hr i) (hinj i) (hn i) (ht i) (hmonic i) (L i)
  refine ⟨(∏ i, Polynomial.aeval (L i) (t i + V i)) - ∏ i, Polynomial.aeval (L i) (t i),
    combine r L u Q, ?_, fun j _ _ h => combine_deg hu j h, ?_⟩
  · rw [add_sub_cancel]
    exact combine_sum L P t V u Q φ hp he
  · intro w a δ ha hL hδ hl
    exact direction_loss t V ht hv (fun i => (Nat.le_add_left ..).trans (hn i)) L ha hL hδ hl

end Assembly

end Consecutive.Detect
