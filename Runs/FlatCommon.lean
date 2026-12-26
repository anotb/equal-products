module

public import Runs.FlatAssignment
public import Mathlib.FieldTheory.SplittingField.Construction

@[expose] public section

/-!
# A single number field and the finite helper count

The splitting field of a finite product contains every fibre and a square
root of −1. The helper count uses only the individual degrees.
-/

noncomputable section

open Polynomial NumberField
open Consecutive.Fibre
open OAI.NumberTheory.Transcendence.Arith (PPlace)

namespace Consecutive.Flat

/-- The polynomial whose splitting field serves simultaneously at every prime. -/
def commonPolynomial {ι : Type*} [Fintype ι] (d : ℕ) (a : ι → ℤ) : ℚ[X] :=
  (X ^ 2 + C 1) * ∏ i, fibrePolynomial ℚ d (a i)

theorem commonPolynomial_monic {ι : Type*} [Fintype ι] {d : ℕ}
    (hd : 0 < d) (a : ι → ℤ) : (commonPolynomial d a).Monic :=
  (monic_X_pow_add_C 1 (by decide : 2 ≠ 0)).mul
    (monic_prod_of_monic _ _ fun i _ => monic_fibrePolynomial ℚ hd (a i))

theorem splits_fibres {ι : Type*} [Fintype ι] {d : ℕ} {a : ι → ℤ}
    {K : Type*} [Field K] [CharZero K] (hd : 0 < d)
    (hs : ((commonPolynomial d a).map (algebraMap ℚ K)).Splits) (i : ι) :
    (fibrePolynomial K d (a i)).Splits := by
  have hi : fibrePolynomial ℚ d (a i) ∣ commonPolynomial d a :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have ht := hs.of_dvd (Polynomial.map_ne_zero (commonPolynomial_monic hd a).ne_zero)
    (Polynomial.map_dvd _ hi)
  rwa [map_fibrePolynomial] at ht

theorem integral_sqrt_neg_one {ι : Type*} [Fintype ι] {d : ℕ} {a : ι → ℤ}
    {K : Type*} [Field K] [CharZero K] (hd : 0 < d)
    (hs : ((commonPolynomial d a).map (algebraMap ℚ K)).Splits) :
    ∃ u : 𝓞 K, u ^ 2 = -1 := by
  have hdv : X ^ 2 + C (1 : ℚ) ∣ commonPolynomial d a := dvd_mul_right _ _
  have ht := hs.of_dvd (Polynomial.map_ne_zero (commonPolynomial_monic hd a).ne_zero)
    (Polynomial.map_dvd _ hdv)
  rw [Polynomial.map_add, Polynomial.map_pow, map_X, map_C, map_one] at ht
  obtain ⟨u, hu⟩ := ht.exists_eval_eq_zero (by rw [degree_X_pow_add_C (by decide)]; simp)
  rw [eval_add, eval_pow, eval_X, eval_C] at hu
  have hi : IsIntegral ℤ u := by
    refine ⟨X ^ 2 + C 1, monic_X_pow_add_C 1 (by decide), ?_⟩
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_one]
    exact hu
  let u' : 𝓞 K := ⟨u, hi⟩
  refine ⟨u', ?_⟩
  apply RingOfIntegers.coe_injective
  rw [map_pow, map_neg, map_one]
  exact eq_neg_of_add_eq_zero_left hu

/-- The field can be chosen after the finite list of fibre parameters is fixed. -/
theorem common_field {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d) (a : ι → ℤ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      (∃ u : 𝓞 K, u ^ 2 = -1) ∧ ∀ i, (fibrePolynomial K d (a i)).Splits := by
  let K := (commonPolynomial d a).SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have hs := Polynomial.SplittingField.splits (commonPolynomial d a)
  exact ⟨K, inferInstance, inferInstance, integral_sqrt_neg_one hd hs, splits_fibres hd hs⟩


/-- Simultaneous realization and count for a finite family of local groups.
The dimension estimate counts embeddings, so places selecting the same
embedding introduce no extra copies. -/
theorem common_groups {ι : Type*} [Fintype ι] {d s : ℕ} (hd : 0 < d)
    {ℓ : ι → ℕ} [∀ i, Fact (ℓ i).Prime] {x : ℤ} {a r t : ι → ℤ}
    {z : ∀ i, ℤ_[ℓ i]} (h : ∀ i, Place (ℓ i) d s x (a i) (r i) (t i) (z i)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      (∃ u : 𝓞 K, u ^ 2 = -1) ∧
      (∀ i, (fibrePolynomial K d (a i)).Splits) ∧
      (∀ i (v : PPlace K (ℓ i)), ∃ ρ : Assigned (z i) v, ρ.hom ∈ (h i).embeddings K) ∧
      (∀ i, ((h i).embeddings K).Nonempty) ∧
      (∑ i, ((h i).embeddings K).card) ≤ Fintype.card ι * d := by
  obtain ⟨K, fld, nf, neg, hs⟩ := common_field hd a
  refine ⟨K, fld, nf, neg, hs, fun i => (h i).cover (hs i), ?_, ?_⟩
  · intro i
    obtain ⟨v⟩ : Nonempty (PPlace K (ℓ i)) := inferInstance
    obtain ⟨ρ, hρ⟩ := (h i).cover (hs i) v
    exact ⟨ρ.hom, hρ⟩
  · calc
      _ ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => (h i).embeddings_card
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end Consecutive.Flat
