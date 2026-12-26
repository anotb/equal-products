module

public import Runs.DetectHeight

/-!
# The common integer factor for two moving lengths

Each input form may have a different logarithmic scale. The estimates
are uniform over all target displacements in the specified range.
-/

@[expose] public section
noncomputable section
namespace Consecutive.Detect

open Finset Real

variable {ι : Type*} [Fintype ι] {g M τ Δ R : ℝ}

theorem projected_weight_error (x : ι → ℤ) (n : ι → ℕ) (a : ι → ℝ)
    (ha : ∀ i, |log (x i) - a i * M| ≤ R) :
    |(∑ i, n i * log (x i)) - (∑ i, n i * a i) * M| ≤
      R * (∑ i, (n i : ℝ)) := by
  rw [sum_mul, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [mul_assoc, ← mul_sub, abs_mul, Nat.abs_cast, mul_comm R]
  exact mul_le_mul_of_nonneg_left (ha i) (Nat.cast_nonneg _)

/-- Both estimates before use of any slack. -/
theorem projected_core_error (x u : ι → ℤ) (n e : ι → ℕ) (a : ι → ℝ)
    (hx : ∀ i, x i ≠ 0) (hlarge : ∀ i, 2 * (e i + (n i : ℤ)) ≤ |x i|)
    (he : ∀ i, 2 * e i ≤ n i) (hu : ∀ i, |u i| ≤ e i)
    (hR : 0 ≤ R) (ha : ∀ i, |log (x i) - a i * M| ≤ R) (hτ : ∑ i, n i * a i = τ) :
    let target := ∏ i, raw (x i + u i) (n i)
    let common := ∏ i, core (x i) (n i) (e i)
    let err := (R + log 2) * ∑ i, (n i : ℝ)
    common ∣ target ∧ target ≠ 0 ∧ common ≠ 0 ∧
      |log target - τ * M| ≤ err ∧
      |log common - (τ - 2 * ∑ i, e i * a i) * M| ≤ err := by
  dsimp only
  obtain ⟨hd,ht,hc,hu',he'⟩ := target_and_core univ x u n e
    (fun i _ => hx i) (fun i _ => hlarge i) (fun i _ => he i) (fun i _ => hu i)
  have h₁ := projected_weight_error x n a ha
  rw [hτ] at h₁
  have h₂ := projected_weight_error x (fun i => n i - 2*e i) a ha
  simp only [Nat.cast_sub (he _), Nat.cast_mul, Nat.cast_ofNat, sub_mul, mul_assoc,
    sum_sub_distrib, ← mul_sum, hτ] at h₂
  have hl : R * ((∑ i, (n i : ℝ)) - 2 * ∑ i, (e i : ℝ)) ≤ R * ∑ i, (n i : ℝ) :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hR
  rw [← sum_mul] at hu' he'
  refine ⟨hd,ht,hc,?_,?_⟩
  · exact (abs_sub_le _ _ _).trans ((add_le_add hu' h₁).trans (le_of_eq (by ring)))
  · rw [sub_mul τ, mul_assoc]
    exact (abs_sub_le _ _ _).trans ((add_le_add he' (h₂.trans hl)).trans (le_of_eq (by ring)))

/-- The common divisor statement including d = D^b. The upper bound
for the target retains its absolute error for use as a digit budget. -/
theorem moving_core (x u : ι → ℤ) (n e : ι → ℕ) (a : ι → ℝ)
    (D : ℤ) (b : ℕ) (hD : D ≠ 0) (hΔ : b * log D = Δ * M) (hM : 0 ≤ M)
    (hx : ∀ i, x i ≠ 0) (hlarge : ∀ i, 2 * (e i + (n i : ℤ)) ≤ |x i|)
    (he : ∀ i, 2 * e i ≤ n i) (hu : ∀ i, |u i| ≤ e i)
    (hR : 0 ≤ R) (ha : ∀ i, |log (x i) - a i * M| ≤ R) (hτ : ∑ i, n i * a i = τ)
    (hsmall : 2 * ∑ i, e i * a i ≤ g/2)
    (herr : (R + log 2) * ∑ i, (n i : ℝ) ≤ g*M/2) :
    let target := ∏ i, raw (x i + u i) (n i)
    let common := ∏ i, core (x i) (n i) (e i)
    D^b * common ∣ D^b * target ∧ D^b * target ≠ 0 ∧ D^b * common ≠ 0 ∧
      log target ≤ τ * M + (R + log 2) * ∑ i, (n i : ℝ) ∧
      (Δ + τ - g) * M ≤ log (D^b * common : ℤ) := by
  dsimp only
  obtain ⟨hd,ht,hc,hu',he'⟩ := projected_core_error x u n e a hx hlarge he hu hR ha hτ
  refine ⟨mul_dvd_mul_left _ hd, mul_ne_zero (pow_ne_zero _ hD) ht,
    mul_ne_zero (pow_ne_zero _ hD) hc, ?_, ?_⟩
  · linarith only [(abs_le.mp hu').2]
  · rw [Int.cast_mul, Int.cast_pow, log_mul (pow_ne_zero _ (Int.cast_ne_zero.mpr hD))
      (Int.cast_ne_zero.mpr hc), log_pow, hΔ]
    linarith only [(abs_le.mp he').1, herr, mul_le_mul_of_nonneg_right hsmall hM]

end Consecutive.Detect
