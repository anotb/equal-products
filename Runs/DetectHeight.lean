module

public import Runs.DetectCore

/-!
# Explicit loss in the logarithm of a common product

The signed case allows a finite family of arbitrary integral forms. All
error bounds are uniform over displacements. They avoid any sign choices
for an oblique direction.
-/

@[expose] public section

namespace Consecutive.Detect

open Finset Real

/-- A factor at distance at most half its absolute value from a nonzero
integer has logarithm within log 2. -/
theorem log_near {x z : ℤ} (hx : x ≠ 0) (hz : 2 * |z - x| ≤ |x|) :
    z ≠ 0 ∧ |log z - log x| ≤ log 2 := by
  have h1 := abs_sub_abs_le_abs_sub z x
  have h2 := abs_sub_abs_le_abs_sub x z
  rw [abs_sub_comm x z] at h2
  have h₁ : |(z:ℝ)| ≤ 2 * |(x:ℝ)| := by
    exact_mod_cast (show |z| ≤ 2 * |x| by omega)
  have h₂ : |(x:ℝ)| ≤ 2 * |(z:ℝ)| := by
    exact_mod_cast (show |x| ≤ 2 * |z| by omega)
  have hx' : 0 < |(x:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx)
  have hz' : 0 < |(z:ℝ)| := by linarith
  have a := log_le_log hz' h₁
  have b := log_le_log hx' h₂
  rw [log_mul (by norm_num) hx'.ne', log_abs, log_abs] at a
  rw [log_mul (by norm_num) hz'.ne', log_abs, log_abs] at b
  exact ⟨Int.cast_ne_zero.mp (abs_pos.mp hz'), abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- A uniform additive product bound, with explicit non-vanishing. -/
theorem log_product_error {ι : Type*} (s : Finset ι) (z : ι → ℤ) (a d : ι → ℝ)
    (h : ∀ i ∈ s, z i ≠ 0 ∧ |log (z i) - a i| ≤ d i) :
    (∏ i ∈ s, z i) ≠ 0 ∧ |log (∏ i ∈ s, z i : ℤ) - ∑ i ∈ s, a i| ≤ ∑ i ∈ s, d i := by
  refine ⟨prod_ne_zero_iff.mpr (fun i hi => (h i hi).1), ?_⟩
  rw [Int.cast_prod, log_prod (fun i hi => Int.cast_ne_zero.mpr (h i hi).1),
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun i hi => (h i hi).2

theorem raw_error {x u : ℤ} {n e : ℕ} (hx : x ≠ 0)
    (hlarge : 2 * (e + (n : ℤ)) ≤ |x|) (hu : |u| ≤ e) :
    raw (x+u) n ≠ 0 ∧ |log (raw (x+u) n) - n * log x| ≤ n * log 2 := by
  have hf (i : ℕ) (hi : i ∈ range n) :
      x+u+1+i ≠ 0 ∧ |log (x+u+1+i : ℤ) - log x| ≤ log 2 := by
    have hi' := mem_range.mp hi
    apply log_near hx
    rw [abs_le] at hu
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by omega, by omega⟩) (by decide : (0:ℤ) ≤ 2)).trans hlarge
  simpa only [raw, sum_const, card_range, nsmul_eq_mul] using
    log_product_error (range n) (fun i => x+u+1+i) (fun _ => log x) (fun _ => log 2) hf

theorem core_error {x : ℤ} {n e : ℕ} (hx : x ≠ 0)
    (hlarge : 2 * (e + (n : ℤ)) ≤ |x|) (he : 2*e ≤ n) :
    core x n e ≠ 0 ∧
    |log (core x n e) - (n-2*(e:ℝ)) * log x| ≤ n * log 2 := by
  have h := raw_error (u := e) (n := n-2*e) (e := e) hx (by omega) (by simp)
  rw [Nat.cast_sub he, Nat.cast_mul, Nat.cast_ofNat] at h
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (by simp) (log_nonneg (by norm_num)))⟩

/-- Joint divisibility and both product estimates with the precise loss
2 Σ eᵢ log |xᵢ| from shrinking intervals. -/
theorem target_and_core {ι : Type*} (s : Finset ι) (x u : ι → ℤ) (n e : ι → ℕ)
    (hx : ∀ i ∈ s, x i ≠ 0) (hlarge : ∀ i ∈ s, 2 * (e i + (n i : ℤ)) ≤ |x i|)
    (he : ∀ i ∈ s, 2 * e i ≤ n i) (hu : ∀ i ∈ s, |u i| ≤ e i) :
    let target := ∏ i ∈ s, raw (x i + u i) (n i)
    let common := ∏ i ∈ s, core (x i) (n i) (e i)
    let mass := ∑ i ∈ s, n i * log (x i)
    let loss := 2 * ∑ i ∈ s, e i * log (x i)
    let err := ∑ i ∈ s, n i * log 2
    common ∣ target ∧ target ≠ 0 ∧ common ≠ 0 ∧
      |log target - mass| ≤ err ∧ |log common - (mass-loss)| ≤ err := by
  dsimp only
  have ht := log_product_error s (fun i => raw (x i + u i) (n i))
    (fun i => n i * log (x i)) (fun i => n i * log 2)
    (fun i hi => raw_error (hx i hi) (hlarge i hi) (hu i hi))
  have hc := log_product_error s (fun i => core (x i) (n i) (e i))
    (fun i => (n i - 2*(e i : ℝ)) * log (x i)) (fun i => n i * log 2)
    (fun i hi => core_error (hx i hi) (hlarge i hi) (he i hi))
  refine ⟨core_prod_dvd s x n e he u hu, ht.1, hc.1, ht.2, ?_⟩
  simpa only [sub_mul, mul_assoc, sum_sub_distrib, mul_sum] using hc.2

end Consecutive.Detect
