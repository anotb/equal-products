module

public import Runs.FibrePrice
public import Runs.DetectPull

/-!
# Coordinate budgets for integer targets and algebraic helpers

At an integer target a degree-`a` expression in the moving variable
pays `a log(x/k)`. At a helper the whole moving-variable cost can be
charged to each of the bounded-degree factors, using the root estimate.
-/

@[expose] public section

namespace Consecutive.Fibre

open MvPolynomial Real Finset
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type*} {q : σ} {z : σ → ℂ} {w : σ → ℝ} {B N U k : ℕ}

theorem translationCost_of_le {Y g E : ℝ} (hB : 0 < B) (hY : 0 ≤ Y)
    (hfac : ‖z q‖ + N + 2 ≤ Y * exp g)
    (hcost : ∀ n ≤ N, n * g + (log B + Y) ≤ n * w q + E)
    (hcoord : ∀ i, i ≠ q → ‖z i‖ + 1 ≤ exp (w i)) :
    TranslationCost q B N z w E := by
  refine ⟨?_, hcoord⟩
  intro n hn v hv
  apply Cost.mono _ (hcost n hn)
  apply shiftedFactor_cost _ _ _ hB hY
  intro i hi
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi.le.trans hn
  have h₁ := norm_add_le (z q + (v : ℂ)) (i : ℂ)
  have h₂ := norm_add_le (z q) (v : ℂ)
  rw [Complex.norm_natCast] at h₁
  rw [Complex.norm_intCast, ← Int.norm_eq_abs] at h₂
  linarith only [hi', h₁, h₂, hfac, hv]

/-- Per-factor cost at the targets. -/
noncomputable def targetCharge (B U k : ℕ) : ℝ := log B + (U + 5) * k

theorem target_translationCost {x X₀ : ℕ}
    (hB : 0 < B) (hk : 0 < k) (hx : k ≤ x) (hX : X₀ ≤ x + k)
    (hz : z q = (X₀ : ℂ)) (hw : w q = log x - log k)
    (hcoord : ∀ i, i ≠ q → ‖z i‖ + 1 ≤ exp (w i)) (U : ℕ) :
    TranslationCost q B (U * k) z w (targetCharge B U k) := by
  have hx₀ := hk.trans_le hx
  refine translationCost_of_le (Y := (U + 5) * k) (g := log x - log k)
    hB (by positivity) ?_ (by intro n _; rw [hw]; exact le_rfl) hcoord
  rw [hz, Complex.norm_natCast, Nat.cast_mul, Real.exp_sub,
    Real.exp_log (by positivity), Real.exp_log (by positivity), mul_assoc,
    mul_div_cancel₀ _ (show (k : ℝ) ≠ 0 by positivity)]
  have h₁ : (X₀ : ℝ) ≤ x + (k : ℝ) := by exact_mod_cast hX
  have h₂ : (k : ℝ) ≤ x := by exact_mod_cast hx
  have h₃ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg U)]

/-- The extra mixed term permits arbitrarily large `log H / d`. -/
noncomputable def helperCharge (B U k d : ℕ) (a : ℤ) : ℝ :=
  targetCharge B U k + U * (k : ℝ) * (log⁺ ‖a‖ / d)

theorem helper_translationCost {a v : ℤ} {d : ℕ} {β : ℂ}
    (hB : 0 < B) (hd : 0 < d) (hdk : d ≤ k)
    (hroot : (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ))
    (hz : z q = β + v) (hv : ‖v‖ ≤ k) (hw : w q = 0)
    (hcoord : ∀ i, i ≠ q → ‖z i‖ + 1 ≤ exp (w i)) (U : ℕ) :
    TranslationCost q B (U * k) z w (helperCharge B U k d a) := by
  let g := log⁺ ‖a‖ / d
  obtain ⟨hA, ha⟩ := exp_scale_spec hd a
  have hg : 0 ≤ g := div_nonneg Real.posLog_nonneg (Nat.cast_nonneg _)
  refine translationCost_of_le (Y := (U + 5) * k) (g := g)
    hB (by positivity) ?_ ?_ hcoord
  · have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hd.trans_le hdk
    have hdk' : (d : ℝ) ≤ k := by exact_mod_cast hdk
    have hz₁ := norm_add_le β (v : ℂ)
    rw [Complex.norm_intCast, ← Int.norm_eq_abs] at hz₁
    have hz₂ : ‖β‖ ≤ 2 * k * exp g :=
      (norm_root_le_mul hd hroot hA ha).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdk' (by norm_num)) (Real.exp_nonneg _))
    have h₃ := le_mul_of_one_le_right
      (show (0 : ℝ) ≤ (U + 3) * (k : ℝ) by positivity) hA
    rw [hz, Nat.cast_mul]
    unfold g at *
    linarith only [hk₁, hv, hz₁, hz₂, h₃]
  · intro n hn
    have hn' : (n : ℝ) ≤ U * (k : ℝ) := by exact_mod_cast hn
    rw [hw, mul_zero, zero_add, helperCharge, targetCharge]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right hn' hg) _).trans_eq (add_comm _ _)

/-- A length-`n` signed-digit decoder has coefficient budget `n V + log n`
when its translated digits and the radix each have budget `V`. -/
theorem digits_cost {n : ℕ} (θ : σ) (y : Fin n → σ) {V : ℝ} (hV : 0 ≤ V)
    (hθ : ‖z θ‖ + 1 ≤ exp V) (hy : ∀ i, ‖z (y i)‖ + 1 ≤ exp V) :
    Cost (MvPolynomial.translate z (MvPolynomial.map (Int.castRingHom ℂ)
      (Detect.digits θ y))) (n * V + log n) := by
  have hvar : ∀ i, ‖z i‖ + 1 ≤ exp V → Cost (MvPolynomial.translate z (X i)) V := by
    intro i hi
    rw [Cost, translate_X]
    apply (norm_add_le _ _).trans
    rwa [norm_C, norm_X]
  rw [Cost, Detect.digits, map_sum, map_sum]
  apply le_trans (b := ∑ _i : Fin n, exp (n * V))
  · apply norm_sum_le_of_le
    intro i _
    rw [map_mul, map_pow, map_X, map_X, map_mul, map_pow]
    apply Cost.mono ((hvar _ (hy i)).mul ((hvar _ hθ).pow _))
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    linarith only [mul_le_mul_of_nonneg_right hi hV]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.exp_add, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Real.exp_log (by positivity)]

end Consecutive.Fibre
