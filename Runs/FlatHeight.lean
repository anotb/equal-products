module

public import Runs.FlatPlace
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

@[expose] public section

/-!
# The logarithmic cost of two-point interpolation

Writing the coefficient bound with log-plus leaves coefficient one on the
input log-plus norm. All other terms have a common factor d log ℓ.
-/

noncomputable section

open Polynomial Real
open Consecutive.Fibre

namespace Consecutive.Flat

def coefficientCost (s : ℕ) := fibreCost s * totalCost s + 1

def proxyCost (s : ℕ) := fibreCost s * multiplierCost s + 2 * s

/-- A polynomial cost with linear dependence on the raw input. -/
theorem log_mass_bound {A G : ℤ[X]} {N ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (h : mass G ≤ ℓ ^ N * (1 + mass A)) :
    log⁺ (coeffNorm G) ≤ log⁺ (coeffNorm A) + ((N : ℝ) + 1) * log (ℓ : ℝ) := by
  have he : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hp : (1 : ℝ) ≤ ℓ := by linarith
  have hu : coeffNorm G ≤ (ℓ : ℝ) ^ N * (1 + coeffNorm A) := by
    rw [← mass_eq_coeffNorm, ← mass_eq_coeffNorm]
    exact_mod_cast h
  let M := max 1 (coeffNorm A)
  have hM : 1 ≤ M := le_max_left _ _
  have hA : coeffNorm A ≤ M := le_max_right _ _
  have hM' : 1 + coeffNorm A ≤ (ℓ : ℝ) * M := by
    apply (add_le_add hM hA).trans
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right he (by linarith)
  have hGM : max 1 (coeffNorm G) ≤ (ℓ : ℝ) ^ (N + 1) * M := by
    refine max_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) hM) (hu.trans ?_)
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hM' (by positivity)
  rw [Real.posLog_eq_log_max_one (coeffNorm_nonneg _),
    Real.posLog_eq_log_max_one (coeffNorm_nonneg _)]
  refine (Real.log_le_log (by positivity) hGM).trans ?_
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow, Nat.cast_add_one, add_comm]

theorem log_nat_bound {m ℓ N : ℕ} (hℓ : 1 ≤ ℓ) (h : m ≤ ℓ ^ N) :
    log⁺ (m : ℝ) ≤ (N : ℝ) * log (ℓ : ℝ) := by
  have hu : (m : ℝ) ≤ (ℓ : ℝ) ^ N := by exact_mod_cast h
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [Real.posLog_eq_log_max_one (Nat.cast_nonneg _), ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ hl) hu)

namespace Place

variable {ℓ s d : ℕ} [hℓ : Fact ℓ.Prime] {x a r t : ℤ} {z : ℤ_[ℓ]}

theorem multiplier_bound (h : Place ℓ d s x a r t z) :
    multiplier (fibrePolynomial ℤ d a) r ℓ s ≤ ℓ ^ (fibreCost s * d * multiplierCost s) :=
  h.normalized.multiplier_le h.degree_pos (by unfold fibreCost; omega)
    (natDegree_fibrePolynomial _ _ _).le h.mass_bound

theorem proxy_bound (h : Place ℓ d s x a r t z) {y : ℤ}
    (hy : 0 ≤ y) (hy' : y < (ℓ : ℤ) ^ (2 * s)) :
    ((multiplier (fibrePolynomial ℤ d a) r ℓ s : ℤ) * y).natAbs ≤ ℓ ^ (proxyCost s * d) := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [← Nat.cast_pow] at hy'
  have hy₀ : y.natAbs ≤ ℓ ^ (2 * s) := by omega
  refine (Nat.mul_le_mul h.multiplier_bound hy₀).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right hℓ.out.pos
  unfold proxyCost
  rw [add_mul, mul_right_comm]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h.degree_pos) _

theorem log_proxy_bound (h : Place ℓ d s x a r t z) {y : ℤ}
    (hy : 0 ≤ y) (hy' : y < (ℓ : ℤ) ^ (2 * s)) :
    log⁺ ‖(multiplier (fibrePolynomial ℤ d a) r ℓ s : ℤ) * y‖ ≤
      (proxyCost s : ℝ) * d * log (ℓ : ℝ) := by
  have hu := log_nat_bound hℓ.out.pos (h.proxy_bound hy hy')
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
    ← Nat.cast_mul]
  exact hu

/-- The integral flattening lemma for a fibre, with both congruences,
the uniform coefficient box and the logarithmic inequality. -/
theorem flatten (h : Place ℓ d s x a r t z) {A : ℤ[X]} (hA : A.natDegree ≤ d) :
    let F := fibrePolynomial ℤ d a
    ∃ (y : ℤ) (G : ℤ[X]),
      0 ≤ y ∧ y < (ℓ : ℤ) ^ (2 * s) ∧
      (ℓ : ℤ_[ℓ]) ^ (2 * s) ∣
        (t : ℤ_[ℓ]) * atRoot F.derivative z ^ (2 * s) * atRoot A z - (y : ℤ_[ℓ]) ∧
      (ℓ : ℤ) ^ (2 * s) ∣ (multiplier F r ℓ s : ℤ) * y - A.eval x ∧
      TwoPoint F (C t * A) G r y s (denominator F r ℓ s) ∧
      G.natDegree ≤ degreeCost s * d ∧
      mass G ≤ ℓ ^ (fibreCost s * d * totalCost s) * (1 + mass A) ∧
      log⁺ (coeffNorm G) ≤ log⁺ (coeffNorm A) + (coefficientCost s : ℝ) * d * log (ℓ : ℝ) := by
  obtain ⟨y, G, hy, hy', he, he', hG, hGd, hGM⟩ :=
    h.normalized.flatten_bound h.degree_pos (by unfold fibreCost; omega)
      (natDegree_fibrePolynomial _ _ _).le h.mass_bound hA
  refine ⟨y, G, hy, hy', ?_, ?_, hG, hGd, hGM, ?_⟩
  · rw [← toZModPow_zero_iff, map_sub, map_mul, map_mul, map_intCast, map_pow, map_atRoot,
      map_atRoot, h.reduction, map_intCast, sub_eq_zero]
    have ht : atRoot (C t * A) (x : ZMod (ℓ ^ (2 * s))) =
        (t : ZMod (ℓ ^ (2 * s))) * atRoot A (x : ZMod (ℓ ^ (2 * s))) := by
      unfold atRoot
      rw [Polynomial.map_mul, map_C, eval_mul, eval_C]
      rfl
    rw [ht, ← mul_assoc, mul_comm _ (t : ZMod (ℓ ^ (2 * s)))] at he
    exact he
  · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, sub_eq_zero, ← atRoot_int]
    exact he'
  · refine (log_mass_bound hℓ.out.two_le hGM).trans (add_le_add_right ?_ _)
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hℓ.out.pos))
    rw [← Nat.cast_add_one, ← Nat.cast_mul]
    apply Nat.cast_le.mpr
    unfold coefficientCost
    rw [add_mul, one_mul, mul_right_comm]
    exact Nat.add_le_add_left h.degree_pos _

end Place

end Consecutive.Flat
