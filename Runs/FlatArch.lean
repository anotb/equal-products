module

public import Runs.FlatHeight
public import Runs.FibreArch

@[expose] public section

/-!
# All complex embeddings of a helper group

The shift has polynomial size in ℓ, independent of the degree. The projective
scale is bounded by a power of ℓ whose exponent is linear in the degree.
-/

noncomputable section

open Polynomial Real
open Consecutive.Fibre

namespace Consecutive.Flat

/-- Root, shift and scale exponents, depending on s only. -/
def rootCost (s : ℕ) := 2 * s + 3

def shiftCost (s : ℕ) := rootCost s + 1

def derivativeCost (s : ℕ) := 1 + fibreCost s + rootCost s

def scaleCost (s : ℕ) := proxyCost s + derivativeCost s * (2 * s)

def scaleAt (F : ℤ[X]) (r t : ℤ) (ℓ s : ℕ) {R : Type*} [CommRing R] (β : R) :=
  (multiplier F r ℓ s : R) * t * atRoot F.derivative β ^ (2 * s)

theorem norm_atRoot_le {P : ℤ[X]} {β : ℂ} {B : ℝ} {d : ℕ}
    (hP : P.natDegree ≤ d) (hB : 1 ≤ B) (hβ : ‖β‖ ≤ B) :
    ‖atRoot P β‖ ≤ coeffNorm P * B ^ d := by
  rw [atRoot, eval_map, eval₂_eq_sum, sum_def, coeffNorm, sum_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [norm_mul, norm_pow, Int.coe_castRingHom]
  simp only [Complex.norm_intCast, Int.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) hβ _).trans
    (pow_le_pow_right₀ hB ((le_natDegree_of_mem_supp _ hi).trans hP))

theorem norm_int_le_of_natAbs_le {x : ℤ} {M : ℕ} (h : x.natAbs ≤ M) : ‖x‖ ≤ (M : ℝ) := by
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast h

namespace Place

variable {ℓ s d : ℕ} [hℓ : Fact ℓ.Prime] {x a r t : ℤ} {z : ℤ_[ℓ]}

theorem norm_root (h : Place ℓ d s x a r t z) {β : ℂ}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    ‖β‖ ≤ (ℓ : ℝ) ^ rootCost s := by
  have he : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.two_le
  have hp : (1 : ℝ) ≤ ℓ := by linarith
  have hroot : (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ) := by
    rwa [atRoot, eval_map, eval₂_fibrePolynomial, sub_eq_zero] at hβ
  have ha : ‖a‖ ≤ ((ℓ : ℝ) ^ (2 * s + 1)) ^ d := by
    have hu : a.natAbs ≤ ℓ ^ (2 * s + 1) :=
      h.parameter_bound.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h.degree_lt)
    have hu' := norm_int_le_of_natAbs_le hu
    rw [Nat.cast_pow] at hu'
    exact hu'.trans (le_self_pow₀ (one_le_pow₀ hp) h.degree_pos.ne')
  refine (norm_root_le_mul h.degree_pos hroot (one_le_pow₀ hp) ha).trans ?_
  have hd : (d : ℝ) ≤ ℓ := by exact_mod_cast h.degree_lt.le
  unfold rootCost
  rw [show 2 * s + 3 = 2 + (2 * s + 1) by omega, pow_add _ 2, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul he hd (by positivity) (by positivity))
    (by positivity)

theorem norm_offset (h : Place ℓ d s x a r t z) {β : ℂ}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    ‖β - (r : ℂ)‖ ≤ (ℓ : ℝ) ^ shiftCost s := by
  have he : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.two_le
  have hp : (1 : ℝ) ≤ ℓ := by linarith
  have hr : ‖(r : ℂ)‖ ≤ (ℓ : ℝ) ^ rootCost s := by
    obtain ⟨hr₀, hr₁⟩ := h.normalized.center
    rw [← Nat.cast_pow] at hr₁
    rw [Complex.norm_intCast, ← Int.norm_eq_abs]
    have ht := norm_int_le_of_natAbs_le (by omega : r.natAbs ≤ ℓ ^ 2)
    rw [Nat.cast_pow] at ht
    exact ht.trans (pow_le_pow_right₀ hp (by unfold rootCost; omega))
  refine (norm_sub_le _ _).trans ((add_le_add (h.norm_root hβ) hr).trans ?_)
  rw [← two_mul, shiftCost, pow_succ']
  exact mul_le_mul_of_nonneg_right he (by positivity)


/-- The complex derivative of the equation costs only O_s(d log ℓ)
in logarithmic height. -/
theorem norm_derivative (h : Place ℓ d s x a r t z) {β : ℂ}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    ‖atRoot (fibrePolynomial ℤ d a).derivative β‖ ≤
      (ℓ : ℝ) ^ (derivativeCost s * d) := by
  let F := fibrePolynomial ℤ d a
  have hd : F.natDegree = d := natDegree_fibrePolynomial _ _ _
  have hd' := (natDegree_derivative_le F).trans ((Nat.sub_le _ _).trans hd.le)
  have hm : mass F.derivative ≤ ℓ ^ ((1 + fibreCost s) * d) := by
    have ht : mass F.derivative ≤ 2 ^ d * mass F := by
      simpa only [hasseDeriv_one, hd] using mass_hasseDeriv F 1
    rw [add_mul, one_mul, pow_add]
    exact ht.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hℓ.out.two_le d) h.mass_bound)
  have hM : coeffNorm F.derivative ≤ (ℓ : ℝ) ^ ((1 + fibreCost s) * d) := by
    rw [← mass_eq_coeffNorm]
    exact_mod_cast hm
  have hp : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.pos
  refine (norm_atRoot_le hd' (one_le_pow₀ hp) (h.norm_root hβ)).trans ?_
  rw [derivativeCost, add_mul, pow_add, pow_mul _ (rootCost s)]
  exact mul_le_mul_of_nonneg_right hM (by positivity)

theorem norm_scale (h : Place ℓ d s x a r t z) {β : ℂ}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    ‖scaleAt (fibrePolynomial ℤ d a) r t ℓ s β‖ ≤ (ℓ : ℝ) ^ (scaleCost s * d) := by
  have hp : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.pos
  have hm : (multiplier (fibrePolynomial ℤ d a) r ℓ s : ℝ) ≤
      (ℓ : ℝ) ^ (fibreCost s * d * multiplierCost s) := by exact_mod_cast h.multiplier_bound
  have ht : ‖(t : ℂ)‖ ≤ (ℓ : ℝ) ^ (2 * s) := by
    obtain ⟨ht₀, ht₁⟩ := h.normalized.scale
    rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ t by omega))]
    exact_mod_cast ht₁
  rw [scaleAt, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  refine (mul_le_mul (mul_le_mul hm ht (norm_nonneg _) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) (h.norm_derivative hβ) _) (by positivity)
    (by positivity)).trans ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ hp
  unfold scaleCost proxyCost
  rw [add_mul, add_mul, mul_right_comm (fibreCost s), mul_right_comm (derivativeCost s)]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h.degree_pos) _) _

theorem log_scale (h : Place ℓ d s x a r t z) {β : ℂ}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    log⁺ ‖scaleAt (fibrePolynomial ℤ d a) r t ℓ s β‖ ≤
      (scaleCost s : ℝ) * d * log (ℓ : ℝ) := by
  have hp : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.pos
  rw [Real.posLog_eq_log_max_one (norm_nonneg _), ← Nat.cast_mul, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ hp) (h.norm_scale hβ))

end Place

end Consecutive.Flat
