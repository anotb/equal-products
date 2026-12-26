module

public import Runs.FlatCommon

@[expose] public section

/-!
# Projective labels at the selected finite and all infinite places

An input polynomial gives one algebraic-integer coordinate. The special
case A = 1 is the homogeneous coordinate. The estimates remain uniform
over all selected embeddings of a given fibre.
-/

noncomputable section

open Polynomial NumberField Real
open Consecutive.Fibre
open OAI.NumberTheory.Transcendence.Arith (PPlace)

namespace Consecutive.Flat

variable {ℓ s d : ℕ} [hℓ : Fact ℓ.Prime] {x a r t : ℤ} {z : ℤ_[ℓ]}
  {K : Type*} [Field K]

/-- The exact scaled value represented by an integer polynomial A. -/
def coordinate (F A : ℤ[X]) (r t : ℤ) (ℓ s : ℕ) {R : Type*} [CommRing R] (β : R) :=
  scaleAt F r t ℓ s β * atRoot A β

theorem coordinate_one (F : ℤ[X]) (r t : ℤ) (ℓ s : ℕ) {R : Type*} [CommRing R] (β : R) :
    coordinate F 1 r t ℓ s β = scaleAt F r t ℓ s β := by
  rw [coordinate, atRoot, Polynomial.map_one, eval_one, mul_one]

theorem map_coordinate {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F A : ℤ[X]) (r t : ℤ) (ℓ s : ℕ) (β : R) :
    f (coordinate F A r t ℓ s β) = coordinate F A r t ℓ s (f β) := by
  rw [coordinate, map_mul, map_scaleAt, map_atRoot]
  rfl

namespace Place

theorem scale_reduction (h : Place ℓ d s x a r t z) :
    groupReduction z (2 * s) (scaleAt (fibrePolynomial ℤ d a) r t ℓ s h.beta) = 1 := by
  rw [map_scaleAt, h.beta_reduction, h.reduction]
  exact h.normalized.normalization

theorem coordinate_reduction (h : Place ℓ d s x a r t z) (A : ℤ[X]) :
    groupReduction z (2 * s) (coordinate (fibrePolynomial ℤ d a) A r t ℓ s h.beta) =
      ↑(A.eval x) := by
  rw [coordinate, map_mul, h.scale_reduction, one_mul, map_atRoot,
    h.beta_reduction, h.reduction, atRoot_int]

theorem coordinate_height (h : Place ℓ d s x a r t z) {β : 𝓞 K}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) {A : ℤ[X]} (hA : A.natDegree ≤ d)
    (v : InfinitePlace K) :
    log⁺ (v (↑(coordinate (fibrePolynomial ℤ d a) A r t ℓ s β) : K)) ≤
      log⁺ (coeffNorm A) + (↑(scaleCost s + rootCost s) : ℝ) * d * log (ℓ : ℝ) := by
  let f := v.embedding.comp (algebraMap (𝓞 K) K)
  have hc : atRoot (fibrePolynomial ℤ d a) (f β) = 0 := by
    rw [← map_atRoot, hβ, map_zero]
  have hp : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.pos
  have hA' := norm_atRoot_le hA (one_le_pow₀ hp) (h.norm_root hc)
  rw [← v.norm_embedding_eq]
  change log⁺ ‖f (coordinate (fibrePolynomial ℤ d a) A r t ℓ s β)‖ ≤ _
  rw [map_coordinate, coordinate, norm_mul]
  refine Real.posLog_mul.trans ((add_le_add (h.log_scale hc)
    ((Real.posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) hA').trans
      Real.posLog_mul)).trans ?_)
  rw [Real.posLog_pow, Real.posLog_pow, Real.posLog_eq_log_max_one (Nat.cast_nonneg _),
    max_eq_right hp, Nat.cast_add]
  exact le_of_eq (by ring)

end Place

namespace Assigned

variable [NumberField K] {v : PPlace K ℓ}

/-- Full local precision of each algebraic coordinate, normalized relative
to the rational target. -/
theorem coordinate_congr (ρ : Assigned z v) (h : Place ℓ d s x a r t z)
    {A : ℤ[X]} {u : ℤ} (hu : (ℓ : ℤ) ^ (2 * s) ∣ A.eval x - u) :
    v.val.abv ((↑(coordinate (fibrePolynomial ℤ d a) A r t ℓ s (ρ.integers h.beta)) : K) - u) ≤
      v.val.abv ((ℓ : K) ^ (2 * s)) := by
  have he : groupReduction z (2 * s) (coordinate (fibrePolynomial ℤ d a) A r t ℓ s h.beta) =
      groupReduction z (2 * s) (u : 𝓞 (GroupField z)) := by
    rw [h.coordinate_reduction, map_intCast, ← sub_eq_zero, ← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    exact hu
  have hh := ρ.abv_sub_le he
  rw [map_coordinate, map_intCast, RingOfIntegers.coe_eq_algebraMap (u : 𝓞 K),
    map_intCast] at hh
  exact hh

theorem scale_congr (ρ : Assigned z v) (h : Place ℓ d s x a r t z) :
    v.val.abv ((↑(scaleAt (fibrePolynomial ℤ d a) r t ℓ s (ρ.integers h.beta)) : K) - 1) ≤
      v.val.abv ((ℓ : K) ^ (2 * s)) := by
  simpa only [coordinate_one, Int.cast_one] using
    ρ.coordinate_congr h (A := 1) (u := 1) (by simp)

/-- In particular the additional homogeneous coordinate is a unit at v. -/
theorem scale_norm (ρ : Assigned z v) (h : Place ℓ d s x a r t z) :
    v.val.abv (↑(scaleAt (fibrePolynomial ℤ d a) r t ℓ s (ρ.integers h.beta)) : K) = 1 := by
  rw [← map_scaleAt, ρ.abv, ← PadicInt.isUnit_iff]
  apply unit_of_reduces_to_unit (Nat.mul_pos (by decide : 0 < 2) h.normalized.order)
  exact h.scale_reduction.symm ▸ isUnit_one

end Assigned

end Consecutive.Flat
