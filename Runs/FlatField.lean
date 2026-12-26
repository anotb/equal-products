module

public import Runs.FlatArch
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section

/-!
# The assigned algebraic root and the two transport coordinates

A local lift is realized by an algebraic integer in any splitting field
with the specified embedding. The shift has an integral representative
with denominator one and a single height bound at every infinite place.
-/

noncomputable section

open Polynomial NumberField Real
open Consecutive.Fibre

namespace Consecutive.Flat

theorem map_scaleAt {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (F : ℤ[X]) (r t : ℤ) (ℓ s : ℕ) (β : K) :
    f (scaleAt F r t ℓ s β) = scaleAt F r t ℓ s (f β) := by
  rw [scaleAt, map_mul, map_mul, map_pow, map_atRoot, map_natCast, map_intCast]
  rfl

theorem integral_of_fibre {K : Type*} [CommRing K] {d : ℕ} {a : ℤ} {β : K}
    (hd : 0 < d) (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    IsIntegral ℤ β := by
  refine ⟨fibrePolynomial ℤ d a, monic_fibrePolynomial ℤ hd a, ?_⟩
  rw [← eval_map, algebraMap_int_eq]
  exact hβ

theorem atRoot_coe {K : Type*} [Field K] {F : ℤ[X]} {β : 𝓞 K} :
    atRoot F (β : K) = 0 ↔ atRoot F β = 0 := by
  rw [RingOfIntegers.coe_eq_algebraMap, ← map_atRoot]
  exact (map_eq_zero_iff (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective)

namespace Place

variable {ℓ s d : ℕ} [hℓ : Fact ℓ.Prime] {x a r t : ℤ} {z : ℤ_[ℓ]}
  {K : Type*} [Field K]

/-- Any splitting field in a common extension realizes the selected lift. -/
theorem realized (h : Place ℓ d s x a r t z)
    {L : Type*} [CommRing L] [IsDomain L] (f : K →+* L) (g : ℤ_[ℓ] →+* L)
    (hsplit : (fibrePolynomial K d a).Splits) :
    ∃ β : 𝓞 K, atRoot (fibrePolynomial ℤ d a) β = 0 ∧ f (β : K) = g z := by
  have hz : atRoot (fibrePolynomial ℤ d a) (g z) = 0 := by
    rw [← map_atRoot, h.root, map_zero]
  have hs : ((fibrePolynomial K d a).map f).IsRoot (g z) := by
    rw [map_fibrePolynomial, IsRoot]
    rwa [atRoot, map_fibrePolynomial] at hz
  obtain ⟨β, hβ⟩ := hsplit.mem_range_of_isRoot
    (monic_fibrePolynomial K h.degree_pos a).ne_zero hs
  have hr : atRoot (fibrePolynomial ℤ d a) β = 0 := by
    apply f.injective
    rw [map_atRoot, hβ, hz, map_zero]
  let β' : 𝓞 K := ⟨β, integral_of_fibre h.degree_pos hr⟩
  exact ⟨β', atRoot_coe.mp hr, hβ⟩

/-- The projective scale is nonzero at every characteristic-zero root. -/
theorem scale_ne_zero (h : Place ℓ d s x a r t z) [CharZero K] {β : K}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    scaleAt (fibrePolynomial ℤ d a) r t ℓ s β ≠ 0 := by
  have hs := h.separable.map (f := algebraMap ℚ K)
  rw [map_fibrePolynomial, separable_def] at hs
  have hcop := hs.map (evalRingHom β)
  change IsCoprime ((fibrePolynomial K d a).eval β)
    ((fibrePolynomial K d a).derivative.eval β) at hcop
  have hr : (fibrePolynomial K d a).eval β = 0 := by
    rwa [atRoot, map_fibrePolynomial] at hβ
  rw [hr, isCoprime_zero_left] at hcop
  have hder : atRoot (fibrePolynomial ℤ d a).derivative β ≠ 0 := by
    rw [atRoot, ← derivative_map, map_fibrePolynomial]
    exact hcop.ne_zero
  have ht : 0 < t := h.normalized.scale.1
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr h.normalized.multiplier_pos.ne')
    (Int.cast_ne_zero.mpr ht.ne')) (pow_ne_zero _ hder)


theorem transport_height (h : Place ℓ d s x a r t z) {β : 𝓞 K}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) (v : InfinitePlace K) :
    v (↑(β - (r : 𝓞 K)) : K) ≤ exp ((shiftCost s : ℝ) * log (ℓ : ℝ)) := by
  let f := v.embedding.comp (algebraMap (𝓞 K) K)
  have hc : atRoot (fibrePolynomial ℤ d a) (f β) = 0 := by
    rw [← map_atRoot, hβ, map_zero]
  rw [← v.norm_embedding_eq, Real.exp_nat_mul,
    Real.exp_log (by exact_mod_cast hℓ.out.pos : (0 : ℝ) < ℓ)]
  change ‖f (β - (r : 𝓞 K))‖ ≤ _
  rw [map_sub, map_intCast]
  exact h.norm_offset hc

theorem scale_height (h : Place ℓ d s x a r t z) {β : 𝓞 K}
    (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) (v : InfinitePlace K) :
    log⁺ (v (↑(scaleAt (fibrePolynomial ℤ d a) r t ℓ s β) : K)) ≤
      (scaleCost s : ℝ) * d * log (ℓ : ℝ) := by
  let f := v.embedding.comp (algebraMap (𝓞 K) K)
  have hc : atRoot (fibrePolynomial ℤ d a) (f β) = 0 := by
    rw [← map_atRoot, hβ, map_zero]
  rw [← v.norm_embedding_eq]
  change log⁺ ‖f (scaleAt (fibrePolynomial ℤ d a) r t ℓ s β)‖ ≤ _
  rw [map_scaleAt]
  exact h.log_scale hc

end Place

end Consecutive.Flat
