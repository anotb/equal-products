module

public import Runs.RealizeBounds
public import Runs.RealizeIntegral
public import Runs.DetectMatrices
public import Runs.FlatLabels

@[expose] public section

/-!
# Helper labels in the common number field

Integer polynomials provide the raw coordinates. The same projective scale
works for every target in the group. Reduction at the assigned place gives
the target values with precision ℓ^(2s), including the homogeneous slot.
-/

noncomputable section

namespace Consecutive.Realize

open Polynomial NumberField Real
open Consecutive.Fibre (fibrePolynomial)
open Consecutive.Flat (atRoot scaleAt)
open OAI.NumberTheory.Transcendence.Arith (PPlace)

variable {L J ℓ s d N T : ℕ} {a u : ℤ} {p : Params} {B : ℝ}
  {len : Entry L J → ℕ} {z : Slot len → ℤ} {R : Type} [CommRing R]

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

/-- Raw helper label in any receiving ring. -/
def values (z : Slot len → ℤ) (β : R) (j : Slot len) := atRoot (h.label z j) β

theorem values_x (β : R) : h.values z β .x = β + u := by
  rw [values, ← specialize_eq, label, pack, specialize_shift]

theorem values_unit (β : R) : h.values z β .unit = p.unitLift (ℓ ^ (2*s)) := by
  rw [values, ← specialize_eq, label, pack, specialize_nat]

theorem values_map {S : Type} [CommRing S] (f : R →+* S) (β : R) :
    f ∘ h.values z β = h.values z (f β) := by
  funext j
  exact Flat.map_atRoot f _ _

theorem binomialPoint {β : R} (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    Detect.BinomialPoint p.B₀ N (h.values z β .x) := by
  refine Or.inr ⟨d, β, u, a, h.degree, h.clearing, h.values_x _, ?_⟩
  rwa [atRoot, eval_map, Fibre.eval₂_fibrePolynomial, sub_eq_zero] at hβ

variable [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
  {x r t : ℤ} {α : ℤ_[ℓ]}

/-- The helper input required by the integral detector. -/
theorem realized (hpl : Flat.Place ℓ d s x a r t α)
    (hn : ∀ e, 0 < len e) {β : 𝓞 K} (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) :
    Realized p (h.values z β) (scaleAt (fibrePolynomial ℤ d a) r t ℓ s β) := by
  refine ⟨?_, h.label_encoded hn hβ, ?_⟩
  · rw [h.values_unit]
    exact Nat.cast_ne_zero.mpr (p.unitLift_pos _ h.modulus_pos).ne'
  · intro he
    apply hpl.scale_ne_zero (Flat.atRoot_coe.mpr hβ)
    rw [RingOfIntegers.coe_eq_algebraMap, ← Flat.map_scaleAt, he, map_zero]


theorem group_reduction (hpl : Flat.Place ℓ d s x a r t α) (hx : x = p.x)
    (hz : Target p u z) (j : Slot len) :
    Flat.groupReduction α (2*s) (h.values z hpl.beta j) = (z j : ZMod (ℓ ^ (2*s))) := by
  rw [values, Flat.map_atRoot, hpl.beta_reduction, hpl.reduction, hx, Flat.atRoot_int]
  exact h.residue hz j

theorem raw_congr {v : PPlace K ℓ} (ρ : Flat.Assigned α v)
    (hpl : Flat.Place ℓ d s x a r t α) (hx : x = p.x) (hz : Target p u z) (j : Slot len) :
    v.val.abv ((↑(h.values z (ρ.integers hpl.beta) j) : K) - z j) ≤
      v.val.abv ((ℓ : K) ^ (2*s)) := by
  have he : Flat.groupReduction α (2*s) (h.values z hpl.beta j) =
      Flat.groupReduction α (2*s) (z j : 𝓞 (Flat.GroupField α)) := by
    rw [h.group_reduction hpl hx hz, map_intCast]
  have hh := Flat.Assigned.abv_sub_le ρ he
  rw [values, Flat.map_atRoot, map_intCast, RingOfIntegers.coe_eq_algebraMap (z j : 𝓞 K),
    map_intCast] at hh
  exact hh

theorem projective_congr {v : PPlace K ℓ} (ρ : Flat.Assigned α v)
    (hpl : Flat.Place ℓ d s x a r t α) (hx : x = p.x) (hz : Target p u z) (j : Slot len) :
    let β := ρ.integers hpl.beta
    let μ := scaleAt (fibrePolynomial ℤ d a) r t ℓ s β
    v.val.abv ((↑(μ * h.values z β j) : K) - z j) ≤ v.val.abv ((ℓ : K) ^ (2*s)) := by
  subst x
  exact Flat.Assigned.coordinate_congr ρ hpl (h.divisible hz j)

omit [NumberField K] in
theorem projective_height (hpl : Flat.Place ℓ d s x a r t α)
    (hk : p.k < ℓ) (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    {β : 𝓞 K} (hβ : atRoot (fibrePolynomial ℤ d a) β = 0) (j : Slot len)
    (v : InfinitePlace K) :
    let μ := scaleAt (fibrePolynomial ℤ d a) r t ℓ s β
    log⁺ (v (↑(μ * h.values z β j) : K)) ≤
      B + (labelCost p s J T : ℝ) * log (ℓ : ℝ) +
      (↑(Flat.scaleCost s + Flat.rootCost s) : ℝ) * d * log (ℓ : ℝ) := by
  exact (hpl.coordinate_height hβ (h.degree_le (z := z) j) v).trans
    (add_le_add_left (h.label_log hk hl hlen j) _)

end Lift

end Consecutive.Realize
