module

public import Runs.CRTEntries
public import Runs.DecodeReduction
public import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Local polynomial division for algebraic labels

At a place over ℓ>N the factorial denominators of the binomial probe
are units. The two labels need to be congruent at this particular
place only. All changes of Taylor center are made in its valuation ring.
-/

@[expose] public section
noncomputable section
namespace Consecutive.IntegerProbe
open NumberField OAI.NumberTheory.Transcendence.Arith
open Consecutive.IntegerProxy Consecutive.Price
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

namespace Local
variable {K : Type} [Field K] [NumberField K] {ℓ N b : ℕ}

abbrev integers (v : FinPlace K) := (v.valuation K).integer
abbrev includeRing (v : FinPlace K) : integers v →+* K := (integers v).subtype

theorem mem_iff (v : FinPlace K) {x : K} : x ∈ integers v ↔ v.abv x ≤ 1 :=
  (Valuation.mem_integer_iff ..).trans (v.abv_le_one_iff x).symm

def toLocal (v : FinPlace K) (x : 𝓞 K) : integers v :=
  ⟨(x:K), (mem_iff v).mpr (v.abv_le_one x)⟩

theorem dvd_iff (v : FinPlace K) (x y : integers v) :
    y ∣ x ↔ v.abv (x:K) ≤ v.abv (y:K) := by
  constructor
  · rintro ⟨a, rfl⟩
    change v.abv ((y:K)*(a:K)) ≤ _
    rw [map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) ((mem_iff v).mp a.property)
  · intro h
    by_cases hy : (y:K) = 0
    · rw [hy, map_zero] at h
      have hx : (x:K) = 0 := by
        by_contra hn
        exact (v.abv.pos hn).not_ge h
      have : x = 0 := Subtype.ext hx
      exact this ▸ dvd_zero _
    have hm : (x:K)/(y:K) ∈ integers v := by
      rw [mem_iff, map_div₀]
      exact (div_le_one (v.abv.pos hy)).mpr h
    exact ⟨⟨(x:K)/(y:K),hm⟩, Subtype.ext (mul_div_cancel₀ _ hy).symm⟩

theorem factorial_unit (v : PPlace K ℓ) (h : N < ℓ) :
    IsUnit (N.factorial : integers v.val) := by
  have hp : ℓ.Prime := v.property ▸ v.val.resPrime.property
  have hne : (N.factorial : 𝓞 K) ∉ v.val.asIdeal := by
    have hn : (N.factorial : ℤ) ∉ Ideal.under ℤ v.val.asIdeal := by
      rw [v.val.under_int, Ideal.mem_span_singleton, v.property, Int.natCast_dvd_natCast,
        hp.dvd_factorial]
      exact h.not_ge
    rw [Ideal.mem_under, map_natCast] at hn
    exact hn
  have ho := (v.val.abv_eq_one_iff _).mpr hne
  change v.val.abv (Readout.coefficient (N.factorial : 𝓞 K)) = 1 at ho
  rw [map_natCast] at ho
  rw [isUnit_iff_dvd_one, dvd_iff]
  change v.val.abv (includeRing v.val 1) ≤ v.val.abv (includeRing v.val N.factorial)
  rw [map_one, map_one, map_natCast, ho]

theorem sub_dvd (v : FinPlace K) {x y : 𝓞 K}
    (h : v.abv ((x:K) - y) ≤ v.abv (ℓ:K)) : (ℓ : integers v) ∣ toLocal v x - toLocal v y := by
  rw [dvd_iff]
  change v.abv ((x:K)-y) ≤ v.abv (includeRing v ℓ)
  rw [map_natCast]
  exact h

theorem transport (v : FinPlace K) {x : integers v}
    (h : (ℓ:integers v)^b ∣ x) : v.abv (includeRing v x) ≤ v.abv ((ℓ:K)^b) := by
  have hh := (dvd_iff v _ _).mp h
  change v.abv (includeRing v x) ≤ v.abv (includeRing v ((ℓ:integers v)^b)) at hh
  rwa [map_pow, map_natCast] at hh

end Local

end Consecutive.IntegerProbe
