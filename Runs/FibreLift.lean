module

public import Runs.FibreAtPlace
public import Runs.FibreTiny
public import Runs.RealizeOrdinary

@[expose] public section

/-! # The binomial helper weights at an arbitrary algebraic lift -/

noncomputable section

namespace Consecutive.Fibre.Margins

open Realize Detect Final.Fixed IntegerProbe Real NumberField
open OAI.NumberTheory.Transcendence.PolyAction

variable {K : Type} [Field K] {p : Params} {T J N U j L R : ℕ}
    {P : Prices T J} {ω χ H A B : ℝ} {s d ℓ F : ℕ} {a u : ℤ}
    {I : Bool → Finset (Slot (code p ω P.M L R) →₀ ℕ)}
    {z : Slot (code p ω P.M L R) → ℤ}
    (h : Margins p P N U j ω)
include h

theorem lifted_entry_bound
    (hscale : HelperScale p.k U d s χ A H B) (hχ : 0 ≤ χ) (hH : 0 ≤ H)
    (hw : helperWeight P.D P.R ω p.b p.m ≤ exp (350 * χ))
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight (code p ω P.M L R) (xWeight p P.M) ω) i ≤ P.budget t)
    (hℓ : d < ℓ) (hℓ' : (ℓ : ℝ) ≤ 2 * A * H)
    (ha : 1 ≤ a ∧ a ≤ d * (ℓ : ℤ) ^ (2 * s)) (hl : p.l ≤ ℓ)
    (hlen : ∀ e, code p ω P.M L R e ≤ F) (hc : labelCost p s R F ≤ d)
    (y : Lift p u a ℓ s d (U * p.k) L R B)
    {β : 𝓞 K} (hβ : Flat.atRoot (fibrePolynomial ℤ d a) β = 0)
    (w : InfinitePlace K) (alt : Bool) (v v' : Fin (registerWidth p P.g j))
    (r : Decode.Row I) (o : Mon (Slot (code p ω P.M L R)) J) :
    w (Binomial.entry K .x p.B₀ (U * p.k) T J p.n p.b p.m
      (digitPoly _ .D) (digitPoly _ .Y)
      ((algebraMap (𝓞 K) K) ∘ y.values z β) alt v v' r o) ≤
      exp (exp (-140 * χ) * (T * H)) := by
  let ψ := w.embedding.comp (algebraMap (𝓞 K) K)
  have hroot : Flat.atRoot (fibrePolynomial ℤ d a) (ψ β) = 0 := by
    rw [← Flat.map_atRoot, hβ, map_zero]
  have hcost := y.translationCost (z := z) hscale.degree_le hl hlen hroot U
  have hcharge : helperCharge p.B₀ U p.k d a ≤ exp (-500 * χ) / 50 * H := by
    rw [y.clearing]
    exact hscale.charge hℓ hℓ' ha.1 ha.2
  have hbudget := helperBudget_le hχ hH (zero_le_one.trans (y.one_le_cost F))
    hw hcharge (hscale.slots hℓ hℓ' hc)
  rw [← y.values_map] at hcost
  exact h.helper_at_infinity w (y.one_le_cost F) (helperCharge_nonneg ..) hcost
    hI hbudget alt v v' r o

end Consecutive.Fibre.Margins
