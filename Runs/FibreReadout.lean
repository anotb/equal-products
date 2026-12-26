module

public import Runs.FibreFixed
public import Runs.CRTFibreEntries

/-! # The two ordinary alternatives at all observation points -/

@[expose] public section
noncomputable section

namespace Consecutive.Fibre.Margins

open Realize Detect Final.Fixed IntegerProbe Real NumberField IntegerProxy Price
open OAI.NumberTheory.Transcendence.PolyAction

variable {K : Type} [Field K] [NumberField K]
    {p : Params} {T J N U j L R V : ℕ} {P : Prices T J} {ω : ℝ}
    {Q : ProbeParameters}
    {I : Bool → Finset (Slot (code p ω P.M L R) →₀ ℕ)}
    {x : Q.I × Q.Target → Slot (code p ω P.M L R) → 𝓞 K}
    {z : Q.Target → Slot (code p ω P.M L R) → ℤ} {u : Q.Target → ℤ}
    {G : Readout.Tags Q (Mon (Slot (code p ω P.M L R)) J) (Fin V) (𝓞 K)}
    {S : Readout.Rows Q (Decode.Row I) (Mon (Slot (code p ω P.M L R)) J) (𝓞 K)}
    (h : Margins p P N U j ω)

include h

theorem readout
    (hV : V = registerWidth p P.g j)
    (hf : Binomial.OnFibre j G S .x p.B₀ (U * p.k) T p.n p.b p.m
      (digitPoly _ .D) (digitPoly _ .Y) x)
    (hH : P.H = Q.H) (hζ : Q.σ.zeta ≤ P.ζ) (hQ : 0 ≤ Q.H)
    (hx : ∀ l k, x (Q.star,l) k = (z l k : 𝓞 K))
    (hu : ∀ l, |u l| ≤ (radius P.g p.k : ℤ)) (hz : ∀ l, Target p (u l) (z l))
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight (code p ω P.M L R) (xWeight p P.M) ω) i ≤ P.budget t)
    (hh : ∀ i : Readout.Helpers Q, ∀ (w : InfinitePlace K) l o (v v' : Fin V)
      (r : Decode.Row I) a, w (Binomial.entry K .x p.B₀ (U * p.k) T J p.n p.b p.m
        (digitPoly _ .D) (digitPoly _ .Y)
        (Readout.coefficient ∘ x (i.val,l)) a v v' r o)
        ≤ exp (exp (-140 * Q.X) * Readout.weight Q T)) :
    Readout.Entries T G S P.first (Prices.divisor (shared p P.g) T J J) := by
  subst V
  obtain ⟨A,hA,hc⟩ := h.saving hu hz hI
  exact hf.entries hH hζ hQ hx hA (hc K) hh

end Consecutive.Fibre.Margins
