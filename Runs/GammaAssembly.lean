module

public import Runs.GammaReaders
public import Runs.GammaHeights
public import Runs.GammaSpecialize
public import Runs.TransportProduct

@[expose] public section

/-! Uniform local estimates and simultaneous certificate specialization
for the finite group system. -/

noncomputable section

namespace Consecutive.Gamma.Groups

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open OAI.NumberTheory.Transcendence.Arith (PPlace FinPlace)
open OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket (Families)

variable {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    [primes : ∀ p : S, Fact p.val.Prime] {d s B : ℕ}
    (G : Groups K S d s) {Axis Target : Type}

/-- The projective scale of a realized helper, in the common field. -/
def scale (i : G.Helpers) : 𝓞 K :=
  scaleAt (fibrePolynomial ℤ d (G.c i.1)) (G.u i.1) (G.k i.1) i.1.val s (G.root i)

theorem scale_ne (i : G.Helpers) : G.scale i ≠ 0 := by
  have h := (G.place i.1).scale_ne_zero (atRoot_coe.mpr (G.root_eq i))
  intro hz
  apply h
  rw [RingOfIntegers.coe_eq_algebraMap, ← map_scaleAt]
  exact (congrArg _ hz).trans (map_zero _)

theorem labels_finite (T : Target → Axis → ℤ) (U : S → Target → Axis → ℤ[X])
    (i : Option G.Helpers × Target) (a : Axis) (w : FinPlace K) :
    w.abv ((G.labels T U i a : 𝓞 K) : K) ≤ 1 := w.abv_le_one _

theorem labels_arch (P : ProbeParameters) (hs : P.s = s) (hwin : Network.Window P d B)
    (hi : ∀ p : S, p.val ≤ B) (T : Target → Axis → ℤ) (U : S → Target → Axis → ℤ[X])
    (hd : ∀ p l a, (U p l a).natDegree ≤ d)
    (hm : ∀ p l a, (mass (U p l a) : ℝ) ≤ exp (span P 391))
    (v : InfinitePlace K) (i : G.Helpers) (l : Target) (a : Axis) :
    v ((G.labels T U (some i,l) a : 𝓞 K) : K) ≤ exp (span P 390) := by
  subst s
  rw [labels]
  exact Network.coordinate_arch hwin (hi i.1) (G.place i.1) (G.root_eq i)
    (hd i.1 l a) (hm i.1 l a) v

/-- An arbitrary eventual collection of packet and nonvanishing conditions can
be imposed on a common reduction with all projective scales invertible. -/
theorem specialize_scales [NeZero s] {u : 𝓞 K} (hu : u ^ 2 = -1)
    {R : ∀ p : ℕ, [Fact p.Prime] → (𝓞 K →+* W p s (ZMod p)) → Prop}
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)), R p φ) :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (e : K →+* ℚ_[p]),
      let φ := wittReduction s e
      p % 4 = 1 ∧ (∀ i, IsUnit (φ (G.scale i))) ∧ R p φ :=
  Gamma.specialize hu G.scale G.scale_ne h

end Consecutive.Gamma.Groups
