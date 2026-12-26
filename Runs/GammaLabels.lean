module

public import Runs.GammaLifts
public import Runs.RealizePlaces
public import Runs.DetectIntegral

@[expose] public section

/-! Simultaneous homogeneous coordinates for the detector and transport.
Both constructions use literally the same labels. -/

noncomputable section

namespace Consecutive.Gamma.Groups

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.Realize Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport

variable {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
    {d s N L J : ℕ} {B : ℝ} {par : Params}
    {ι : Type} {len : Entry L J → ℕ} {δ : ι → ℤ}
    {K : Type} [Field K] (G : Groups K S d s)
    (lifts : ∀ (p : S) (i : ι), Lift par (δ i) (G.c p) p.val s d N L J B)
    (T : ι → Slot len → ℤ)

def target (i : ι) : Option (Slot len) → ℤ := Detect.homogeneous 1 (T i)

def inputs (p : S) (i : ι) : Option (Slot len) → ℤ[X] :=
  Detect.homogeneous 1 (G.polynomials lifts T p i)

theorem inputs_degree (p : S) (i : ι) (a : Option (Slot len)) :
    (G.inputs lifts T p i a).natDegree ≤ d := by
  cases a with
  | none => simp [inputs, Detect.homogeneous]
  | some a => simpa [inputs, Detect.homogeneous] using G.polynomials_degree lifts T p i a

theorem inputs_congr (hx : G.x = (par.x : ℤ)) (ht : ∀ i, Target par (δ i) (T i))
    (p : S) (i : ι) (a : Option (Slot len)) :
    (p.val : ℤ) ^ (2*s) ∣ (G.inputs lifts T p i a).eval G.x - target T i a := by
  cases a with
  | none => simp [inputs, target, Detect.homogeneous]
  | some a =>
    simpa [inputs, target, Detect.homogeneous] using G.polynomials_congr lifts T hx ht p i a

variable [NumberField K]

def raw : Option G.Helpers × ι → Slot len → 𝓞 K
  | (none,i) => Int.castRingHom (𝓞 K) ∘ T i
  | (some j,i) => (lifts j.1 i).values (T i) (G.root j)

def factor : Option G.Helpers × ι → 𝓞 K
  | (none,_) => 1
  | (some j,_) => G.scale j

theorem factor_ne (i : Option G.Helpers × ι) : G.factor i ≠ 0 := by
  rcases i with ⟨_|j,i⟩
  · exact one_ne_zero
  · exact G.scale_ne j

theorem raw_realized (hp : Admissible par) (hu : ∀ i, |δ i| ≤ (par.k : ℤ))
    (ht : ∀ i, Target par (δ i) (T i)) (hn : ∀ e, 0 < len e)
    (i : Option G.Helpers × ι) : Realized par (G.raw lifts T i) (G.factor i) := by
  rcases i with ⟨_|j,i⟩
  · exact (ht i).realized hp (hu i) _
  · exact (lifts j.1 i).realized (G.place j.1) hn (G.root_eq j)

theorem raw_integral (hp : Admissible par) (hu : ∀ i, |δ i| ≤ (par.k : ℤ))
    (ht : ∀ i, Target par (δ i) (T i)) (hn : ∀ e, 0 < len e) :
    Detect.IntegralLabels par (G.raw lifts T) :=
  ⟨fun i => (G.raw_realized lifts T hp hu ht hn i).unit,
   fun i => (G.raw_realized lifts T hp hu ht hn i).eqs⟩

theorem raw_point (i : Option G.Helpers × ι) :
    Detect.BinomialPoint par.B₀ N (G.raw lifts T i .x) := by
  rcases i with ⟨_|j,i⟩
  · exact Or.inl ⟨T i .x, rfl⟩
  · exact (lifts j.1 i).binomialPoint (G.root_eq j)

theorem homogeneous_labels :
    G.labels (target T) (G.inputs lifts T) =
      fun i => Detect.homogeneous (G.factor i) (G.raw lifts T i) := by
  funext i a
  rcases i with ⟨_|j,i⟩
  · cases a <;> simp [labels, target, Detect.homogeneous, factor, raw]
  · cases a <;>
      simp [labels, inputs, Detect.homogeneous, factor, raw, scale,
        coordinate, atRoot, polynomials, Lift.values]

end Consecutive.Gamma.Groups
