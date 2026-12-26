module

public import Runs.TransportObstruction
public import Runs.GammaReaders

@[expose] public section

/-!
# The algebraic obstruction at one instance

Given the bounded polynomial coordinates on the ordinary fibre, the
congruence-preserving network exists, and the asserted price plan is
impossible for large degree. The local tests use all finite places
realizing the same embedding of the chosen simple field.
-/

noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Filter NumberField Real Polynomial
open Consecutive.Price.Readout
open Consecutive.Flat OAI.NumberTheory.Transcendence.Arith

variable {Axis Λ K : Type} [Fintype Axis] [Fintype Λ] [Nonempty Λ] [DecidableEq Λ]
    [Field K] [NumberField K] {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
    {R : Tuning Axis} {d W : ℕ} {H : ℝ}

/-- Prime bounds and room on the algebraic grouping side. -/
structure Frame (R : Tuning Axis) (H : ℝ) (d W : ℕ) (S : Finset ℕ) : Prop where
  ready : R.Ready H
  pos : 0 < d
  order : exp (4*R.X) * d ≤ W
  fee : d * log W ≤ exp (-399*R.X)*H
  lo (p : S) : exp (4 * R.X) * d ≤ p.val
  hi (p : S) : p.val ≤ W
  ne : S.Nonempty
  weight : Heavy R.X H S

namespace Frame

variable (f : Frame R H d W S)

omit primes in
theorem window (Λ : Type) : Gamma.Network.Window (R.base Λ f.ready) d W :=
  ⟨f.pos, f.order, f.fee⟩

abbrev params (G : Gamma.Groups K S d R.s) (Λ : Type) : ProbeParameters :=
  G.params (R.base Λ f.ready) rfl f.lo f.hi (f.window Λ)

theorem obstruction_data (G : Gamma.Groups K S d R.s)
    {x : Λ → Axis → ℤ} {y : Option G.Helpers × Λ → Axis → 𝓞 K}
    (h : Coordinates (f.params G Λ) d W x y G.tests) (i j k : ℕ) :
    ∀ᶠ T : ℕ in atTop, IsEmpty
      (Plan (f.params G Λ) T y G.tests S i j k) := by
  obtain ⟨p, hp⟩ := f.ne
  let l : S := ⟨p,hp⟩
  obtain ⟨a⟩ : Nonempty (PPlace K l.val) := inferInstance
  obtain ⟨ρ, hρ⟩ := (G.place l).cover (G.split l) a
  let w : G.Helpers := ⟨l, ⟨ρ.hom,hρ⟩⟩
  let A := R.signs (f.params G Λ) rfl
  exact eventual_obstruction A _ _ ⟨some w, Option.some_ne_none _⟩
    (h.readers A) (fun p h => (primes ⟨p,h⟩).out)
    (Heavy.mass (P := f.params G Λ) f.weight) i j k

theorem algebraic_obstruction (G : Gamma.Groups K S d R.s)
    (x : Λ → Axis → ℤ) (U : S → Λ → Axis → Polynomial ℤ)
    (hx : ∀ l a, |(x l a : ℝ)| ≤ exp (2 * H / R.K))
    (hd : ∀ p l a, (U p l a).natDegree ≤ d)
    (hm : ∀ p l a, (mass (U p l a) : ℝ) ≤ exp (exp (-391*R.X)*H))
    (hr : ∀ p l a, (p.val : ℤ)^(2*R.s) ∣ (U p l a).eval G.x - x l a)
    (i j k : ℕ) :
    ∀ᶠ T : ℕ in atTop, IsEmpty
      (Plan (f.params G Λ) T (G.labels x U) G.tests S i j k) :=
  f.obstruction_data G (G.coordinates (R.base Λ f.ready) rfl f.lo f.hi (f.window Λ)
    x U (R.base_room Λ f.ready) hx hd hm hr) i j k

end Frame
end Consecutive.IntegerProxy.PrimeTransport
