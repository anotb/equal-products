module

public import Runs.TransportMass

/-! High-interval obstruction. The input no longer includes a choice of
network, observer radius, or a matrix congruence. -/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Filter NumberField Real
open Consecutive.Price.Readout
open HighLabels

variable {ι Λ : Type} [Fintype ι] [Fintype Λ] [Nonempty Λ] [DecidableEq Λ] {a : Data ι} {len : Entry ι → ℕ}
    {d : ℕ} {X : Bool → ℕ} {u : Λ → Bool → ℤ} {θ : ℕ}
    {x : Λ → Col len → ℤ} {S : Finset ℕ} {H A : ℝ} {R : Tuning (Col len)}

theorem high_obstruction (K : Type) [Field K] [NumberField K]
    (sel : R.Selected H A d S)
    (h : HighLabels.Family a len d X u θ x)
    (hx : ∀ l j, |(x l j : ℝ)| ≤ exp (2 * H / R.K))
    (hy : ∀ p ∈ S, ∀ l j, |(a.lift (p^R.s) (x l) j : ℝ)| ≤ exp (exp (-390 * R.X) * H))
    (i j k : ℕ) :
    ∀ᶠ T : ℕ in atTop, IsEmpty
      (Plan (sel.band.params Λ) T (fun i j => (points a x S R.s i j : 𝓞 K))
        (integralMod K (sel.band.params Λ)) S i j k) := by
  obtain ⟨p, hp⟩ := sel.exists_prime
  exact eventual_obstruction (sel.band.signing Λ) _ _
    ⟨some ⟨p,hp⟩, Option.some_ne_none _⟩
    (high_readers K sel.band h sel.exclude hx hy) sel.band.prime
    (Heavy.mass (P := sel.band.params Λ) sel.mass) i j k

end Consecutive.IntegerProxy.PrimeTransport
