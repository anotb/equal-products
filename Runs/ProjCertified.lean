module

public import Runs.ProjIntegral

/-! The high-grid integer probes as a certified arithmetic readout. -/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial NumberField Filter OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Detect Consecutive.Final Consecutive.IntegerProbe
open Consecutive.Decode Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open Consecutive.Price.Readout OAI.NumberTheory.Transcendence.PolyAction

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {m b T j A k l N C₀ W₀ B B' L J e k₀ θ d : ℕ}
  {len : Entry (Index L J) → ℕ}
  {c : Bool → ℝ} {v : Entry (Index L J) → ℝ}
  {δ U γ Δ g δ₀ ω rs qs R G ρ b₀ H : ℝ}
  {X h : Bool → ℕ} {u : Λ → Bool → ℤ} {x : Λ → Col len → ℤ}
  {tuning : Tuning (Col len)} {S : Finset ℕ}

theorem Supply.certified_grid (K : Type) [Field K]
    (sp : Supply δ m A b C₀ W₀ e k₀)
    (ha : Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v)
    (F : Family (grid L J k l b B B' (movingLeading e k l N)) len d X u θ x)
    (band : tuning.Band H S) (hs' : tuning.s = m+1)
    (hd : 0 < d) (ht : ∀ t, eval (node X u t) (movingLeading e k l N) ≠ 0)
    (hw : ∀ i, 0 < weights len c ω i) (hw' : ∀ i, weights len c ω i ≤ 1)
    (hu : Function.Injective u) (hb : ∀ t i, |u t i| ≤ (h i : ℤ))
    (hs : spanCost (weights len c ω) axis (boxes X h) ≤ b₀)
    (pl : Plan (Γ Δ e k l N c) g (movingCap A e C₀ W₀ δ U G R) b₀ ρ)
    (hT : 1 ≤ ρ*T) (hsize : Fintype.card (Col len) ≤ T) (hj : j = ⌊ρ*T⌋₊)
    (hC : movingCap A e C₀ W₀ δ U G R + 3 ≤ tuning.σ.Cstar)
    (hr : tuning.σ.rho ≤ ρ/2) :
    let H₀ := movingCap A e C₀ W₀ δ U G R
    let I := sets hw (Γ Δ e k l N c) g H₀ T
    let q := mZero len b (movingLeading e k l N)
    let z := points (grid L J k l b B B' (movingLeading e k l N)) x S tuning.s
    Certified T (probeRows (band.params Λ) K I q T j z)
      (fun i a => (z i a : 𝓞 K)) := by
  exact sp.certified (Q:=band.params Λ) K ha F S tuning.s id rfl hs' hC hr hd ht
    hw hw' hu hb hs pl hT hsize hj

end Consecutive.HighLabels
