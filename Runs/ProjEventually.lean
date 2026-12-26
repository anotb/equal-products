module

public import Runs.ProjDecode

/-!
# Eventual certificates for each fixed family

Simulation primes and ordinary Taylor order are fixed before choosing
the characteristic. Their values need no upper bound here.
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Consecutive.WittGrid Consecutive.Detect Consecutive.Final
open Consecutive.Decode Consecutive.IntegerProbe
open OAI.NumberTheory.Transcendence.PolyAction Filter

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {m b T j A k l N C₀ W₀ B B' L J e k₀ θ d : ℕ}
  {len : Entry (Index L J) → ℕ}
  {c : Bool → ℝ} {v : Entry (Index L J) → ℝ}
  {δ U γ Δ g δ₀ ω rs qs R G ρ b₀ : ℝ}
  {X h : Bool → ℕ} {u : Λ → Bool → ℤ} {x : Λ → Col len → ℤ}

/-- ZMod p contains all these finite integer data for sufficiently large p.
The labels may include arbitrarily many auxiliary scenarios. -/
theorem Supply.eventually_decode
    (sp : Supply δ m A b C₀ W₀ e k₀)
    (ha : Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v)
    (F : Family (grid L J k l b B B' (movingLeading e k l N)) len d X u θ x)
    (S : Finset ℕ) (s : ℕ)
    (hd : 0 < d) (ht : ∀ t, eval (node X u t) (movingLeading e k l N) ≠ 0)
    (hw : ∀ i, 0 < weights len c ω i) (hw' : ∀ i, weights len c ω i ≤ 1)
    (hu : Function.Injective u) (hb : ∀ t i, |u t i| ≤ (h i : ℤ))
    (hs : spanCost (weights len c ω) axis (boxes X h) ≤ b₀)
    (pl : Plan (Γ Δ e k l N c) g (movingCap A e C₀ W₀ δ U G R) b₀ ρ)
    (hT : 1 ≤ ρ*T) (hsize : Fintype.card (Col len) ≤ T) (hj : j = ⌊ρ*T⌋₊) :
    let H := movingCap A e C₀ W₀ δ U G R
    let I := sets hw (Γ Δ e k l N c) g H T
    let q := mZero len b (movingLeading e k l N)
    let z := points (grid L J k l b B B' (movingLeading e k l N)) x S s
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      SimCert (fun i => witt p m (ZMod p) (z i))
        (fun i a => (probe j I (factor q T j) (z i) a).map (Int.castRingHom (ZMod p)))
        false (Prod.mk none) ((H+3)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  intro H I q z
  have hp : ∀ᶠ p : ℕ in atTop, ∀ a, (eval (x a) q).natAbs < p :=
    eventually_all.mpr (fun _ => eventually_gt_atTop _)
  have hh : ∀ᶠ p : ℕ in atTop, ∀ i, 2*h i < p :=
    eventually_all.mpr (fun _ => eventually_gt_atTop _)
  filter_upwards [hp, hh, eventually_gt_atTop (20*k), eventually_gt_atTop (20*l),
    eventually_gt_atTop e, eventually_ge_atTop (charThreshold e k l),
    eventually_gt_atTop (Fintype.card Λ)] with p hp hh hk hl he hchar hcard
  intro _
  have hcard' : Fintype.card Λ < Fintype.card (ZMod p) := by rw [ZMod.card]; exact hcard
  have hsep := F.separated hu hb hw hs hh m
  exact sp.decoder ha z (Prod.mk none) (fun i => points_mem i) (F.centers S s hd ht)
    hk hl he hchar hcard' hp hw hw' pl hT hsize hj hsep

end Consecutive.HighLabels
