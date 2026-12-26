module

public import Runs.DecodeCertified
public import Runs.ProjEventually
public import Runs.RankMovingCert

/-!
# Readout certificate for the two growing blocks

The integer rows have already been fixed before taking the limit over
certificate primes. A change of simulation labels can repeat any of the
integer lifts while the distinguished group stays unchanged.
-/

@[expose] public section
noncomputable section

namespace Consecutive.HighLabels

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Detect Consecutive.Final
open Consecutive.Decode Consecutive.IntegerProbe
open Consecutive.IntegerProxy Consecutive.Price.Readout
open NumberField Filter

variable {Q : ProbeParameters} [Fintype Q.Target] [DecidableEq Q.Target]
  {m b T j A k l N C₀ W₀ B B' L J e k₀ θ d : ℕ}
  {len : Entry (Index L J) → ℕ}
  {c : Bool → ℝ} {v : Entry (Index L J) → ℝ}
  {δ U γ Δ g δ₀ ω rs qs R G ρ b₀ : ℝ}
  {X h : Bool → ℕ} {u : Q.Target → Bool → ℤ} {x : Q.Target → Col len → ℤ}

theorem Supply.certified (K : Type) [Field K]
    (sp : Supply δ m A b C₀ W₀ e k₀)
    (ha : Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v)
    (F : Family (grid L J k l b B B' (movingLeading e k l N)) len d X u θ x)
    (S : Finset ℕ) (s : ℕ)
    (idx : Q.I → Option ↥S) (hstar : idx Q.star = none) (hs' : Q.s = m+1)
    (hc : movingCap A e C₀ W₀ δ U G R + 3 ≤ Q.σ.Cstar) (hr : Q.σ.rho ≤ ρ/2)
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
    let y (i : Q.I × Q.Target) := z (idx i.1,i.2)
    Certified T (Rank.Moving.ordinary (P := Q) K j T I q y) (intPoints K y) := by
  intro H I q z y
  let rows (i : Q.I × Q.Target) (a : Bool) := Decode.probe j I (factor q T j) (y i) a
  apply certified_of_integer (P := Q) (z := y) (S := rows) K hs' hc hr
  filter_upwards [sp.eventually_decode ha F S s hd ht hw hw' hu hb hs pl hT hsize hj] with p h
  intro inst
  exact SimCert.pull (@h inst) (fun i : Q.I × Q.Target => (idx i.1,i.2))
    (Prod.mk Q.star) (by intro i; exact Prod.ext hstar rfl)

end Consecutive.HighLabels
