module

public import Runs.ProjLeading
public import Runs.HighLabelsMoving
public import Runs.FinalCostTwo

/-!
# The detector certificate for arbitrary integer labels

The uniform parameters are chosen first, followed by the lengths and
the complete set of integer labels. Only then is the field chosen.
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open Consecutive.Detect Consecutive.Final

variable {α K : Type} [Field K]
  {A k l N p m b C₀ W₀ B B' L J e k₀ : ℕ}
  {len : Entry (Index L J) → ℕ}
  {c : Bool → ℝ} {v : Entry (Index L J) → ℝ}
  {δ U γ Δ g δ₀ ω rs qs R G : ℝ}
  {S : Set (Col len → ℤ)} {T : α → Col len → ℤ}

/-- Uniform existence of grid witnesses in the two growing lengths. -/
structure Supply (δ : ℝ) (m A b C₀ W₀ e k₀ : ℕ) : Prop where
  slots : 0 < m
  large : 100 ≤ A
  power : 2*b = A
  energy : 0 < C₀
  cap : 0 < e
  start : 0 < k₀
  packet : ∀ {k l : ℕ}, k₀ ≤ k → k₀ ≤ l →
    ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p],
      20*k < p → 20*l < p → e < p →
      ∃ (f : WP Bool (m+1) K) (P : MvPolynomial Bool K),
        Packet p b C₀ W₀ (k*e) (l*e) e (δ*k*A) (δ*l*A) (outer k) (outer l) f P

theorem supply_large (hδ : 0 < δ) :
    ∃ m A b C₀ W₀ e k₀, 10^6 ≤ m ∧ Supply δ m A b C₀ W₀ e k₀ := by
  obtain ⟨m,A,b,C₀,W₀,e,k₀,h1,h2,h3,h4,h5,_,h6,h7⟩ := moving_packet_large hδ
  exact ⟨m,A,b,C₀,W₀,e,k₀,h1,(show 0 < 10^6 by norm_num).trans_le h1,h2,h3,h4,h5,h6,h7⟩

theorem supply (hδ : 0 < δ) : ∃ m A b C₀ W₀ e k₀, Supply δ m A b C₀ W₀ e k₀ := by
  obtain ⟨m,A,b,C₀,W₀,e,k₀,h1,h2,h3,h4,h5,_,h6,h7⟩ := moving_packet hδ
  exact ⟨m,A,b,C₀,W₀,e,k₀,h1,h2,h3,h4,h5,h6,h7⟩

/-- Integer identities and the rectangle of shifted targets. -/
structure IntegerCenters (k l b B B' e N : ℕ) (len : Entry (Index L J) → ℕ)
    (S : Set (Col len → ℤ)) (T : α → Col len → ℤ) : Prop where
  mem : ∀ a, T a ∈ S
  valid : ∀ z ∈ S, (grid L J k l b B B' (movingLeading e k l N)).Valid (HighLabels.raw z) (readAll z)
  nonzero : ∀ a, eval (T a) (mZero len b (movingLeading e k l N)) ≠ 0
  shifts : ∃ (u : α → Bool → ℤ) (z : Bool → ℤ),
    (∀ a, |u a false| ≤ (k:ℤ) ∧ |u a true| ≤ (l:ℤ)) ∧
    ∀ a i, HighLabels.raw (T a) i = z i + u a i

/-- The real and integer bounds containing no characteristic-dependent data. -/
structure Admissible (δ U γ Δ g δ₀ ω rs qs R G : ℝ) (A b W₀ e k₀ k l N B B' : ℕ)
    (len : Entry (Index L J) → ℕ) (c : Bool → ℝ) (v : Entry (Index L J) → ℝ) : Prop where
  largeX : k₀ ≤ k
  largeY : k₀ ≤ l
  longX : e < k
  longY : e < l
  length : 2*e*e+e+1 ≤ N
  tableX : coeffX e N*k < (L+1)*B
  tableY : coeffY e N*l < (J+1)*B'
  radix : 0 ≤ ω
  encoded : ∀ i, len i * ω ≤ v i
  rem : ∀ i, v (remSlot i) ≤ rs
  quo : ∀ i, v (quoSlot i) ≤ qs
  lowerX : δ₀ ≤ k*c false
  lowerY : δ₀ ≤ l*c true
  budget : MovingBudget A b k l e W₀ B B' (fiveCosts c v) (c false) (c true)
    δ U γ Δ (movingLeadingCost e k l N (c false) (c true)) g δ₀ ω rs qs R G


variable [Fintype α] [Fintype K] [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem Supply.realize (h : Supply δ m A b C₀ W₀ e k₀)
    (ha : Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v)
    (hc : IntegerCenters k l b B B' e N len S T)
    (hk : 20*k < p) (hl : 20*l < p) (he : e < p)
    (hchar : charThreshold e k l ≤ p) (hcard : Fintype.card α < Fintype.card K)
    (hp : ∀ a, (eval (T a) (mZero len b (movingLeading e k l N))).natAbs < p) :
    let τ := movingLeadingCost e k l N (c false) (c true)
    let H := movingCap A e C₀ W₀ δ U G R
    1 ≤ H ∧ Δ+τ ≤ H ∧ b*v divSlot+τ ≤ Δ+τ+g ∧
      ∃ F J', Pair (weights len c ω) (witt p m K '' S) (fun a => witt p m K (T a))
        (liftPoly K (mZero len b (movingLeading e k l N))) (Δ+τ-8*g) H H H F J' := by
  obtain ⟨f,P,hf⟩ := h.packet (K:=K) ha.largeX ha.largeY hk hl he
  obtain ⟨u,z,hd,hs⟩ := hc.shifts
  have hz := movingLabels (m:=m) (K:=K) hc.mem hc.valid hc.nonzero hp u z hd hs
  have hw := movingWeights K v (c:=c) (fun i => ha.budget.nonneg (.coord i))
    ha.radix ha.encoded ha.rem ha.quo
    (le_refl ((coeffX e N*k:ℕ):ℝ)) (le_refl ((coeffY e N*l:ℕ):ℝ))
  have hδ : 0 ≤ δ₀ :=
    le_trans (mul_nonneg (by norm_num) ha.budget.saving.le) ha.budget.drop
  have hp' := leading_pair hf h.cap ha.longX ha.longY ha.length hchar hz hw
    ha.tableX ha.tableY hcard hδ ha.lowerX ha.lowerY
  rw [← lift_mZero] at hp'
  exact ha.budget.output (C:=C₀) hp'

end Consecutive.HighLabels
