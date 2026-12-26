module

public import Runs.DetectFixedPull

/-!
# Fixed-length grid data after the six entries have been decoded
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Elim Five Six
open scoped Polynomial

abbrev Grid (L J : ℕ) := Fin (L+1) × Fin (J+1)

variable {σ K : Type} [Field K] {p m k l z b C₀ W₀ D e n L J : ℕ}

def xWt (v : Six → ℝ) := v (five (coord false))
def yWt (v : Six → ℝ) := v (five (coord true))
def dWt (v : Six → ℝ) := v (five common)

/-- Ordinary weighted costs of the leading product and error. -/
def leadingCost (v : Six → ℝ) (n z : ℕ) := n * xWt v + z * yWt v
def errorCost (v : Six → ℝ) (k n z : ℕ) :=
  max (↑(n-k : ℕ)*xWt v + z*yWt v) (n*xWt v + ↑(z-1 : ℕ)*yWt v)

def inputCost (v : Six → ℝ) (dx dy : ℝ) := dx * xWt v + dy * yWt v

def contactCost (v : Six → ℝ) (dx dy : ℝ) (k l m W₀ : ℕ) :=
  inputCost v (dx+2*W₀*(outer k).card) (dy+2*W₀*(positive l).card) +
    W₀ * (dWt v + v (five (aux false)) + v (five (aux true))) + denExp m W₀ * v unit

def residualCost (wx wθ ω : ℝ) (Bx Bθ z e : ℕ) :=
  Bx*wx + Bθ*wθ + ↑(z+z : ℕ)*ω + e*max wx wθ

/-- A coordinate code for five entries and a shared unit, with raw X and
a single radix for the digits. The table entries have uniform costs
rs and qs over the entire rectangle. -/
structure FixedCode {ny : ℕ} (Q : Six → MvPolynomial σ ℤ)
    (r q : Grid L J → MvPolynomial σ ℤ) (x θ : σ) (y : Fin ny → σ)
    (v : Six → ℝ) (w : σ → ℝ) (ω rs qs : ℝ) : Prop where
  hx : xy Q false = X x
  hy : xy Q true = digits θ y
  diff : x ≠ θ
  digits_ne : ∀ i, y i ≠ x ∧ y i ≠ θ
  v_nonneg : ∀ i, 0 ≤ v i
  w_nonneg : ∀ i, 0 ≤ w i
  ω_nonneg : 0 ≤ ω
  digits_small : ∀ i, w (y i) ≤ ω
  coord : ∀ i, Deg w (v i) (Q i)
  rem : ∀ i, Deg w rs (r i)
  quot : ∀ i, Deg w qs (q i)

variable [Fact p.Prime]

/-- Ordinary table, evaluated in the residue field. The z argument is the
full tuple of Witt vectors. -/
def FixedTable (Q : Six → MvPolynomial σ ℤ) (r q : Grid L J → MvPolynomial σ ℤ)
    (x θ : σ) (B n z b Bx Bθ : ℕ) (u : σ → W p (m+1) K) : Prop :=
  ∀ i, eval (point u) (divPower K Q b) * eval (point u) (binomTable K B Bx Bθ x θ i) =
    eval (point u) (liftPoly K (r i)) +
      eval (point u) (leadingTerm Q (scaledT K B n) z) * eval (point u) (liftPoly K (q i))

/-- The product identity after passing from the two projected coordinates
to the common code. -/
theorem fixed_identity [CharP K p] {dx dy : ℝ} {hz : z ≤ k}
    {κ : Bool → W p (m+1) K} {t : K[X]} {S : Indices m}
    {g : FixedIndex k S → WP Bool (m+1) K} {M : FixedIndex k S → WP Six (m+1) K}
    {R : ShortIndex k z S → WP Bool (m+1) K} {V : MvPolynomial Bool K}
    (h : FixedSystem b C₀ W₀ D e n l dx dy hz κ t S g M R V)
    (Q : Six → MvPolynomial σ ℤ) :
    project p m (leadingTerm Q t z + xySub Q V) =
      ∑ i, pull p (xy Q) (R i) * pull p (xy Q) (g (embed hz i)) := by
  rw [leadingTerm, ← map_add, ← pull_two_bases, h.relation, map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_mul ..

theorem fixed_reach {α : Type} {dx dy : ℝ} {hz : z ≤ k}
    {κ : Bool → W p (m+1) K} {t : K[X]} {S : Indices m}
    {g : FixedIndex k S → WP Bool (m+1) K} {M : FixedIndex k S → WP Six (m+1) K}
    {R : ShortIndex k z S → WP Bool (m+1) K} {V : MvPolynomial Bool K}
    (h : FixedSystem b C₀ W₀ D e n l dx dy hz κ t S g M R V)
    {Q : Six → MvPolynomial σ ℤ} {x₀ y₀ B b₀ : ℕ}
    {T : α → σ → W p (m+1) K} {δ : α → ℤ}
    (hT : ∀ a, readAt Q (T a) = target p m K x₀ y₀ k l b₀ B (δ a))
    (hx : 3*k+1 ≤ x₀) (hδ : ∀ a, -(k:ℤ) ≤ δ a ∧ δ a ≤ k) :
    ∀ a b i, waeval (T a) (pull p (xy Q) (g (embed hz i))) ≠ 0 →
        ∃ j, waeval (T b) (pull p (xy Q) (g j)) ≠ 0 := by
  simp_rw [pull_six_eval]
  refine h.reach (fun a => readAt Q (T a)) δ x₀ y₀ hδ ?_ ?_
  · intro a
    rw [hT, target_X (hδ a).1 (by omega)]
  · intro a
    rw [hT, target_Y]

end Consecutive.Detect
