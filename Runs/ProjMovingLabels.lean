module

public import Runs.ProjAxes
public import Runs.WittMoving
public import Runs.DetectOutput

/-! Integer labels and projected divisions for the two moving lengths. -/

@[expose] public section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open Five

variable {σ α : Type} {K : Type} [Field K] {p m b k l B B' L J : ℕ}

def coords (Q : Five → MvPolynomial σ ℤ) (i : Bool) := Q (coord i)

def substitute (Q : Five → MvPolynomial σ ℤ) :
    MvPolynomial Bool K →ₐ[K] MvPolynomial σ K :=
  aeval (fun i => liftPoly K (coords Q i))

def monomialTable (B B' : ℕ) (x y : σ) (i : Fin (L+1) × Fin (J+1)) :
    MvPolynomial σ K :=
  X x ^ (i.1.val * B) * X y ^ (i.2.val * B')

/-- Labels need the two Witt product equations and one scalar equation per
block. Only the targets must avoid the zeros of the projected product. -/
structure MovingLabels (k l b B B' : ℕ) (x y : σ) (Q : Five → MvPolynomial σ ℤ)
    (F : MvPolynomial Bool K) (r q : Fin (L+1) × Fin (J+1) → MvPolynomial σ K)
    [Fact p.Prime] (Z : Set (σ → W p (m+1) K)) (T : α → σ → W p (m+1) K) : Prop where
  mem : ∀ a, T a ∈ Z
  hit : ∀ a, eval (Detect.point (T a)) (liftPoly K (Q common) ^ b * substitute Q F) ≠ 0
  productX : ∀ z ∈ Z, block (inner k) (readAt Q z (coord false)) =
    readAt Q z common * readAt Q z (aux false)
  productY : ∀ z ∈ Z, block (inner l) (readAt Q z (coord true)) =
    readAt Q z common * readAt Q z (aux true)
  table : ∀ z ∈ Z, ∀ i : Fin (L+1) × Fin (J+1),
    eval (Detect.point z) (liftPoly K (Q common) ^ b) *
      eval (Detect.point z) (monomialTable B B' x y i) =
    eval (Detect.point z) (r i) + eval (Detect.point z) (substitute Q F) *
      eval (Detect.point z) (q i)
  shifts : ∃ (δ : α → Bool → ℤ) (z : Bool → W p (m+1) K),
    (∀ a, |δ a false| ≤ (k:ℤ) ∧ |δ a true| ≤ (l:ℤ)) ∧
    ∀ a i, readAt Q (T a) (coord i) = z i + δ a i

/-- Degree budgets for a fixed choice of coordinates. -/
structure MovingWeights [DecidableEq σ] (x y : σ) (Q : Five → MvPolynomial σ ℤ)
    (r q : Fin (L+1) × Fin (J+1) → MvPolynomial σ K) (w : σ → ℝ) (v : Five → ℝ)
    (rx ry cr cq : ℝ) (nx ny : ℕ) : Prop where
  distinct : x ≠ y
  w_nonneg : ∀ i, 0 ≤ w i
  v_nonneg : ∀ i, 0 ≤ v i
  code : ∀ i, Deg w (v i) (Q i)
  axes : AxisCosts (coords Q) x y rx ry nx ny
  remainder : ∀ i, Deg w cr (r i)
  quotient : ∀ i, Deg w cq (q i)

def movingInputCost (v : Five → ℝ) (dx dy : ℝ) :=
  dx * v (coord false) + dy * v (coord true)

def movingContactCost (k l W₀ : ℕ) (v : Five → ℝ) (dx dy : ℝ) :=
  (dx+2*W₀*(outer k).card) * v (coord false) + (dy+2*W₀*(outer l).card) *
    v (coord true) + W₀ * (v common + v (aux false) + v (aux true))

def movingSplitCost (B B' e : ℕ) (w : σ → ℝ) (x y : σ) :=
  B*w x + B'*w y + e*max (w x) (w y)

end Consecutive.Detect
