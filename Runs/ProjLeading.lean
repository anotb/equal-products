module

public import Runs.ProjMovingSystem

/-!
# The high-pair detector

For fixed labels satisfying the arithmetic equations and target
conditions, this constructs the two representatives with no polynomial,
elimination, contact or decomposition assumptions beyond those equations.
-/

@[expose] public section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open Consecutive.Elim Five

variable {σ α K : Type} [Field K] [DecidableEq σ] [Fintype α] [Fintype K]
  {A k l U p m b C₀ W₀ B B' L J : ℕ} [Fact p.Prime] [CharP K p]
  {w : σ → ℝ} {v : Five → ℝ} {dx dy cr cq δ : ℝ}
  {x y : σ} {Q : Five → MvPolynomial σ ℤ}
  {r q : Fin (L+1) × Fin (J+1) → MvPolynomial σ K}
  {Z : Set (σ → W p (m+1) K)} {T : α → σ → W p (m+1) K}

def leadingLeft (A k l U b B B' : ℕ) (w : σ → ℝ) (v : Five → ℝ) (x y : σ)
    (dx dy cr δ : ℝ) :=
  let τ := movingLeadingCost A k l U (v (coord false)) (v (coord true))
  leftCost 0 (b*v common) τ (τ-δ) (movingSplitCost B B' A w x y+cr)
    (movingInputCost v dx dy)

def leadingRight (A k l U b W₀ B B' : ℕ) (w : σ → ℝ) (v : Five → ℝ) (x y : σ)
    (dx dy cq : ℝ) :=
  let τ := movingLeadingCost A k l U (v (coord false)) (v (coord true))
  rightCost 0 (b*v common) τ (movingSplitCost B B' A w x y+cq)
    (movingContactCost k l W₀ v dx dy)

theorem leading_pair {f : WP Bool (m+1) K} {P : MvPolynomial Bool K}
    (hf : Packet p b C₀ W₀ (k*A) (l*A) A dx dy (outer k) (outer l) f P)
    (hA : 1 ≤ A) (hk : A < k) (hl : A < l) (hU : 2*A*A+A+1 ≤ U)
    (hchar : charThreshold A k l ≤ p)
    (hZ : MovingLabels k l b B B' x y Q (liftPoly K (movingLeading A k l U)) r q Z T)
    (hW : MovingWeights x y Q r q w v (↑(coeffX A U*k : ℕ)) (↑(coeffY A U*l : ℕ))
      cr cq (coeffX A U*k) (coeffY A U*l))
    (hL : coeffX A U*k < (L+1)*B) (hJ : coeffY A U*l < (J+1)*B')
    (hcard : Fintype.card α < Fintype.card K)
    (hδ : 0 ≤ δ) (hx : δ ≤ k*v (coord false)) (hy : δ ≤ l*v (coord true)) :
    ∃ a b' : WP σ (m+1) K,
      Pair w Z T (liftPoly K (Q common)^b * substitute Q (liftPoly K (movingLeading A k l U)))
        (leadingLeft A k l U b B B' w v x y dx dy cr δ)
        (leadingRight A k l U b W₀ B B' w v x y dx dy cq)
        (leftCost 0 0 0 0 A C₀) (rightCost 0 0 0 A W₀) a b' := by
  obtain ⟨V,S,g,H,R,hM,hD⟩ := leading_system hf hA hk hl hU hchar
  obtain ⟨ht,hv⟩ := hD _ _ _ (hW.v_nonneg (coord false)) (hW.v_nonneg (coord true))
    hδ hx hy
  have he (j : Bool) : Deg w (if j then v (coord true) else v (coord false))
      (liftPoly K (coords Q j)) := by
    cases j
    · exact (hW.code _).map _
    · exact (hW.code _).map _
  exact moving_pair hM hZ hW hL hJ hcard (ht.aeval he) (hv.aeval he)

end Consecutive.Detect
