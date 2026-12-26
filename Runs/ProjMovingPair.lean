module

public import Runs.ProjMovingPull

/-! The two simultaneous representatives on the full set of moving labels. -/

@[expose] public section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open Five

variable {σ α ι K : Type} [Field K] [Fintype ι] {p m b k l B B' L J W₀ C₀ e : ℕ}
  [Fact p.Prime] {o : ι → Bool → ℤ} {h : bounded k l o}
  {x y : σ} {Q : Five → MvPolynomial σ ℤ} {F V : MvPolynomial Bool K}
  {r q : Fin (L+1) × Fin (J+1) → MvPolynomial σ K}
  {Z : Set (σ → W p (m+1) K)} {T : α → σ → W p (m+1) K}
  {S : Indices m} {g : MovingIndex k l S → WP Bool (m+1) K}
  {H : MovingIndex k l S → WP Five (m+1) K} {R : ι × ↥S → WP Bool (m+1) K}
  {dx dy rx ry : ℝ}


variable [CharP K p] [Fintype α] [Fintype K] [DecidableEq σ]
  {w : σ → ℝ} {v : Five → ℝ} {cr cq ct cV : ℝ} {nx ny : ℕ}

/-- Two representatives for long intervals, including contact, exact
divisibility and common nonvanishing at all targets. -/
theorem moving_pair (hM : MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry h F V S g H R)
    (hZ : MovingLabels k l b B B' x y Q F r q Z T)
    (hW : MovingWeights x y Q r q w v rx ry cr cq nx ny)
    (hL : nx < (L+1)*B) (hJ : ny < (J+1)*B')
    (hcard : Fintype.card α < Fintype.card K)
    (ht : Deg w ct (substitute Q F)) (hv : Deg w cV (substitute Q V)) :
    ∃ a b' : WP σ (m+1) K,
      Pair w Z T (liftPoly K (Q common)^b * substitute Q F)
        (leftCost 0 (b*v common) ct cV (movingSplitCost B B' e w x y+cr) (movingInputCost v dx dy))
        (rightCost 0 (b*v common) ct (movingSplitCost B B' e w x y+cq) (movingContactCost k l W₀ v dx dy))
        (leftCost 0 0 0 0 e C₀) (rightCost 0 0 0 e W₀) a b' := by
  refine projected_pair (J:=1) (movingEmbed h) T hZ.mem (by simp) hZ.hit hcard
    (moving_pull_reach hM hZ) (moving_pull_relation hM Q) (moving_pull_jet hM hZ)
    hZ.table (moving_multiplier_cost hM hW hL hJ)
    (Deg.one le_rfl) ?_ ht hv (moving_input_cost hM hW)
    (moving_contact_cost hM hW) hW.remainder hW.quotient
  exact ((hW.code common).map (Int.castRingHom K)).pow b

end Consecutive.Detect
