module

public import Runs.ProjMovingLabels

/-! Pulling the long-interval identity and all contacts to the label space. -/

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

theorem pull_onFive (Q : Five → MvPolynomial σ ℤ) (f : WP Bool (m+1) K) :
    pull p Q (onFive p f) = pull p (coords Q) f := by
  rw [onFive, algHom_waeval]
  exact waeval_congr (fun i => by simp [pull, coords]) _

theorem moving_pull_reach (hM : MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry h F V S g H R)
    (hZ : MovingLabels k l b B B' x y Q F r q Z T)
    (a a' : α) (i : ι × ↥S)
    (hi : waeval (T a) (pull p (coords Q) (g (movingEmbed h i))) ≠ 0) :
    ∃ j, waeval (T a') (pull p (coords Q) (g j)) ≠ 0 := by
  obtain ⟨δ,z,hδ,hz⟩ := hZ.shifts
  rw [← pull_onFive, pull_eval] at hi
  obtain ⟨j,hj⟩ := hM.reach (fun a => readAt Q (T a)) δ z hδ hz a a' i hi
  refine ⟨j, ?_⟩
  rw [← pull_onFive, pull_eval]
  exact hj

variable [CharP K p]

theorem moving_pull_jet (hM : MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry h F V S g H R)
    (hZ : MovingLabels k l b B B' x y Q F r q Z T)
    (z) (hz : z ∈ Z) (i : MovingIndex k l S) :
    Jet z ((p : ℝ)^m/2) (project p m (1 : MvPolynomial σ K) * pull p (coords Q) (g i))
      (project p m (liftPoly K (Q common) ^ b) * pull p Q (H i)) := by
  have hj := (hM.contact i).jet (readAt Q z) (hZ.productX z hz) (hZ.productY z hz)
  have h' := pull_jet (Q:=Q) hj
  change Jet z _ (pull p Q (onFive p (g i)))
    (pull p Q (X (common,0)^(b*p^m) * H i)) at h'
  rw [pull_onFive, map_mul, pull_base_power] at h'
  rw [map_one, one_mul]
  exact h'.mono (half_le_self (pow_nonneg (Nat.cast_nonneg _) _))

theorem moving_pull_relation (hM : MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry h F V S g H R)
    (Q : Five → MvPolynomial σ ℤ) :
    project p m (substitute Q F + substitute Q V) =
      ∑ i, pull p (coords Q) (R i) * pull p (coords Q) (g (movingEmbed h i)) := by
  have h' := congrArg (pull p (coords Q)) hM.relation
  change pull p (coords Q) (project p m (F+V)) = _ at h'
  rw [pull_project, map_add, map_sum] at h'
  simpa only [substitute,map_mul] using h'

variable [DecidableEq σ] {w : σ → ℝ} {v : Five → ℝ} {cr cq : ℝ} {nx ny : ℕ}

theorem moving_input_cost (hM : MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry h F V S g H R)
    (hW : MovingWeights x y Q r q w v rx ry cr cq nx ny)
    (i : MovingIndex k l S) :
    WPBound p w (movingInputCost v dx dy * (p:ℝ)^m) (C₀ * (p:ℝ)^m)
      (pull p (coords Q) (g i)) :=
  ⟨pull_two (hM.inputs i) (hW.v_nonneg (coord false)) (hW.v_nonneg (coord true))
      (hW.code (coord false)) (hW.code (coord true)), pull_energy _ (hM.inputs i).en⟩

theorem moving_contact_cost (hM : MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry h F V S g H R)
    (hW : MovingWeights x y Q r q w v rx ry cr cq nx ny)
    (i : MovingIndex k l S) :
    WPBound p w (movingContactCost k l W₀ v dx dy * (p:ℝ)^m) (W₀ * (p:ℝ)^m)
      (pull p Q (H i)) :=
  ⟨pull_degree ((hM.contact i).deg v hW.v_nonneg) hW.code,
    pull_energy _ (hM.contact i).en⟩

theorem moving_multiplier_cost (hM : MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry h F V S g H R)
    (hW : MovingWeights x y Q r q w v rx ry cr cq nx ny)
    (hL : nx < (L+1)*B) (hJ : ny < (J+1)*B') (i : ι × ↥S) :
    Decomp p w (movingSplitCost B B' e w x y * (p:ℝ)^m) (e * (p:ℝ)^m)
      (fun j : Fin (L+1) × Fin (J+1) =>
        project p m (monomialTable B B' x y j)) (pull p (coords Q) (R i)) :=
  decomp_axes (hM.multipliers i) hW.distinct hW.w_nonneg hW.axes hL hJ

end Consecutive.Detect
