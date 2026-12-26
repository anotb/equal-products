module

public import Runs.LabelPair
public import Runs.LabelAxis

/-! Explicit bounds on the two additive price charges. All factors depend
only on fixed dimensions, separation and the lower bounds on axis costs. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.Price Consecutive.Price.Readout Consecutive.IntegerProxy
open MvPolynomial NumberField OAI.NumberTheory.Transcendence.PolyAction

variable {K σ Z N : Type} {P : ProbeParameters}
  [Field K] [Fintype σ] {Γ g c b ρ δ : ℝ} {m n j k T : ℕ}
  {v : σ → ℝ}

lemma log_nodes {a b d : ℕ} (h : a ≤ b*d) :
    log (a:ℝ) ≤ log (b:ℝ) + log (d:ℝ) := by
  by_cases ha : a = 0
  · rw [ha,Nat.cast_zero,Real.log_zero]
    exact add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hb : 0 < b*d := lt_of_lt_of_le (Nat.pos_of_ne_zero ha) h
  have hd := Nat.pos_of_ne_zero (right_ne_zero_of_mul hb.ne')
  have hb' := Nat.pos_of_ne_zero (left_ne_zero_of_mul hb.ne')
  rw [← Real.log_mul (by positivity) (by positivity),← Nat.cast_mul]
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr h)

def nPair (m n j : ℕ) := 3*(m*(j+1))*(3*(n*(j+1)))

theorem pair_nodes (m n j : ℕ) :
    nPair m n j ≤ m*n*(side j*side j)*1296 := by
  have h := side_bound j
  unfold nPair
  calc
    _ ≤ 3*(m*(12*side j))*(3*(n*(12*side j))) := by gcongr
    _ = _ := by ring

theorem single_nodes (m j : ℕ) :
    3*(m*(j+1)) ≤ m*singleSide j*18 := by
  have h := single_bound j
  calc
    _ ≤ 3*(m*(6*singleSide j)) := by gcongr
    _ = _ := by ring

theorem pair_cost (j : ℕ) (hN : m*n = Nat.card N) :
    log (Nat.card (Fin (nPair m n j))) ≤
    log (Nat.card (N × Fin (side j * side j))) + log 1296 := by
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin,←hN]
  simpa only [Nat.cast_ofNat] using log_nodes (pair_nodes m n j)

theorem single_cost (j : ℕ) (hN : m = Nat.card N) :
    log (Nat.card (Fin (3*(m*(j+1))))) ≤
    log (Nat.card (N × Fin (singleSide j))) + log 18 := by
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin,←hN]
  simpa only [Nat.cast_ofNat] using log_nodes (single_nodes m j)

theorem covers_short (plan : Decode.Plan Γ g c b ρ) (hv : ∀ i, 0 < v i)
    (hT : 1 ≤ ρ*T) (hK : k = ⌊ρ*T⌋₊) (hj : j ≤ k) :
    Decode.Covers (Decode.sets hv Γ g c T false) v (Decode.selectorCost b j) := by
  apply (plan.select hv hT hK false).mono
  have hb := plan.sep_nn
  unfold Decode.selectorCost
  gcongr

def radix (c ρ δ : ℝ) := Decode.width c ρ δ

def basisCost (Z : Type) (c ρ δ : ℝ) (b : ℕ) : ℝ :=
  log (Decode.toll Bool Z (radix c ρ δ) b (2*radix c ρ δ))

lemma radix_pos (plan : Decode.Plan Γ g c b ρ) (hd : 0 < δ) : 0 < radix c ρ δ := by
  have hh := plan.cost_nn
  have hr := plan.rho_pos
  exact Nat.ceil_pos.mpr (by positivity)

abbrev FibreCount (Z : Type) (c ρ δ : ℝ) (b j : ℕ) :=
  Fibres Bool Z (radix c ρ δ) b (radix c ρ δ * (j+1))

theorem basis_charge (Z : Type) [Finite Z] (c ρ δ : ℝ) (b j : ℕ) :
    log (Nat.card (FibreCount Z c ρ δ b j)) ≤
      log (Nat.card (Rest Z j)) + basisCost Z c ρ δ b := by
  refine Decode.fibre_log _ _ _ _ ?_
  rw [mul_comm 2, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem row_rate (plan : Decode.Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (hd : 0 < δ)
    (hj : j = ⌊ρ*T⌋₊ / 2)
    (i : σ) (hi : δ ≤ m * v i) (r : Decode.Row (Decode.sets hv Γ g c T)) :
    r.2.val i < radix c ρ δ * (m*(j+1)) :=
  plan.exponent_lt hΓ hv hd hj r.2.property i hi

theorem other_rate (plan : Decode.Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (hd : 0 < δ)
    (hj : j = ⌊ρ*T⌋₊ / 2)
    (e : Z ↪ σ) (he : ∀ z, δ ≤ v (e z))
    (r : Decode.Row (Decode.sets hv Γ g c T)) (z : Z) :
    r.2.val (e z) < radix c ρ δ * (j+1) := by
  simpa using row_rate (m:=1) plan hΓ hv hd hj (e z) (by simpa using he z) r

end Consecutive.Label
