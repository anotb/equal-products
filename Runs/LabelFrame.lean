module

public import Runs.LabelHighPanel
public import Runs.HighLabelsFrameBound
public import Runs.TransportHigh
public import Runs.PriceGrid

/-! Simultaneous rectangularity in the transport format and the
uniform lower bound on per-axis costs. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.HighLabels Consecutive.Elim Consecutive.Elim.Plan
open Consecutive.IntegerProxy.PrimeTransport

variable {U γ M ω E H : ℝ} {x k y l : ℕ} {P : Plan U γ} {S : Finset ℕ}
  {z : Rectangle (P.widths k l) → HighLabels.Col (P.Digits x k y l M ω) → ℤ}
  {R : Tuning (HighLabels.Col (P.Digits x k y l M ω))}

theorem frame_panel (K : Type) [Field K] [CharZero K] (F : P.Labels x k y l M ω z)
    (b : R.Band H S) (hd : ∀ ℓ ∈ S, ¬ ℓ ∣ gcdNat x k y l)
    (hw : ∀ ℓ ∈ S, ∀ i, 2 * P.widths k l i < ℓ) :
    ∀ i, (highPair (P.Digits x k y l M ω)).Panel
      (Price.Grid.points (P := b.params (Rectangle (P.widths k l))) K
        (points (P.table k l) z S R.s) i)
      (2 * P.widths k l false + 1) (2 * P.widths k l true + 1) :=
  highPanel K F (offset_injective _) (offset_bound _)
    (fun ℓ hℓ => ⟨b.prime _ hℓ,hd ℓ hℓ,hw ℓ hℓ⟩) (by have := R.s_lo; omega)

def floorWeight (P : Plan U γ) (ω : ℝ) := min ω (U⁻¹ / P.H)

theorem cost_one {H : ℕ} (hH : 0 < H) {w : ℝ} (hw : 0 ≤ w)
    (h : U⁻¹ ≤ k * w) :
    U⁻¹ / H ≤ ↑(2*(k/H)+1 : ℕ)*w := by
  rw [div_le_iff₀ (by positivity),mul_right_comm,←Nat.cast_mul]
  have hl : k < (k/H+1)*H := (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self _)
  exact h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hl.le.trans (Nat.mul_le_mul_right _ (by omega)))) hw)

theorem frame_weight (h : Frame P x k y l M ω E) :
    let p := highPair (P.Digits x k y l M ω)
    let w := weights (P.Digits x k y l M ω) (axisCost x y M) ω
    let m := 2 * P.widths k l false + 1
    let n := 2 * P.widths k l true + 1
    0 < floorWeight P ω ∧ floorWeight P ω ≤ m * w p.i ∧
    floorWeight P ω ≤ n * w p.j ∧ (∀ z, floorWeight P ω ≤ w (p.e z)) ∧
    m * w p.i + n * w p.j ≤ 6 * U := by
  intro p w m n
  refine ⟨lt_min h.digits (div_pos (inv_pos.mpr P.U_pos) (Nat.cast_pos.mpr P.grid_pos)),
    (min_le_right ..).trans (cost_one P.grid_pos (h.axis false).1.le h.lowerX),
    (min_le_right ..).trans (cost_one P.grid_pos (h.axis true).1.le h.lowerY),
    fun _ => min_le_left .., ?_⟩
  have hs := h.axes_cost
  rw [IntegerProbe.spanCost, boxes_card, boxes_card] at hs
  exact hs

theorem frame_card (P : Plan U γ) (k l : ℕ) :
    (2 * P.widths k l false + 1)*(2 * P.widths k l true + 1) =
    Fintype.card (Rectangle (P.widths k l)) := by
  simp [Rectangle]

end Consecutive.Label
