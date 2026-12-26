module

public import Runs.ProjCertificate

/-! Integral degree and norm bounds for the high leading product. -/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Detect Consecutive.Final Consecutive.Elim

variable {α K : Type} [Field K]
  {A k l N p m b C₀ W₀ B B' L J e k₀ : ℕ}
  {len : Entry (Index L J) → ℕ}
  {c : Bool → ℝ} {v : Entry (Index L J) → ℝ}
  {δ U γ Δ g δ₀ ω rs qs R G : ℝ}

theorem direction_deg (c : Bool → ℝ) (ν : Direction e k l) :
    Deg c (ν.cost (c false) (c true)) (directionForm ν) := by
  unfold Direction.cost directionForm linear
  split
  next h =>
    rw [h, map_zero, zero_mul, zero_add]
    exact Deg.C_mul (Deg.X le_rfl) _
  split
  next h =>
    rw [h, map_zero, zero_mul, add_zero]
    exact Deg.C_mul (Deg.X le_rfl) _
  exact Deg.add (Deg.C_mul (Deg.X (le_max_left ..)) _) (Deg.C_mul (Deg.X (le_max_right ..)) _)

theorem leading_deg (hc : ∀ i, 0 ≤ c i) :
    Deg c (movingLeadingCost e k l N (c false) (c true)) (movingLeading e k l N) := by
  refine Deg.prod (fun ν _ => ?_)
  have h (j : ℕ) := (direction_deg c ν).add
    (Deg.C (r := (1 + (j:ℤ))) (ν.cost_nonneg (hc _) (hc _)))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Deg.prod (s:=Finset.range (lengths N ν))
      (d:=fun _ => ν.cost (c false) (c true)) (fun j _ => h j)

theorem leading_mZero_degree (hc : ∀ i, 0 ≤ c i) (hω : 0 ≤ ω)
    (hd : len divSlot * ω ≤ v divSlot) :
    Deg (weights len c ω) (b*v divSlot + movingLeadingCost e k l N (c false) (c true))
      (mZero len b (movingLeading e k l N)) :=
  ((readPoly_degree hω divSlot).mono hd |>.pow _).mul ((leading_deg hc).rename fun _ => le_rfl)

theorem Admissible.gamma_le_cap
    (ha : Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v) (C : ℕ) :
    Δ + movingLeadingCost e k l N (c false) (c true) + g ≤ movingCap A e C W₀ δ U G R := by
  have h := ha.budget
  have h1 := h.rangeNonneg
  have h2 := h.boundNonneg
  have h3 := h.degree
  have h4 : 0 ≤ 2*δ*A*U + 84*(W₀:ℝ)*U + 3*W₀*R := by positivity
  unfold movingCap Final.cap
  linarith only [h.bound, h.small, h4, h1, Nat.cast_nonneg (α:=ℝ) e,
    Nat.cast_nonneg (α:=ℝ) C, Nat.cast_nonneg (α:=ℝ) W₀]

theorem Admissible.degree
    (ha : Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v) :
    Deg (weights len c ω) (Δ + movingLeadingCost e k l N (c false) (c true) + g)
      (mZero len b (movingLeading e k l N)) := by
  have hc : ∀ i, 0 ≤ c i := fun i => ha.budget.nonneg (.coord i)
  refine (leading_mZero_degree hc ha.radix (ha.encoded divSlot)).mono ?_
  have hd : b * v divSlot ≤ Δ + 3*b*ω := ha.budget.encoded
  linarith only [hd,ha.budget.precision,ha.budget.saving]

end Consecutive.HighLabels
