module

public import Runs.DetectTargets
public import Runs.FinalCostPair

/-!
# The fixed detector before choosing a certificate prime

A setup specifies the integer code and all its weights. The parameters
obtained from the packet construction depend only on the fixed length.
The same setup is used for every sufficiently large prime and every
finite family of admissible auxiliary labels.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Realize Consecutive.Final

variable {L J : ℕ}

/-- Finite arithmetic, table size and cost assumptions. No bound depends
on the entries of a helper label. -/
structure FixedSetup (P : Params) (m A C₀ W₀ N : ℕ) (len : Entry L J → ℕ)
    (wx wy ω Δ g rs qs R : ℝ) : Prop where
  packets : FixedParameters P.l m A P.b C₀ W₀ P.m
  adm : Admissible P
  large : 51 ≤ P.k
  degree : P.m ≤ P.k
  leading : (P.m+1)*(P.k*P.m)+P.k ≤ P.n
  tableX : P.n+P.k+P.m*(P.k*P.m)+P.k*P.m < (L+1)*P.Bx
  tableθ : (P.m+P.m)*(len .Y-1) < (J+1)*P.Bθ
  rem : ∀ i, len (.rem i) * ω ≤ rs
  quot : ∀ i, len (.quo i) * ω ≤ qs
  budget : FixedBudget A P.b P.k P.l P.n N P.m m W₀ P.Bx P.Bθ
    (rawWeight len wx ω) wx ω wy ω Δ g rs qs R

/-- An explicit sufficient lower threshold for the certificate prime. -/
def primeFloor (P : Params) (L card : ℕ) :=
  20*P.k + P.l + P.k*P.m + (P.x+P.k+P.n) + P.y + P.B₀ + L*P.Bx + card

def fixedΓ (P : Params) (wx wy Δ : ℝ) := Δ+(P.n*wx+P.m*wy)
def fixedC (P : Params) (A C₀ W₀ N : ℕ) (R : ℝ) :=
  fixedCap A P.b P.l N P.m C₀ W₀ R

/-- The ordinary multiplier of a coded instance. -/
def ordinaryMultiplier (K : Type) [Field K] (P : Params) (len : Entry L J → ℕ) :=
  Fibre.multiplier K (.x : Slot len) P.B₀ P.n P.b P.m (digitPoly len .D) (digitPoly len .Y)

namespace FixedSetup

variable {P : Params} {m A C₀ W₀ N : ℕ} {len : Entry L J → ℕ}
  {wx wy ω Δ g rs qs R : ℝ} (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
include h

theorem x_pos : 0 < wx := by
  have hx := h.budget.xlower
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by linarith [h.budget.saving]) hx)
    (Nat.cast_nonneg _)

theorem ω_pos : 0 < ω := h.x_pos.trans_le h.budget.xsmall

theorem ω_le : ω ≤ 1 := by
  have hd : 1 ≤ 6*((denExp m W₀ : ℝ) + P.b + P.m + 1) := by
    linarith [Nat.cast_nonneg (α:=ℝ) (denExp m W₀),
      Nat.cast_nonneg (α:=ℝ) P.b, Nat.cast_nonneg (α:=ℝ) P.m]
  linarith [mul_le_mul_of_nonneg_right hd h.ω_pos.le, h.budget.precision, h.budget.small]

theorem slot_pos (i : Slot len) : 0 < slotWeight len wx ω i := by
  cases i <;> first | exact h.x_pos | exact h.ω_pos

theorem slot_le (i : Slot len) : slotWeight len wx ω i ≤ 1 := by
  cases i <;> first | exact h.budget.xsmall.trans h.ω_le | exact h.ω_le

theorem cost_le : fixedΓ P wx wy Δ + g ≤ fixedC P A C₀ W₀ N R := by
  have hr := h.budget.rangeNonneg
  have hu : 0 ≤ 2*A + 42*W₀ + 2*W₀*P.l + 3*W₀*R + 1 := by positivity
  have hv := h.budget.gamma
  unfold fixedΓ fixedC fixedCap cap
  linarith only [hu,hv,h.budget.small,hr, Nat.cast_nonneg (α:=ℝ) P.m,
    Nat.cast_nonneg (α:=ℝ) C₀, Nat.cast_nonneg (α:=ℝ) W₀]

theorem gamma_low : 0 ≤ fixedΓ P wx wy Δ - 8*g := by
  have hy := h.budget.ylower
  have hy' : 0 ≤ wy := by linarith [h.budget.saving]
  have hA : (100 : ℝ) ≤ A := by exact_mod_cast h.budget.size
  unfold fixedΓ
  linarith only [hA,h.budget.dlower,h.budget.small,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.n) h.x_pos.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.m) hy']

end FixedSetup

end Consecutive.Detect
