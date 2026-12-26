module

public import Runs.DetectFixedPair
public import Runs.FinalCostCap
public import Runs.FinalCostFixed

/-! # The fixed detector at uniformly bounded cost -/

@[expose] public section
noncomputable section

namespace Consecutive.Final

open Detect WittGrid Five Six OAI.NumberTheory.ABC.Witt

/-- A choice of the fixed cap, depending on the height allowance R
of the encoded entries and the coefficient N of the leading degree. -/
def fixedCap (A b l N z C W : ℕ) (R : ℝ) : ℝ :=
  cap (2*b + N + (z : ℝ)) (R+4)
    (2*A + 42*W + 2*W*l + 3*W*R + 1) z C W

/-- Normalized inequalities needed at an individual target grid.
The parameters u and Y are the costs before encoding. -/
structure FixedBudget (A b k l n N z m W Bx Bθ : ℕ)
    (v : Six → ℝ) (wx wθ wy ω Δ g rs qs R : ℝ) : Prop where
  size : 100 ≤ A
  pos : 0 < k
  length : k ≤ n
  upper : n ≤ N*k
  degree : 1 ≤ z
  saving : 0 < g
  small : g ≤ 1/64
  precision : 6*((denExp m W : ℝ) + b + z + 1)*ω ≤ g
  x : xWt v = wx
  xsmall : wx ≤ ω
  tsmall : wθ ≤ ω
  unit : v .unit ≤ ω
  xlower : 32*g ≤ k*wx
  xupper : k*wx ≤ 1
  ylower : 32*g ≤ wy
  yupper : wy ≤ 1
  y : yWt v ≤ wy+3*ω
  ysmall : yWt v ≤ 0.35
  d : b * dWt v ≤ Δ + 3*b*ω
  dlower : (A : ℝ)/2 ≤ Δ
  dupper : Δ ≤ 2*b
  r : rs ≤ n*wx + z*wy + 3*ω
  xb : Bx*wx ≤ g
  tb : Bθ*wθ ≤ g
  nonneg : ∀ i, 0 ≤ v i
  rangeNonneg : 0 ≤ R
  boundD : dWt v ≤ R
  boundR : v (.five (.aux false)) ≤ R
  boundS : v (.five (.aux true)) ≤ R
  boundQ : qs ≤ R

variable {A b k l n N z m W Bx Bθ C : ℕ}
  {v : Six → ℝ} {wx wθ wy ω Δ g rs qs R : ℝ}

namespace FixedBudget

variable (h : FixedBudget A b k l n N z m W Bx Bθ v wx wθ wy ω Δ g rs qs R)
include h

theorem left :
    Window g (Δ+(n*wx+z*wy)) (denExp m W*v .unit) (b*dWt v)
      (leadingCost v n z) (errorCost v k n z)
      (residualCost wx wθ ω Bx Bθ z z+rs)
      (inputCost v (0.03*k*A) (1.20*A)) := by
  unfold leadingCost errorCost inputCost
  rw [h.x]
  have hnonneg : 0 ≤ wx := h.x ▸ h.nonneg (.five (.coord false))
  exact fixed_window h.size h.length h.degree h.saving h.small h.precision
    hnonneg h.xsmall h.tsmall h.unit h.xlower h.xupper h.ylower h.y h.ysmall
    h.d h.dlower h.r h.xb h.tb

theorem losses :
    denExp m W * v .unit ≤ g ∧
    residualCost wx wθ ω Bx Bθ z z + qs ≤ R + 4 := by
  have hx : 0 ≤ wx := by rw [← h.x]; exact h.nonneg _
  have ho := hx.trans h.xsmall
  have hm := mul_nonneg (Nat.cast_nonneg (denExp m W)) ho
  have hb := mul_nonneg (Nat.cast_nonneg b) ho
  have hz := mul_nonneg (Nat.cast_nonneg z) ho
  have h₁ := mul_le_mul_of_nonneg_left h.unit (Nat.cast_nonneg (denExp m W))
  have h₂ := mul_le_mul_of_nonneg_left (max_le h.xsmall h.tsmall) (Nat.cast_nonneg z)
  unfold residualCost
  rw [Nat.cast_add]
  exact ⟨by linarith only [h.precision, h₁, hm, hb, hz, ho],
    by linarith only [h.precision, h₂, hm, hb, hz, ho, h.xb, h.tb, h.boundQ, h.small]⟩

theorem gamma : Δ+(n*wx+z*wy) ≤ 2*b + N + (z : ℝ) := by
  have hx : 0 ≤ wx := by rw [← h.x]; exact h.nonneg _
  have hn : (n : ℝ) ≤ N*(k : ℝ) := by exact_mod_cast h.upper
  linarith only [h.dupper, mul_le_mul_of_nonneg_right hn hx,
    mul_le_mul_of_nonneg_left h.xupper (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left h.yupper (Nat.cast_nonneg z)]

theorem contact :
    contactCost v (0.03*k*A) (1.20*A) k l m W ≤
      2*A + 42*W + 2*W*l + 3*W*R + 1 := by
  have hx : 0 ≤ wx := by rw [← h.x]; exact h.nonneg _
  have ho : (↑(outer k).card : ℝ) ≤ 21*k := by exact_mod_cast outer_le h.pos
  have ho' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ho hx) (Nat.cast_nonneg W)
  have hY : yWt v ≤ 1 := by linarith only [h.ysmall]
  unfold contactCost inputCost
  rw [h.x, positive_card]
  linarith only [ho',h.losses.1,h.small,
    mul_le_mul_of_nonneg_left h.xupper (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_left h.xupper (Nat.cast_nonneg A),
    mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg A),
    mul_le_mul_of_nonneg_left hY (show 0 ≤ (W : ℝ) * l by positivity),
    mul_le_mul_of_nonneg_left h.boundD (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_left h.boundR (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_left h.boundS (Nat.cast_nonneg W),
    Nat.cast_nonneg (α := ℝ) A]

theorem capped (C : ℕ) :
    Capped g (Δ+(n*wx+z*wy)) (denExp m W*v .unit) (b*dWt v)
      (leadingCost v n z) (errorCost v k n z) (residualCost wx wθ ω Bx Bθ z z+rs)
      (residualCost wx wθ ω Bx Bθ z z+qs) (inputCost v (0.03*k*A) (1.20*A))
      (contactCost v (0.03*k*A) (1.20*A) k l m W) z C W (fixedCap A b l N z C W R) := by
  have hR := h.rangeNonneg
  exact h.left.capped h.saving.le (by linarith only [h.small]) h.losses.1
    (by positivity) h.gamma (by positivity) h.losses.2 (by positivity) h.contact
    (Nat.cast_nonneg z) (Nat.cast_nonneg C) (Nat.cast_nonneg W)

end FixedBudget


/-- Convert the bound delivered by the fixed polynomial system to
a cap independent of ω, leaving the saving explicit. -/
theorem FixedBudget.output {α σ K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    {w : σ → ℝ} {S : Set (σ → OAI.NumberTheory.ABC.Witt.W p (m+1) K)}
    {T : α → σ → OAI.NumberTheory.ABC.Witt.W p (m+1) K}
    {m₀ : MvPolynomial σ K}
    (h : FixedBudget A b k l n N z m W Bx Bθ v wx wθ wy ω Δ g rs qs R)
    (hdet : Deg w (b*dWt v + leadingCost v n z) m₀ ∧ ∃ F G, Pair w S T m₀
      (leftCost (denExp m W * v .unit) (b*dWt v)
        (leadingCost v n z) (errorCost v k n z)
        (residualCost wx wθ ω Bx Bθ z z+rs) (inputCost v (0.03*k*A) (1.20*A)))
      (rightCost (denExp m W * v .unit) (b*dWt v)
        (leadingCost v n z) (residualCost wx wθ ω Bx Bθ z z+qs)
        (contactCost v (0.03*k*A) (1.20*A) k l m W))
      (leftCost 0 0 0 0 z C) (rightCost 0 0 0 z W) F G) :
    let Γ := Δ+(n*wx+z*wy)
    let H := fixedCap A b l N z C W R
    1 ≤ H ∧ Γ ≤ H ∧ Deg w (Γ+g) m₀ ∧
      ∃ F G, Pair w S T m₀ (Γ-8*g) H H H F G := by
  have h' := h.capped C
  exact ⟨h'.key,h'.gamma,hdet.1.mono h'.factor,h'.close hdet.2⟩


end Consecutive.Final
