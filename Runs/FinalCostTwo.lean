module

public import Runs.ProjMovingPair
public import Runs.FinalCostCap
public import Runs.FinalCostMoving

/-! # Uniform moving-pair cost cap -/

@[expose] public section
noncomputable section

namespace Consecutive.Final

open Detect WittGrid Five OAI.NumberTheory.ABC.Witt

def movingCap (A e C W : ℕ) (δ U G R : ℝ) : ℝ :=
  cap G (R+3) (2*δ*A*U + 84*W*U + 3*W*R) e C W

structure MovingBudget (A b k l e W Bx By : ℕ) (v : Five → ℝ)
    (wx wy δ U γ Δ τ g δ₀ ω rs qs R G : ℝ) : Prop where
  count : 2*b = A
  power : 0 < b
  kpos : 0 < k
  lpos : 0 < l
  saving : 0 < g
  small : g ≤ 1
  scale : 32*g ≤ γ
  precision : 6*(b:ℝ)*ω ≤ g
  degree : 0 < δ
  tiny : 8*δ*U ≤ γ
  drop : 16*g ≤ δ₀
  x : v (.coord false) = wx
  y : v (.coord true) = wy
  xupper : k*wx ≤ U
  yupper : l*wy ≤ U
  encoded : b * v .common ≤ Δ + 3*b*ω
  gain : b*γ ≤ Δ
  rem : rs ≤ τ+g
  heights : e * max wx wy ≤ g
  xb : Bx*wx ≤ g
  yb : By*wy ≤ g
  nonneg : ∀ i, 0 ≤ v i
  bound : Δ+τ ≤ G
  capNonneg : 0 ≤ G
  boundNonneg : 0 ≤ U
  rangeNonneg : 0 ≤ R
  boundD : v .common ≤ R
  boundR : v (.aux false) ≤ R
  boundS : v (.aux true) ≤ R
  boundQ : qs ≤ R

variable {A b k l e W Bx By C : ℕ} {v : Five → ℝ}
  {wx wy δ U γ Δ τ g δ₀ ω rs qs R G : ℝ}

namespace MovingBudget

variable (h : MovingBudget A b k l e W Bx By v wx wy δ U γ Δ τ g δ₀ ω rs qs R G)
include h

theorem left :
    Window g (Δ+τ) 0 (b*v common) τ (τ-δ₀)
      ((Bx*wx + By*wy + e*max wx wy) + rs)
      (movingInputCost v (δ*k*A) (δ*l*A)) := by
  unfold movingInputCost
  rw [h.x,h.y]
  exact moving_window h.count h.power h.saving h.scale h.degree h.tiny h.drop h.precision
    h.xupper h.yupper h.encoded h.gain h.rem h.heights h.xb h.yb

theorem contact :
    movingContactCost k l W v (δ*k*A) (δ*l*A) ≤
      2*δ*A*U + 84*W*U + 3*W*R := by
  have hx : 0 ≤ wx := by rw [← h.x]; exact h.nonneg _
  have hy : 0 ≤ wy := by rw [← h.y]; exact h.nonneg _
  have ho (u : ℕ) (hu : 0 < u) : (↑(outer u).card : ℝ) ≤ 21*u := by
    exact_mod_cast outer_le hu
  have hx' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ho k h.kpos) hx)
    (Nat.cast_nonneg W)
  have hy' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ho l h.lpos) hy)
    (Nat.cast_nonneg W)
  have hδ : 0 ≤ δ * A := mul_nonneg h.degree.le (Nat.cast_nonneg _)
  unfold movingContactCost
  rw [h.x,h.y]
  linarith only [hx',hy',
    mul_le_mul_of_nonneg_left h.xupper (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_left h.yupper (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_left h.xupper hδ,
    mul_le_mul_of_nonneg_left h.yupper hδ,
    mul_le_mul_of_nonneg_left h.boundD (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_left h.boundR (Nat.cast_nonneg W),
    mul_le_mul_of_nonneg_left h.boundS (Nat.cast_nonneg W)]

theorem capped (C : ℕ) :
    Capped g (Δ+τ) 0 (b*v common) τ (τ-δ₀)
      ((Bx*wx + By*wy + e*max wx wy) + rs)
      ((Bx*wx + By*wy + e*max wx wy) + qs)
      (movingInputCost v (δ*k*A) (δ*l*A)) (movingContactCost k l W v (δ*k*A) (δ*l*A))
      e C W (movingCap A e C W δ U G R) := by
  have hR := h.rangeNonneg
  have hU := h.boundNonneg
  have hd := h.degree
  have hq : Bx*wx + By*wy + e*max wx wy + qs ≤ R+3 := by
    linarith only [h.xb,h.yb,h.heights,h.small,h.boundQ]
  exact h.left.capped h.saving.le h.small h.saving.le h.capNonneg h.bound (by positivity) hq
    (by positivity) h.contact (Nat.cast_nonneg e) (Nat.cast_nonneg C) (Nat.cast_nonneg W)

theorem output {α σ K : Type} [Field K] {p m : ℕ} [Fact p.Prime]
    {w : σ → ℝ} {S : Set (σ → OAI.NumberTheory.ABC.Witt.W p (m+1) K)}
    {T : α → σ → OAI.NumberTheory.ABC.Witt.W p (m+1) K}
    {m₀ : MvPolynomial σ K}
    (hdet : ∃ F J, Pair w S T m₀
      (leftCost 0 (b*v common) τ (τ-δ₀) ((Bx*wx + By*wy + e*max wx wy) + rs)
        (movingInputCost v (δ*k*A) (δ*l*A)))
      (rightCost 0 (b*v common) τ ((Bx*wx + By*wy + e*max wx wy) + qs)
        (movingContactCost k l W v (δ*k*A) (δ*l*A)))
      (leftCost 0 0 0 0 e C) (rightCost 0 0 0 e W) F J) :
    let H := movingCap A e C W δ U G R
    1 ≤ H ∧ Δ+τ ≤ H ∧ b*v common + τ ≤ Δ+τ+g ∧
      ∃ F J, Pair w S T m₀ (Δ+τ-8*g) H H H F J := by
  have h' := h.capped C
  exact ⟨h'.key,h'.gamma,h'.factor,h'.close hdet⟩

end MovingBudget

end Consecutive.Final
