module

public import Runs.FibreSaving
public import Runs.FinalCore

/-!
# Finite numerical inequalities for the binomial targets

The detector supplies its normalized weights and common core. The
additional bounds here pay for the factorial charges and ensure that
the two evaluation registers fit the ordinary price allowance.
-/

noncomputable section

@[expose] public section

namespace Consecutive.Fibre

open Realize Detect Final.Fixed IntegerProbe Real

/-- The width of the evaluation register. -/
def registerWidth (p : Params) (g : ℝ) (j : ℕ) : ℕ :=
  (2 * radius g p.k + 1) * (j + 1)

/-- Arithmetic and scale assumptions before the choice of labels.
All logarithms refer to the original integer parameters. -/
structure Margins (p : Params) {T J : ℕ} (P : Prices T J) (N U j : ℕ) (ω : ℝ) : Prop where
  regime : Regime p N ω P.g P.M
  gamma : P.Γ = fixedΓ p (xWeight p P.M) (yWeight p P.M) (gain p P.M)
  cap : P.Γ + P.g ≤ P.D
  precision : 6 * ((p.b : ℝ) + p.m + 1) * ω ≤ P.g
  leading : N ≤ U
  rows : max P.D P.R < U * (32 * P.g)
  size : 6 ≤ T
  order : 2 * j ≤ J
  charges : (10 * (U : ℝ) + 15) * p.k ≤ P.g * P.M / 8
  coding : 70 * (p.k : ℝ) + 10 * ((p.b : ℝ) + p.m) ≤ ω * P.M
  radix : p.θ = Final.Fixed.radix ω P.M
  tilt : log 3 ≤ ω * P.tilt

namespace Margins

variable {p : Params} {T J N U j : ℕ} {P : Prices T J} {ω : ℝ}
    (h : Margins p P N U j ω)
include h

theorem n_le : p.n ≤ U * p.k :=
  h.regime.degree.le.trans (Nat.mul_le_mul_right _ h.leading)

omit h in
theorem j_le (P : Prices T J) : 3 * J ≤ T := by
  have hl : P.g ≤ P.D := by linarith only [P.slack_pos, P.slack_le, P.price_le]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul, Nat.cast_ofNat]
  apply (mul_le_mul_iff_left₀ P.slack_pos).mp
  linarith only [P.truncation, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) J)]

theorem t_pos : 0 < T := lt_of_lt_of_le (by decide : 0 < 6) h.size

theorem orders : 3 * (j + 1) ≤ T ∧ j ≤ J ∧ J ≤ T := by
  have h₁ := h.size
  have h₂ := j_le P
  have h₃ := h.order
  omega

theorem width_le : registerWidth p P.g j ≤ U * p.k * T := by
  have h₁ := h.regime.radius_small
  have hk := h.regime.kpos
  have ht := h.orders.1
  have hu := h.regime.positive.trans_le h.leading
  have h₂ : 2 * radius P.g p.k + 1 ≤ p.k * 3 := by omega
  rw [registerWidth]
  calc
    _ ≤ p.k * 3 * (j + 1) := Nat.mul_le_mul_right _ h₂
    _ = p.k * (3 * (j + 1)) := Nat.mul_assoc _ _ _
    _ ≤ U * p.k * T := Nat.mul_le_mul (Nat.le_mul_of_pos_left p.k hu) ht

theorem width_price :
    (registerWidth p P.g j : ℝ) * (log p.x - log p.k) ≤ P.g * T * P.M / 4 := by
  have hh := h.regime
  have h₁ := mul_le_mul_of_nonneg_right hh.first (Ratio.log_nat_nonneg p.x)
  have h₂ : (2 * (radius P.g p.k : ℝ) + 1) * (log p.x - log p.k) ≤
      3 * P.g * P.M / 4 := by
    have he : P.g * P.M = P.g * p.k * log p.x := by rw [hh.mass]; ring
    linarith only [hh.radius_loss, h₁, he, Ratio.log_nat_nonneg p.k]
  have hj : (j : ℝ) + 1 ≤ T / 3 := by
    have hs : (3 : ℝ) * (j + 1) ≤ T := by exact_mod_cast h.orders.1
    linarith
  rw [registerWidth]
  push_cast
  have hm := P.main_pos
  have hg := P.slack_pos
  have h₃ := mul_le_mul h₂ hj (by positivity) (by positivity)
  linarith only [h₃]

theorem small_precision : 6 * ω ≤ P.g := by
  linarith only [h.precision, mul_nonneg (Nat.cast_nonneg (α := ℝ) p.b) h.regime.ωpos.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) p.m) h.regime.ωpos.le]

theorem charge_le :
    3 * targetCharge p.B₀ U p.k + 7 * (U : ℝ) * p.k ≤ P.g * P.M / 4 := by
  rw [targetCharge]
  linarith only [h.charges, h.regime.clearing,
    mul_le_mul_of_nonneg_right h.small_precision P.main_pos.le]

theorem charge_half : targetCharge p.B₀ U p.k ≤ P.M / 2 := by
  linarith only [h.charge_le, mul_le_mul_of_nonneg_right h.regime.gsmall P.main_pos.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) U) (Nat.cast_nonneg p.k), P.main_pos]

theorem tags {a c : ℕ} (ha : a < registerWidth p P.g j) (hc : c < registerWidth p P.g j) :
    ((a : ℝ) + c) * (log p.x - log p.k) + 3 * T * targetCharge p.B₀ U p.k +
      J * log (U * p.k).lcmUpto ≤ 2 * P.tag := by
  have hg := sub_nonneg.mpr (Ratio.log_mono_nat h.regime.xge)
  have h₁ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha.le) hg).trans h.width_price
  have h₂ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc.le) hg).trans h.width_price
  have h₃ := mul_le_mul ((Nat.cast_le (α := ℝ)).mpr h.orders.2.2)
    (log_lcmUpto_le (U * p.k)) (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  rw [Nat.cast_mul] at h₃
  unfold Prices.tag
  linarith only [h₁, h₂, h₃,
    mul_le_mul_of_nonneg_right h.charge_le (Nat.cast_nonneg (α := ℝ) T)]

theorem index_le {σ : Type} {w : σ → ℝ} {q : σ}
    (hw : ∀ i, 0 ≤ w i) (hqx : w q = xWeight p P.M) {I : Bool → Finset (σ →₀ ℕ)}
    (hI : ∀ t, ∀ i ∈ I t, Finsupp.weight w i ≤ P.budget t) :
    ∀ t, ∀ i ∈ I t, i q < U * p.k * T := by
  intro t i hi
  have hq : 32 * P.g ≤ p.k * w q := by rw [hqx]; exact h.regime.xlower
  apply index_of_budget hw hq h.rows h.t_pos
  apply (hI _ _ hi).trans
  rw [Prices.budget]
  split
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      ((sub_le_self _ (by linarith only [P.slack_pos])).trans
        (P.price_le.trans (le_max_left _ _))) (Nat.cast_nonneg _)

end Margins

end Consecutive.Fibre
