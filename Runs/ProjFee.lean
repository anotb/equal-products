module

public import Runs.HighLabelsEmbed
public import Runs.LabelFrame

/-!
# Uniform channel charge for varying digit lengths

Enlarging the alphabet keeps the charges at the two distinguished axes
fixed. Only the number of other Taylor orders enters the comparison.
-/

@[expose] public section
noncomputable section

namespace Consecutive

open Real

theorem Label.basisCost_mono {Z Z' : Type} (h : Nat.card Z ≤ Nat.card Z')
    (c ρ δ : ℝ) (b : ℕ) :
    basisCost Z c ρ δ b ≤ basisCost Z' c ρ δ b := by
  unfold basisCost Decode.toll
  by_cases ha : radix c ρ δ = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hp : 0 < 2 * radix c ρ δ := by positivity
  have hn : 0 < Nat.card Bool := Nat.card_pos
  have hfac := Nat.factorial_pos (Nat.card Z)
  exact log_le_log (by positivity) (Nat.cast_le.mpr
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp h))
      (Nat.factorial_le h)))

theorem Price.Numeric.channelFloor_mono {f g : ℝ} (h : f ≤ g) (S c : ℝ) :
    channelFloor S c f ≤ channelFloor S c g := by
  unfold channelFloor Label.fee Label.charge
  exact Nat.ceil_mono (max_le_max le_rfl (max_le_max
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h dist_nonneg))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h dist_nonneg))))

namespace Elim.Plan

open Label Price

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

theorem Frame.others_card (h : Frame P x k y l M ω E) :
    Nat.card (Others (P.Digits x k y l M ω)) ≤ Nat.card (Others (P.maxDigits ω)) := by
  have hc : Fintype.card (Bool ⊕ Others (P.Digits x k y l M ω)) ≤
      Fintype.card (Bool ⊕ Others (P.maxDigits ω)) := h.card_le
  rw [Fintype.card_sum, Fintype.card_sum, Nat.add_le_add_iff_left] at hc
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

theorem Frame.channel_fee (h : Frame P x k y l M ω E) (S ρ : ℝ) :
    let c := P.multiplierCap
    let δ := floorWeight P ω
    Numeric.channelFloor S (log 1296)
      (basisCost (Others (P.Digits x k y l M ω)) c ρ δ (radix c ρ δ)) ≤
    Numeric.channelFloor S (log 1296)
      (basisCost (Others (P.maxDigits ω)) c ρ δ (radix c ρ δ)) :=
  Numeric.channelFloor_mono (basisCost_mono h.others_card ..) _ _

end Elim.Plan
end Consecutive
