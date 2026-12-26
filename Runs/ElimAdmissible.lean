module

public import Runs.ElimFrameTools

/-!
# Admissibility from concrete heights and the logarithmic gcd budget
-/

public section
namespace Consecutive.Elim.Plan.Frame
open Real HighLabels Detect Final

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}
variable (h : Frame P x k y l M ω E)
include h

lemma d_nonneg : 0 ≤ dNorm x k y l M := P.gain.le.trans h.div_low
lemma τ_nonneg : 0 ≤ P.τ x k y l M := h.leading.1
lemma τ_upper : P.τ x k y l M ≤ P.G := h.leading.2.trans P.G_rem

lemma Γ_upper : P.Δ x k y l M + P.τ x k y l M ≤ P.G :=
  add_le_add (mul_le_mul_of_nonneg_left h.div_high (Nat.cast_nonneg P.b)) h.leading.2

lemma width_cost : 3*ω ≤ P.g ∧ ω ≤ P.g/2 ∧ ω ≤ 1 :=
  P.precision_small h.digits.le h.precise

lemma len_bound (i) : P.len (dNorm x k y l M) (P.τ x k y l M) ω i ≤ P.lenCap ω :=
  P.len_upper h.div_high h.τ_upper h.digits.le i

lemma budget :
    MovingBudget P.A P.b k l P.e P.W₀ (k/P.D) (l/P.D)
      (fiveCosts (axisCost x y M) (P.v (dNorm x k y l M) (P.τ x k y l M) ω))
      (axisCost x y M false) (axisCost x y M true)
      P.δ U γ (P.Δ x k y l M) (P.τ x k y l M) P.g U⁻¹ ω
      (P.τ x k y l M + P.g) P.R P.R P.G := by
  refine ⟨P.supply.power,P.b_pos,h.kpos,h.lpos,P.saving,P.small,P.scale,
    P.precision_budget h.precise,P.degree,P.tiny,P.drop,rfl,rfl,h.upperX',h.upperY',
    ?_,mul_le_mul_of_nonneg_left h.div_low (Nat.cast_nonneg _),le_rfl,h.residual,?_,?_,?_,
    h.Γ_upper,P.G_nonneg,P.U_pos.le,P.R_nonneg,?_,?_,?_,le_rfl⟩
  · change (P.b:ℝ) * (dNorm x k y l M + 3*ω) ≤ P.b * dNorm x k y l M + 3*P.b*ω
    exact le_of_eq (by ring)
  · change (↑(k/P.D : ℕ):ℝ) * (log x / M) ≤ P.g
    rw [← mul_div_assoc]
    exact (div_le_iff₀ h.mass).mpr h.xb
  · change (↑(l/P.D : ℕ):ℝ) * (log y / M) ≤ P.g
    rw [← mul_div_assoc]
    exact (div_le_iff₀ h.mass).mpr h.yb
  · rintro (i|_|i)
    · exact (h.axis i).1.le
    · exact P.v_nonneg h.d_nonneg h.τ_nonneg h.digits.le divSlot
    · exact P.v_nonneg h.d_nonneg h.τ_nonneg h.digits.le (auxSlot i)
  · exact P.v_upper h.div_high h.τ_upper h.width_cost.2.2 divSlot
  · exact P.v_upper h.div_high h.τ_upper h.width_cost.2.2 (auxSlot false)
  · exact P.v_upper h.div_high h.τ_upper h.width_cost.2.2 (auxSlot true)

/-- All detector inputs for the two variable lengths. -/
theorem admissible :
    HighLabels.Admissible P.δ U γ (P.Δ x k y l M) P.g U⁻¹ ω (P.τ x k y l M + P.g)
      P.R P.R P.G P.A P.b P.W₀ P.e P.k₀ k l P.N (k/P.D) (l/P.D)
      (P.len (dNorm x k y l M) (P.τ x k y l M) ω) (axisCost x y M)
      (P.v (dNorm x k y l M) (P.τ x k y l M) ω) := by
  refine ⟨h.startX,h.startY,h.lengthX,h.lengthY,P.length,table_size h.tableX P.table_x,
    table_size h.tableY P.table_y,h.digits.le,P.encoded h.d_nonneg h.τ_nonneg h.digits,
    fun i => ?_,fun i => ?_,h.lowerX,h.lowerY,h.budget⟩
  · rw [v_rem]
    exact add_le_add le_rfl h.width_cost.1
  · exact P.v_upper h.div_high h.τ_upper h.width_cost.2.2 (quoSlot i)

end Consecutive.Elim.Plan.Frame
