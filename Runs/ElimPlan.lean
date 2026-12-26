module

public import Runs.ElimPrecise
public import Runs.ProjCertificate

/-!
# Choosing the constants in the moving detector

The scale bound U and gcd proportion γ come first. The direction list,
table size, and grid denominator can all be chosen before the digit
weight, the individual lengths and the certificate field.
-/

@[expose] public section
namespace Consecutive.Elim
open Real HighLabels Detect Final

/-- Fixed constants of the two-length detector. H is the denominator
of the grid fractions, D the denominator of the degree fractions. -/
structure Plan (U γ : ℝ) where
  δ : ℝ
  g : ℝ
  m : ℕ
  A : ℕ
  b : ℕ
  C₀ : ℕ
  W₀ : ℕ
  e : ℕ
  k₀ : ℕ
  N : ℕ
  D : ℕ
  H : ℕ
  L : ℕ
  J : ℕ
  size : 1 ≤ U
  gain : 0 < γ
  degree : 0 < δ
  tiny : 8*δ*U ≤ γ
  saving : 0 < g
  small : g ≤ 1
  scale : 32*g ≤ γ
  drop : 16*g ≤ U⁻¹
  slots : 10^6 ≤ m
  supply : Supply δ m A b C₀ W₀ e k₀
  length : 2*e*e+e+1 ≤ N
  table_pos : 0 < D
  table_cost : U ≤ D*g
  table_x : 2*D*coeffX e N ≤ L
  table_y : 2*D*coeffY e N ≤ J
  grid_pos : 0 < H
  grid_width : 4*e*e ≤ H*N
  grid_loss : 8 * Direction.cap e * (e:ℝ)*e*U ≤ g*H

namespace Plan

variable {U γ : ℝ} (P : Plan U γ)

theorem exists_plan (hU : 1 ≤ U) (hγ : 0 < γ) : Nonempty (Plan U γ) := by
  have hu := zero_lt_one.trans_le hU
  obtain ⟨δ,hδ,hδ'⟩ := exists_moving_degree hU hγ
  obtain ⟨m,A,b,C₀,W₀,e,k₀,hm,hs⟩ := HighLabels.supply_large hδ
  let g := min 1 (min (γ/32) (U⁻¹/16))
  have hg : 0 < g := by dsimp [g]; positivity
  have hg1 : g ≤ 1 := min_le_left ..
  have hg2 : 32*g ≤ γ := by
    have : g ≤ γ/32 := (min_le_right ..).trans (min_le_left ..)
    linarith
  have hg3 : 16*g ≤ U⁻¹ := by
    have : g ≤ U⁻¹/16 := (min_le_right ..).trans (min_le_right ..)
    linarith
  let N := 2*e*e+e+1
  obtain ⟨D,hD⟩ := exists_nat_gt (U/g)
  have hd : 0 < D := Nat.cast_pos.mp ((div_pos hu hg).trans hD)
  obtain ⟨H,hH⟩ := exists_nat_gt (8 * Direction.cap e * (e:ℝ)*e*U/g)
  let H' := H + 4*e*e + 1
  have hh : H ≤ H' := by unfold H'; omega
  refine ⟨⟨δ,g,m,A,b,C₀,W₀,e,k₀,N,D,H',2*D*coeffX e N,2*D*coeffY e N,
    hU,hγ,hδ,hδ',hg,hg1,hg2,hg3,hm,hs,le_rfl,hd,(div_lt_iff₀ hg).mp hD |>.le,
    le_rfl,le_rfl,by unfold H'; omega,?_,?_⟩⟩
  · exact le_trans (show 4*e*e ≤ H' by unfold H'; omega)
      (Nat.le_mul_of_pos_right _ (by unfold N; omega))
  · rw [mul_comm g]
    exact ((div_lt_iff₀ hg).mp (hH.trans_le (Nat.cast_le.mpr hh))).le

include P in
lemma U_pos : 0 < U := zero_lt_one.trans_le P.size

lemma b_pos : 0 < P.b := by
  have := P.supply.power
  have := P.supply.large
  omega

lemma N_pos : 0 < P.N := by have := P.length; omega

/-- Cost precision needed after fixing the detector. -/
noncomputable def precision : ℝ := P.g / (6 * P.b)

lemma precision_pos : 0 < P.precision := by
  unfold precision
  have := P.saving
  have := P.b_pos
  positivity

lemma precision_budget {ω : ℝ} (hw : ω ≤ P.precision) : 6*P.b*ω ≤ P.g := by
  unfold precision at hw
  rw [mul_comm]
  exact (le_div_iff₀ (by have := P.b_pos; positivity)).mp hw

lemma precision_small {ω : ℝ} (hω : 0 ≤ ω) (hw : ω ≤ P.precision) :
    3*ω ≤ P.g ∧ ω ≤ P.g/2 ∧ ω ≤ 1 := by
  have hb := mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr P.b_pos) hω
  have hp := P.precision_budget hw
  have hs := P.small
  constructor
  · linarith
  · constructor <;> linarith

end Plan
end Consecutive.Elim
