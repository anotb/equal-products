module

public import Runs.FibreMargins

/-! # Heights of the ordinary digit labels in the factorial basis -/

@[expose] public section
noncomputable section

namespace Consecutive.Fibre

open Realize Detect Final.Fixed IntegerProbe Real MvPolynomial WittGrid
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {p : Params} {T J N U j L R : ℕ} {P : Prices T J} {ω : ℝ}
    {len : Entry L R → ℕ} {z : Slot len → ℤ} {u : ℤ}

theorem eval_target_digits (hz : Target p u z) (e : Entry L R) :
    MvPolynomial.eval z (digitPoly len e) = p.entries u e := by
  have he := eval_digitPoly z e
  rw [show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _] at he
  exact he.trans (hz.values e)

theorem slot_digit_cost {x : Slot len → ℂ} {V : ℝ} (hV : 0 ≤ V)
    (hx : ∀ i, i ≠ .x → ‖x i‖ + 1 ≤ exp V) (e : Entry L R) :
    Cost (MvPolynomial.translate x (MvPolynomial.map (Int.castRingHom ℂ)
      (digitPoly len e))) (len e * V + log (len e)) :=
  digits_cost (z := x) .radix (Slot.digit e) hV (hx .radix (by simp))
    (fun i => hx (.digit e i) (by simp))

namespace Margins

variable (h : Margins p P N U j ω)
include h

theorem center_le : centerUnit p.k ≤ p.θ := by
  have hp : 0 < centerUnit p.k := Nat.pow_pos (Nat.lcmUpto_pos _) (n := 2)
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (Real.log_le_log_iff (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr h.regime.adm.radix)).mp
  apply le_trans _ h.regime.radixLower
  rw [centerUnit, Ratio.log_nat_pow]
  have h₁ := log_lcmUpto_le (4*p.k+1)
  push_cast at h₁ ⊢
  have hk : (1 : ℝ) ≤ p.k := by exact_mod_cast h.regime.kpos
  linarith only [h₁, hk, h.coding, Nat.cast_nonneg (α := ℝ) p.b, Nat.cast_nonneg (α := ℝ) p.m]

theorem radix_bound : (p.θ : ℝ) + 1 ≤ exp (ω * P.wide) := by
  have h₁ := Nat.ceil_lt_add_one (exp_pos (ω * P.M)).le
  have h₂ := one_le_exp (mul_nonneg h.regime.ωpos.le P.main_pos.le)
  have h₃ := Real.exp_le_exp.mpr h.tilt
  rw [Real.exp_log (by norm_num)] at h₃
  rw [h.radix, Final.Fixed.radix, Prices.wide, mul_add, exp_add]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (exp_pos (ω*P.M)).le]

theorem coord (hz : Target p u z) :
    ∀ i, i ≠ .x → ‖(z i : ℂ)‖ + 1 ≤ exp (ω * P.wide) := by
  intro i hi
  apply le_trans _ h.radix_bound
  apply add_le_add_left
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  apply Nat.cast_le.mpr
  cases i with
  | x => exact (hi rfl).elim
  | unit => rw [hz.unit, Int.natAbs_natCast]; exact h.center_le
  | radix => rw [hz.radix, Int.natAbs_natCast]
  | digit e i => exact (hz.small e i).le

theorem target (hz : Target p u z) (hu : |u| ≤ (radius P.g p.k : ℤ)) :
    TranslationCost .x p.B₀ (U * p.k) (fun i => (z i : ℂ))
      (slotWeight len (log p.x - log p.k) (ω * P.wide)) (targetCharge p.B₀ U p.k) := by
  have h₁ := (Regime.x_offset hu).1
  have h₂ := h.regime.radius_small
  refine target_translationCost (q := (.x : Slot len)) (z := fun i => (z i : ℂ))
    (w := slotWeight len (log p.x - log p.k) (ω * P.wide)) h.regime.adm.clearing h.regime.kpos h.regime.xge
    (X₀ := p.X₀ u) (by omega) (by rw [hz.x, Int.cast_natCast]) rfl ?_ U
  intro i hi
  cases i <;> first | exact (hi rfl).elim | exact h.coord hz _ hi

theorem target_rows {I : Bool → Finset (Slot len →₀ ℕ)}
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight len (xWeight p P.M) ω) i ≤ P.budget t) :
    ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight len (log p.x - log p.k) (ω * P.wide)) i ≤ P.budget t * P.wide := by
  intro t i hi
  apply le_trans _ (mul_le_mul_of_nonneg_right (hI t i hi) P.wide_nonneg)
  apply weight_mono_scaled
  intro t
  cases t <;> try exact le_rfl
  change log p.x - log p.k ≤ xWeight p P.M * P.wide
  rw [← h.regime.x_mass, Prices.wide]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right P.tilt_nonneg) h.regime.x_nonneg

theorem index_slot {I : Bool → Finset (Slot len →₀ ℕ)}
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight len (xWeight p P.M) ω) i ≤ P.budget t) :
    ∀ t, ∀ i ∈ I t, i .x < U * p.k * T :=
  h.index_le (slotWeight_nonneg len h.regime.x_nonneg h.regime.ωpos.le) rfl hI

theorem code_bound (L R : ℕ) :
    code p ω P.M L R .D * ω ≤ 5 ∧ code p ω P.M L R .Y * ω ≤ 5 := by
  constructor
  · linarith only [h.regime.code_d L R, h.regime.dupper, h.regime.wsmall]
  · linarith only [h.regime.code_y L R, h.regime.yupper]

theorem digit_weight (L R : ℕ) :
    p.b * (code p ω P.M L R .D * ω) + p.n * xWeight p P.M +
      p.m * (code p ω P.M L R .Y * ω) ≤ P.D := by
  have hc := h.cap
  rw [h.gamma, fixedΓ, gain] at hc
  linarith only [hc, h.precision, h.regime.ωpos, P.slack_pos,
    mul_le_mul_of_nonneg_left (h.regime.code_d L R) (Nat.cast_nonneg p.b),
    mul_le_mul_of_nonneg_left (h.regime.code_y L R) (Nat.cast_nonneg p.m)]

omit h in
theorem log_length (n : ℕ) : log n ≤ (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · linarith only [Real.log_le_sub_one_of_pos (Nat.cast_pos (α := ℝ) |>.mpr hn)]

theorem digit_overhead (L R : ℕ) :
    p.b * log (code p ω P.M L R .D) + p.m * log (code p ω P.M L R .Y) ≤ P.M / 2 := by
  apply (mul_le_mul_iff_left₀ h.regime.ωpos).mp
  have hd := (mul_le_mul_of_nonneg_right (log_length _) h.regime.ωpos.le).trans
    (h.code_bound L R).1
  have hy := (mul_le_mul_of_nonneg_right (log_length _) h.regime.ωpos.le).trans
    (h.code_bound L R).2
  linarith only [h.coding, Nat.cast_nonneg (α := ℝ) p.k,
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p.b),
    mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg p.m)]

theorem target_multiplier {z : Slot (code p ω P.M L R) → ℤ}
    (hz : Target p u z) (hu : |u| ≤ (radius P.g p.k : ℤ)) :
    Cost (MvPolynomial.translate (fun i => (z i : ℂ))
      (ordinaryMultiplier ℂ p (code p ω P.M L R))) P.multiplier := by
  have hV := mul_nonneg h.regime.ωpos.le P.wide_nonneg
  have hd := slot_digit_cost (x := fun i => (z i : ℂ)) hV (h.coord hz) .D
  have hy := slot_digit_cost (x := fun i => (z i : ℂ)) hV (h.coord hz) .Y
  apply ((h.target hz hu).multiplier_cost h.n_le hd hy p.b p.m).mono
  rw [slotWeight, Prices.multiplier]
  have hx : log p.x - log p.k ≤ xWeight p P.M * P.wide := by
    rw [← h.regime.x_mass, Prices.wide]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right P.tilt_nonneg) h.regime.x_nonneg
  linarith only [h.digit_overhead L R, h.charge_half,
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg p.n),
    mul_le_mul_of_nonneg_right (h.digit_weight L R) P.wide_nonneg]

end Margins

end Consecutive.Fibre
