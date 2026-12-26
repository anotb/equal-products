module

public import Runs.RealizeCost

@[expose] public section

/-!
# Raw digit and signed-sum bounds

For strings of length at most T the overhead is a fixed power of the
simulation prime times the number of raw slots. The logarithmic estimate
is additive in the common representative height.
-/

noncomputable section

namespace Consecutive.Realize

open Polynomial Real
open Consecutive.Flat (mass mass_add mass_sub mass_mul mass_C mass_X mass_sum mass_pow)
open Consecutive.Fibre (coeffNorm coeffNorm_nonneg)

variable {L J ℓ s d N M T : ℕ} {a u : ℤ} {p : Params} {B : ℝ}
  {len : Entry L J → ℕ} {z : Slot len → ℤ}

theorem read_mass {θ : ℤ[X]} {w : Fin T → ℤ[X]} (hM : 2 ≤ M)
    (hθ : mass θ ≤ M) (hw : ∀ i, mass (w i) ≤ M) :
    mass (read θ w) ≤ M ^ (2 * T) := by
  unfold read
  refine (mass_sum _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin T, M ^ T := by
      apply Finset.sum_le_sum
      intro i _
      apply (mass_mul _ _).trans
      apply (Nat.mul_le_mul (hw i) ((mass_pow _ _).trans (Nat.pow_le_pow_left hθ _))).trans
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) i.isLt
    _ = T * M ^ T := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ _ := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hM).le

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

theorem digit_mass (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    (e : Entry L J) (i : Fin (len e)) :
    mass (h.digits z e i) ≤ (ℓ ^ (2*s)) ^ stringCost p J T * ⌊exp B⌋₊ := by
  let M := ℓ ^ (2*s)
  let E := ⌊exp B⌋₊
  let c := entryCost p J + 2 * T
  have hp := h.modulus_pos
  have hM : 2 ≤ M := h.prime.two_le.trans h.prime_le_modulus
  have hE : 0 < E := one_le_floor h.height_nonneg
  have hw (j : Fin (len e)) : mass (initial M z e j) ≤ M := by
    rw [initial, mass_C_nat]
    exact small_le hp _
  have hθ : mass (C (p.radixLift M : ℤ)) ≤ M := by
    rw [mass_C_nat]
    exact small_le hp _
  have hread : mass (read (C (p.radixLift M : ℤ)) (initial M z e)) ≤ M ^ c * E := by
    refine (read_mass hM hθ hw).trans ?_
    apply (Nat.pow_le_pow_right hp (show 2 * len e ≤ c by have := hlen e; unfold c; omega)).trans
    exact Nat.le_mul_of_pos_right _ hE
  have he : mass (h.entries e) ≤ M ^ c * E :=
    (h.entry_mass hl e).trans (cost_mono hp (Nat.le_add_right _ _))
  rw [digits, correct]
  refine (mass_add _ _).trans (cost_add hM ?_ ?_)
  · exact (hw i).trans (cost_constant hp hE (Nat.succ_pos _))
  split
  · exact (mass_sub _ _).trans (cost_add hM he hread)
  · simp

theorem label_mass (hk : p.k < ℓ) (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T) (j : Slot len) :
    mass (h.label z j) ≤ ℓ ^ labelCost p s J T * ⌊exp B⌋₊ := by
  have hp := h.modulus_pos
  have hE := one_le_floor h.height_nonneg
  have hc : 2 ≤ stringCost p J T := by unfold stringCost; omega
  rw [labelCost, pow_mul]
  cases j with
  | x =>
    rw [label, pack]
    apply (mass_add _ _).trans
    rw [mass_X, mass_C]
    have hu := h.shift
    rw [← Int.natCast_natAbs] at hu
    exact (show 1 + u.natAbs ≤ ℓ by omega).trans
      (h.prime_le_modulus.trans (cost_constant hp hE (by omega)))
  | unit =>
    rw [label, pack, mass_C_nat]
    exact (p.unitLift_le _ hp).trans
      ((Nat.pow_le_pow_right hp hc).trans (Nat.le_mul_of_pos_right _ hE))
  | radix =>
    rw [label, pack, mass_C_nat]
    exact (small_le hp _).trans (cost_constant hp hE (by omega))
  | digit e i => exact h.digit_mass hl hlen e i


theorem signed_mass (hk : p.k < ℓ) (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    {w : Slot len → ℤ} {c : ℤ} (hw : ∀ j, (w j).natAbs ≤ 1) (hc : c.natAbs ≤ 1) :
    mass (h.signed z w c) ≤ (1 + Fintype.card (Slot len)) *
      (ℓ ^ labelCost p s J T * ⌊exp B⌋₊) := by
  rw [signed, add_mul, one_mul]
  refine (mass_add _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [mass_C]
    exact hc.trans (Nat.mul_pos (pow_pos h.prime.pos _) (one_le_floor h.height_nonneg))
  · refine (mass_sum _ _).trans ?_
    rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j _
    refine (mass_mul _ _).trans ?_
    rw [mass_C]
    exact (Nat.mul_le_mul_right _ (hw j)).trans ((one_mul _).le.trans (h.label_mass hk hl hlen j))

end Lift

/-- Conversion of the integer box to the exact log-plus convention. -/
theorem log_cost {Q : ℤ[X]} {C k : ℕ} (hℓ : 0 < ℓ) (hC : 0 < C) (hB : 0 ≤ B)
    (h : mass Q ≤ C * (ℓ ^ k * ⌊exp B⌋₊)) :
    log⁺ (coeffNorm Q) ≤ B + (k : ℝ) * log (ℓ : ℝ) + log (C : ℝ) := by
  have hc : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hp : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hQ : coeffNorm Q ≤ (C : ℝ) * ((ℓ : ℝ) ^ k * exp B) := by
    rw [← Flat.mass_eq_coeffNorm]
    apply (Nat.cast_le (α := ℝ)).mpr h |>.trans
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos B).le) (by positivity)) (by positivity)
  have hi := one_le_mul_of_one_le_of_one_le hc
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp (n := k)) (Real.one_le_exp hB))
  rw [Real.posLog_eq_log_max_one (coeffNorm_nonneg _)]
  refine (Real.log_le_log (by positivity) (max_le hi hQ)).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp]
  exact le_of_eq (by ring)

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

theorem label_log (hk : p.k < ℓ) (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T) (j : Slot len) :
    log⁺ (coeffNorm (h.label z j)) ≤ B + (labelCost p s J T : ℝ) * log (ℓ : ℝ) := by
  simpa using log_cost h.prime.pos (by decide : 0 < 1) h.height_nonneg
    ((h.label_mass (z := z) hk hl hlen j).trans (one_mul _).symm.le)

theorem signed_log (hk : p.k < ℓ) (hl : p.l ≤ ℓ) (hlen : ∀ e, len e ≤ T)
    {w : Slot len → ℤ} {c : ℤ} (hw : ∀ j, (w j).natAbs ≤ 1) (hc : c.natAbs ≤ 1) :
    log⁺ (coeffNorm (h.signed z w c)) ≤ B + (labelCost p s J T : ℝ) * log (ℓ : ℝ) +
      log (↑(1 + Fintype.card (Slot len)) : ℝ) :=
  log_cost h.prime.pos (by omega) h.height_nonneg (h.signed_mass hk hl hlen hw hc)

end Lift

end Consecutive.Realize
