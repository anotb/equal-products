module

public import Runs.RealizeDegree

@[expose] public section

/-!
# Exact coefficient costs of the helper entries

The nonconstant factors are never multiplied by one another. In particular,
the bound from the normalized binomial representatives occurs only once.
-/

noncomputable section

namespace Consecutive.Realize

open Polynomial Real
open Consecutive.Flat (mass mass_add mass_sub mass_mul mass_C mass_X mass_sum mass_pow)
open Consecutive.Fibre (coeffNorm coeffNorm_nonneg)

variable {L J ℓ s d N M T : ℕ} {a u : ℤ} {p : Params} {B : ℝ}
  {len : Entry L J → ℕ} {z : Slot len → ℤ}

theorem mass_le_floor {Q : ℤ[X]} (h : log⁺ (coeffNorm Q) ≤ B) :
    mass Q ≤ ⌊exp B⌋₊ := by
  rw [Real.posLog_eq_log_max_one (coeffNorm_nonneg _)] at h
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by positivity)] at he
  apply Nat.le_floor
  rw [Flat.mass_eq_coeffNorm]
  exact (le_max_right _ _).trans he

theorem one_le_floor (h : 0 ≤ B) : 1 ≤ ⌊exp B⌋₊ :=
  Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_exp h)

theorem mass_C_nat (a : ℕ) : mass (C (a : ℤ)) = a := by
  rw [mass_C, Int.natAbs_natCast]

section Arithmetic

variable {i j E n m : ℕ}

theorem cost_mono (hM : 0 < M) (h : i ≤ j) : M ^ i * E ≤ M ^ j * E :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM h)

theorem cost_constant (hM : 0 < M) (hE : 0 < E) (hi : 1 ≤ i) :
    M ≤ M ^ i * E :=
  ((pow_one M).symm.le.trans (Nat.pow_le_pow_right hM hi)).trans
    (Nat.le_mul_of_pos_right _ hE)

theorem cost_add (hM : 2 ≤ M) (hn : n ≤ M ^ i * E) (hm : m ≤ M ^ i * E) :
    n + m ≤ M ^ (i + 1) * E := by
  rw [pow_succ', mul_assoc]
  exact (Nat.add_le_add hn hm).trans ((two_mul _).symm.le.trans (Nat.mul_le_mul_right _ hM))

theorem mass_scalar {Q : ℤ[X]} (hn : n ≤ M ^ i) (hQ : mass Q ≤ E) :
    mass (C (n : ℤ) * Q) ≤ M ^ i * E := by
  apply (mass_mul _ _).trans
  rw [mass_C_nat]
  exact Nat.mul_le_mul hn hQ

end Arithmetic

/-- Common exponent for the lifted values, before expanding into digits. -/
def entryCost (p : Params) (J : ℕ) :=
  2 * p.l + 1 + (p.b + J * p.Bθ + p.m + 2)

/-- Additional allowance for the units correction, for strings up to length T. -/
def stringCost (p : Params) (J T : ℕ) := entryCost p J + 2 * T + 2

def labelCost (p : Params) (s J T : ℕ) := 2 * s * stringCost p J T

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

include h in
theorem height_nonneg : 0 ≤ B := Real.posLog_nonneg.trans h.large_spec.size

include h in
theorem prime_le_modulus : ℓ ≤ ℓ ^ (2*s) :=
  (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right h.prime.pos
    (Nat.mul_pos (by decide) h.order))

include h in
theorem sLift_bound (hl : p.l ≤ ℓ) :
    p.sLift (ℓ ^ (2*s)) ≤ (ℓ ^ (2*s)) ^ (2 * p.l + 1) := by
  let M := ℓ ^ (2*s)
  have hM : 2 ≤ M := h.prime.two_le.trans h.prime_le_modulus
  have hY : p.yLift M + p.l ≤ M ^ 2 := by
    rw [sq]
    exact (Nat.add_le_add (small_le h.modulus_pos _) (hl.trans h.prime_le_modulus)).trans
      ((two_mul _).symm.le.trans (Nat.mul_le_mul_right _ hM))
  unfold Params.sLift
  rw [pow_succ', pow_mul _ 2 p.l]
  exact Nat.mul_le_mul (small_le h.modulus_pos _)
    ((Ratio.P_le_pow _ _).trans (Nat.pow_le_pow_left hY _))


theorem rem_mass (i : Cell L J) :
    mass (h.entries (.rem i)) ≤
      (ℓ ^ (2*s)) ^ (p.b + J * p.Bθ + p.m + 2) * ⌊exp B⌋₊ := by
  let M := ℓ ^ (2*s)
  have hM : 2 ≤ M := h.prime.two_le.trans h.prime_le_modulus
  have hA : p.dLift M ^ p.b * p.radixLift M ^ (i.2.val * p.Bθ) ≤ M ^ (p.b + J * p.Bθ) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (small_le h.modulus_pos _) _)
      ((Nat.pow_le_pow_left (small_le h.modulus_pos _) _).trans
        (Nat.pow_le_pow_right h.modulus_pos (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.2.isLt))))
  have hT : p.yLift M ^ p.m * p.quotientLift M u i ≤ M ^ (p.m + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (small_le h.modulus_pos _) _) (small_le h.modulus_pos _)
  rw [entries]
  refine (mass_sub _ _).trans (cost_add hM ?_ ?_)
  · exact (mass_scalar hA (mass_le_floor (h.rows_spec i).size)).trans
      (cost_mono h.modulus_pos (by omega))
  · exact (mass_scalar hT (mass_le_floor h.lead_spec.size)).trans
      (cost_mono h.modulus_pos (by omega))

theorem entry_mass (hl : p.l ≤ ℓ) (e : Entry L J) :
    mass (h.entries e) ≤ (ℓ ^ (2*s)) ^ entryCost p J * ⌊exp B⌋₊ := by
  have hp := h.modulus_pos
  have hE := one_le_floor h.height_nonneg
  have hi : 1 ≤ entryCost p J := by unfold entryCost; omega
  cases e with
  | Y | D | quo =>
    rw [entries, mass_C_nat]
    exact (small_le hp _).trans (cost_constant hp hE hi)
  | R =>
    rw [entries]
    exact mass_scalar ((small_le hp _).trans ((pow_one _).symm.le.trans
      (Nat.pow_le_pow_right hp hi))) (mass_le_floor h.large_spec.size)
  | S =>
    rw [entries, mass_C_nat]
    exact (h.sLift_bound hl).trans ((Nat.pow_le_pow_right hp
      (by unfold entryCost; omega : 2 * p.l + 1 ≤ entryCost p J)).trans
      (Nat.le_mul_of_pos_right _ hE))
  | rem i => exact (h.rem_mass i).trans (cost_mono hp (Nat.le_add_left _ _))

end Lift

end Consecutive.Realize
