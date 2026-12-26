module

public import Runs.RealizeLift

@[expose] public section

/-!
# Agreement of all lifted entries at the simulation prime

The remainders are formed by the exact table equation. The target quotient
is lifted first. No division of polynomials occurs at a helper.
-/

noncomputable section

namespace Consecutive.Realize

open Polynomial
open Consecutive.WittGrid
open Consecutive.Fibre
open Consecutive.Detect (binom binom_eq_multichoose)
open Consecutive.Ratio (P)

variable {L J ℓ s d N M : ℕ} {a u : ℤ} {p : Params} {B : ℝ}

def reduceAt (x : ℤ) (M : ℕ) : ℤ[X] →+* ZMod M :=
  (Int.castRingHom _).comp (evalRingHom x)

theorem reduceAt_C (x : ℤ) (M : ℕ) (n : ℤ) : reduceAt x M (C n) = n := by
  rw [reduceAt, RingHom.comp_apply, coe_evalRingHom, eval_C]
  rfl

theorem reduceAt_nat (x : ℤ) (M n : ℕ) : reduceAt x M (C (n : ℤ)) = n := by
  rw [reduceAt_C, Int.cast_natCast]

theorem reduceAt_rep {m y : ℕ} {v : ℤ} {Q : ℤ[X]}
    (hQ : Representative ℓ (2*s) d N m p.x a v B Q)
    (hc : p.B₀ = clearing d N) (hv : (p.x : ℤ) + v = (y : ℤ) + 1) :
    reduceAt p.x (ℓ ^ (2*s)) Q = ↑(if m = 0 then 1 else p.B₀ * binom y m) := by
  have h := hQ.residue
  rw [hv] at h
  have hb : normalized d N ((y : ℤ) + 1) m =
      (↑(if m = 0 then 1 else p.B₀ * binom y m) : ℤ) := by
    rw [normalized, hc]
    split
    · rfl
    · rw [Nat.cast_mul, binom_eq_multichoose]
  rw [hb] at h
  change (↑(Q.eval (p.x : ℤ)) : ZMod (ℓ ^ (2*s))) = _
  rw [← Int.cast_natCast (R := ZMod (ℓ ^ (2*s))), ZMod.intCast_eq_intCast_iff, Nat.cast_pow]
  exact h

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

theorem large_residue :
    reduceAt p.x (ℓ ^ (2*s)) h.large =
      ↑(p.B₀ * binom (p.X₀ u - (2*p.k+1)) (4*p.k+1)) := by
  obtain ⟨_, _, hX, hx⟩ := h.valid.offset_bounds h.shift
  have he := reduceAt_rep (p := p) (y := p.X₀ u - (2*p.k+1)) h.large_spec h.clearing (by omega)
  rwa [ite_eq_right (by omega : 4 * p.k + 1 ≠ 0)] at he

theorem lead_residue : reduceAt p.x (ℓ ^ (2*s)) h.lead = ↑(p.tx u) := by
  have hx := (h.valid.offset_bounds h.shift).2.2.2
  have he := reduceAt_rep (p := p) (y := p.X₀ u) h.lead_spec h.clearing (by omega)
  rw [ite_eq_right h.valid.n.ne'] at he
  exact he

theorem row_residue (i : Cell L J) :
    reduceAt p.x (ℓ ^ (2*s)) (h.rows i) = ↑(p.part u i) := by
  obtain ⟨_, _, hX, hx⟩ := h.valid.offset_bounds h.shift
  exact reduceAt_rep (p := p) (y := p.X₀ u - 1) (h.rows_spec i) h.clearing (by omega)


include h in
theorem scalar_residue :
    (p.D : ZMod (ℓ ^ (2*s))) * p.scalar (ℓ ^ (2*s)) = centerUnit p.k := by
  have he := p.unitLift_cast _ h.modulus_pos h.divisor_unit
  rw [Params.unitLift, Nat.cast_mul, Params.dLift, small_cast h.modulus_pos] at he
  exact (mul_comm _ _).trans he

theorem R_residue :
    reduceAt p.x (ℓ ^ (2*s)) (h.entries .R) = ↑(p.entries (L := L) (J := J) u .R) := by
  rw [entries, map_mul, reduceAt_nat, h.large_residue]
  apply h.divisor_unit.mul_left_cancel
  rw [← mul_assoc, h.scalar_residue, ← Nat.cast_mul, ← Nat.cast_mul,
    (h.valid.center (L := L) (J := J) h.shift).1]

theorem S_residue :
    reduceAt p.x (ℓ ^ (2*s)) (h.entries .S) = ↑(p.entries (L := L) (J := J) u .S) := by
  rw [entries, reduceAt_nat, Params.sLift, Nat.cast_mul]
  apply h.divisor_unit.mul_left_cancel
  rw [← mul_assoc, h.scalar_residue, ← positive_cast, Params.yLift, small_cast h.modulus_pos,
    positive_cast, ← Nat.cast_mul, ← Nat.cast_mul, (h.valid.center (L := L) (J := J) h.shift).2]

theorem rem_residue (i : Cell L J) :
    reduceAt p.x (ℓ ^ (2*s)) (h.entries (.rem i)) = ↑(p.entries u (.rem i)) := by
  have ht := congrArg (Nat.cast : ℕ → ZMod (ℓ ^ (2*s))) (p.table u i)
  simp only [Params.t₀, Nat.cast_mul, Nat.cast_pow, Nat.cast_add] at ht
  rw [entries, map_sub, map_mul, map_mul, reduceAt_nat, reduceAt_nat, h.lead_residue, h.row_residue]
  simp only [Nat.cast_mul, Nat.cast_pow, Params.dLift, Params.radixLift, Params.yLift,
    Params.quotientLift, small_cast h.modulus_pos]
  apply sub_eq_iff_eq_add.mpr
  convert ht using 1 <;> ring

theorem entries_residue (e : Entry L J) :
    reduceAt p.x (ℓ ^ (2*s)) (h.entries e) = ↑(p.entries u e) := by
  cases e with
  | R => exact h.R_residue
  | S => exact h.S_residue
  | rem i => exact h.rem_residue i
  | Y => rw [entries, reduceAt_nat, Params.yLift, small_cast h.modulus_pos]; rfl
  | D => rw [entries, reduceAt_nat, Params.dLift, small_cast h.modulus_pos]; rfl
  | quo i => rw [entries, reduceAt_nat, Params.quotientLift, small_cast h.modulus_pos]

end Lift

end Consecutive.Realize
