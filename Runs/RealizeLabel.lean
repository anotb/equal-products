module

public import Runs.RealizeExact
public import Runs.RealizeResidue

@[expose] public section

/-!
# Digit labels in the common integral polynomial order

The units digit is the only digit that depends on a nonconstant polynomial.
Every slot agrees with the corresponding target slot modulo ℓ^(2s), and all
decoded equations hold at every root.
-/

noncomputable section

namespace Consecutive.Realize

open Polynomial
open Consecutive.Fibre
open Consecutive.Flat (atRoot)

variable {L J ℓ s d N M : ℕ} {a u : ℤ} {p : Params} {B : ℝ}
  {len : Entry L J → ℕ} {z : Slot len → ℤ} {R : Type} [CommRing R]

/-- The first pass replaces every target digit by a small representative. -/
def initial (M : ℕ) (z : Slot len → ℤ) (e : Entry L J) (i : Fin (len e)) : ℤ[X] :=
  C (small M (z (.digit e i) : ZMod M) : ℤ)

theorem initial_residue (hM : 0 < M) (x : ℤ) (e : Entry L J) (i : Fin (len e)) :
    reduceAt x M (initial M z e i) = (z (.digit e i) : ZMod M) := by
  rw [initial, reduceAt_nat, small_cast hM]

namespace Lift

variable (h : Lift p u a ℓ s d N L J B)

def digits (z : Slot len → ℤ) (e : Entry L J) : Fin (len e) → ℤ[X] :=
  correct (C (p.radixLift (ℓ ^ (2*s)) : ℤ)) (h.entries e) (initial (ℓ ^ (2*s)) z e)

def label (z : Slot len → ℤ) : Slot len → ℤ[X] :=
  pack (X + C u) (C (p.unitLift (ℓ ^ (2*s)) : ℤ))
    (C (p.radixLift (ℓ ^ (2*s)) : ℤ)) (h.digits z)

theorem unpack_label (hn : ∀ e, 0 < len e) :
    unpack (h.label z) = h.entries :=
  unpack_pack (fun e => read_correct (hn e) _ _ _)

theorem label_encoded (hn : ∀ e, 0 < len e) {α : R}
    (hα : atRoot (fibrePolynomial ℤ d a) α = 0) :
    Encoded p.k p.l p.b p.n p.m p.B₀ p.Bx p.Bθ (fun j => atRoot (h.label z j) α) := by
  have hu : unpack (specialize α ∘ h.label z) = specialize α ∘ h.entries := by
    funext e
    rw [← map_unpack, h.unpack_label hn]
    rfl
  simp_rw [← specialize_eq]
  change Encoded _ _ _ _ _ _ _ _ (specialize α ∘ h.label z)
  unfold Encoded
  rw [decode, hu]
  refine ⟨specialize α h.lead, fun i => specialize α (h.rows i), ?_⟩
  simp only [Function.comp_apply, label, pack, specialize_nat, specialize_shift]
  exact h.equations hα

theorem digit_residue (hz : Target p u z) (e : Entry L J) (i : Fin (len e)) :
    reduceAt p.x (ℓ ^ (2*s)) (h.digits z e i) = (z (.digit e i) : ZMod (ℓ ^ (2*s))) := by
  let f := reduceAt p.x (ℓ ^ (2*s))
  have hc : f (h.entries e) = read (f (C (p.radixLift (ℓ ^ (2*s)) : ℤ)))
      (fun i => f (initial (ℓ ^ (2*s)) z e i)) := by
    unfold f
    rw [h.entries_residue, ← Int.cast_natCast, ← hz.values]
    change Int.castRingHom (ZMod (ℓ ^ (2*s))) (unpack z e) = _
    unfold unpack
    rw [map_read, hz.radix]
    simp only [reduceAt_nat, Params.radixLift, small_cast h.modulus_pos,
      initial_residue h.modulus_pos, Int.coe_castRingHom, Int.cast_natCast]
  exact (map_correct hc i).trans (initial_residue h.modulus_pos _ _ _)


theorem residue (hz : Target p u z) (j : Slot len) :
    reduceAt p.x (ℓ ^ (2*s)) (h.label z j) = (z j : ZMod (ℓ ^ (2*s))) := by
  cases j with
  | x =>
    rw [hz.x_eq h.valid h.shift, label, pack, reduceAt, RingHom.comp_apply,
      coe_evalRingHom, eval_add, eval_X, eval_C]
    rfl
  | unit =>
    rw [hz.unit, label, pack, reduceAt_nat, Int.cast_natCast,
      Params.unitLift_cast p _ h.modulus_pos h.divisor_unit]
  | radix =>
    rw [hz.radix, label, pack, reduceAt_nat, Int.cast_natCast,
      Params.radixLift, small_cast h.modulus_pos]
  | digit e i => exact h.digit_residue hz e i

theorem divisible (hz : Target p u z) (j : Slot len) :
    (ℓ : ℤ) ^ (2*s) ∣ (h.label z j).eval (p.x : ℤ) - z j := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  exact h.residue hz j

theorem unit_slot (z : Slot len → ℤ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ (ℓ ^ (2*s)) ^ 2 ∧ h.label z .unit = C (n : ℤ) :=
  ⟨p.unitLift (ℓ ^ (2*s)), p.unitLift_pos _ h.modulus_pos, p.unitLift_le _ h.modulus_pos, rfl⟩

theorem unit_ne_zero {K : Type} [Field K] {q : ℕ} [CharP K q] (z : Slot len → ℤ)
    (hq : (ℓ ^ (2*s)) ^ 2 < q) (α : K) : atRoot (h.label z .unit) α ≠ 0 := by
  obtain ⟨c, hc, hc', he⟩ := h.unit_slot z
  rw [he, ← specialize_eq, specialize_nat, Ne, CharP.cast_eq_zero_iff]
  exact fun hd => (hc'.trans_lt hq).not_ge (Nat.le_of_dvd hc hd)

end Lift

end Consecutive.Realize
