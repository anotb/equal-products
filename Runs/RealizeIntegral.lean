module

public import Runs.RealizeTarget

/-!
# Integral inputs to the simultaneous detector

The projective scale is separate from the raw coordinate list. Target and
helper labels have the same interface over the common integral ring.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Realize

variable {L J : ℕ} {len : Entry L J → ℕ}
  {R : Type} [CommRing R] {p : Params} {u : ℤ} {z : Slot len → ℤ}

structure Realized (p : Params) (x : Slot len → R) (μ : R) : Prop where
  unit : x .unit ≠ 0
  eqs : Encoded p.k p.l p.b p.n p.m p.B₀ p.Bx p.Bθ x
  scale : μ ≠ 0

theorem Target.realized (h : Target p u z) (hp : Admissible p) (hu : |u| ≤ (p.k : ℤ))
    (R : Type) [CommRing R] [CharZero R] : Realized p (Int.castRingHom R ∘ z) 1 :=
  ⟨Int.cast_ne_zero.mpr h.unit_pos.ne', (h.encoded hp hu).map _, one_ne_zero⟩

end Consecutive.Realize
