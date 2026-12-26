module

public import Runs.TransportObstruction

/-!
# Restricting a single set of channels to changing digit lengths

Choose the sign matrix for an upper bound on all label sets. Extending
the shorter vectors by zero preserves both moments exactly, so every
interval pair can use the originally chosen scales and helper primes.
-/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Filter NumberField Real Finset OAI.NumberTheory.ABC

variable {Axis Sub : Type} [Fintype Axis] [Fintype Sub]

namespace Tuning

theorem moments_restrict {n : ℕ} {M : Fin n → Axis → ℤ} (h : Polar.Moments M)
    (e : Sub ↪ Axis) : Polar.Moments (fun i x => M i (e x)) := by
  have h₂ (v : Sub → ℝ) : ∑ i, v i ^ 2 =
      ∑ j, (Function.extend e v (fun _ => 0) j) ^ 2 := by
    exact Fintype.sum_of_injective e e.injective _ _
      (fun i hi => by rw [Function.extend_apply' _ _ _ hi]; norm_num)
      (fun i => by rw [e.injective.extend_apply])
  have hw (v : Sub → ℝ) (i : Fin n) : ∑ a, (M i (e a) : ℝ) * v a =
      ∑ a, (M i a : ℝ) * Function.extend e v (fun _ => 0) a := by
    exact Fintype.sum_of_injective e e.injective _ _
      (fun j hj => by rw [Function.extend_apply' _ _ _ hj, mul_zero])
      (fun j => by rw [e.injective.extend_apply])
  constructor
  · intro v
    simp_rw [hw v, h₂ v]
    exact h.second _
  · intro v
    simp_rw [hw v, h₂ v]
    exact h.fourth _

/-- All network parameters are unchanged under restriction of axes. -/
abbrev restrict (R : Tuning Axis) (e : Sub ↪ Axis) : Tuning Sub where
  σ := R.σ
  s := R.s
  s_lo := R.s_lo
  s_hi := R.s_hi
  K := R.K
  K_lo := R.K_lo
  n_lo := R.n_lo
  M i j := R.M i (e j)
  sign i j := R.sign i (e j)
  moments := moments_restrict R.moments e

variable {R : Tuning Axis} {H A : ℝ} {S : Finset ℕ} {D : ℕ}

theorem Ready.restrict (h : R.Ready H) (e : Sub ↪ Axis) : (R.restrict e).Ready H := by
  have hc : (Fintype.card Sub : ℝ) ≤ Fintype.card Axis :=
    Nat.cast_le.mpr (Fintype.card_le_of_injective e e.injective)
  exact ⟨h.large, hc.trans h.target, hc.trans h.helper⟩

theorem Band.restrict (b : R.Band H S) (e : Sub ↪ Axis) : (R.restrict e).Band H S :=
  ⟨b.ready.restrict e, b.prime, b.lo, b.hi⟩

theorem Selected.restrict (sel : R.Selected H A D S) (e : Sub ↪ Axis) :
    (R.restrict e).Selected H A D S :=
  ⟨sel.band.restrict e, sel.exists_prime, sel.mass, sel.window, sel.exclude⟩

end Tuning
end Consecutive.IntegerProxy.PrimeTransport
