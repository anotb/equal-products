module

public import Runs.TransportPlain
import OAI.NumberTheory.Transcendence.Arith.Scl

/-! The all-integer version gives matrix congruences modulo the global
prime powers, and therefore at every extension of each simulation place. -/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport


attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {L : ℝ} {T d W q : ℕ} {Q : Families P.s P.s}
    {K : Type} [Field K]


variable {Axis : Type} [Fintype Axis]

theorem Room.integer_fee (h : Room P Axis) :
    (Fintype.card Axis : ℝ) * exp (span P 390) ≤ exp (span P 388) := by
  apply (mul_le_mul_of_nonneg_right h.helper (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  scl unfold [span] only [scale_bounds P]

/-- A family of ordinary integer lifts. -/
structure Integral (P : ProbeParameters) (x : P.I × P.Target → Axis → ℤ) : Prop where
  room : Room P Axis
  small (l a) : |(x (P.star,l) a : ℝ)| ≤ exp (2 * P.H / P.K)
  tiny (i) (hi : i ≠ P.star) (l a) : |(x (i,l) a : ℝ)| ≤ exp (span P 390)
  cong (i) (hi : i ≠ P.star) (l a) :
    (P.prime i : ℤ)^P.s ∣ x (P.star,l) a - x (i,l) a

variable {x : P.I × P.Target → Axis → ℤ}

theorem Integral.small_sums (A : Signing P Axis) (h : Integral P x) :
    Small P (fun i j => A.total j.2 (x (i,j.1))) :=
  ⟨fun j => (A.total_bound j.2 (h.small j.1)).trans h.room.target_fee,
    fun i hi j => (A.total_bound j.2 (h.tiny i hi j.1)).trans h.room.integer_fee,
    fun i hi j => A.total_congr j.2 (h.cong i hi j.1)⟩

theorem Integral.readers (K : Type) [Field K] [CharZero K] (A : Signing P Axis)
    (h : Integral P x) :
    ∃ e : ℕ, ∀ᶠ T : ℕ in atTop,
      ∃ r : Readers P T (A.encode (fun i a => (x i a : 𝓞 K))) (integralMod K P),
        Fintype.card r.b.D ≤ T ^ e := by
  have t := integer_readers K P _ (h.small_sums A)
  have he : A.encode (fun i a => (x i a : 𝓞 K)) =
      (fun i (j : Column P) => (A.total j.2 (x (i,j.1)) : 𝓞 K)) := by
    funext i j
    exact (A.total_cast _ _ _).symm
  rw [he]
  exact t

end Consecutive.IntegerProxy.PrimeTransport
