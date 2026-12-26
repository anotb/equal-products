module

public import Runs.TransportColumn
public import Runs.TransportReaders
import OAI.NumberTheory.Transcendence.Arith.Scl

/-! Keep the matrix and the input-size assumptions common to both schedules. -/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport


attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {L : ℝ} {T d W q : ℕ} {Q : Families P.s P.s}
    {K : Type} [Field K]

open OAI.NumberTheory.ABC

variable {Axis : Type} [Fintype Axis]

structure Signing (P : ProbeParameters) (Axis : Type) [Fintype Axis] where
  M : Fin P.σ.n → Axis → ℤ
  sign : ∀ j x, |M j x| = 1
  moments : Polar.Moments M

namespace Signing

theorem exists_of_dvd (P : ProbeParameters) (Axis : Type) [Fintype Axis]
    (Q : ℕ) (h₂ : 2 ≤ Q) (hQ : ∃ n : ℕ, Q = 2^n)
    (hc : Fintype.card Axis ≤ Q) (hd : Q^2 ∣ P.σ.n) :
    Nonempty (Signing P Axis) := by
  obtain ⟨M, hM, hm⟩ := Polar.signs Q h₂ hQ Axis P.σ.n hc hd
  exact ⟨⟨M, hM, hm⟩⟩

variable (A : Signing P Axis)

def encode (x : P.I × P.Target → Axis → 𝓞 K) (i : P.I) (j : Column P) : 𝓞 K :=
  ∑ a, (A.M j.2 a : 𝓞 K) * x (i,j.1) a

def total (j : Fin P.σ.n) (x : Axis → ℤ) : ℤ :=
  ∑ a, A.M j a * x a

theorem total_bound {x : Axis → ℤ} (j : Fin P.σ.n) {r : ℝ}
    (hx : ∀ a, |(x a : ℝ)| ≤ exp r) :
    |(A.total j x : ℝ)| ≤ Fintype.card Axis * exp r := by
  unfold total
  rw [Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hs : ∑ _a : Axis, exp r = Fintype.card Axis * exp r := by simp
  rw [← hs]
  apply Finset.sum_le_sum
  intro a _
  rw [Int.cast_mul, abs_mul, ← Int.cast_abs, A.sign, Int.cast_one, one_mul]
  exact hx a

theorem total_congr (j : Fin P.σ.n) {x z : Axis → ℤ} {D : ℤ}
    (h : ∀ a, D ∣ x a - z a) : D ∣ A.total j x - A.total j z := by
  rw [total, total, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun a _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (h a) _

theorem total_cast (j : Fin P.σ.n) (x : Axis → ℤ) (R : Type) [CommRing R] :
    (A.total j x : R) = ∑ a, (A.M j a : R) * x a := by
  simp only [total, Int.cast_sum, Int.cast_mul]

end Signing

/-- Coordinate count is fixed before H is chosen. -/
structure Room (P : ProbeParameters) (Axis : Type) [Fintype Axis] : Prop where
  target : Fintype.card Axis ≤ exp (P.H / P.K)
  helper : Fintype.card Axis ≤ exp (span P 391)

theorem Room.target_fee (h : Room P Axis) :
    (Fintype.card Axis : ℝ) * exp (2 * P.H / P.K) ≤ exp (3 * P.H / P.K) := by
  apply (mul_le_mul_of_nonneg_right h.target (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (by congr 1; ring)

theorem Room.helper_fee (h : Room P Axis) :
    (Fintype.card Axis : ℝ) * exp (span P 391) ≤ exp (span P 390) := by
  apply (mul_le_mul_of_nonneg_right h.helper (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  scl unfold [span] only [scale_bounds P]

end Consecutive.IntegerProxy.PrimeTransport
