module

public import Runs.TransportSigning
import OAI.NumberTheory.ABC.Transport.Good

/-! Integer networks over a number field. -/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport


attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {L : ℝ} {T d W q : ℕ} {Q : Families P.s P.s}
    {K : Type} [Field K]

open OAI.NumberTheory.ABC.Transport (red red_mul)

variable [CharZero K]

/-- Ordinary integer labels yield the stronger global divisibility. -/
def integralMod (K : Type) [Field K] (P : ProbeParameters) (i : P.I)
    (b : ℕ) (x y : 𝓞 K) : Prop :=
  (P.prime i : 𝓞 K)^b ∣ x - y

variable {y : P.I → Column P → ℤ}

theorem Buffered.integral_cong
    (b : Buffered P L T Q.onInt y) (i : P.I) (hi : i ≠ P.star)
    (j : Column P) (r s : b.D) :
    integralMod K P i (P.prec T) ((Buffered.Family.ofInt (K := K) b).total i j r s)
      ((Buffered.Family.ofInt (K := K) b).total P.star j r s) := by
  let M (i : P.I) := b.back * b.outward i j * b.via
  have red_eq : red (P.prime i ^ P.prec T) (M i) =
      red (P.prime i ^ P.prec T) (M P.star) := by
    simp only [M, red_mul, b.outward_cong i hi j]
  have he : (M i r s : ZMod (P.prime i ^ P.prec T)) = (M P.star r s : ZMod _) :=
    congrArg (fun A => A r s) red_eq
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow] at he
  have to_int (u : P.I) :
      (Buffered.Family.ofInt (K := K) b).total u j = castMatrix K (M u) := by
    change castMatrix K (b.back * b.outward u j) * castMatrix K b.via = _
    unfold M
    simp only [castMatrix, Matrix.map_mul]
  rw [to_int, to_int]
  have H := map_dvd (Int.castRingHom (𝓞 K)) he
  rw [map_sub, map_pow, map_natCast] at H
  exact H

theorem integer_readers (K : Type) [Field K] [CharZero K] (P : ProbeParameters)
    (y : P.I → Column P → ℤ) (h : Small P y) :
    ∃ e : ℕ, ∀ᶠ T : ℕ in atTop, ∃ r : Readers P T (fun i j => (y i j : 𝓞 K)) (integralMod K P),
      Fintype.card r.b.D ≤ T ^ e := by
  obtain ⟨L, e, _, _, hs⟩ := buffered_networks P
  refine ⟨2 * e, ?_⟩
  filter_upwards [OAI.NumberTheory.ABC.Assembly.eventually_fit P.σ
    ((eventually_ge_atTop (P.s^3)).and hs)] with T hT
  obtain ⟨q, fit, hq, hs⟩ := hT
  let shape : Shape P.s P.s := ⟨id, monotone_id, Function.surjective_id⟩
  obtain ⟨Q, str, grid⟩ := Decode.exists_readers shape P.σ.a q hq
    P.σ.a_pos P.σ.a_le
  obtain ⟨b, _, hc⟩ := hs T Q.onInt y 1 one_pos fit.lo fit.hi str.onInt h
  refine ⟨⟨q, fit, Q, shape, str, grid, L, y, b, Buffered.Family.ofInt b,
    b.integral_cong⟩, ?_⟩
  rw [one_mul] at hc
  rw [pow_mul]
  exact hc.trans (Nat.pow_le_pow_left fit.q_le _)

end Consecutive.IntegerProxy.PrimeTransport
