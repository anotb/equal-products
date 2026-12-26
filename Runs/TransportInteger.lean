module

public import Runs.TransportNetworkExistence
import OAI.NumberTheory.ABC.Transport.Good
import OAI.NumberTheory.ABC.Decoder.Group

/-! Closing the network at the integral proxy, with no further correction. -/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

attribute [local instance] s_ne_zero

lemma allowance_nonneg (P : ProbeParameters) (T : ℕ) (i : P.I) : 0 ≤ allowance P T i := by
  have hh := H_pos P
  have hs : 0 < P.σ.S := lt_of_lt_of_le (by norm_num) P.σ.hS
  unfold allowance Scale.zeta height
  split <;> positivity

lemma err_nonneg (P : ProbeParameters) : 0 ≤ error P := (exp_pos _).le

variable {P : ProbeParameters} {L : ℝ} {T : ℕ} {W : PacketSys (G P.s ℤ)}
    {y : P.I → P.Target × Fin P.σ.n → ℤ}

/-- Return contraction, left translated to the endpoint of the central move. -/
def Buffered.close (b : Buffered P L T W y) : Network P T W y where
  start := b.start
  hub := b.hub
  D := b.D
  size_minus := b.size_minus
  size_plus := b.size_plus
  minus := b.minus
  plus := b.plus
  minus_even := b.minus_even
  plus_even := b.plus_even
  via := b.via
  leg i j := b.back * b.outward i j
  via_good := b.via_good
  leg_good i j := by
    have h := (b.outward_good i j).trans ((b.back_good i).leftTranslate (central P.s (y i j)))
    simp_rw [← central_comm]
    exact h.mono (show _ ≤ allowance P T i by linarith only [allowance_nonneg P T i])
      (show _ ≤ error P by linarith only [err_nonneg P])
  leg_cong i hi j := by rw [red_mul, red_mul, b.outward_cong i hi j]

/-- Integer simultaneous transport with the stated prime and precision ranges. -/
theorem networks_exist : NetworksExist := by
  intro P
  obtain ⟨_, e, _, _, h⟩ := buffered_networks P
  refine ⟨e, ?_⟩
  filter_upwards [h] with q hq
  intro T W y hT hT' str h₁ h₂ h₃
  obtain ⟨b, _, hb⟩ := hq T W y 1 one_pos hT hT' str ⟨h₁, h₂, h₃⟩
  rw [one_mul] at hb
  exact ⟨b.close, hb⟩

end Consecutive.IntegerProxy.PrimeTransport
