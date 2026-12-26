module

public import Runs.TransportAlgebraicObstruction
public import Runs.GammaSimulation
public import OAI.NumberTheory.Transcendence.Arith.Scl

@[expose] public section

/-! Choosing a network frame simultaneously with the dyadic simulation
primes and the degree-d fibres. The selected scale A is independent of
the endpoints and of the interval length. -/

noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Filter NumberField Real Polynomial
open Consecutive.Fibre

variable {Axis : Type} [Fintype Axis]
    {R : Tuning Axis} {ε δ A c : ℝ} {U : ℕ}

namespace Tuning

theorem frame_of_simulation (R : Tuning Axis)
    (hε : 0 < ε) (hε' : ε < 1) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ (H : ℝ), c * k * log k ≤ H →
      ∀ {S : Finset ℕ} {V B : ℝ} {x D N : ℕ},
      SimulationSet S R.X A H V B x D (fibreDegree ε k) N R.s →
      Frame R H (fibreDegree ε k) ⌈2*A*H⌉₊ S := by
  obtain ⟨M, hm⟩ := eventually_atTop.1 R.ready
  have large : ∀ᶠ k : ℕ in atTop, M ≤ c * k * log k := by scl only [hc]
  filter_upwards [large, Gamma.simulation_window R.X hε hε' hA hc]
    with k hk hwin
  intro H hH S V B x D N hs
  have ready : R.Ready H := hm H (hk.trans hH)
  have hpos : 0 < H := (exp_pos _).trans_le ready.large
  obtain ⟨w, h₁, h₂⟩ := hwin (R.base Unit ready) rfl hH hs
  exact ⟨ready, w.positive, w.large, w.budget, h₁, h₂, hs.nonempty,
    Heavy.of_lower hA hpos (fun _ hp => (hs.primes _ hp).2.1) hs.weight⟩

/-- All local data, prime mass, and network size conditions at once. -/
theorem choose_simulation (R : Tuning Axis) (C : ℝ)
    (hU : 0 < U) (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ k : ℕ in atTop, ∀ (x D : ℕ) (H : ℝ),
      k ≤ x → 0 < D → D ≤ (x + k) ^ k → k * log x ≤ H →
      let d := fibreDegree ε k
      let S := simPrimes ⌊A * H⌋₊ (excluded D x d)
      SimulationSet S R.X A H (C*k) ((U * ε + δ) * H) x D d (U * k) R.s ∧
      Frame R H d ⌈2*A*H⌉₊ S := by
  have hs : 0 < R.s := lt_of_lt_of_le (by norm_num) R.s_lo
  obtain ⟨A, hA, hsim⟩ := simulation_sets R.X C hU hs hε hε' hδ
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hsim,
    R.frame_of_simulation hε (by linarith : ε < 1) (zero_lt_one.trans_le hA) zero_lt_one]
    with k hk hu hf
  intro x D H hx hD hD' hH d S
  have localSet := hu x D H hx hD hD' hH
  refine ⟨localSet, hf H ?_ localSet⟩
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (Nat.cast_le.mpr hx))
    (Nat.cast_nonneg k)).trans hH

end Tuning
end Consecutive.IntegerProxy.PrimeTransport
