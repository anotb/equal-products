module

public import Runs.TransportHigh
public import Runs.FibreSelection
public import Runs.PriceEventual

/-!
# The dyadic prime band for integer and algebraic transport

The prime-counting estimate is explicit and elementary. Transfer its
lower-endpoint logarithm to the exact weighted sum used by the price
inequality. No dependence on T enters the choice of primes.
-/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Filter NumberField Real Finset
open Consecutive.Fibre Consecutive.Price.Readout

/-- Exact prime mass in the form needed for the obstruction. -/
def Heavy (χ H : ℝ) (S : Finset ℕ) : Prop :=
  ∀ᶠ T : ℕ in atTop, exp (500 * χ) * ((T : ℝ) * H) ≤
    (simOrders χ T : ℝ) * ∑ p ∈ S, log p

theorem Heavy.of_lower {χ H A : ℝ} {S : Finset ℕ} (hA : 0 < A) (hH : 0 < H)
    (lo : ∀ p ∈ S, A * H < p)
    (h : ∀ T : ℝ, H ≤ T →
      exp (500 * χ) * T * H ≤ simOrders χ T * (S.card : ℝ) * log (A * H)) :
    Heavy χ H S := by
  have hsum : S.card * log (A * H) ≤ ∑ p ∈ S, log p := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp => log_le_log (mul_pos hA hH) (lo p hp).le
  unfold Heavy
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop H)] with T hT
  rw [← mul_assoc]
  exact (h T hT).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

theorem Heavy.mass {P : ProbeParameters} {S : Finset ℕ} (h : Heavy P.X P.H S) :
    ∀ᶠ T : ℕ in atTop,
      exp (500 * P.X) * weight P T ≤ (P.prec T : ℝ) * ∑ p ∈ S, log p :=
  h

variable {Axis : Type} [Fintype Axis]

namespace Tuning

/-- Dyadic input, including the nonempty set of usable primes. -/
structure Selected (R : Tuning Axis) (H A : ℝ) (D : ℕ) (S : Finset ℕ) : Prop where
  band : R.Band H S
  exists_prime : S.Nonempty
  mass : Heavy R.X H S
  window (p) (hp : p ∈ S) : A * H < p ∧ (p : ℝ) ≤ 2 * A * H
  exclude (p) (hp : p ∈ S) : ¬ p ∣ D

theorem select (R : Tuning Axis) (C : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ H : ℝ in atTop, ∀ D : ℕ, 0 < D → log D ≤ C * H →
      R.Selected H A D (simPrimes ⌊A * H⌋₊ D) := by
  obtain ⟨A, hA, h⟩ := simulation_prime_selection R.X C
  have hA' := zero_lt_one.trans_le hA
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_gt_atTop 0, h, R.bands hA'] with H hH sel band
  intro D hD hlog
  obtain ⟨hne, hp, hm⟩ := sel D hD hlog
  exact ⟨band _ (fun p h => ⟨(hp p h).1, (hp p h).2.1, (hp p h).2.2.1⟩), hne,
    Heavy.of_lower hA' hH (fun p h => (hp p h).2.1) hm,
    fun p h => ⟨(hp p h).2.1, (hp p h).2.2.1⟩, fun p h => (hp p h).2.2.2⟩

end Tuning
end Consecutive.IntegerProxy.PrimeTransport
