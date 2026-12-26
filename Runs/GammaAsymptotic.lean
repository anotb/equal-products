module

public import Runs.GammaMiddle
public import Runs.FibreScale

@[expose] public section

/-! The dyadic simulation interval fits the network for all sufficiently
large k. The order of quantifiers permits the height and the label set
to vary after k is fixed. -/

noncomputable section

namespace Consecutive.Gamma.Network

open Real Filter Consecutive.Fibre Consecutive.IntegerProxy
  Consecutive.IntegerProxy.PrimeTransport

theorem eventually_window_bounds {ε A c : ℝ} (χ : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ H : ℝ, c * k * log k ≤ H →
      let d := fibreDegree ε k
      let W := ⌈2 * A * H⌉₊
      0 < d ∧ exp (4 * χ) * d ≤ A * H ∧ A * H ≤ W ∧
        d * log W ≤ exp (-399 * χ) * H := by
  scl unfold [fibreDegree] only [hε, hε', hA, hc]

theorem eventually_window {ε A c : ℝ} (χ : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ P : ProbeParameters, P.X = χ → c * k * log k ≤ P.H →
      let d := fibreDegree ε k
      let W := ⌈2 * A * P.H⌉₊
      Window P d W ∧ ∀ ℓ : ℕ, A * P.H < ℓ → (ℓ : ℝ) ≤ 2 * A * P.H →
        exp (4 * P.X) * d ≤ ℓ ∧ ℓ ≤ W := by
  filter_upwards [eventually_window_bounds χ hε hε' hA hc] with k hk
  intro P hχ hH d W
  obtain ⟨hd, hlo, hle, hbudget⟩ := hk P.H hH
  rw [← hχ] at hlo hbudget
  refine ⟨⟨hd, hlo.trans hle, hbudget⟩, ?_⟩
  intro ℓ h₁ h₂
  exact ⟨hlo.trans h₁.le, Nat.cast_le.mp (h₂.trans (Nat.le_ceil _))⟩

end Consecutive.Gamma.Network
