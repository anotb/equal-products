module

public import Runs.GammaWindow
public import Runs.FlatLabels

@[expose] public section

/-! Uniform common-field bounds for raw algebraic labels at every embedding.
These bounds do not depend on the degree of the field containing the roots. -/

noncomputable section

namespace Consecutive.Gamma.Network

open Polynomial NumberField Real Consecutive.IntegerProxy
  Consecutive.IntegerProxy.PrimeTransport Consecutive.Flat Consecutive.Fibre
open OAI.NumberTheory.Transcendence.Arith (FinPlace)

variable {P : ProbeParameters} {d W ℓ : ℕ} {K : Type} [Field K]
    [hp : Fact ℓ.Prime] {x c u k : ℤ} {z : ℤ_[ℓ]} {β : 𝓞 K} {U : ℤ[X]}

theorem coefficient_bound {H : ℝ} (hH : 0 ≤ H) (hm : (mass U : ℝ) ≤ exp H) :
    log⁺ (coeffNorm U) ≤ H := by
  rw [← mass_eq_coeffNorm, Real.posLog_eq_log_max_one (Nat.cast_nonneg _)]
  exact (Real.log_le_iff_le_exp (by positivity)).mpr (max_le (Real.one_le_exp hH) hm)

theorem mass_bound {H : ℝ} (hm : log⁺ (coeffNorm U) ≤ H) :
    (mass U : ℝ) ≤ exp H := by
  rw [← mass_eq_coeffNorm, Real.posLog_eq_log_max_one (Nat.cast_nonneg _)] at hm
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).mp hm)

theorem coordinate_excess (w : Window P d W) (hl : ℓ ≤ W) :
    (↑(scaleCost P.s + rootCost P.s) : ℝ) * d * log (ℓ : ℝ) ≤ span P 395 := by
  have hc : (↑(scaleCost P.s + rootCost P.s) : ℝ) ≤ exp P.X := by
    scl unfold [scaleCost, proxyCost, fibreCost, multiplierCost, derivativeCost, rootCost]
      only [scale_bounds P]
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hp.out.pos) (Nat.cast_le.mpr hl : (ℓ : ℝ) ≤ W)
  scl unfold [span] only [scale_bounds P, w.large, w.positive, w.budget, hlog, hc]

theorem coordinate_arch (w : Window P d W) (hl : ℓ ≤ W)
    (g : Place ℓ d P.s x c u k z) (hβ : atRoot (fibrePolynomial ℤ d c) β = 0)
    (hd : U.natDegree ≤ d) (hm : (mass U : ℝ) ≤ exp (span P 391))
    (v : InfinitePlace K) :
    v (↑(coordinate (fibrePolynomial ℤ d c) U u k ℓ P.s β) : K) ≤ exp (span P 390) := by
  have hμ := coefficient_bound (span_pos P 391).le hm
  have h := (g.coordinate_height hβ hd v).trans (add_le_add hμ (coordinate_excess w hl))
  have he : log⁺ (v (↑(coordinate (fibrePolynomial ℤ d c) U u k ℓ P.s β) : K)) ≤
      span P 390 := h.trans (by scl unfold [span] only [scale_bounds P])
  rw [Real.posLog_eq_log_max_one (apply_nonneg _ _)] at he
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).mp he)

omit [hp : Fact ℓ.Prime] in
theorem coordinate_finite [NumberField K] (F U : ℤ[X]) (β : 𝓞 K) (v : FinPlace K) :
    v.abv (↑(coordinate F U u k ℓ P.s β) : K) ≤ 1 := v.abv_le_one _

end Consecutive.Gamma.Network
