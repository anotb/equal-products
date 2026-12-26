module

public import Runs.ProjFrame
public import Runs.ProjCertified

/-!
# The arithmetic comparison inputs at a fixed pair of intervals

The target height and divisibility conditions are proved jointly with
the decoder. Both use the same leading polynomial, grid and coordinates.
-/

@[expose] public section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Final Filter MvPolynomial NumberField
open OAI.NumberTheory.ABC.Witt
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Consecutive.IntegerProbe Consecutive.Decode Consecutive.IntegerProxy
open Consecutive.IntegerProxy.PrimeTransport Consecutive.Price.Readout

variable {U γ M ω E ρ H ζ : ℝ} {x k y l T J : ℕ} {P : Elim.Plan U γ}
  {z : Rectangle (P.widths k l) → Col (P.Digits x k y l M ω) → ℤ}

namespace Frame

variable (h : Frame P x k y l M ω E) (F : P.Labels x k y l M ω z)
include h F

theorem probe_input
    (a : Parameters (P.price x k y l M) P.g P.multiplierCap (6*U) ρ M E H ζ T J)
    (hf : ‖P.f x k y l M ω‖ ≤ exp M) :
    Input a.prices (sets h.weights_pos (P.price x k y l M) P.g P.multiplierCap T)
      (P.axisWeights x k y l M ω) (P.f x k y l M ω) z |P.shared x k y l| := by
  refine a.input h.weights_pos (h.target_height F) h.f_degree_cap hf h.shared_ne ?_ h.shared_gain
  intro t
  rw [Frame.multiplier F]
  exact (h.targets _ (offset_bound _ t)).1

theorem probe_certified (K : Type) [Field K] {S : Finset ℕ}
    {tuning : Tuning (Col (P.Digits x k y l M ω))}
    (band : tuning.Band H S) (hs : tuning.s = P.m+1)
    (a : Parameters (P.price x k y l M) P.g P.multiplierCap (6*U) ρ M E H ζ T J)
    (hsize : Fintype.card (Col (P.Digits x k y l M ω)) ≤ T)
    (hC : P.multiplierCap + 3 ≤ tuning.σ.Cstar) (hr : tuning.σ.rho ≤ ρ/2) :
    let I := sets h.weights_pos (P.price x k y l M) P.g P.multiplierCap T
    let r := points (P.table k l) z S tuning.s
    Certified T (probeRows (band.params (Rectangle (P.widths k l))) K I (P.f x k y l M ω) T J r)
      (fun i j => (r i j : 𝓞 K)) :=
  P.supply.certified_grid K h.admissible F band hs (gcdNat_pos ..) h.not_zero
    h.weights_pos h.weights_le (offset_injective _) (offset_bound _) h.axes_cost
    a.plan a.order_pos hsize a.order hC hr

end Frame

end Consecutive.Elim.Plan
