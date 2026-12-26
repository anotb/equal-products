module

public import Runs.HighLabelsPrimes
public import Runs.TransportRestrict

/-!
# The high pair supplies all integer labels and the transport obstruction
-/

@[expose] public section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Ratio MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

open Filter Final NumberField IntegerProxy.PrimeTransport

/-- The complete input to both the high-grid rank calculation and
the simultaneous integer transport. No order T has been chosen. -/
structure Prepared (P : Plan U γ) (x k y l : ℕ) (M ω E H A : ℝ)
    (R : Tuning (Col (P.Digits x k y l M ω))) (S : Finset ℕ)
    (z : Rectangle (P.widths k l) → Col (P.Digits x k y l M ω) → ℤ) : Prop where
  frame : P.Frame x k y l M ω E
  family : P.Labels x k y l M ω z
  selected : R.Selected H A (gcdNat x k y l) S
  lifts : P.Lifts x k y l M ω (exp (-390*R.X)) R.s S
  targets : ∀ j i, |(z j i : ℝ)| ≤ exp (2*H/R.K)
  helpers : ∀ p ∈ S, ∀ j i, |((P.table k l).lift (p^R.s) (z j) i : ℝ)| ≤
    exp (exp (-390*R.X)*H)

variable {C H A : ℝ} {S : Finset ℕ}

theorem Frame.prepare (h : P.Frame x k y l M ω E)
    {R : Tuning (Col (P.maxDigits ω))}
    (hh : M ≤ H) (hω : ω ≤ R.K⁻¹)
    (sel : R.Selected H A (gcdNat x k y l) S)
    (lifts : P.Lifts x k y l M ω (exp (-390*R.X)) R.s S)
    (hc : ∀ i, axisCost x y M i ≤ R.K⁻¹) :
    ∃ z, P.Prepared x k y l M ω E H A (R.restrict h.embed) S z := by
  obtain ⟨z,F⟩ := h.exists_labels
  refine ⟨z,h,F,sel.restrict h.embed,lifts,h.target_small F hh R.K_pos hc hω,?_⟩
  intro p hp j i
  exact (lifts.tiny h (exp_pos _).le hp (z j) i).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh (exp_pos _).le))

section Uniform

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ}

theorem prepare_eventually (P : Plan U γ) (R : Tuning (Col (P.maxDigits ω)))
    (hs : PairShape x k y l M) (hω : 0 < ω) (hc : ω ≤ R.K⁻¹) (hC : 1 ≤ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n in atTop, ∀ E,
      ∀ h : Frame P (x n) (k n) (y n) (l n) (M n) ω E,
      ∃ S z, P.Prepared (x n) (k n) (y n) (l n) (M n) ω E (C*M n) A
        (R.restrict h.embed) S z := by
  obtain ⟨A,hA,ha⟩ := P.high_selection R hs hω hC
  refine ⟨A,hA,?_⟩
  filter_upwards [ha] with n hn
  intro E h
  obtain ⟨S,sel,L,hx⟩ := hn E h
  exact ⟨S, h.prepare (le_mul_of_one_le_left h.mass.le hC) hc sel L hx⟩

end Uniform

namespace Prepared

variable {R : Tuning (Col (P.Digits x k y l M ω))}
  {z : Rectangle (P.widths k l) → Col (P.Digits x k y l M ω) → ℤ}
  (D : P.Prepared x k y l M ω E H A R S z)

abbrev params := D.selected.band.params (Rectangle (P.widths k l))

include D

theorem integral :
    Integral D.params (points (P.table k l) z S R.s) :=
  integral_points D.selected.band D.family D.selected.exclude D.targets D.helpers

theorem obstruction (K : Type) [Field K] [NumberField K] (i j t : ℕ) :
    ∀ᶠ T : ℕ in atTop, IsEmpty
      (Price.Readout.Plan D.params T
        (fun a r => (points (P.table k l) z S R.s a r : 𝓞 K))
        (integralMod K D.params) S i j t) :=
  high_obstruction K D.selected D.family D.targets D.helpers i j t

end Prepared

end Consecutive.Elim.Plan
