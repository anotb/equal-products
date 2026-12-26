module

public import Runs.HighLabelsEmbed
public import Runs.TransportMass

/-!
# Simultaneous selection of all simulation primes after fixing the tuning
-/

@[expose] public section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Ratio MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

open Filter Final IntegerProxy.PrimeTransport

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ} {C η : ℝ}

/-- A single dyadic constant works for every sufficiently large
instance. The prime set and all the lifts are independent of T. -/
theorem chosen_primes {Axis : Type} [Fintype Axis] (P : Plan U γ)
    (R : Tuning Axis) (hs : PairShape x k y l M)
    (hω : 0 < ω) (hC : 1 ≤ C) (hη : 0 < η) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n in atTop, ∀ E,
      Frame P (x n) (k n) (y n) (l n) (M n) ω E →
      ∃ S : Finset ℕ,
        R.Selected (C*M n) A (gcdNat (x n) (k n) (y n) (l n)) S ∧
        P.Lifts (x n) (k n) (y n) (l n) (M n) ω η R.s S ∧
        (∀ i, axisCost (x n) (y n) (M n) i ≤ R.K⁻¹) := by
  obtain ⟨A,hA,hp⟩ := R.select (U+1)
  have hc := zero_lt_one.trans_le hC
  have ha := zero_lt_one.trans_le hA
  have hu := P.U_pos
  have ht := (hs.mass_large.const_mul_atTop hc).eventually hp
  have hs' : 0 < R.s := lt_of_lt_of_le (by norm_num : 0 < 10^6) R.s_lo
  refine ⟨A,hA,?_⟩
  filter_upwards [ht, P.axis_eventually (ω:=ω) hs R.K_pos,
    P.lifts_eventually hs hω hη (show 0 < 2*A*C by positivity) hs'] with n hwin hax hl
  intro E h
  have hm := le_mul_of_one_le_left h.mass.le hC
  have hd := h.gcd_log_le.trans (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ U+1))
  have sel := hwin _ (gcdNat_pos (x n) (k n) (y n) (l n)) hd
  refine ⟨_,sel,hl E h _ ?_,hax E h⟩
  intro p he
  obtain ⟨h1,h2⟩ := sel.window p he
  refine ⟨(hm.trans (le_mul_of_one_le_left (mul_pos hc h.mass).le hA)).trans_lt h1,?_⟩
  rw [mul_assoc (2*A)]
  exact h2

/-- This specialization reuses the strongest raw transport saving as
the common weighted probe saving. -/
theorem high_selection (P : Plan U γ) (R : Tuning (Col (P.maxDigits ω)))
    (hs : PairShape x k y l M) (hω : 0 < ω) (hC : 1 ≤ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n in atTop, ∀ E,
      Frame P (x n) (k n) (y n) (l n) (M n) ω E →
      ∃ S : Finset ℕ,
        R.Selected (C*M n) A (gcdNat (x n) (k n) (y n) (l n)) S ∧
        P.Lifts (x n) (k n) (y n) (l n) (M n) ω (exp (-390*R.X)) R.s S ∧
        (∀ i, axisCost (x n) (y n) (M n) i ≤ R.K⁻¹) :=
  P.chosen_primes R hs hω hC (exp_pos _)

end Consecutive.Elim.Plan
