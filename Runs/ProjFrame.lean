module

public import Runs.ProjSmall
public import Runs.HighLabelsFrameBound
public import Runs.CRTProbeParameters

/-! Degree, input heights and arithmetic savings in the high pair. -/

@[expose] public section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Final Filter MvPolynomial
open OAI.NumberTheory.ABC.Witt
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

def multiplierCap (P : Plan U γ) : ℝ :=
  movingCap P.A P.e P.C₀ P.W₀ P.δ U P.G P.R

abbrev axisWeights (P : Plan U γ) (x k y l : ℕ) (M ω : ℝ) :=
  weights (P.Digits x k y l M ω) (axisCost x y M) ω

def price (P : Plan U γ) (x k y l : ℕ) (M : ℝ) :=
  P.Δ x k y l M + P.τ x k y l M

namespace Frame

variable (h : Frame P x k y l M ω E)
include h

lemma f_degree :
    Deg (P.axisWeights x k y l M ω) (P.price x k y l M + P.g) (P.f x k y l M ω) :=
  h.admissible.degree

lemma f_degree_cap :
    Deg (P.axisWeights x k y l M ω) P.multiplierCap (P.f x k y l M ω) :=
  h.f_degree.mono (h.admissible.gamma_le_cap P.C₀)

lemma shared_ne : P.shared x k y l ≠ 0 := by
  exact (h.targets 0 (fun i => by simp)).2.1

lemma shared_gain :
    (P.price x k y l M - P.g)*M ≤ log (P.shared x k y l) :=
  (h.targets 0 (fun i => by simp)).2.2.2.2

lemma norm_bound (hle : 2*P.e+P.N ≤ max k l) :
    let D := (↑(max k l) : ℝ)
    let C := 2 * Direction.cap P.e * (P.N : ℝ)
    ‖P.f x k y l M ω‖ ≤ exp (P.b * log (P.lenCap ω) + C * (D * log D)) := by
  refine (mZero_exp _ P.supply.cap (P.len_pos _ _ _ _) hle).trans ?_
  have he := log_le_log (Nat.cast_pos.mpr (P.len_pos (dNorm x k y l M)
    (P.τ x k y l M) ω divSlot)) (Nat.cast_le.mpr (h.len_bound divSlot))
  gcongr

end Frame

section Asymptotic
variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ} {ε : ℝ}

/-- Coefficient sum at the auxiliary evaluation points. -/
theorem leading_eventually (P : Plan U γ) (hs : PairShape x k y l M) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖(P.table (k n) (l n)).t‖ ≤ exp (ε * M n) := by
  let len : Entry Unit → ℕ := fun _ => 1
  have hi : Function.Injective (HighLabels.axis (len:=len)) := fun _ _ h => Sum.inl.inj h
  filter_upwards [mZero_small hs P.N 0 len P.supply.cap (by exact Nat.zero_lt_one) hε] with n hn
  rw [mZero, pow_zero, one_mul, norm_rename hi] at hn
  exact hn

/-- The target polynomial has the same small-height estimate even if the
digit counts vary across the sequence. -/
theorem multiplier_eventually (P : Plan U γ) (hs : PairShape x k y l M)
    (ω : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ E, Frame P (x n) (k n) (y n) (l n) (M n) ω E →
      ‖P.f (x n) (k n) (y n) (l n) (M n) ω‖ ≤ exp (ε * M n) := by
  let C : ℝ := 2 * Direction.cap P.e * P.N
  have hC : 0 ≤ C := by unfold C; positivity
  let d := (P.b:ℝ) * log (P.lenCap ω)
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _)
    (log_nonneg (Nat.one_le_cast.mpr (HighLabels.length_pos ..)))
  filter_upwards [hs.max_tendsto.eventually (eventually_ge_atTop (2*P.e+P.N)),
    hs.small_const d (ε/2) (by positivity), hs.small (ε/2/(C+1)) (by positivity)]
    with n hn hd' hs'
  intro E h
  refine (h.norm_bound hn).trans (exp_le_exp.mpr ?_)
  have h1 : 1 ≤ (↑(max (k n) (l n)) : ℝ) :=
    Nat.one_le_cast.mpr (h.kpos.trans_le (le_max_left ..))
  have h2 := mul_le_mul_of_nonneg_left h1 hd
  rw [mul_one, mul_comm] at h2
  rw [div_mul_eq_mul_div] at hs'
  have h3 := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hs'
  have h4 := mul_nonneg (zero_le_one.trans h1) (log_nonneg h1)
  change d + C * _ ≤ _
  linarith only [h2, hd', h3, h4]

end Asymptotic

end Consecutive.Elim.Plan
