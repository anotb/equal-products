module

public import Runs.GammaNetwork

@[expose] public section

/-! Uniform windows for all fibres of a fixed degree. -/

noncomputable section

namespace Consecutive.Gamma.Network

open Real Filter OAI.NumberTheory.ABC Consecutive.IntegerProxy
  Consecutive.IntegerProxy.PrimeTransport Consecutive.Flat Correction
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

def degree (P : ProbeParameters) (d : ℕ) := degreeCost P.s * d
def radiusBase (P : ProbeParameters) := ⌈exp (span P 365)⌉₊

/-- The widest allowed prime W may be shared by all labels. -/
structure Window (P : ProbeParameters) (d W : ℕ) : Prop where
  positive : 0 < d
  large : exp (4 * P.X) * d ≤ W
  budget : (d : ℝ) * log W ≤ span P 399

variable {P : ProbeParameters} {d W : ℕ} {L : ℝ}

theorem count_window (P : ProbeParameters) (hd : 0 < d) :
    (count P (degree P d) : ℝ) ≤ exp (4 * P.X) * d := by
  apply (count_upper P _).trans
  scl unfold [degree, degreeCost] only [scale_bounds P, hd]

theorem count_le_prime {i : P.I} (hd : 0 < d)
    (h : exp (4 * P.X) * d ≤ P.prime i) :
    count P (degree P d) ≤ P.prime i :=
  Nat.cast_le.mp ((count_window P hd).trans h)

theorem radius_upper (P : ProbeParameters) : log (radiusBase P) ≤ span P 360 := by
  scl unfold [radiusBase, span] only [scale_bounds P]

namespace Window

variable (w : Window P d W)
include w

theorem widths (hL : span P 300 ≤ L) :
    Widths P.s L (degree P d) (radiusBase P) (W^6) (count P (degree P d)) (accuracy P) := by
  have hN : (degree P d : ℝ) ≤ exp P.X * d := by
    scl unfold [degree, degreeCost] only [scale_bounds P, w.positive]
  apply uniform_widths
  · scl only [scale_bounds P, w.large, w.positive]
  · exact Nat.ceil_pos.mpr (exp_pos _)
  · scl unfold [accuracy] only [scale_bounds P, w.large, w.positive]
  · scl only [scale_bounds P, w.large, w.positive, hN]
  · exact Nat.cast_le.mp ((count_window P w.positive).trans w.large)
  · exact Nat.ceil_pos.mpr (exp_pos _)
  · apply le_trans _ hL
    scl unfold [span] only [scale_bounds P, w.large, w.positive, hN, w.budget, radius_upper P]

theorem small {ℓ : ℕ} (hl : ℓ ≤ W) :
    ((degree P d : ℝ) + P.s) * log ℓ ≤ span P 380 := by
  have hN : (degree P d : ℝ) + P.s ≤ exp P.X * d := by
    scl unfold [degree, degreeCost] only [scale_bounds P, w.positive]
  by_cases h0 : ℓ = 0
  · simpa [h0] using (span_pos P 380).le
  have hlog : log ℓ ≤ log W := log_le_log (by positivity) (Nat.cast_le.mpr hl)
  scl unfold [span] only [scale_bounds P, w.large, w.positive, w.budget, hlog, hN]

theorem mass_ok {ℓ : ℕ} (hp : 0 < ℓ) (hl : ℓ ≤ W) {n : ℕ}
    (hn : (n : ℝ) ≤ exp (span P 390)) :
    ℓ ^ (fibreCost P.s * d * totalCost P.s) * (1 + n) ≤ radiusBase P := by
  have hc : (fibreCost P.s : ℝ) * totalCost P.s ≤ exp P.X := by
    scl unfold [fibreCost, totalCost, degreeCost, firstCost] only [scale_bounds P]
  have hlog : log ℓ ≤ log W := log_le_log (by positivity) (Nat.cast_le.mpr hl)
  have hu : (ℓ : ℝ) ^ (fibreCost P.s * d * totalCost P.s) ≤ exp (span P 380) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow]
    push_cast
    rw [mul_right_comm (fibreCost P.s : ℝ)]
    scl unfold [span] only [scale_bounds P, w.large, w.positive, w.budget, hlog, hc]
  apply (Nat.cast_le (α := ℝ)).mp
  apply le_trans _ (Nat.le_ceil (exp (span P 365)))
  push_cast
  scl unfold [span] only [scale_bounds P, hu, hn]

theorem proxy_ok {ℓ : ℕ} (hp : 0 < ℓ) (hl : ℓ ≤ W) {y : ℤ}
    (hy : y.natAbs ≤ ℓ ^ (proxyCost P.s * d)) : |(y : ℝ)| ≤ exp (span P 388) := by
  have hc : (proxyCost P.s : ℝ) ≤ exp P.X := by
    scl unfold [proxyCost, fibreCost, multiplierCost] only [scale_bounds P]
  have hlog : log ℓ ≤ log W := log_le_log (by positivity) (Nat.cast_le.mpr hl)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  apply (Nat.cast_le.mpr hy).trans
  rw [Nat.cast_pow]
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow, Nat.cast_mul]
  scl unfold [span] only [scale_bounds P, w.large, w.positive, w.budget, hlog, hc]

end Window

/-- Repetition factor required by the integer network. -/
def extra (P : ProbeParameters) (d W : ℕ) (L : ℝ) (q : ℕ) :=
  length P.s L (degree P d) (radiusBase P) (W^6) (count P (degree P d)) (orders P q)

theorem extra_poly (P : ProbeParameters) (d W : ℕ) (L : ℝ) :
    ∀ᶠ q : ℕ in atTop, extra P d W L q ≤ q^2 :=
  length_poly _ _ _ _ _ _ (exp_pos _) (step_one P)

theorem extra_pos (C : Setup P) (d W : ℕ) (L : ℝ) : 0 < extra P d W L C.q := by
  let : NeZero (count P (degree P d)) := ⟨(count_pos _ _).ne'⟩
  let : NeZero (orders P C.q) := ⟨(fit C (degree P d)).2.ne'⟩
  unfold extra length
  exact Fintype.card_pos

end Consecutive.Gamma.Network
