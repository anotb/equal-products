module

public import Runs.DecodeSchedule
public import Runs.FinalPrices

/-!
# Specializing the common detector scales

Each axis type embeds into the bounded master type, preserving signs and
all scalar parameters. The ordinary-channel loss and the fibre clearing
cost fit the same scale.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed.Frame.Schedule

open Real Filter Ratio Realize Detect
open IntegerProxy.PrimeTransport (Tuning)

variable {l : ℕ} {f : Frame l} (s : f.Schedule) {p : Params} {M : ℝ}

/-- Width used in the scalar label count. -/
def δ := min (f.g^2) s.ω

theorem δ_pos : 0 < s.δ :=
  lt_min (sq_pos_of_pos (f.gpos s.positive)) s.precision.1

theorem δ_le : s.δ ≤ s.ω := min_le_right _ _

theorem δ_count (r : Ready f p s.ω M) :
    s.δ ≤ Fintype.card (Index f p) * xWeight p M := by
  exact (min_le_left _ _).trans ((by linarith only [sq_nonneg f.g] :
    f.g^2 ≤ 4*f.g^2).trans r.count_lower)

theorem channels (r : Ready f p s.ω M) :
    Price.Numeric.channelFloor s.R.σ.S (log 18)
      (Consecutive.Label.basisCost {z : Label f p s.ω M // z ≠ .x}
        (fixedC p f.A f.C₀ f.W₀ f.N f.R) s.ρ s.δ 1) ≤ s.R.σ.n := by
  rw [r.cap_eq]
  refine Decode.feeCut_le (σ:=s.R.σ) s.fee _ ?_
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans (r.dim.trans (Nat.le_succ _))

/-- Positive slack when selecting all auxiliary primes. -/
def τ := exp (-500*s.R.X)/100

theorem τ_pos : 0 < s.τ := by unfold τ; positivity

theorem τ_bound : f.U*s.ε+s.τ ≤ exp (-500*s.R.X)/50 := by
  unfold τ
  linarith only [s.clearing]

def B (H : ℝ) := (f.U*s.ε+s.τ)*H

theorem B_bound {H : ℝ} (hH : 0 ≤ H) : s.B H ≤ exp (-392*s.R.X)*H := by
  apply mul_le_mul_of_nonneg_right _ hH
  apply s.τ_bound.trans
  have hx : -500*s.R.X ≤ -392*s.R.X := by linarith only [s.R.X_pos]
  linarith only [Real.exp_le_exp.mpr hx,exp_pos (-392*s.R.X)]

theorem zeta_pos : 0 < s.R.σ.zeta := by
  exact one_div_pos.mpr (by linarith only [s.R.σ.hS])

theorem restriction (r : Ready f p s.ω M) :
    Nonempty (Option (Label f p s.ω M) ↪ Fin (f.dim s.ω+1)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_option,Fintype.card_fin]
  exact Nat.succ_le_succ r.dim

def embedding (r : Ready f p s.ω M) : Option (Label f p s.ω M) ↪ Fin (f.dim s.ω+1) :=
  Classical.choice (s.restriction r)

abbrev tuning (r : Ready f p s.ω M) : Tuning (Option (Label f p s.ω M)) :=
  s.R.restrict (s.embedding r)

end Consecutive.Final.Fixed.Frame.Schedule
