module

public import Runs.FinalCalibrated

/-! # The observer scale for a calibrated family -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

variable {l : ℕ} {f : Frame l} {p : Params} {ω M : ℝ}

namespace Ready

variable (r : Ready f p ω M)
include r

theorem D_le : p.D ≤ (p.x+p.k)^p.k := by
  have hd : p.D ∣ P p.x p.k := by
    rw [P_eq_factorial_binom]
    exact (strip_dvd (binom p.x p.k) p.b₀).trans (dvd_mul_left _ _)
  have hx : 0 < p.x := by have := r.regime.adm.large; omega
  have hp := (pow_pos (lt_trans hx (Nat.lt_succ_self p.x)) p.k).trans_le (pow_le_P p.x p.k)
  exact (Nat.le_of_dvd hp hd).trans (P_le_pow p.x p.k)

theorem observer : M ≤ (3*f.C+4)*M :=
  le_mul_of_one_le_left r.regime.m_pos.le (by linarith only [f.cap_ge])

theorem precision_bound : 6*((p.b : ℝ)+p.m+1)*ω ≤ f.g := by
  rw [r.power,r.projected]
  linarith only [r.precision.2,mul_nonneg (Nat.cast_nonneg (denExp f.m f.W₀)) r.precision.1.le]

theorem log_mass : p.k * log p.k ≤ M := by
  rw [r.regime.mass]
  exact mul_le_mul_of_nonneg_left (log_mono_nat r.regime.xge) (Nat.cast_nonneg _)

theorem log_magnitude : p.k * log p.x ≤ (3*f.C+4)*M := by
  exact r.regime.mass.symm.trans_le r.observer

end Ready

end Consecutive.Final.Fixed
