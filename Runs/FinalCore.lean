module

public import Runs.FinalSetup

/-! # An integer divisor at every translated target -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

def radius (g : ℝ) (k : ℕ) := ⌊g*k/8⌋₊

def shared (p : Params) (g : ℝ) :=
  p.D ^ p.b * (binomCore p.x p.n (radius g p.k) * p.y ^ p.m)

variable {p : Params} {N : ℕ} {ω g M : ℝ} {u : ℤ}

theorem radius_upper (hg : 0 < g) (k : ℕ) :
    (radius g k : ℝ) ≤ g*k/8 := Nat.floor_le (by positivity)

theorem radius_lower {k : ℕ} (hg : 16 ≤ g*k) :
    g*k/16 ≤ (radius g k : ℝ) := by
  unfold radius
  linarith only [hg,Nat.lt_floor_add_one (g*k/8)]

namespace Regime

variable (h : Regime p N ω g M)
include h

theorem radius_small : 2*radius g p.k ≤ p.k := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [radius_upper h.gpos p.k,
    mul_le_mul_of_nonneg_right h.gsmall (Nat.cast_nonneg p.k),Nat.cast_nonneg (α:=ℝ) p.k]

theorem radius_loss :
    2*radius g p.k*(log p.x-log p.k) ≤ g*M/4 := by
  have h₁ := mul_le_mul_of_nonneg_right (radius_upper h.gpos p.k)
    (sub_nonneg.mpr (log_mono_nat h.xge))
  rw [h.mass]
  linarith only [h₁,mul_nonneg (mul_nonneg h.gpos.le (Nat.cast_nonneg p.k))
    (log_nat_nonneg p.k)]

omit h in
theorem x_offset (hu : |u| ≤ (radius g p.k : ℤ)) :
    p.X₀ u ≤ p.x + radius g p.k ∧ p.x ≤ p.X₀ u + radius g p.k := by
  rw [abs_le] at hu
  unfold Params.X₀
  omega

theorem shared_pos : 0 < shared p g :=
  Nat.mul_pos (Nat.pow_pos p.D_pos) (Nat.mul_pos (binomCore_pos ..) (Nat.pow_pos h.adm.y))

theorem divisor (hu : |u| ≤ (radius g p.k : ℤ)) :
    shared p g ∣ p.D^p.b * p.t₀ u ∧
    log (p.t₀ u) ≤ (lead p M+ω)*M ∧
    (fixedΓ p (xWeight p M) (yWeight p M) (gain p M)-g)*M ≤ log (shared p g) := by
  have hn : p.k ≤ p.n := h.degree.symm ▸ Nat.le_mul_of_pos_left _ h.positive
  obtain ⟨h₁,h₂⟩ := x_offset hu
  obtain ⟨hd,_,_,ht,hc⟩ := normalized_target_and_core h.positive
    (Nat.pow_pos p.D_pos (n:=p.b)) h.adm.clearing h.adm.y h.kpos h.xge hn h.degree.le
    (h.radius_small.trans hn) h₁ h₂ (m:=p.m)
  refine ⟨hd,?_,?_⟩
  · rw [add_mul,h.lead_mass]
    unfold Params.t₀ Params.tx
    linarith only [ht,h.clearing,h.targetError,mul_pos h.ωpos h.m_pos]
  · change ((gain p M+lead p M)-g)*M ≤ log (shared p g)
    rw [sub_mul,add_mul,h.lead_mass,h.gain_mass]
    unfold shared
    linarith only [hc,h.coreError,h.radius_loss,mul_pos h.gpos h.m_pos]

end Regime

end Consecutive.Final.Fixed
