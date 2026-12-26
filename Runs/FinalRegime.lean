module

public import Runs.FinalRadix

/-! # Arithmetic estimates for one fixed-length instance -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

def xWeight (p : Params) (M : ℝ) := (log p.x - log p.k)/M
def yWeight (p : Params) (M : ℝ) := log p.y/M
def dWeight (p : Params) (M : ℝ) := log p.D/M
def lead (p : Params) (M : ℝ) := p.n*xWeight p M + p.m*yWeight p M
def gain (p : Params) (M : ℝ) := p.b*dWeight p M
def residual (p : Params) (M ω : ℝ) := lead p M + 3*ω

/-- All hypotheses are finite inequalities. They are independent of
the certificate prime and uniform over all target shifts. -/
structure Regime (p : Params) (N : ℕ) (ω g M : ℝ) : Prop where
  adm : Admissible p
  kpos : 0 < p.k
  ylarge : p.l ≤ p.y
  lpos : 0 < p.l
  logx : 1 ≤ log p.x
  mass : M = p.k * log p.x
  gpos : 0 < g
  gsmall : g ≤ 1/64
  ωpos : 0 < ω
  small : 2*ω ≤ g
  first : 2 ≤ g*p.k
  xwidth : p.Bx = ⌊g*p.k⌋₊
  twidth : p.Bθ = ⌊g/ω⌋₊
  positive : 0 < N
  degree : p.n = N*p.k
  radixLower : ω*M ≤ log p.θ
  radixUpper : log p.θ ≤ 2*ω*M
  clearing : log p.B₀ ≤ ω*M/4
  targetError : p.n*(log ↑(2*N+1)+1) ≤ ω*M/2
  coreError : p.n*(log N+14) ≤ g*M/2
  xsmall : xWeight p M ≤ ω
  xlower : 32*g ≤ p.k*xWeight p M
  ylower : 32*g ≤ yWeight p M
  yupper : yWeight p M + 3*ω ≤ 0.35
  dlower : 0.6 ≤ dWeight p M
  dupper : dWeight p M ≤ 2

variable {p : Params} {N : ℕ} {ω g M : ℝ}

namespace Regime

variable (h : Regime p N ω g M)
include h

theorem m_ge : (p.k : ℝ) ≤ M :=
  h.mass.symm ▸ le_mul_of_one_le_right (Nat.cast_nonneg _) h.logx

theorem m_pos : 0 < M := (Nat.cast_pos.mpr h.kpos).trans_le h.m_ge

theorem wsmall : ω ≤ 1 := by linarith only [h.small,h.gsmall]

theorem xge : p.k ≤ p.x := by have := h.adm.large; omega

theorem x_nonneg : 0 ≤ xWeight p M :=
  div_nonneg (sub_nonneg.mpr (log_mono_nat h.xge)) h.m_pos.le

theorem y_nonneg : 0 ≤ yWeight p M := div_nonneg (log_nat_nonneg _) h.m_pos.le

theorem d_nonneg : 0 ≤ dWeight p M := by linarith only [h.dlower]

theorem lead_nonneg : 0 ≤ lead p M :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) h.x_nonneg)
    (mul_nonneg (Nat.cast_nonneg _) h.y_nonneg)

theorem x_mass : xWeight p M * M = log p.x - log p.k := div_mul_cancel₀ _ h.m_pos.ne'

theorem y_mass : yWeight p M * M = log p.y := div_mul_cancel₀ _ h.m_pos.ne'

theorem d_mass : dWeight p M * M = log p.D := div_mul_cancel₀ _ h.m_pos.ne'

theorem lead_mass : lead p M * M = p.n*(log p.x-log p.k) + p.m*log p.y := by
  unfold lead
  rw [add_mul, mul_assoc,h.x_mass,mul_assoc,h.y_mass]

theorem gain_mass : gain p M * M = log ↑(p.D^p.b) := by
  unfold gain
  rw [mul_assoc,h.d_mass,log_nat_pow]

theorem x_upper : p.k*xWeight p M ≤ 1 := by
  unfold xWeight
  rw [← mul_div_assoc,div_le_iff₀ h.m_pos,one_mul,h.mass]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (log_nat_nonneg _)) (Nat.cast_nonneg _)

theorem bx_le : p.Bx ≤ p.k := by
  rw [h.xwidth]
  apply Nat.cast_le (α:=ℝ) |>.mp
  have hg := h.gpos
  exact (Nat.floor_le (by positivity : 0 ≤ g*p.k)).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [h.gsmall]))

theorem bx_cost : p.Bx*xWeight p M ≤ g := by
  have hg := h.gpos
  rw [h.xwidth]
  have h₁ := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ g*p.k)) h.x_nonneg
  linarith only [h₁,mul_le_mul_of_nonneg_left h.x_upper hg.le]

theorem bt_cost : p.Bθ*ω ≤ g := by
  rw [h.twidth]
  have h₁ := Nat.floor_le (div_nonneg h.gpos.le h.ωpos.le)
  exact (le_div_iff₀ h.ωpos).mp h₁

theorem logB : log p.B₀ ≤ M := by
  linarith only [h.clearing,mul_le_mul_of_nonneg_right h.wsmall h.m_pos.le,h.m_pos]

theorem logD : log p.D ≤ 2*M := by
  rw [← h.d_mass]
  exact mul_le_mul_of_nonneg_right h.dupper h.m_pos.le

theorem logY : log p.y ≤ M := by
  rw [← h.y_mass]
  exact mul_le_of_le_one_left h.m_pos.le (by linarith only [h.yupper,h.ωpos])

theorem log_unit : log (centerUnit p.k) ≤ 70*M := by
  have hl := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) (4*p.k+1))
  rw [Chebyshev.psi_eq_log_lcmUpto] at hl
  have hr := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))
    (Nat.cast_nonneg (α:=ℝ) (4*p.k+1))
  have hh : (↑(4*p.k+1) : ℝ) ≤ 5*p.k := by
    exact_mod_cast (show 4*p.k+1 ≤ 5*p.k by have := h.kpos; omega)
  rw [centerUnit,log_nat_pow,Nat.cast_ofNat]
  linarith only [hl,hr,hh,h.m_ge]

end Regime

end Consecutive.Final.Fixed
