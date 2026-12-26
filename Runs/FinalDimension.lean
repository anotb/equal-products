module

public import Runs.FinalExtract
public import Runs.RealizeCard

/-! # The concrete target grid, its height and its dimension -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

def limitLen (L J l b z N : ℕ) (ω : ℝ) : ℕ :=
  digitsFor ω (max (entryAllowance L J l b) (N+(z:ℝ)))

def dimCap (L J l b z N : ℕ) (ω : ℝ) : ℕ :=
  3 + (4 + 2 * ((L+1)*(J+1))) * limitLen L J l b z N ω

def offset {h : ℕ} (i : Fin (2*h+1)) : ℤ := i.val - (h : ℤ)

theorem offset_abs {h : ℕ} (i : Fin (2*h+1)) : |offset i| ≤ (h:ℤ) := by
  have hi := i.isLt
  unfold offset
  rw [abs_le]
  omega

theorem offset_inj (h : ℕ) : Function.Injective (offset (h:=h)) := by
  intro i j hij
  unfold offset at hij
  exact Fin.ext (by omega)

variable {p : Params} {N L J : ℕ} {ω g M : ℝ} {u : ℤ} {len : Entry L J → ℕ}
  {t : Slot len → ℤ}

namespace Regime

variable (h : Regime p N ω g M)
include h

theorem lead_le : lead p M ≤ N + (p.m:ℝ) := by
  have h₁ : yWeight p M ≤ 1 := by linarith only [h.yupper,h.ωpos]
  unfold lead
  rw [h.degree,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left h.x_upper (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p.m)]

theorem code_bound (e : Entry L J) :
    code p ω M L J e ≤ limitLen L J p.l p.b p.m N ω := by
  have hr := allowance_big L J p.l p.b
  cases e <;> apply digitsFor_mono h.ωpos
  · exact le_max_of_le_left (by linarith only [hr,h.yupper,h.ωpos])
  · exact le_max_of_le_left (by linarith only [hr,h.dupper])
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact le_max_of_le_right h.lead_le
  · exact le_max_left _ _

theorem dim_bound (L J : ℕ) :
    Fintype.card (Slot (code p ω M L J)) ≤ dimCap L J p.l p.b p.m N ω :=
  slot_card_le h.code_bound

theorem unit_bound : log (centerUnit p.k) ≤ 70*p.k := by
  have hl := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) (4*p.k+1))
  rw [Chebyshev.psi_eq_log_lcmUpto] at hl
  have hr := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))
    (Nat.cast_nonneg (α:=ℝ) (4*p.k+1))
  have hh : (↑(4*p.k+1) : ℝ) ≤ 5*p.k := by
    exact_mod_cast (show 4*p.k+1 ≤ 5*p.k by have := h.kpos; omega)
  rw [centerUnit,log_nat_pow,Nat.cast_ofNat]
  linarith only [hl,hr,hh]

theorem actual_log (hh : 70*p.k ≤ ω*M) (hd : 1 ≤ ω*p.k)
    (hu : |u| ≤ (p.k : ℤ)) (ht : Target p u t) (j : Slot len) :
    log ((t j).natAbs) ≤ 2*ω*M := by
  cases j with
  | x =>
    rw [ht.x,Int.natAbs_natCast]
    have h₁ := log_mono_nat ((h.adm.offset_bounds hu).1.trans
      (show p.x+p.k ≤ 2*p.x by have := h.xge; omega))
    have hx : 0 < p.x := h.kpos.trans_le h.xge
    rw [log_nat_mul (by decide) hx,Nat.cast_ofNat] at h₁
    rw [h.mass]
    linarith only [h₁,log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),
      h.logx,mul_le_mul_of_nonneg_right hd (log_nat_nonneg p.x)]
  | unit =>
    rw [ht.unit,Int.natAbs_natCast]
    linarith only [h.unit_bound,hh,mul_pos h.ωpos h.m_pos]
  | radix =>
    rw [ht.radix,Int.natAbs_natCast]
    exact h.radixUpper
  | digit e i =>
    exact (log_mono_nat (ht.small e i).le).trans h.radixUpper

theorem count_bound :
    (↑(2*radius g p.k+1):ℝ)* xWeight p M ≤ 2 := by
  have hs : (↑(2*radius g p.k+1):ℝ) ≤ 2*p.k := by
    exact_mod_cast (show 2*radius g p.k+1 ≤ 2*p.k by
      have := h.radius_small
      have := h.kpos
      omega)
  linarith only [mul_le_mul_of_nonneg_right hs h.x_nonneg,h.x_upper]

omit h in
theorem count_lower (hl : 16 ≤ g*p.k) :
    g/8*p.k ≤ (↑(2*radius g p.k+1):ℝ) := by
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  linarith only [radius_lower hl]

end Regime

end Consecutive.Final.Fixed
