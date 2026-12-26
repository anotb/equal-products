module

public import Runs.DetectSetup
public import Runs.FinalBasic
public import Runs.DetectFixedHeight

/-! # Widths of the fixed-length digit strings and division table -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

def digitsFor (ω H : ℝ) := ⌈H/ω⌉₊ + 2

def radix (ω M : ℝ) := ⌈exp (ω*M)⌉₊

def lengths {L J : ℕ} (ω wy d τ R : ℝ) : Entry L J → ℕ
  | .Y => digitsFor ω wy
  | .D => digitsFor ω d
  | .rem _ => digitsFor ω τ
  | _ => digitsFor ω R

def leadingScale (z : ℕ) := (z+1)*z+1

def firstCount (g : ℝ) (N z : ℕ) :=
  ⌈2 * (↑(N+1+z*z+z) : ℝ) / g⌉₊

def secondCount (g : ℝ) (z : ℕ) :=
  ⌈4 * (z : ℝ) / g⌉₊

def entryAllowance (L J l b : ℕ) : ℝ :=
  100 + 2*l + 2*b + L*(1+log ↑(L+2)) + 2*J

variable {g ω M H wy d τ R : ℝ} {k L J N z l b : ℕ}

theorem digitsFor_pos (ω H : ℝ) : 0 < digitsFor ω H := by unfold digitsFor; omega

theorem lengths_pos (e : Entry L J) : 0 < lengths ω wy d τ R e := by
  cases e <;> exact digitsFor_pos ..

theorem digitsFor_lower (hω : 0 < ω) (H : ℝ) :
    H + 2*ω ≤ digitsFor ω H * ω := by
  have h := (div_le_iff₀ hω).mp (Nat.le_ceil (H/ω))
  rw [digitsFor,Nat.cast_add,Nat.cast_ofNat,add_mul]
  exact add_le_add h le_rfl

theorem digitsFor_upper (hω : 0 < ω) (hH : 0 ≤ H) :
    digitsFor ω H * ω ≤ H + 3*ω := by
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hH hω.le)) hω
  rw [add_mul,div_mul_cancel₀ _ hω.ne'] at h
  rw [digitsFor,Nat.cast_add,Nat.cast_ofNat]
  linarith

theorem digitsFor_mono (hω : 0 < ω) : Monotone (digitsFor ω) := by
  intro x y hxy
  exact Nat.add_le_add_right (Nat.ceil_mono (div_le_div_of_nonneg_right hxy hω.le)) _

theorem radix_pos (ω M : ℝ) : 0 < radix ω M := Nat.ceil_pos.mpr (exp_pos _)

theorem radix_lower (ω M : ℝ) : ω*M ≤ log ↑(radix ω M) :=
  (le_log_iff_exp_le (Nat.cast_pos.mpr (radix_pos ω M))).mpr (Nat.le_ceil _)

theorem radix_upper (h : log 2 ≤ ω*M) : log ↑(radix ω M) ≤ 2*ω*M := by
  have h₁ := Nat.ceil_lt_add_one (exp_pos (ω*M)).le
  have h₂ : 1 ≤ exp (ω*M) :=
    one_le_exp (le_trans (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) h)
  have h₃ : ↑(radix ω M) ≤ 2 * exp (ω*M) := by
    unfold radix
    linarith only [h₁,h₂]
  have h₄ := log_le_log (Nat.cast_pos.mpr (radix_pos _ _)) h₃
  rw [log_mul (by positivity) (by positivity), log_exp] at h₄
  linarith

theorem within_digits {θ n : ℕ} (hM : 0 < M) (hω : 0 < ω) (hθ : 0 < θ)
    (hlo : ω*M ≤ log θ) (hn : log n ≤ (H+ω)*M) : n < θ ^ digitsFor ω H := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact pow_pos hθ _
  have hv : log n < log ↑(θ ^ digitsFor ω H) := by
    rw [log_nat_pow]
    linarith only [hn,mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (digitsFor ω H)),
      mul_le_mul_of_nonneg_right (digitsFor_lower hω H) hM.le,mul_pos hω hM]
  exact lt_of_not_ge fun hle => hv.not_ge (log_mono_nat hle)

theorem allowance_100 (L J l b : ℕ) :
    100 + 2*l + 2*b + 2*J ≤ entryAllowance L J l b := by
  unfold entryAllowance
  linarith only [mul_nonneg (Nat.cast_nonneg L) (add_nonneg zero_le_one (log_nat_nonneg (L+2)))]

theorem allowance_big (L J l b : ℕ) : 100 ≤ entryAllowance L J l b := by
  linarith only [allowance_100 L J l b,Nat.cast_nonneg (α:=ℝ) l,Nat.cast_nonneg (α:=ℝ) b,
    Nat.cast_nonneg (α:=ℝ) J]


theorem first_coverage (hg : 0 < g) (hk : 2 ≤ g * k) (N z : ℕ) :
    N*k+k+z*(k*z)+k*z < (firstCount g N z+1)*⌊g*k⌋₊ := by
  let m := N+1+z*z+z
  have h₁ : 2*(m : ℝ)/g ≤ firstCount g N z := Nat.le_ceil _
  have h₂ : 2*(m : ℝ) < (firstCount g N z+1)*g :=
    (div_lt_iff₀ hg).mp (lt_of_le_of_lt h₁ (lt_add_one _))
  have h₃ : g*k ≤ 2 * ↑⌊g*k⌋₊ := by linarith only [Nat.lt_floor_add_one (g*k),hk]
  have h₄ : 0 < k := by
    by_contra! hk'
    rw [show k = 0 by omega, Nat.cast_zero, mul_zero] at hk
    norm_num at hk
  have h₅ := mul_lt_mul_of_pos_right h₂ (Nat.cast_pos.mpr h₄ : (0:ℝ) < k)
  have h₆ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (firstCount g N z : ℝ)+1 by positivity)
  rw [show N*k+k+z*(k*z)+k*z = m*k by unfold m; ring]
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add (firstCount g N z),Nat.cast_one]
  linarith only [h₅,h₆]

theorem second_coverage (hg : 0 < g) (hω : 0 < ω)
    (hsmall : 2*ω ≤ g) {ny : ℕ} (hy : ny*ω ≤ 1) (z : ℕ) :
    (z+z)*(ny-1) < (secondCount g z+1)*⌊g/ω⌋₊ := by
  have h₁ : 4*(z : ℝ)/g ≤ secondCount g z := Nat.le_ceil _
  have h₂ : 4*(z : ℝ) < (secondCount g z+1)*g :=
    (div_lt_iff₀ hg).mp (lt_of_le_of_lt h₁ (lt_add_one _))
  have h₃ : g ≤ 2 * ↑⌊g/ω⌋₊ * ω := by
    have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (g/ω)) hω
    rw [div_mul_cancel₀ _ hω.ne'] at h
    linarith only [h,hsmall]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (secondCount g z : ℝ)+1 by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg z)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le ny 1)) ?_
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  exact lt_of_mul_lt_mul_right (by linarith only [h₂,h₄,h₅]) hω.le

theorem leading_eq (z k : ℕ) : (z+1)*(k*z)+k = leadingScale z * k := by
  unfold leadingScale
  ring

end Consecutive.Final.Fixed
