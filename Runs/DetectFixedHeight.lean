module

public import Runs.DetectCore
public import Runs.RatioLog

/-!
# Explicit logarithmic bounds for the normalized detector

Write g = log x − log k and n = A k. The loss from the common
integer core relative to ng is at most 2hg + (log A + 14)n.
All assertions hold at each integer instance.
-/

public section

namespace Consecutive.Detect

open Real Consecutive.Ratio

variable {x X y n k h a b : ℕ}

theorem P_eq_factorial_binom (x n : ℕ) :
    P x n = n.factorial * binom x n := by rw [factorial_mul_binom, P_eq_ascFactorial]

theorem log_binom (x n : ℕ) :
    log (binom x n) = log (P x n) - log n.factorial := by
  rw [P_eq_factorial_binom, log_nat_mul (Nat.factorial_pos _) (binom_pos ..)]
  ring

theorem log_strip (ha : 0 < a) (hb : 0 < b) :
    log a - log b ≤ log (strip a b) ∧ log (strip a b) ≤ log a := by
  have hm := log_nat_mul (strip_pos ha b) (Nat.gcd_pos_of_pos_left b ha)
  rw [strip_mul] at hm
  have hu := log_mono_nat (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b))
  exact ⟨by linarith, by linarith [log_nat_nonneg (a.gcd b)]⟩

theorem log_binom_lower (x n : ℕ) :
    n * (log x - log n) ≤ log (binom x n) := by
  rw [log_binom]
  have hf := log_mono_nat (Nat.factorial_le_pow n)
  rw [log_nat_pow] at hf
  have hp := mul_le_mul_of_nonneg_left (log_mono_nat (Nat.le_succ x)) (Nat.cast_nonneg (α := ℝ) n)
  linarith [le_log_P x n]

theorem log_binom_upper (x n : ℕ) :
    log (binom x n) ≤ n * (log ↑(x+n) - log n + 1) := by
  rw [log_binom]
  linarith [log_P_le x n, log_factorial_lower n]

/-- D in the fixed length estimate has the right mass even when x grows
only polynomially. -/
theorem log_D (hk : 0 < k) (hx : k ≤ x) (hb : 0 < b) :
    let D := strip (binom x k) b
    k * (log x - log k) - log b ≤ log D ∧
      log D ≤ k * (log x - log k + 2) := by
  have hr := log_strip (binom_pos x k) hb
  refine ⟨(sub_le_sub_right ?_ _).trans hr.1, hr.2.trans ((log_binom_upper ..).trans ?_)⟩
  · exact log_binom_lower x k
  · have hl := log_mono_nat (show x+k ≤ 2*x by omega)
    rw [log_nat_mul (by omega) (by omega), Nat.cast_ofNat] at hl
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem log_binomCore_lower {A : ℕ} (hA : 0 < A) (hk : 0 < k)
    (hn : n ≤ A * k) (hh : 2 * h ≤ n) :
    ((n:ℝ)-2*h) * (log x - log k) - n * (log A + 14) ≤ log (binomCore x n h) := by
  have hr := (log_strip (binom_pos (x+h) (n-2*h)) (Nat.pow_pos (Nat.lcmUpto_pos n) (n:=2))).1
  rw [log_nat_pow, Nat.cast_ofNat] at hr
  apply le_trans _ hr
  have hq := log_mono_nat (show n-2*h ≤ A*k by omega)
  rw [log_nat_mul hA hk] at hq
  have hh' : 0 ≤ (n:ℝ) - 2*h := sub_nonneg.mpr (by exact_mod_cast hh)
  have hm := mul_le_mul_of_nonneg_left
    (show log x - (log A + log k) ≤ log ↑(x+h) - log ↑(n-2*h) by
       linarith [log_mono_nat (Nat.le_add_right x h)]) hh'
  have hl := log_binom_lower (x+h) (n-2*h)
  rw [Nat.cast_sub hh, Nat.cast_mul, Nat.cast_ofNat] at hl
  rw [Nat.cast_sub hh, Nat.cast_mul, Nat.cast_ofNat] at hm
  have hL := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) n)
  rw [Chebyshev.psi_eq_log_lcmUpto] at hL
  have h₄ := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))
    (Nat.cast_nonneg (α:=ℝ) n)
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (log_nat_nonneg A)]

theorem log_binom_target_upper {A : ℕ} (hk : 0 < k) (hx : k ≤ x)
    (hn : k ≤ n) (hn' : n ≤ A * k) (hX : X ≤ x+n) :
    log (binom X n) ≤ n * (log x - log k + (log ↑(2*A+1) + 1)) := by
  apply (log_binom_upper ..).trans
  have hx' := Nat.mul_le_mul_left A hx
  have h₁ : X+n ≤ (2*A+1)*x := by nlinarith
  have hs := log_mono_nat h₁
  rw [log_nat_mul (by omega) (by omega)] at hs
  exact mul_le_mul_of_nonneg_left (by linarith [log_mono_nat hn]) (Nat.cast_nonneg _)

/-- One finite-instance form of the target/core estimates. There is no
choice of constants hidden in the bound. A may be larger than n/k. -/
theorem normalized_target_and_core {A d B m : ℕ} (hA : 0 < A)
    (hd : 0 < d) (hB : 0 < B) (hy : 0 < y) (hk : 0 < k) (hx : k ≤ x)
    (hn : k ≤ n) (hn' : n ≤ A*k) (hh : 2*h ≤ n)
    (hX₁ : X ≤ x+h) (hX₂ : x ≤ X+h) :
    let t := B * binom X n * y^m
    let c := binomCore x n h * y^m
    let g := log x - log k
    let τM := n*g + m*log y
    d * c ∣ d * t ∧ 0 < t ∧ 0 < c ∧
      log t ≤ τM + log B + n*(log ↑(2*A+1)+1) ∧
      log d + τM - 2*h*g - n*(log A+14) ≤ log ↑(d*c) := by
  have ht := Nat.mul_pos (Nat.mul_pos hB (binom_pos X n)) (Nat.pow_pos hy (n:=m))
  have hc := Nat.mul_pos (binomCore_pos x n h) (Nat.pow_pos hy (n:=m))
  refine ⟨binomCore_target hh hX₁ hX₂ d y m B, ht, hc, ?_, ?_⟩
  · rw [log_nat_mul (Nat.mul_pos hB (binom_pos ..)) (Nat.pow_pos hy),
      log_nat_mul hB (binom_pos ..), log_nat_pow]
    linarith [log_binom_target_upper hk hx hn hn' (by omega : X ≤ x+n)]
  · rw [log_nat_mul hd hc, log_nat_mul (binomCore_pos ..) (Nat.pow_pos hy), log_nat_pow]
    linarith [log_binomCore_lower (x:=x) hA hk hn' hh]

/-- The ratio hypothesis supplies the divisibility input of the fixed
detector with no assumptions on coprimality of the multipliers. -/
theorem ratio_to_binom (a b x y k l : ℕ) (eq : a * P x k = b * P y l) :
    binom x k ∣ b * P y l := by
  rw [← eq, P_eq_factorial_binom]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

/-- All center quotients exist simultaneously as positive integers for
any one normalized solution with x ≥ 3k+1. -/
theorem normalized_centers {B z : ℕ} (hB : 0 < B) (hz : 0 < z)
    (hx : 3*k+1 ≤ x) (h : binom x k ∣ b*z) :
    let D := strip (binom x k) b
    let L := (4*k+1).lcmUpto ^ 2
    0 < D ∧ ∃ S > 0, L * z = D * S ∧
      ∀ X : ℕ, X ≤ x+k → x ≤ X+k →
        ∃ R > 0, L * (B * binom (X-(2*k+1)) (4*k+1)) = D * R := by
  dsimp only
  have hL := Nat.pow_pos (Nat.lcmUpto_pos (4*k+1)) (n:=2)
  obtain ⟨_,hd⟩ := normalized_center_both (X:=x) (by omega) (by omega) (by omega) h B
  obtain ⟨S,hs⟩ := hd
  refine ⟨strip_pos (binom_pos ..) _, S, Nat.pos_of_mul_pos_left (hs ▸ Nat.mul_pos hL hz), hs, ?_⟩
  intro X hX hX'
  obtain ⟨R,hr⟩ := (normalized_center_both hX hX' (by omega) h B).1
  exact ⟨R, Nat.pos_of_mul_pos_left (hr ▸ Nat.mul_pos hL (Nat.mul_pos hB (binom_pos ..))), hr⟩

end Consecutive.Detect
