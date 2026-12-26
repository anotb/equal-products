module

public import Runs.FinalShape
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Prime powers are short compared with either individual endpoint

The high-pair hypothesis only names K log K. After passage to any
fixed multiple of the observation scale, K log M is still negligible.
This estimate is uniform throughout the dyadic interval of primes.
-/

@[expose] public section
noncomputable section
namespace Consecutive.Final.PairShape

open Real Filter

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ} (h : PairShape x k y l M)
include h

theorem mass_per_step :
    Tendsto (fun n => M n / (max (k n) (l n) : ℕ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [h.max_tendsto.eventually (eventually_gt_atTop 0),
    h.small_const b 1 zero_lt_one] with n hn he
  rw [one_mul,mul_comm] at he
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr he.le

theorem mass_large : Tendsto M atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [h.max_tendsto.eventually (eventually_ge_atTop 1),
    h.small_const (max b 0) 1 zero_lt_one] with n hn he
  rw [one_mul] at he
  exact (le_max_left b 0).trans
    ((le_mul_of_one_le_left (le_max_right _ _) (Nat.one_le_cast.mpr hn)).trans he.le)

theorem log_mass_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (max (k n) (l n) : ℕ) * log (M n) ≤ ε * M n := by
  filter_upwards [h.small (ε/2) (by positivity),h.mass_pos,
    h.max_tendsto.eventually (eventually_gt_atTop 0),
    h.mass_per_step.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < ε/2 by positivity))]
    with n hs hm hk hq
  let K : ℝ := (max (k n) (l n) : ℕ)
  have hK : 0 < K := Nat.cast_pos.mpr hk
  change ‖log (M n / K)‖ ≤ ε/2*‖M n/K‖ at hq
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (div_pos hm hK)] at hq
  have ht := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hq) hK.le
  rw [log_div hm.ne' hK.ne', mul_left_comm K, mul_div_cancel₀ _ hK.ne'] at ht
  change K * log K < _ at hs
  change K * log (M n) ≤ _
  linarith

theorem log_dyadic {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (max (k n) (l n) : ℕ) * log (A * M n) ≤ ε * M n := by
  filter_upwards [h.mass_pos, h.log_mass_small (show 0 < ε/2 by positivity),
    h.small_const (log A) (ε/2) (by positivity)] with n hm ht hs
  rw [log_mul hA.ne' hm.ne',mul_add]
  linarith

theorem prime_log_small {A ε : ℝ} (s : ℕ) (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p : ℕ, 0 < p → (p:ℝ) ≤ A * M n →
      (max (k n) (l n) : ℕ) * (3*log (↑(p^s:ℕ) : ℝ)) ≤ ε*M n := by
  let C := 3*(s:ℝ)+1
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [h.log_dyadic hA (div_pos hε hc)] with n hn
  intro p hp hh
  rw [Nat.cast_pow,log_pow]
  have hn' := mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hp) hh)
    (Nat.cast_nonneg (α:=ℝ) (max (k n) (l n)))
  have h1 := mul_le_mul_of_nonneg_right (hn'.trans hn) hc.le
  rw [mul_comm (ε / C * M n),← mul_assoc,mul_div_cancel₀ _ hc.ne'] at h1
  have h0 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (max (k n) (l n)))
    (log_nonneg (Nat.one_le_cast.mpr hp))
  unfold C at h1
  linarith

end Consecutive.Final.PairShape
