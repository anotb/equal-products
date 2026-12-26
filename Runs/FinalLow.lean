module

public import Runs.FinalGap

@[expose] public section

/-! # In the polynomial range the first endpoint is nearly quadratic

The constants are separated from the sequence. The upper bound on y
is polynomial in k, with any fixed exponent. -/

namespace Consecutive.Final

open Ratio Filter Real

variable {a b x k y l : ℕ}

theorem eventually_loglog (U ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, U + 2 * log (log k) < ε * log k := by
  filter_upwards [log_k_tendsto.eventually (eventually_gt_atTop (U / (ε/2))),
    log_k_tendsto.eventually (Real.isLittleO_log_id_atTop.def (by positivity : 0 < ε/4))]
    with k hk h
  rw [id_eq, norm_eq_abs, norm_eq_abs, abs_of_nonneg (log_nat_nonneg k)] at h
  linarith only [(div_lt_iff₀ (by positivity : 0 < ε/2)).mp hk,
    (le_abs_self _).trans h]

theorem eventually_sqlog_lt (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, D * (log k)^2 < ε * k := by
  filter_upwards [eventually_loglog (log D - log ε) 1 zero_lt_one,
    log_k_tendsto.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with k h hk hk'
  rw [← log_lt_log_iff (by positivity) (by positivity), log_mul hD.ne' (by positivity),
    log_pow, log_mul hε.ne' (by positivity), Nat.cast_ofNat]
  linarith

/-- Extract the length and displacement inequalities with a common
coefficient in front of the squared logarithm. -/
theorem eventually_bounded_cost (a : ℕ) (hb : 0 < b) (C : ℝ) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a * P x k = b * P y l → log ↑(y+l) ≤ C * log k →
      k - (l : ℝ) ≤ D * (log k)^2 ∧
      2 * ((k - (l : ℝ)) * log ↑(x+k) + log a) ≤ D * (log k)^2 := by
  let A := (3 + 2*C) / log 2
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A + 2*(A*C+1), by positivity, ?_⟩
  filter_upwards [log_k_tendsto.eventually (eventually_ge_atTop 1),
    log_k_tendsto.eventually (eventually_ge_atTop (log a)),
    log_k_tendsto.eventually (eventually_ge_atTop (log b)),
    log_k_tendsto.eventually (eventually_ge_atTop (log 2))]
    with k hk hka hkb hk2
  intro x y l hl hlk hxy heq hlog
  have hd : k - (l : ℝ) ≤ A * log k := by
    apply le_of_mul_le_mul_right _ h2
    have hA' : A * log 2 = 3 + 2*C := div_mul_cancel₀ _ h2.ne'
    linarith only [log_length_gap hb hl hlk heq, hkb, hk2, hlog,
      congrArg (fun z : ℝ => z * log k) hA']
  have hlog' := (log_mono_nat (show x+k ≤ y+l by omega)).trans hlog
  have he := mul_le_mul hd hlog' (log_nat_nonneg _) (mul_nonneg hA.le (log_nat_nonneg _))
  have hsq : log k ≤ (log k)^2 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left hsq hA.le
  have h₂ := mul_nonneg (by positivity : 0 ≤ A*C+1) (sq_nonneg (log k))
  have h₃ := mul_nonneg hA.le (sq_nonneg (log k))
  exact ⟨by linarith only [h₁,h₂,hd], by linarith only [he,hka,hsq,h₃]⟩

theorem eventually_endpoints_close (ha : 0 < a) (hb : 0 < b)
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a * P x k = b * P y l → log ↑(y+l) ≤ C * log k →
      (1-ε)*k < l ∧ (y + (l : ℝ)) ≤ (1+ε)*(x + (k : ℝ)) := by
  obtain ⟨D,hD,h⟩ := eventually_bounded_cost a hb C hC
  filter_upwards [h, eventually_sqlog_lt D ε hD hε,
    eventually_sqlog_lt D (1/2) hD (by norm_num),
    eventually_sqlog_lt D (ε/(2*(1+ε))) hD (by positivity)] with k hk h₁ h₂ h₃
  intro x y l hl hlk hxy heq hlog
  obtain ⟨hd,he⟩ := hk x y l hl hlk hxy heq hlog
  have hhalf : (k : ℝ) ≤ 2*l := by linarith
  have h₄ : (1+ε)* (D * (log k)^2) ≤ ε*l := by
    have hh := (lt_div_iff₀ (show 0 < 2*(1+ε) by positivity)).mp
      (show D*(log k)^2 < ε * k/(2*(1+ε)) from h₃.trans_eq (by ring))
    linarith only [hh, mul_le_mul_of_nonneg_left hhalf hε.le]
  have h₅ : l * (y + (l : ℝ) - (x + (k : ℝ))) ≤ (y + (l : ℝ)) * (D * (log k)^2) := by
    linarith only [endpoint_gap ha hb (by omega : 0 < k) hxy heq,
      mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ y + (l : ℝ))]
  refine ⟨by linarith only [hd,h₁], ?_⟩
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < l by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 1+ε by positivity),
    mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ y + (l : ℝ))]


/-- A uniform lower bound for log x/log k at any fixed polynomial
height. This uses no estimate on primes in short intervals. -/
theorem eventually_low_log_x (ha : 0 < a) (hb : 0 < b)
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a * P x k = b * P y l → log ↑(y+l) ≤ C * log k →
      k < x ∧ (2-ε) * log k < log x := by
  obtain ⟨D,hD,h⟩ := eventually_bounded_cost a hb C hC
  filter_upwards [h, eventually_endpoints_close ha hb C (1/2) hC (by norm_num),
    eventually_loglog (log (8*D) + log 2) (min ε 1) (by positivity),
    log_k_tendsto.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with k hk hc he hlogk hk'
  intro x y l hl hlk hxy heq hlog
  obtain ⟨hl',hy⟩ := hc x y l hl hlk hxy heq hlog
  have h₁ : (k : ℝ)^2 ≤ 4 * l * (y + (l : ℝ) - (x + (k : ℝ))) := by
    have h₁ : (k : ℝ) ≤ 2*l := by linarith
    have h₂ : (x : ℝ) + k ≤ y := by exact_mod_cast hxy
    have h₃ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
    linarith only [h₃, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg l)]
  have h₂ := (hk x y l hl hlk hxy heq hlog).2
  have h₃ : (k : ℝ)^2 ≤ (8*D)* (log k)^2 * (x + (k : ℝ)) := by
    have hx : (y + (l : ℝ)) ≤ 2 * (x + (k : ℝ)) := by
      linarith only [hy, Nat.cast_nonneg (α := ℝ) x, Nat.cast_nonneg (α := ℝ) k]
    linarith only [h₁, endpoint_gap ha hb hk' hxy heq,
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ y + (l : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hx (show 0 ≤ D * (log k)^2 by positivity)]
  have h₄ := log_le_log (by positivity) h₃
  rw [log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity)
    (by positivity), log_pow, Nat.cast_ofNat, ← Nat.cast_add] at h₄
  have h₅ : (2-min ε 1) * log k < max (log x) (log k) := by
    linarith only [h₄, log_add_le_max x k hk', he]
  have h₆ : log k ≤ (2-min ε 1) * log k :=
    le_mul_of_one_le_left hlogk.le (by linarith only [min_le_right ε (1 : ℝ)])
  have hx : k < x := by
    by_contra! hx
    rw [max_eq_right (log_mono_nat hx)] at h₅
    exact h₅.not_ge h₆
  rw [max_eq_left (log_mono_nat hx.le)] at h₅
  exact ⟨hx,(mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left ε 1) 2)
    hlogk.le).trans_lt h₅⟩

end Consecutive.Final
