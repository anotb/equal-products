module

public import Runs.RatioABC

/-! # Polynomial lower bound on the lower endpoint -/

@[expose] public section

namespace Consecutive.Ratio

open Filter Real UniqueFactorizationMonoid

variable {a b x k y l : ℕ}

theorem log_k_tendsto : Tendsto (fun k : ℕ => log k) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Absorb an arbitrary linear error into a prescribed loss of slope.
The choice of δ precedes that of the constant C. -/
private theorem absorb_error (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ z : ℝ,
      d*k*log k ≤ (1+δ)*z + k*C → (d-ε)*k*log k < z := by
  let δ := (ε/2)/d
  have hδ : 0 < δ := by unfold δ; positivity
  have hδd : δ*d = ε/2 := div_mul_cancel₀ _ hd.ne'
  have hcoef : (1+δ)*(d-ε) ≤ d-ε/2 := by nlinarith
  refine ⟨δ, hδ, fun C => ?_⟩
  filter_upwards [eventually_gt_atTop 0, log_k_tendsto.eventually
    (eventually_gt_atTop (C/(ε/2)))] with k hk hk'
  intro z hz
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h₁ := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : (0 : ℝ) < ε/2)).mp hk') hkr
  have h₂ := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hkr.le (log_nat_nonneg k))
  by_contra! hh
  have h₃ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+δ by positivity)
  linarith only [hz, h₁, h₂, h₃]

/-- A finite bound valid for every solution with fixed l. -/
theorem factorial_vs_log_y (ha : 0 < a) (hb : 0 < b) (l : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x k y : ℕ, 0 < k → 0 < y → a * P x k = b * P y l →
      k * log k ≤ (1+δ) * log y + k*C := by
  obtain ⟨C,hC⟩ := defect_P_le l δ hδ
  refine ⟨1 + log 4 + |C + log b|, fun x k y hk hy eq => ?_⟩
  have h₁ := hC y hy
  rw [defect] at h₁
  have h₂ : C + log b ≤ k * |C + log b| :=
    (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr hk))
  linarith [log_radical_budget ha hb eq]

/-- A uniform lower bound on log y/(k log k), for a fixed right length. -/
theorem eventually_log_y_lower (ha : 0 < a) (hb : 0 < b) (l : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x y : ℕ, x+k ≤ y → a * P x k = b * P y l →
      1-ε < log y / (k * log k) := by
  obtain ⟨δ,hδ,h⟩ := absorb_error 1 ε zero_lt_one hε
  obtain ⟨C,hC⟩ := factorial_vs_log_y ha hb l δ hδ
  filter_upwards [h C, eventually_gt_atTop 1] with k hk hk'
  intro x y hxy eq
  have hp : (0 : ℝ) < k := by positivity
  have hl := log_pos (Nat.one_lt_cast.mpr hk' : (1 : ℝ) < k)
  rw [lt_div_iff₀ (mul_pos hp hl), ← mul_assoc]
  apply hk
  rw [one_mul]
  exact hC x k y (by omega) (by omega) eq

theorem log_add_le_max (x k : ℕ) (hk : 0 < k) :
    log ↑(x+k) ≤ max (log x) (log k) + log 2 := by
  have h : x+k ≤ max x k * 2 := by omega
  have h' := log_mono_nat h
  rw [log_nat_mul (by omega) (by decide), Nat.cast_ofNat] at h'
  rcases le_total x k with h₁ | h₁
  · rw [max_eq_right h₁] at h'
    exact h'.trans (add_le_add (le_max_right _ _) le_rfl)
  · rw [max_eq_left h₁] at h'
    exact h'.trans (add_le_add (le_max_left _ _) le_rfl)

theorem log_y_vs_log_x (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    l * log y ≤ k * log ↑(x+k) + log a := by
  have hy := (mul_le_mul_of_nonneg_left (log_mono_nat (Nat.le_succ y))
    (Nat.cast_nonneg l : (0 : ℝ) ≤ l)).trans (le_log_P y l)
  linarith [log_P_gap ha hb eq, log_nat_nonneg b, log_P_le x k]

theorem factorial_vs_log_x (ha : 0 < a) (hb : 0 < b) (l : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x k y : ℕ, 0 < k → 0 < y → a * P x k = b * P y l →
      (l : ℝ)*k*log k ≤ (1+δ)*(k * max (log x) (log k)) + k*C := by
  obtain ⟨C,hC⟩ := factorial_vs_log_y ha hb l δ hδ
  refine ⟨l*C + (1+δ)*(log 2 + log a), fun x k y hk hy eq => ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (hC x k y hk hy eq) (Nat.cast_nonneg l)
  have h₂ : l * log y ≤ k * (max (log x) (log k) + log 2) + k * log a :=
    (log_y_vs_log_x ha hb eq).trans (add_le_add
      (mul_le_mul_of_nonneg_left (log_add_le_max x k hk) (Nat.cast_nonneg _))
      (le_mul_of_one_le_left (log_nat_nonneg a) (Nat.one_le_cast.mpr hk)))
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+δ by positivity)]

/-- For each fixed l ≥ 3 the lower endpoint eventually exceeds k, and
the lower limit of log x/log k is at least l. -/
theorem eventually_log_x_lower (ha : 0 < a) (hb : 0 < b) (hl : 2 < l)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x y : ℕ, x+k ≤ y → a * P x k = b * P y l →
      k < x ∧ (l : ℝ)-ε < log x / log k := by
  have hl' : (2 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨δ,hδ,h⟩ := absorb_error l (min ε 1) (by linarith) (by positivity)
  obtain ⟨C,hC⟩ := factorial_vs_log_x ha hb l δ hδ
  filter_upwards [h C, eventually_gt_atTop 1] with k hk hk'
  intro x y hxy eq
  have hp : (0 : ℝ) < k := by positivity
  have hlog := log_pos (Nat.one_lt_cast.mpr hk' : (1 : ℝ) < k)
  have h₁ := hk _ (hC x k y (by omega) (by omega) eq)
  rw [mul_comm _ (k : ℝ), mul_assoc, mul_lt_mul_iff_right₀ hp] at h₁
  have h₂ : log k ≤ ((l : ℝ) - min ε 1) * log k :=
    le_mul_of_one_le_left hlog.le (by linarith [min_le_right ε (1 : ℝ)])
  have hkx : k < x := by
    by_contra! hx
    rw [max_eq_right (log_mono_nat hx)] at h₁
    exact h₁.not_ge h₂
  rw [max_eq_left (log_mono_nat hkx.le)] at h₁
  refine ⟨hkx, (lt_div_iff₀ hlog).mpr ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (min_le_left ε 1) l) hlog.le) h₁

end Consecutive.Ratio
