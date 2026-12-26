module

public import Runs.RatioLong

@[expose] public section

/-! # Inputs and reductions for equal products of two intervals

The propositions name the independent inputs. In particular a proof
of the reduction alone is not a proof of finiteness. -/

namespace Consecutive.Final

open Ratio Filter Real

/-- The fixed-length case is needed only for the lower block at least
as long as the upper block. -/
def FixedPair (a b : ℕ) : Prop :=
  ∀ k l : ℕ, 2 < l → l ≤ k →
    {(x, y) : ℕ × ℕ | x+k ≤ y ∧ a * P x k = b * P y l}.Finite

/-- Equivalent relative weights in the convention used below. -/
def Balanced (U V : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |U n - V n| ≤ ε * U n

/-- The fixed-right-length exclusion, Proposition 10.1. The lower
limit and relative error appear in ε form. -/
def FixedExclusion (b : ℕ) : Prop :=
  ∀ l : ℕ, 2 < l → ∀ x k y : ℕ → ℕ, Tendsto k atTop atTop →
    (∀ᶠ n in atTop, 0 < x n ∧ 0 < y n) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (l : ℝ) - ε < log (x n) / log (k n)) →
    Balanced (fun n => k n * log (x n)) (fun n => l * log (y n)) →
    (∀ n, P (x n) (k n) / (k n).factorial ∣ b * P (y n) l) → False

/-- Logarithmic mass of primes of multiplicity one in the two blocks. -/
noncomputable def singletonWeight (x k y l : ℕ) : ℝ :=
  ∑ p ∈ simplePrimes (P x k * P y l), log p

/-- A weak consequence of the large-weight assertion of Theorem 1.3. -/
def HighRuns : Prop :=
  ∀ U : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ l : ℕ in atTop, ∀ x k y : ℕ,
    l ≤ k → x+k ≤ y → singletonWeight x k y l ≤ U → log ↑(x+k) ≤ B*log k

/-- A weak consequence of the polynomial-endpoint assertion of Section 9. -/
def LowRuns : Prop :=
  ∀ U C : ℝ, 0 < C → ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ,
    l ≤ k → x+k ≤ y → log ↑(y+l) ≤ C * log k → U < singletonWeight x k y l

variable {a b x k y l : ℕ}

/-- In the range k ≤ x, l ≤ y, the change from upper to lower
endpoint in the weight incurs an explicit error. -/
theorem lower_weight_gap (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < l) (hlk : l ≤ k) (hkx : k ≤ x) (hly : l ≤ y)
    (eq : a * P x k = b * P y l) :
    |k * log x - l * log y| ≤ k * (log 2 + log a + log b) := by
  have hk : 0 < k := lt_of_lt_of_le hl hlk
  have h₁ := log_add_le_max x k hk
  have h₂ := log_add_le_max y l hl
  rw [max_eq_left (log_mono_nat hkx)] at h₁
  rw [max_eq_left (log_mono_nat hly)] at h₂
  have h₃ := le_mul_of_one_le_left (log_nat_nonneg a) (Nat.one_le_cast.mpr hk)
  have h₄ := le_mul_of_one_le_left (log_nat_nonneg b) (Nat.one_le_cast.mpr hk)
  have h₅ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlk) (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  apply abs_le.mpr
  constructor
  · linarith only [log_y_vs_log_x ha hb eq, mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k),
      h₃, h₄, log_nat_nonneg b]
  · linarith only [log_y_vs_log_x hb ha eq.symm, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg l),
      h₃, h₄, h₅, log_nat_nonneg a]

theorem balanced_of_ratio (ha : 0 < a) (hb : 0 < b) (x k y l : ℕ → ℕ)
    (hk : Tendsto k atTop atTop)
    (h : ∀ᶠ n in atTop, 0 < l n ∧ l n ≤ k n ∧ k n ≤ x n ∧ l n ≤ y n ∧
      a * P (x n) (k n) = b * P (y n) (l n)) :
    Balanced (fun n => k n * log (x n)) (fun n => l n * log (y n)) := by
  intro ε hε
  filter_upwards [h, (log_k_tendsto.comp hk).eventually
    (eventually_ge_atTop ((log 2 + log a + log b)/ε))] with n hn hlog
  obtain ⟨hl, hlk, hkx, hly, heq⟩ := hn
  have hx := (div_le_iff₀ hε).mp (hlog.trans (log_mono_nat hkx))
  exact (lower_weight_gap ha hb hl hlk hkx hly heq).trans
    ((mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (k n))).trans_eq (by ring))

/-- The fixed-length exclusion already bounds the first length for
each fixed second length, without using either growing-length input. -/
theorem fixed_right_bound (ha : 0 < a) (hb : 0 < b) (hfixed : FixedExclusion b)
    (hl : 2 < l) :
    ∃ K : ℕ, ∀ x k y : ℕ, x+k ≤ y → a * P x k = b * P y l → k ≤ K := by
  by_contra! hu
  choose x k y hxy heq hk using hu
  have ht : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun n => (hk n).le) tendsto_id
  have hlo (ε : ℝ) (hε : 0 < ε) :=
    ht.eventually (eventually_log_x_lower ha hb hl ε hε)
  have hx : ∀ᶠ n in atTop, k n < x n := by
    filter_upwards [hlo 1 zero_lt_one] with n hn
    exact (hn _ _ (hxy n) (heq n)).1
  refine hfixed l hl x k y ht ?_ ?_ ?_ ?_
  · filter_upwards [hx] with n hn
    have := hxy n
    omega
  · intro ε hε
    filter_upwards [hlo ε hε] with n hn
    exact (hn _ _ (hxy n) (heq n)).2
  · apply balanced_of_ratio ha hb x k y (fun _ => l) ht
    filter_upwards [hx, ht.eventually (eventually_ge_atTop l)] with n hn hn'
    have := hxy n
    exact ⟨by omega, hn', hn.le, by omega, heq n⟩
  · intro n
    rw [← heq]
    exact (Nat.div_dvd_of_dvd (factorial_dvd_P _ _)).trans (dvd_mul_left _ _)

end Consecutive.Final
