module

public import Runs.FinalDirectionLog
public import Runs.FinalReduction

@[expose] public section

/-! # Reduction in the growing-length case

The common-divisor theorem is needed only with lower block at least
as long as the upper block, large first endpoint, and with an explicit
linear-form condition along the whole sequence. -/

namespace Consecutive.Final

open Ratio Filter Real

/-- High-height regime in ε form. -/
def AbovePowers (x k : ℕ → ℕ) : Prop :=
  ∀ U : ℝ, 0 < U → ∀ᶠ n in atTop, U * log (k n) < log (x n)

/-- The opposite-sign linear forms suffice in the positive quadrant.
The axes and same-sign forms are never smaller than the first endpoint. -/
def Separated (x y : ℕ → ℕ) : Prop :=
  ∀ A B : ℕ, 0 < B → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    c * log (x n) ≤ log (apart (A*x n) (B*y n))

/-- The required consequence of the common-divisor assertion, Theorem 1.2.
We take the scale M = k log x and rule out a logarithmic gcd at least M/2. -/
def HighPair : Prop :=
  ∀ x k y l : ℕ → ℕ, Tendsto k atTop atTop → Tendsto l atTop atTop →
    (∀ᶠ n in atTop, l n ≤ k n ∧ 0 < x n ∧ x n ≤ y n) →
    AbovePowers x k →
    Balanced (fun n => k n * log (x n)) (fun n => l n * log (y n)) →
    Separated x y →
    (∀ᶠ n in atTop, k n * log (x n) ≤
      2 * log (Nat.gcd (P (x n) (k n)) (P (y n) (l n)))) → False

/-- Only a polynomial-height assertion is left outside the two
common-divisor estimates. -/
def PolynomialExclusion (a b : ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
    x+k ≤ y → log ↑(y+l) ≤ C*log k → a*P x k ≠ b*P y l

variable {a b : ℕ}

theorem separated_of_ratio (ha : 0 < a) (hb : 0 < b) (x k y l : ℕ → ℕ)
    (ht : Tendsto k atTop atTop) (hhigh : AbovePowers x k)
    (h : ∀ᶠ n in atTop, 2 ≤ l n ∧ l n ≤ k n ∧ x n+k n ≤ y n ∧
      a * P (x n) (k n) = b * P (y n) (l n)) : Separated x y := by
  intro A B hB
  let R := (↑(A+B+1) : ℝ)
  let H := 4 * log a + log b + 5 * log 2 + 4 * R * log R
  have hR : 0 < R := Nat.cast_pos.mpr (Nat.succ_pos _)
  refine ⟨1/(8*R), by positivity, ?_⟩
  filter_upwards [h, (log_k_tendsto.comp ht).eventually (eventually_ge_atTop H),
    hhigh (2*(9+4*R)) (by positivity)] with n hn hk hx
  obtain ⟨hl,hlk,hxy,heq⟩ := hn
  have hdir := log_direction ha hb hB hlk hl hxy heq A
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  change H ≤ log (k n) at hk
  unfold H R at *
  linarith only [hdir,hk,hx]

theorem high_contradiction (ha : 0 < a) (hb : 0 < b) (hp : HighPair)
    (x k y l : ℕ → ℕ) (ht : Tendsto k atTop atTop) (ht' : Tendsto l atTop atTop)
    (hhigh : AbovePowers x k)
    (h : ∀ᶠ n in atTop, l n ≤ k n ∧ x n+k n ≤ y n ∧
      a * P (x n) (k n) = b * P (y n) (l n)) : False := by
  have hkx : ∀ᶠ n in atTop, k n < x n := by
    filter_upwards [hhigh 1 one_pos] with n hn
    rw [one_mul] at hn
    exact lt_of_not_ge fun hle => hn.not_ge (log_mono_nat hle)
  refine hp x k y l ht ht' ?_ hhigh ?_ ?_ ?_
  · filter_upwards [h,hkx] with n hn hn'
    obtain ⟨hlk,hxy,_⟩ := hn
    exact ⟨hlk,by omega,by omega⟩
  · apply balanced_of_ratio ha hb x k y l ht
    filter_upwards [h,hkx,ht'.eventually (eventually_gt_atTop 0)] with n hn hn' hl
    obtain ⟨hlk,hxy,heq⟩ := hn
    exact ⟨hl,hlk,hn'.le,by omega,heq⟩
  · apply separated_of_ratio ha hb x k y l ht hhigh
    filter_upwards [h,ht'.eventually (eventually_ge_atTop 2)] with n hn hl
    exact ⟨hl,hn⟩
  · filter_upwards [h,hkx,ht.eventually (eventually_ge_atTop 1),
      (log_k_tendsto.comp ht).eventually (eventually_ge_atTop (2*log b))] with n hn hn' hk hu
    have hx := mul_le_mul_of_nonneg_left (log_mono_nat (Nat.le_succ (x n))) (Nat.cast_nonneg (k n))
    have h₁ := le_mul_of_one_le_left (log_nat_nonneg (x n)) (Nat.one_le_cast.mpr hk)
    have h₂ := hu.trans (log_mono_nat hn'.le)
    linarith only [hx,h₁,h₂,le_log_P (x n) (k n), (log_gcd_lower ha hb hn.2.2).1]


theorem abovePowers_of_ratio (ha : 0 < a) (hb : 0 < b) (hlow : PolynomialExclusion a b)
    (x k y l : ℕ → ℕ) (ht : Tendsto k atTop atTop) (ht' : Tendsto l atTop atTop)
    (h : ∀ᶠ n in atTop, l n ≤ k n ∧ x n+k n ≤ y n ∧
      a * P (x n) (k n) = b * P (y n) (l n)) : AbovePowers x k := by
  intro U hU
  filter_upwards [h,ht'.eventually (eventually_gt_atTop 0), ht.eventually (eventually_ge_atTop 2),
    ht'.eventually (eventually_log_y_upper ha hb (U+2) (by positivity)),
    ht.eventually (hlow (2*(U+2)+2) (by positivity))] with n hn hl hk hu he
  obtain ⟨hlk,hxy,heq⟩ := hn
  by_contra! hx
  have hlk' : log 2 ≤ log (k n) := by
    simpa using (log_mono_nat (show 2 ≤ k n by assumption))
  have h₁ : max (log (x n)) (log (k n)) ≤ (U+1)*log (k n) := by
    apply max_le
    · linarith only [hx, log_nat_nonneg (k n)]
    · linarith only [mul_nonneg hU.le (log_nat_nonneg (k n))]
  have h₂ : log ↑(x n + k n) ≤ (U+2)*log (k n) := by
    linarith only [log_add_le_max (x n) (k n) (by omega), h₁, hlk']
  exact he _ _ _ hl hlk hxy (hu _ _ _ hlk h₂ heq) heq

/-- Two growing lengths reduce to the common-divisor estimate and
a polynomial upper bound for the endpoints. -/
theorem longBound_of_pair (ha : 0 < a) (hb : 0 < b)
    (hp : HighPair) (hlow : PolynomialExclusion a b) : LongBound a b := by
  rw [LongBound,eventually_atTop]
  by_contra! hu
  have hv (n : ℕ) : ∃ l x k y : ℕ, n ≤ l ∧ l ≤ k ∧ x+k ≤ y ∧ a * P x k = b * P y l := by
    obtain ⟨l,hn,x,k,y,hlk,hxy,heq⟩ := hu n
    exact ⟨l,x,k,y,hn,hlk,hxy,heq⟩
  choose l x k y hl hlk hxy heq using hv
  have ht' : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_id
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hlk ht'
  have h : ∀ᶠ n in atTop, l n ≤ k n ∧ x n+k n ≤ y n ∧
      a * P (x n) (k n) = b * P (y n) (l n) :=
    Eventually.of_forall fun n => ⟨hlk n,hxy n,heq n⟩
  exact high_contradiction ha hb hp x k y l ht ht'
    (abovePowers_of_ratio ha hb hlow x k y l ht ht' h) h

end Consecutive.Final
