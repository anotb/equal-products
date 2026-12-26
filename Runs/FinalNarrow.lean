module

public import Runs.FinalTranslate

/-! # Extracting a cancelling direction -/

@[expose] public section

namespace Consecutive.Final

open Ratio Real Filter

variable {A B : ℕ} {x y : ℕ → ℕ}

/-- Cancellation relative to both endpoints. -/
def Narrow (A B : ℕ) (x y : ℕ → ℕ) : Prop :=
  ∀ U : ℝ, 0 < U → ∀ᶠ n in atTop,
    U * |(A:ℝ)*x n - (B:ℝ)*y n| ≤ min (x n : ℝ) (y n : ℝ)

private theorem near_both {x y A B u : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (h : (1 + u*(A+B)) * |A*x-B*y| ≤ max x y) :
    u * |A*x-B*y| ≤ min x y := by
  have h₁ := abs_nonneg (A*x-B*y)
  have h₂ := le_abs_self (A*x-B*y)
  have h₃ := neg_le_abs (A*x-B*y)
  have hx' := le_mul_of_one_le_left hx hA
  have hy' := le_mul_of_one_le_left hy hB
  have h₄ : max x y ≤ A*x + |A*x-B*y| := max_le (by linarith) (by linarith)
  have h₅ : max x y ≤ B*y + |A*x-B*y| := max_le (by linarith) (by linarith)
  apply le_min
  · apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hA)
    linarith only [h,h₄,mul_nonneg (mul_nonneg hu (zero_le_one.trans hB)) h₁]
  · apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hB)
    linarith only [h,h₅,mul_nonneg (mul_nonneg hu (zero_le_one.trans hA)) h₁]

theorem extract_narrow (h : ¬ NoCancellation x y) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ ∃ u : ℕ → ℕ,
      Tendsto u atTop atTop ∧ Narrow A B (x ∘ u) (y ∘ u) := by
  unfold NoCancellation at h
  push Not at h
  obtain ⟨A,B,hA,hB,hfail⟩ := h
  have hsel (n : ℕ) : ∃ i : ℕ, n ≤ i ∧
      n * |(A:ℝ)*x i - (B:ℝ)*y i| ≤ min (x i : ℝ) (y i : ℝ) := by
    let s := (1 : ℝ) + n*((A:ℝ)+B)
    have hs : 0 < s := by unfold s; positivity
    obtain ⟨i,hi,hbad⟩ := frequently_atTop.mp (hfail s⁻¹ (by positivity)) n
    refine ⟨i,hi,near_both (Nat.one_le_cast.mpr hA) (Nat.one_le_cast.mpr hB)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_⟩
    exact ((lt_inv_mul_iff₀ hs).mp hbad).le
  choose u hu hn using hsel
  refine ⟨A,B,hA,hB,u,tendsto_atTop_mono hu tendsto_id,?_⟩
  intro U _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop U)]
    with n hU
  exact (mul_le_mul_of_nonneg_right hU (abs_nonneg _)).trans (hn n)

theorem cast_apart {m n : ℕ} (h : 1 < apart m n) :
    (apart m n : ℝ) = |(m : ℝ) - n| := by
  unfold apart at *
  rcases le_total m n with hmn | hmn
  · rw [show max 1 (m-n+(n-m)) = n-m by omega, Nat.cast_sub hmn, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmn))]
  · rw [show max 1 (m-n+(n-m)) = m-n by omega, Nat.cast_sub hmn,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmn))]

theorem Narrow.to_apart (h : Narrow A B x y)
    (hne : ∀ᶠ n in atTop, 1 < apart (A*x n) (B*y n)) (U : ℝ) (hU : 0 < U) :
    ∀ᶠ n in atTop, U * ↑(apart (A*x n) (B*y n)) ≤ min (x n : ℝ) (y n : ℝ) := by
  filter_upwards [h U hU,hne] with n hn he
  rw [cast_apart he,Nat.cast_mul,Nat.cast_mul]
  exact hn

/-- If z/x tends to zero, no positive fixed rational direction
can exhibit cancellation in the pair x,z. -/
theorem clean_of_small {z : ℕ → ℕ}
    (h : ∀ U : ℝ, 0<U → ∀ᶠ n in atTop, U*(z n:ℝ) ≤ x n) : NoCancellation x z := by
  intro A B hA hB
  refine ⟨1/2,by norm_num,?_⟩
  filter_upwards [h 1 zero_lt_one,h (2*B) (by positivity)] with n hn ht
  rw [one_mul] at hn
  rw [max_eq_left hn]
  have h₁ := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (x n)) (Nat.one_le_cast.mpr hA)
  apply le_trans _ (le_abs_self _)
  linarith only [h₁,ht]

end Consecutive.Final
