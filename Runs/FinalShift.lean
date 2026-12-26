module

public import Runs.FinalNarrow

/-! # The sequence transformation in the cancelling case -/

@[expose] public section
noncomputable section

namespace Consecutive.Final

open Ratio Real Filter

namespace Shift

def width (A B k l : ℕ) := (A+B)*max k l

def start (A B x k y l : ℕ) := apart (A*x) (B*y) - width A B k l

def size (A B k l : ℕ) := 2 * width A B k l

variable {A B : ℕ} {x k y l : ℕ → ℕ} {M : ℕ → ℝ}

theorem width_le (hA : 0 < A) (B k l : ℕ) : max k l ≤ width A B k l :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem size_ge (hA : 0 < A) (B k l : ℕ) : max k l ≤ size A B k l :=
  (width_le hA B k l).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem small_width (H : PairShape x k y l M) (A B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ↑(max (k n) (l n)) * log ↑(size A B (k n) (l n)) < ε * M n := by
  let t := 2 * (A+B)
  have ht : ∀ k l, size A B k l ≤ (t+1)*max k l := by
    intro k l
    unfold size width t
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  filter_upwards [H.small (ε/2) (by positivity),
    H.small_const (log ↑(t+1)) (ε/2) (by positivity),
    H.max_tendsto.eventually (eventually_gt_atTop 0)] with n hn h₁ h₂
  have h := log_mono_nat (ht (k n) (l n))
  rw [log_nat_mul (Nat.succ_pos _) h₂] at h
  linarith only [hn,h₁,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (max (k n) (l n)))]

theorem small_size (H : PairShape x k y l M) (hA : 0 < A) (B : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ↑(max (k n) (size A B (k n) (l n))) *
        log ↑(max (k n) (size A B (k n) (l n))) < ε*M n := by
  let t := 2 * ((A : ℝ)+B)
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [small_width H A B (ε/t) (by positivity)] with n hn
  rw [max_eq_right ((le_max_left ..).trans (size_ge hA B (k n) (l n)))]
  have hmul : (↑(size A B (k n) (l n)) : ℝ) = t * ↑(max (k n) (l n)) := by
    simp only [size,width,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,t,mul_assoc]
  rw [hmul] at hn
  rw [hmul, mul_assoc]
  exact (mul_lt_mul_of_pos_left hn ht).trans_eq (by rw [← mul_assoc, mul_div_cancel₀ _ ht.ne'])

theorem big_direction (H : PairShape x k y l M) (D : LogDirections x k y l M)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
      size A B (k n) (l n) < apart (A*x n) (B*y n) ∧
      c*M n ≤ (size A B (k n) (l n)) * log ↑(start A B (x n) (k n) (y n) (l n)) := by
  obtain ⟨c,hc,hc'⟩ := D A B hA hB
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [hc', small_width H A B c hc, H.small_const (log ↑(2:ℕ)) (c/2)
    (by positivity)] with n h hn hs
  let K := max (k n) (l n)
  let z := apart (A*x n) (B*y n)
  let t := width A B (k n) (l n)
  have hzt : 2*t < z := by
    by_contra! hle
    exact hn.not_ge (h.trans (mul_le_mul_of_nonneg_left (log_mono_nat hle) (Nat.cast_nonneg K)))
  have hu := log_mono_nat (show z ≤ 2*(z-t) by omega)
  rw [log_nat_mul (by decide) (by omega)] at hu
  have hl : c/2*M n ≤ K*log ↑(z-t) := by
    have h' := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg K)
    change c*M n ≤ (K:ℝ) * log z at h
    change (K:ℝ) * log ↑(2:ℕ) < c/2*M n at hs
    rw [mul_add] at h'
    have h₁ := h.trans h'
    by_contra! he
    exact h₁.not_gt ((add_lt_add hs he).trans_eq (by ring))
  exact ⟨hzt,hl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (size_ge hA B (k n) (l n))) (log_nat_nonneg _))⟩

end Shift

end Consecutive.Final
