module

public import Runs.ExtremaNodes

@[expose] public section

noncomputable section

namespace Consecutive.Extrema

open Polynomial Finset

variable {a b k l i j : ℕ}

def reflection (k : ℕ) (x : ℝ) : ℝ := -(k:ℝ)-1-x

theorem reflected (a k : ℕ) (x : ℝ) :
    aeval (reflection k x) (poly a k) = (-1) ^ k * aeval x (poly a k) := by
  have he : ∏ i ∈ Icc 1 k, (reflection k x + (i:ℝ)) =
      ∏ i ∈ Icc 1 k, -(x + (i:ℝ)) := by
    refine prod_bij' (fun i _ => k+1-i) (fun i _ => k+1-i) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_Icc]; intros; omega
    · simp only [mem_Icc]; intros; omega
    · simp only [mem_Icc]; intros; omega
    · simp only [mem_Icc]; intros; omega
    · intro i hi
      rw [Nat.cast_sub (by exact (mem_Icc.mp hi).2.trans (Nat.le_succ _))]
      unfold reflection
      push_cast
      ring
  rw [aeval_poly_real, aeval_poly_real, he, prod_neg, Nat.card_Icc,
    Nat.add_sub_cancel]
  ring

theorem reflected_abs (a k : ℕ) (x : ℝ) :
    |aeval (reflection k x) (poly a k)| = |aeval x (poly a k)| := by
  simp [reflected, abs_mul, abs_pow]

theorem reflected_index (hi : i ∈ Ico 1 k) : k-i ∈ Ico 1 k := by
  rw [mem_Ico] at *
  omega

theorem node_reflect (hi : i ∈ Ico 1 k) : node k (k-i) = reflection k (node k i) := by
  have hk : i ≤ k := (mem_Ico.mp hi).2.le
  have h : Peak k (k-i) (reflection k (node k i)) := by
    constructor
    · rw [Nat.cast_sub hk]
      unfold reflection
      constructor <;> linarith [(node_bounds hi).1, (node_bounds hi).2]
    · intro y hy
      simp only [Set.mem_Icc, Nat.cast_sub hk] at hy
      have hy' : reflection k y ∈ Set.Icc (- (i:ℝ) - 1) (-i) := by
        unfold reflection
        constructor <;> linarith [hy.1, hy.2]
      have e := (peak_node hi).2 hy'
      dsimp at e ⊢
      rw [reflected_abs] at e ⊢
      exact e
  exact (critical_unique (by decide : 0 < 1)
    (peak_critical (by decide : 0 < 1) (reflected_index hi) h) h.1).symm

theorem even_center {k : ℕ} (hk : 2 ≤ k) (he : k % 2 = 0) :
    node k (k/2) = (-(k:ℝ)-1)/2 := by
  have h : k/2 ∈ Ico 1 k := mem_Ico.mpr (by omega)
  have e := node_reflect h
  rw [show k-k/2 = k/2 by omega] at e
  unfold reflection at e
  linarith

theorem eval_succ (a k : ℕ) (x : ℝ) :
    aeval x (poly a (k+1)) = aeval x (poly a k) * (x+k+1) := by
  rw [aeval_poly_real, aeval_poly_real, prod_Icc_succ_top (by omega)]
  push_cast
  ring

theorem shift (a k : ℕ) (x : ℝ) :
    (x+1) * aeval (x+1) (poly a k) = aeval x (poly a k) * (x+k+1) := by
  induction k with
  | zero => simp [aeval_poly_real, mul_comm]
  | succ k ih =>
    rw [eval_succ, eval_succ, ← mul_assoc, ih]
    push_cast
    ring

def value (a k i : ℕ) := aeval (node k i) (poly a k)

theorem value_ne (ha : 0 < a) (hi : i ∈ Ico 1 k) : value a k i ≠ 0 :=
  eval_gap ha k i (peak_node hi).1

theorem value_reflect (a : ℕ) (hi : i ∈ Ico 1 k) :
    value a k (k-i) = (-1) ^ k * value a k i := by
  rw [value, node_reflect hi, reflected, value]

theorem abs_reflect (a : ℕ) (hi : i ∈ Ico 1 k) :
    |value a k (k-i)| = |value a k i| := by
  rw [value, node_reflect hi, reflected_abs, value]

theorem even_reflect (a : ℕ) (he : k % 2 = 0) (hi : i ∈ Ico 1 k) :
    value a k (k-i) = value a k i := by
  have hk : Even k := Nat.even_iff.mpr he
  rw [value_reflect a hi, hk.neg_one_pow, one_mul]

theorem odd_reflect (a : ℕ) (ho : k % 2 = 1) (hi : i ∈ Ico 1 k) :
    value a k (k-i) = -value a k i := by
  have hk : Odd k := Nat.odd_iff.mpr ho
  rw [value_reflect a hi, hk.neg_one_pow, neg_one_mul]

theorem value_scale (a k i : ℕ) :
    value a k i = (a : ℝ) * value 1 k i := scale a k _

theorem peak_bound (a : ℕ) (hi : i ∈ Ico 1 k) {x : ℝ}
    (hx : x ∈ Set.Icc (-(i:ℝ)-1) (-i)) :
    |aeval x (poly a k)| ≤ |value a k i| := by
  rw [scale a, value_scale a, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left ((peak_node hi).2 hx) (abs_nonneg _)

theorem abs_succ_lt (ha : 0 < a) (hi : 1 ≤ i) (h : i + 1 ≤ k / 2) :
    |value a k (i+1)| < |value a k i| := by
  have hi₀ : i ∈ Ico 1 k := mem_Ico.mpr (by omega)
  have hi₁ : i+1 ∈ Ico 1 k := mem_Ico.mpr (by omega)
  let x := node k (i+1)
  have hx : -(i:ℝ) - 2 < x ∧ x < -(i:ℝ) - 1 := by
    have hv := node_bounds hi₁
    push_cast at hv
    dsimp [x]
    constructor <;> linarith [hv.1, hv.2]
  have h₁ : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h₂ : 2*((i:ℝ)+1) ≤ k := by
    exact_mod_cast (by omega : 2*(i+1) ≤ k)
  have hx₁ : x+1 < 0 := by linarith [hx.2]
  have hx₂ : 0 < x+k+1 := by linarith [hx.1]
  have e := congrArg abs (shift a k x)
  rw [abs_mul, abs_mul, abs_of_neg hx₁, abs_of_pos hx₂, mul_comm _ (x + k + 1)] at e
  have hv : 0 < |aeval x (poly a k)| := abs_pos.mpr (value_ne ha hi₁)
  have hm : -(x+1) * |aeval x (poly a k)| < -(x+1) * |aeval (x+1) (poly a k)| := by
    rw [e]
    exact mul_lt_mul_of_pos_right (by linarith [hx.1]) hv
  exact (lt_of_mul_lt_mul_left hm (by linarith : 0 ≤ -(x+1))).trans_le
    (peak_bound a hi₀ (by constructor <;> linarith [hx.1, hx.2]))

theorem abs_lt (ha : 0 < a) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ k/2) :
    |value a k j| < |value a k i| := by
  induction j, hij using Nat.le_induction with
  | base => exact abs_succ_lt ha hi hj
  | succ j hij ih =>
    exact (abs_succ_lt ha (by omega) hj).trans (ih (by omega))

def fold (k i : ℕ) := min i (k-i)

theorem fold_mem (hi : i ∈ Ico 1 k) : fold k i ∈ Icc 1 (k/2) := by
  rw [mem_Ico] at hi
  rw [mem_Icc, fold]
  omega

theorem abs_fold (a : ℕ) (hi : i ∈ Ico 1 k) :
    |value a k (fold k i)| = |value a k i| := by
  rcases le_total i (k-i) with h | h
  · rw [fold, min_eq_left h]
  · rw [fold, min_eq_right h, abs_reflect a hi]

theorem abs_equal (ha : 0 < a) (hi : i ∈ Ico 1 k) (hj : j ∈ Ico 1 k)
    (h : |value a k i| = |value a k j|) : i = j ∨ i = k-j := by
  have hf : fold k i = fold k j := by
    rw [← abs_fold a hi, ← abs_fold a hj] at h
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp (fold_mem hi)
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp (fold_mem hj)
    rcases lt_trichotomy (fold k i) (fold k j) with e | e | e
    · exact False.elim ((abs_lt ha hi₁ e hj₂).ne h.symm)
    · exact e
    · exact False.elim ((abs_lt ha hj₁ e hi₂).ne h)
  rw [mem_Ico] at hi hj
  unfold fold at hf
  omega

theorem odd_injective (ha : 0 < a) (ho : k % 2 = 1) :
    Set.InjOn (value a k) ↑(Ico 1 k) := by
  intro i hi j hj e
  rcases abs_equal ha hi hj (congrArg abs e) with h | h
  · exact h
  rw [h, odd_reflect a ho hj] at e
  exact False.elim (value_ne ha hj (by linarith))

theorem even_no_opposite (ha : 0 < a) (he : k % 2 = 0) (hi : i ∈ Ico 1 k)
    (hj : j ∈ Ico 1 k) : value a k i ≠ -value a k j := by
  intro e
  have h := abs_equal ha hi hj (by rw [e, abs_neg])
  rcases h with h | h
  · rw [h] at e
    exact value_ne ha hj (by linarith)
  · rw [h, even_reflect a he hj] at e
    exact value_ne ha hj (by linarith)

theorem max_abs (ha : 0 < a) (hi : i ∈ Ico 1 k) :
    |value a k i| ≤ |value a k 1| := by
  rw [← abs_fold a hi]
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (fold_mem hi)
  rcases h₁.eq_or_lt with h | h
  · rw [h]
  · exact (abs_lt ha (le_refl _) h h₂).le

end Consecutive.Extrema

end
