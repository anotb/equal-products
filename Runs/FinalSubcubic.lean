module

public import Runs.FinalBlocks
public import Runs.FinalCubic

@[expose] public section

/-! # Finiteness below the cubic threshold

For every ε>0 the fixed-ratio equation has only finitely many
disjoint solutions with both lengths at least three and first
starting point at most k^(3-ε). Here k is the first length.
The second length and the distance between the blocks are free. -/

namespace Consecutive.Final

open Ratio Real Filter

variable {a b : ℕ}

theorem eventually_left_weight (ha : 0 < a) (hb : 0 < b) (r : ℝ) (hr : 1 ≤ r)
    (ε : ℝ) (hε : 0 < ε)
    (hlow : ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a*P x k = b*P y l → log ↑(y+l) ≤ (2*(r+1)+2)*log k →
      (r-ε)*log k < log x) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 2 < l → r ≤ l → l ≤ k →
      x+k ≤ y → a*P x k = b*P y l → (r-ε)*log k < log x := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (eventually_log_y_upper ha hb (r+1) (by linarith))
  have hf : ∀ᶠ k : ℕ in atTop, ∀ l ∈ Set.Ioo 2 L, ∀ x y : ℕ,
      x+k ≤ y → a*P x k = b*P y l → k < x ∧ (l : ℝ)-ε < log x / log k :=
    (eventually_all_finite (Set.finite_Ioo 2 L)).mpr fun l hl =>
      eventually_log_x_lower ha hb hl.1 ε hε
  filter_upwards [hlow,hf,eventually_gt_atTop 1] with k hk hfixed hk'
  intro x y l hl hrl hlk hxy heq
  have hlog : 0 < log k := log_pos (Nat.one_lt_cast.mpr hk')
  rcases lt_or_ge l L with hlt | hge
  · have h := (hfixed l ⟨hl,hlt⟩ x y hxy heq).2
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hrl ε) hlog.le).trans_lt
      ((lt_div_iff₀ hlog).mp h)
  by_contra! hx
  have hk₂ : log 2 ≤ log k := by simpa using log_mono_nat (show 2 ≤ k by omega)
  have h₁ : max (log x) (log k) ≤ r * log k := by
    exact max_le (hx.trans (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) hlog.le))
      (le_mul_of_one_le_left hlog.le hr)
  have h₂ : log ↑(x+k) ≤ (r+1)*log k := by
    linarith only [h₁,hk₂,log_add_le_max x k (by omega)]
  exact (hk x y l (by omega) hlk hxy heq (hL l hge _ _ _ hlk h₂ heq)).not_ge hx

theorem finite_below_exponent (ha : 0 < a) (hb : 0 < b) (r ε : ℝ) (hre : 0 ≤ r-ε)
    (h : ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 2 < l → r ≤ l → l ≤ k →
      x+k ≤ y → a*P x k = b*P y l → (r-ε)*log k < log x) :
    {(x,k,y,l) : ℕ × ℕ × ℕ × ℕ | 2 < k ∧ 2 < l ∧ x+k ≤ y ∧
      a * P x k = b * P y l ∧ r ≤ l ∧ (x : ℝ) ≤ (k : ℝ)^(r-ε)}.Finite := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ((finite_k_lt_l a b hb).union (finite_bounded_first ha hb K)).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq,hrl,hx⟩
  rcases lt_or_ge k l with hkl | hkl
  · exact Or.inl ⟨by omega,hxy,hkl,heq⟩
  refine Or.inr ⟨hk,hl,hxy,heq,?_⟩
  by_contra! hbig
  have hx' : 0 < x := by
    by_contra! hz
    have hx0 : x = 0 := by omega
    have h₁ := hK k hbig.le x y l hl hrl hkl hxy heq
    rw [hx0, Nat.cast_zero, log_zero] at h₁
    exact h₁.not_ge (mul_nonneg hre (log_nat_nonneg k))
  have hk' : 0 < k := by omega
  exact (hK k hbig.le x y l hl hrl hkl hxy heq).not_ge
    ((le_rpow_iff_log_le (by positivity) (by positivity)).mp hx)


theorem finite_subcubic (ha : 0 < a) (hb : 0 < b) (ε : ℝ) (hε : 0 < ε) :
    {(x,k,y,l) : ℕ × ℕ × ℕ × ℕ | 2 < k ∧ 2 < l ∧ x+k ≤ y ∧
      a * P x k = b * P y l ∧ (x : ℝ) ≤ (k : ℝ)^(3-ε)}.Finite := by
  let δ := min ε 1
  have hδ : 0 < δ := by unfold δ; positivity
  have hr : (0 : ℝ) ≤ 3-δ := by unfold δ; linarith only [min_le_right ε (1 : ℝ)]
  have hu : ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k →
      x+k ≤ y → a*P x k = b*P y l → log ↑(y+l) ≤ (2*(3+1)+2)*log k →
      (3-δ)*log k < log x := by
    filter_upwards [eventually_low_log_cubic ha hb (2*(3+1)+2) δ (by norm_num) hδ] with k hk
    exact fun x y l hl hlk hxy heq hy => (hk x y l hl hlk hxy heq hy).2
  refine (finite_below_exponent ha hb 3 δ hr
    (eventually_left_weight ha hb 3 (by norm_num) δ hδ hu)).subset ?_
  rintro ⟨x,k,y,l⟩ ⟨hk,hl,hxy,heq,hx⟩
  have hl' : (3 : ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l by omega)
  exact ⟨hk,hl,hxy,heq,hl',hx.trans (Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr (by omega)) (sub_le_sub_left (min_le_left ε 1) 3))⟩

theorem finite_below_second_length (ha : 0 < a) (hb : 0 < b)
    (hlow : PolynomialExclusion a b) (r ε : ℝ) (hr : 1 ≤ r) (hε : 0 < ε)
    (hre : ε ≤ r) :
    {(x,k,y,l) : ℕ × ℕ × ℕ × ℕ | 2 < k ∧ 2 < l ∧ x+k ≤ y ∧
      a * P x k = b * P y l ∧ r ≤ l ∧ (x : ℝ) ≤ (k : ℝ)^(r-ε)}.Finite := by
  refine finite_below_exponent ha hb r ε (sub_nonneg.mpr hre)
    (eventually_left_weight ha hb r hr ε hε ?_)
  filter_upwards [hlow (2*(r+1)+2) (by linarith)] with k hk
  exact fun x y l hl hlk hxy heq hy => False.elim (hk x y l hl hlk hxy hy heq)

end Consecutive.Final
