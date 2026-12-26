module

public import Runs.RatioCover

/-! # A fixed finite set of shifts from ordinary abc

Induct on the number of distinct shifts. At each step the map of degree
d loses d-1 factors to ramification. These extra factors carry no new
prime divisors, so the induction only needs epsilon divided by d. -/

@[expose] public section

namespace Consecutive.Ratio

open Finset Real UniqueFactorizationMonoid

variable {S T : Finset ℕ} {m t M a b n : ℕ}

theorem shifted_le (S : Finset ℕ) (n : ℕ) : shifted S n ≤ n ^ #S := by
  rw [shifted, ← prod_const]
  exact prod_le_prod fun i _ => Nat.sub_le n i

private theorem ordered_triple (h : 2 < #S) :
    ∃ m t M : ℕ, m ∈ S ∧ t ∈ S ∧ M ∈ S ∧ m < t ∧ t < M := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp h
  have ho : (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
      (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) := by omega
  rcases ho with h' | h' | h' | h' | h' | h'
  · exact ⟨x,y,z,hx,hy,hz,h'⟩
  · exact ⟨x,z,y,hx,hz,hy,h'⟩
  · exact ⟨y,x,z,hy,hx,hz,h'⟩
  · exact ⟨y,z,x,hy,hz,hx,h'⟩
  · exact ⟨z,x,y,hz,hx,hy,h'⟩
  · exact ⟨z,y,x,hz,hy,hx,h'⟩

private theorem defect_two (m M : ℕ) (hmM : m < M) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, defect (shifted {m,M} n) ≤ (1+ε) * log n + C := by
  obtain ⟨C,hC⟩ := defect_pair m M hmM ε hε
  refine ⟨max 0 C, fun n => ?_⟩
  by_cases h : M < n
  · exact (hC n h).trans (add_le_add le_rfl (le_max_right _ _))
  · refine (defect_le _).trans ?_
    rw [shifted, prod_pair hmM.ne, Nat.sub_eq_zero_of_le (le_of_not_gt h)]
    simp only [mul_zero, Nat.cast_zero, log_zero]
    exact add_nonneg (mul_nonneg (by positivity) (log_nat_nonneg n)) (le_max_left _ _)

open Cover in
private theorem defect_step (hm : m ∈ S) (ht : t ∈ S) (hM : M ∈ S) (h₁ : m < t) (h₂ : t < M)
    (ha : a = 2*(t-m)) (hb : b = 2*(M-t)) (hT : T = S.image (imagePoint m M a b))
    (ε : ℝ) (hε : 0 < ε)
    (ih : ∃ C : ℝ, ∀ n : ℕ, defect (shifted T n) ≤ (1+ε/((a : ℝ)+b)) * log n + C) :
    ∃ C : ℝ, ∀ n : ℕ, defect (shifted S n) ≤ (1+ε) * log n + C := by
  obtain ⟨C,hC⟩ := ih
  let d := (a : ℝ) + b
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have hd : 1 ≤ d := by
    change (1 : ℝ) ≤ (a : ℝ) + b
    exact_mod_cast (show 1 ≤ a + b by omega)
  have hd' : 0 < d := by linarith
  let N := S.sup id + T.sup id + 2*M
  refine ⟨max (C + (d-1)*log 2) (#S * log N), fun n => ?_⟩
  by_cases h : N < n
  · have hM' : M < n := by unfold N at h; omega
    obtain ⟨hlo,hhi⟩ := imagePoint_bounds (b := b) (h₁.trans h₂) ha' hM'
    have hn : ∀ i ∈ S, i < n := by
      intro i hi
      have : i ≤ S.sup id := le_sup (f := id) hi
      unfold N at h
      omega
    have hf : ∀ i ∈ T, i < imagePoint m M a b n := by
      intro i hi
      have : i ≤ T.sup id := le_sup (f := id) hi
      unfold N at h
      omega
    have hlog : log n ≤ log 2 + log ↑(n-M) := by
      have he := log_mono_nat (show n ≤ 2*(n-M) by unfold N at h; omega)
      rwa [log_nat_mul (by decide) (by omega), Nat.cast_ofNat] at he
    have hdiv := defect_transfer hm ht hM h₁ h₂ ha hb hT hn hf
    have hupper : log (imagePoint m M a b n) ≤ d * log n := by
      simpa only [log_nat_pow, Nat.cast_add, d] using log_mono_nat hhi
    have htotal := hdiv.trans ((hC _).trans
      (add_le_add (mul_le_mul_of_nonneg_left hupper
        (show 0 ≤ 1 + ε/d by positivity)) le_rfl))
    have ee : (1+ε/d) * (d * log n) = (d+ε) * log n := by
      rw [← mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hd'.ne']
    change defect (shifted S n) + (d-1)*log ↑(n-M) ≤ (1+ε/d) * (d * log n) + C at htotal
    rw [ee] at htotal
    refine le_trans ?_ (add_le_add le_rfl (le_max_left _ _))
    linarith [mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hd)]
  · have h₀ := log_mono_nat ((shifted_le S n).trans
      (Nat.pow_le_pow_left (le_of_not_gt h) #S))
    rw [log_nat_pow] at h₀
    exact (defect_le _).trans (h₀.trans ((le_max_right _ _).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (log_nat_nonneg _)))))

/-- Ordinary abc implies the radical estimate for every finite set of integer
shifts. The constant can depend on the set of shifts. -/
theorem defect_shifted_le (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, defect (shifted S n) ≤ (1+ε) * log n + C := by
  induction hcard : #S using Nat.strong_induction_on generalizing S ε with
  | h r ih =>
    by_cases hr : r ≤ 1
    · refine ⟨0, fun n => ?_⟩
      have hs := log_mono_nat (shifted_le S n)
      rw [log_nat_pow, hcard] at hs
      rw [add_zero]
      exact (defect_le _).trans (hs.trans (mul_le_mul_of_nonneg_right
        ((Nat.cast_le_one.mpr hr).trans (by linarith)) (log_nat_nonneg _)))
    by_cases hr' : r = 2
    · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (hcard.trans hr')
      rcases lt_or_gt_of_ne hij with h | h
      · exact defect_two i j h ε hε
      · rw [Finset.pair_comm]
        exact defect_two j i h ε hε
    obtain ⟨m,t,M,hm,ht,hM,h₁,h₂⟩ := ordered_triple (S := S) (by omega)
    let a := 2*(t-m)
    let b := 2*(M-t)
    let T := S.image (Cover.imagePoint m M a b)
    have ha : 0 < a := by unfold a; omega
    have hb : 0 < b := by unfold b; omega
    have hl : #T < r := (Cover.card_image_lt hm hM (h₁.trans h₂) ha hb).trans_eq hcard
    apply defect_step hm ht hM h₁ h₂ (a := a) (b := b) (T := T) rfl rfl rfl ε hε
    exact ih _ hl T _ (by positivity) rfl

theorem P_eq_shifted (y l : ℕ) : P y l = shifted (range l) (y+l) := by
  rw [P_eq_ascFactorial, ← Nat.add_descFactorial_eq_ascFactorial,
    Nat.descFactorial_eq_prod_range, shifted]

theorem log_add_le (y l : ℕ) (hy : 0 < y) : log ↑(y+l) ≤ log y + log ↑(l+1) := by
  rw [← log_nat_mul hy (by omega)]
  apply log_mono_nat
  rw [mul_add, mul_one, add_comm]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left l hy) _

/-- Fixed-length runs. The implied constant is independent of the endpoint. -/
theorem defect_P_le (l : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ y : ℕ, 0 < y → defect (P y l) ≤ (1+ε)*log y + C := by
  obtain ⟨C,hC⟩ := defect_shifted_le (range l) ε hε
  refine ⟨(1+ε)*log ↑(l+1) + C, fun y hy => ?_⟩
  rw [P_eq_shifted]
  have h := mul_le_mul_of_nonneg_left (log_add_le y l hy) (show 0 ≤ 1+ε by positivity)
  linarith [hC (y+l)]

theorem radical_P_lower (l : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ y : ℕ, 0 < y →
      ((l : ℝ)-1-ε) * log y ≤ log ↑(radical (P y l) : ℕ) + C := by
  obtain ⟨C,hC⟩ := defect_P_le l ε hε
  refine ⟨C, fun y hy => ?_⟩
  have h := hC y hy
  rw [defect] at h
  have h' := (mul_le_mul_of_nonneg_left (log_mono_nat (Nat.le_succ y))
    (Nat.cast_nonneg l : (0 : ℝ) ≤ l)).trans (le_log_P y l)
  linarith

end Consecutive.Ratio
