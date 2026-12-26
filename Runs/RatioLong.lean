module

public import Runs.RatioLower
public import Runs.RatioWeights

/-! # Uniform estimates for growing lengths

The constant in the fixed-shift estimate may grow arbitrarily fast with
the length. We first fix a chunk size d and only then let l tend to infinity.
No assumption on y/l is needed. -/

@[expose] public section

namespace Consecutive.Ratio

open Finset Filter Real

private theorem chunks (d : ℕ) (hd : 0 < d) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ y, sumDefect y d ≤ 2 * log ↑(y+d) + C) (y l : ℕ) :
    (d : ℝ) * sumDefect y l ≤ l * (2 * log ↑(y+l) + C) + (d : ℝ)^2 * log ↑(y+l) := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    have hl := log_nat_nonneg (y+l)
    by_cases hdl : d ≤ l
    · let m := l-d
      have hml : m < l := by unfold m; omega
      have he : l = m+d := by unfold m; omega
      have hi := ih m hml
      have hlog := log_mono_nat (show y+m ≤ y+l by omega)
      have h₁ := h (y+m)
      rw [Nat.add_assoc, ← he] at h₁
      have h₂ : sumDefect y l = sumDefect y m + sumDefect (y+m) d :=
        he ▸ sumDefect_add y m d
      rw [h₂]
      have h₃ : (l : ℝ) = m + (d : ℝ) := by exact_mod_cast he
      rw [h₃]
      linarith only [hi, mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d),
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m),
        mul_le_mul_of_nonneg_left hlog (sq_nonneg (d : ℝ))]
    · have h₁ := (sumDefect_le y l).trans ((defect_le _).trans (log_P_le y l))
      have hld : (l : ℝ) ≤ d := Nat.cast_le.mpr (by omega)
      have h₂ : (d : ℝ) * l ≤ (d : ℝ)^2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hld (Nat.cast_nonneg _)
      have h₃ : 0 ≤ (l : ℝ) * (2 * log ↑(y+l) + C) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d),
        mul_le_mul_of_nonneg_right h₂ hl, h₃]

theorem sumDefect_bound (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, ∀ y l : ℕ,
      (d : ℝ) * sumDefect y l ≤ l * (2 * log ↑(y+l) + C) + (d : ℝ)^2 * log ↑(y+l) := by
  obtain ⟨C,hC⟩ := defect_shifted_le (range d) 1 zero_lt_one
  refine ⟨max 0 C, chunks d hd _ (le_max_left _ _) ?_⟩
  intro y
  refine (sumDefect_le _ _).trans ?_
  rw [P_eq_shifted]
  have := hC (y+d)
  rw [one_add_one_eq_two] at this
  exact this.trans (add_le_add le_rfl (le_max_right _ _))

/-- The weight of excess multiplicities within entries is uniformly
negligible compared with the logarithmic weight of a long block. -/
theorem eventually_sumDefect_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ y : ℕ, sumDefect y l ≤ ε * l * log ↑(y+l) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (4/ε)
  have hd' : (0 : ℝ) < d := (by positivity : (0 : ℝ) < 4/ε).trans hd
  have h₀ : (4 : ℝ) ≤ d * ε := ((div_lt_iff₀ hε).mp hd).le
  obtain ⟨C,hC⟩ := sumDefect_bound d (Nat.cast_pos.mp hd')
  filter_upwards [eventually_ge_atTop (d^2), log_k_tendsto.eventually
    (eventually_ge_atTop C)] with l hl hlog
  intro y
  have h₁ : (d : ℝ)^2 ≤ l := by exact_mod_cast hl
  have h₂ := hlog.trans (log_mono_nat (Nat.le_add_left l y))
  have h₃ := log_nat_nonneg (y+l)
  apply le_of_mul_le_mul_left _ hd'
  linarith only [hC y l, mul_le_mul_of_nonneg_right h₁ h₃,
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg l),
    mul_le_mul_of_nonneg_right h₀ (mul_nonneg (Nat.cast_nonneg l) h₃)]

theorem eventually_sum_repeatWeight_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ y : ℕ,
      (∑ i ∈ Ioc y (y+l), repeatWeight i) ≤ ε * l * log ↑(y+l) := by
  filter_upwards [eventually_sumDefect_le (ε/2) (by positivity)] with l hl
  intro y
  linarith [sum_repeatWeight_le y l, hl y]

theorem log_factorial_le (l : ℕ) : log l.factorial ≤ l * log l := by
  simpa only [log_nat_pow] using log_mono_nat (Nat.factorial_le_pow l)

/-- There is a uniform factorial allowance for primes repeated across
entries. The remaining error is sublinear in the weight of the block. -/
theorem eventually_defect_P_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ y : ℕ,
      defect (P y l) ≤ ε*l*log ↑(y+l) + l*log l := by
  filter_upwards [eventually_sumDefect_le ε hε] with l hl
  intro y
  exact (defect_le_sumDefect y l).trans (add_le_add (hl y) (log_factorial_le l))

variable {a b : ℕ}

theorem eventually_factorial_balance (ha : 0 < a) (hb : 0 < b) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ᶠ l : ℕ in atTop, ∀ x k y : ℕ, l ≤ k → a * P x k = b * P y l →
      (k : ℝ)*log k ≤ δ*k*log ↑(x+k) + l*log l + k*C := by
  refine ⟨1 + log 4 + log b + δ*(1 + log a), ?_⟩
  filter_upwards [eventually_defect_P_le δ hδ, eventually_gt_atTop 0] with l hl hl'
  intro x k y hlk eq
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
  have h₁ := hl y
  rw [defect] at h₁
  have h₂ := (log_P_compare ha hb eq).2
  have h₃ : (l : ℝ) + log a ≤ k + (k : ℝ) * log a :=
    add_le_add (Nat.cast_le.mpr hlk) (le_mul_of_one_le_left (log_nat_nonneg a) hk)
  have h₄ := le_mul_of_one_le_left (log_nat_nonneg b) hk
  linarith only [log_radical_budget ha hb eq, h₁, h₄,
    mul_le_mul_of_nonneg_left (h₂.trans h₃) hδ.le]

/-- With polynomial lower endpoint and both lengths growing, the ratio
of the lengths tends to one. This leaves only comparable lengths in
the polynomial regime. -/
theorem eventually_lengths_close (ha : 0 < a) (hb : 0 < b) (B : ℝ) (hB : 0 < B)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ x k y : ℕ, l ≤ k → log ↑(x+k) ≤ B*log k →
      a * P x k = b * P y l → (1-ε) * k < l := by
  let δ := (ε/2)/B
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ*B = ε/2 := div_mul_cancel₀ _ hB.ne'
  obtain ⟨C,hC⟩ := eventually_factorial_balance ha hb δ hδ
  filter_upwards [hC, eventually_gt_atTop 1, log_k_tendsto.eventually
    (eventually_gt_atTop (C/(ε/2)))] with l hl hl' hlog
  intro x k y hlk hB' eq
  have hkl : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpos := log_pos (Nat.one_lt_cast.mpr (show 1 < k by omega) : (1 : ℝ) < k)
  have h₁ := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : (0 : ℝ) < ε/2)).mp
    (hlog.trans_le (log_mono_nat hlk))) hkl
  have h₂ : δ*k*log ↑(x+k) ≤ ε/2 * k * log k := by
    rw [← hd]
    have h := mul_le_mul_of_nonneg_left hB' (show 0 ≤ δ * (k : ℝ) by positivity)
    linarith only [h]
  have h₃ := mul_le_mul_of_nonneg_left (log_mono_nat hlk) (Nat.cast_nonneg l)
  apply lt_of_mul_lt_mul_right _ hpos.le
  linarith only [h₁,h₂,h₃,hl x k y hlk eq]

theorem eventually_log_y_upper (ha : 0 < a) (hb : 0 < b) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ l : ℕ in atTop, ∀ x k y : ℕ, l ≤ k → log ↑(x+k) ≤ B*log k →
      a * P x k = b * P y l → log ↑(y+l) ≤ (2*B+2)*log k := by
  filter_upwards [eventually_lengths_close ha hb B hB (1/2) (by norm_num),
    log_k_tendsto.eventually (eventually_ge_atTop (max 1 (log a))),
    eventually_gt_atTop 0] with l hl hlog hl'
  intro x k y hlk hB' eq
  have hlp : (0 : ℝ) < l := Nat.cast_pos.mpr hl'
  have h₁ : (k : ℝ) ≤ 2*l := by linarith [hl x k y hlk hB' eq]
  have h₂ := hlog.trans (log_mono_nat hlk)
  have h₃ := (le_max_left _ _).trans h₂
  have h₄ := (le_max_right _ _).trans h₂
  have h₅ : log a ≤ l * log k := h₄.trans
    (le_mul_of_one_le_left (log_nat_nonneg k) (Nat.one_le_cast.mpr hl'))
  have h₆ := mul_le_mul_of_nonneg_left h₃ hlp.le
  have h₇ := mul_le_mul_of_nonneg_left hB' (Nat.cast_nonneg k)
  have h₈ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hB.le (log_nat_nonneg k))
  apply le_of_mul_le_mul_left _ hlp
  linarith only [(log_P_compare ha hb eq).2,h₅,h₆,h₇,h₈]

end Consecutive.Ratio
