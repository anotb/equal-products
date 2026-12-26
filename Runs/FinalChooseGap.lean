module

public import Runs.FinalGap
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-! # Prime powers in a binomial coefficient and interval differences

For a binomial choose (x+k) k, every prime power dividing the
coefficient divides at least one member of the interval. Conversely
the lcm of that interval divides the binomial times lcm(1,...,k).
Both statements follow from the carries at powers of the prime.

These facts bound the gcd of two binomials by a third binomial at
the much smaller separation of the two intervals. -/

namespace Consecutive.Final

open Ratio Real Finset

variable {a b x k y l p h : ℕ}

/-- A prime power dividing a binomial coefficient is present in at
least one term of the numerator, with its full exponent. -/
theorem choose_has_multiple (hp : p.Prime) (hk : 0 < k)
    (hd : p ^ h ∣ (x+k).choose k) :
    ∃ i : ℕ, 0 < i ∧ i ≤ k ∧ p ^ h ∣ x+i := by
  by_cases h₀ : h = 0
  · exact ⟨1, zero_lt_one, hk, by simp [h₀]⟩
  have hv := (hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero (Nat.le_add_left k x))).mp hd
  let N := Nat.log p (x+k) + 1
  let S := (Ico 1 N).filter fun i => p^i ≤ k % p^i + x % p^i
  rw [Nat.factorization_choose' hp (show Nat.log p (x+k) < N by unfold N; omega)] at hv
  have hex : ∃ j ∈ S, h ≤ j := by
    by_contra! hnone
    have hs : S ⊆ Ico 1 h := fun i hi =>
      mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hi).1).1, hnone i hi⟩
    have hcard := card_le_card hs
    rw [Nat.card_Ico] at hcard
    change h ≤ #S at hv
    omega
  obtain ⟨j,hj,hj'⟩ := hex
  have hu := (mem_filter.mp hj).2
  have ht := Nat.mod_lt x (show 0 < p^j from pow_pos hp.pos _)
  have hkm := Nat.mod_le k (p^j)
  refine ⟨p^j - x % p^j, by omega, by omega, (Nat.pow_dvd_pow p hj').trans ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, Nat.add_sub_of_le ht.le, Nat.mod_self]

/-- A prime power in a term shows up in the binomial coefficient
except for at most the factor already in lcm(1,...,k). -/
theorem multiple_bounds_power (hp : p.Prime) {i : ℕ}
    (hi : 0 < i) (hik : i ≤ k) (hd : p ^ h ∣ x+i) :
    h ≤ ((x+k).choose k).factorization p + (Nat.lcmUpto k).factorization p := by
  let N := h + Nat.log p (x+k) + 1
  rw [Nat.factorization_choose' hp (show Nat.log p (x+k) < N by unfold N; omega),
    Nat.factorization_lcmUpto k hp]
  have hs : Ico (Nat.log p k + 1) (h+1) ⊆
      (Ico 1 N).filter fun j => p^j ≤ k % p^j + x % p^j := by
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by unfold N; omega⟩, ?_⟩
    rw [Nat.mod_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt (by omega : Nat.log p k < j))]
    have hv := Nat.dvd_iff_mod_eq_zero.mp ((Nat.pow_dvd_pow p (by omega : j ≤ h)).trans hd)
    rw [← Nat.mod_add_mod] at hv
    by_contra! hlt
    rw [Nat.mod_eq_of_lt (by omega : x % p^j + i < p^j)] at hv
    exact hi.ne' (Nat.eq_zero_of_add_eq_zero_left hv)
  have hcard := card_le_card hs
  rw [Nat.card_Ico] at hcard
  omega

theorem choose_mul_dvd (hlk : l ≤ k) (eq : a * P x k = b * P y l) :
    (x+k).choose k ∣ b * (y+l).choose l := by
  apply (Nat.mul_dvd_mul_iff_left (Nat.factorial_pos l)).mp
  have h₁ : l.factorial * (x+k).choose k ∣ P x k := by
    rw [P_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose]
    exact mul_dvd_mul (Nat.factorial_dvd_factorial hlk) dvd_rfl
  have h₂ : l.factorial * (x+k).choose k ∣ b * P y l :=
    eq ▸ dvd_mul_of_dvd_right h₁ a
  rwa [P_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose, mul_left_comm] at h₂

/-- The gcd of the two binomial coefficients is supported on the
differences of the intervals, with no loss in multiplicities. -/
theorem gcd_choose_dvd_shift (hl : 0 < l) (hlk : l ≤ k) (hxy : x+k ≤ y) :
    Nat.gcd ((x+k).choose k) ((y+l).choose l) ∣
      ((y-(x+k)) + 2*k).choose (2*k) * Nat.lcmUpto (2*k) := by
  have hx := Nat.choose_pos (Nat.le_add_left k x)
  have hy := Nat.choose_pos (Nat.le_add_left l y)
  have hg := Nat.gcd_pos_of_pos_left ((y+l).choose l) hx
  have hc := Nat.choose_pos (Nat.le_add_left (2*k) (y-(x+k)))
  refine (Nat.factorization_prime_le_iff_dvd hg.ne'
    (Nat.mul_pos hc (Nat.lcmUpto_pos _)).ne').mp ?_
  intro p hp
  let h := (Nat.gcd ((x+k).choose k) ((y+l).choose l)).factorization p
  have hd := (hp.pow_dvd_iff_le_factorization hg.ne').mpr (le_refl h)
  obtain ⟨i,hi,hik,hx'⟩ := choose_has_multiple hp (hl.trans_le hlk)
    (hd.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨j,hj,hjl,hy'⟩ := choose_has_multiple hp hl (hd.trans (Nat.gcd_dvd_right _ _))
  have he : y+j - (x+i) = (y-(x+k)) + (k+j-i) := by omega
  have hdiff := Nat.dvd_sub hy' hx'
  rw [he] at hdiff
  rw [Nat.factorization_mul hc.ne' (Nat.lcmUpto_ne_zero _), Finsupp.add_apply]
  exact multiple_bounds_power hp (by omega : 0 < k+j-i) (by omega : k+j-i ≤ 2*k) hdiff

/-- Direct divisibility obstruction for a fixed-ratio equality. -/
theorem choose_dvd_shift (hl : 0 < l) (hlk : l ≤ k) (hxy : x+k ≤ y)
    (eq : a * P x k = b * P y l) :
    (x+k).choose k ∣ b * (((y-(x+k)) + 2*k).choose (2*k) * Nat.lcmUpto (2*k)) := by
  refine dvd_trans ?_ (mul_dvd_mul_left b (gcd_choose_dvd_shift hl hlk hxy))
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_left _ _) (choose_mul_dvd hlk eq)


theorem log_P_eq_factorial (x k : ℕ) :
    log (P x k) = log k.factorial + log ((x+k).choose k) := by
  rw [P_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose,
    log_nat_mul (Nat.factorial_pos _) (Nat.choose_pos (Nat.le_add_left _ _))]

theorem log_choose_lower (x k : ℕ) :
    k * (log x - log k) ≤ log ((x+k).choose k) := by
  have h := mul_le_mul_of_nonneg_left (log_mono_nat (Nat.le_succ x)) (Nat.cast_nonneg k)
  linarith only [h, le_log_P x k, log_factorial_le k, log_P_eq_factorial x k]

theorem log_choose_upper (x k : ℕ) :
    log ((x+k).choose k) ≤ k * (log ↑(x+k) - log k + 1) := by
  linarith only [log_factorial_lower k, log_P_le x k, log_P_eq_factorial x k]

theorem log_lcmUpto_le (n : ℕ) :
    log (Nat.lcmUpto n) ≤ (log 4 + 4) * n := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)

/-- For a solution, the separation is at least a constant times
the geometric mean of the first endpoint and the larger length. -/
theorem log_separation (hb : 0 < b) (hl : 0 < l) (hlk : l ≤ k) (hxy : x+k ≤ y)
    (eq : a * P x k = b * P y l) :
    log x + log k ≤ 2 * log ↑(y-x) + log b + 2 * (log 4 + 5) := by
  have hk := hl.trans_le hlk
  have hd : 0 < y-x := by omega
  have hc := Nat.choose_pos (Nat.le_add_left (2*k) (y-(x+k)))
  have h := log_mono_nat (Nat.le_of_dvd
    (Nat.mul_pos hb (Nat.mul_pos hc (Nat.lcmUpto_pos _))) (choose_dvd_shift hl hlk hxy eq))
  rw [log_nat_mul hb (Nat.mul_pos hc (Nat.lcmUpto_pos _)), log_nat_mul hc (Nat.lcmUpto_pos _)] at h
  have h' := log_mono_nat (show (y-(x+k)) + 2*k ≤ 2*(y-x) by omega)
  rw [log_nat_mul (by decide : 0 < 2) hd, Nat.cast_ofNat] at h'
  have h₁ := (log_choose_upper (y-(x+k)) (2*k))
  have h₂ := log_lcmUpto_le (2*k)
  rw [log_nat_mul (by decide : 0 < 2) hk, Nat.cast_mul, Nat.cast_ofNat] at h₁
  rw [Nat.cast_mul, Nat.cast_ofNat] at h₂
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by positivity)
  linarith only [h,h₁,h₂, log_choose_lower x k,
    mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg k),
    le_mul_of_one_le_left (log_nat_nonneg b) (Nat.one_le_cast.mpr hk)]

end Consecutive.Final
