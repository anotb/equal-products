module

public import Runs.Ratio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Logarithmic weights of the blocks

The elementary estimates have explicit errors even when the lower block
starts at 1. The factorial bound only uses the tangent line to log. -/

@[expose] public section

namespace Consecutive.Ratio

open Finset Real UniqueFactorizationMonoid

variable {a b x k y l m n : ℕ}

theorem log_nat_nonneg (n : ℕ) : 0 ≤ log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact log_nonneg (Nat.one_le_cast.mpr hn)

theorem log_mono_nat (h : m ≤ n) : log m ≤ log n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using log_nat_nonneg n
  · exact log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h)

theorem log_nat_mul (hm : 0 < m) (hn : 0 < n) :
    log ↑(m * n) = log m + log n := by
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]

theorem log_nat_pow (m n : ℕ) : log ↑(m ^ n) = n * log m := by
  rw [Nat.cast_pow, log_pow]

theorem log_factorial_lower (n : ℕ) : n * log n - n ≤ log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, log_nat_mul (Nat.succ_pos _) (Nat.factorial_pos n)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    have h₁ : (0 : ℝ) < n := by positivity
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < n.succ / (n : ℝ) by positivity)
    rw [log_div (by positivity) h₁.ne'] at h
    have h' := mul_le_mul_of_nonneg_right h h₁.le
    rw [sub_mul _ 1, div_mul_cancel₀ _ h₁.ne', one_mul, Nat.cast_succ] at h'
    rw [Nat.cast_succ]
    nlinarith

theorem factorial_mul_pow_le (x k : ℕ) :
    k.factorial * (x + k) ^ k ≤ P x k * k ^ k := by
  have hc : #(Icc 1 k) = k := by simp
  have hf : k.factorial = ∏ i ∈ Icc 1 k, i := by
    simpa [P] using (P_eq_ascFactorial 0 k).symm
  have hp (n : ℕ) : n ^ k = ∏ _i ∈ Icc 1 k, n := by rw [prod_const, hc]
  rw [hf, hp (x+k), P, hp k, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod
  intro i hi
  have h := (mem_Icc.mp hi).2
  nlinarith

theorem log_P_le (x k : ℕ) : log (P x k) ≤ k * log ↑(x + k) := by
  simpa only [log_nat_pow] using log_mono_nat (P_le_pow x k)

theorem le_log_P (x k : ℕ) : k * log ↑(x + 1) ≤ log (P x k) := by
  simpa only [log_nat_pow] using log_mono_nat (pow_le_P x k)

theorem log_P_error (x k : ℕ) :
    0 ≤ k * log ↑(x + k) - log (P x k) ∧
    k * log ↑(x + k) - log (P x k) ≤ k * log k - log k.factorial ∧
    k * log k - log k.factorial ≤ k := by
  refine ⟨sub_nonneg.mpr (log_P_le x k), ?_, by linarith [log_factorial_lower k]⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [P]
  have h := log_mono_nat (factorial_mul_pow_le x k)
  rw [log_nat_mul (Nat.factorial_pos k) (by positivity), log_nat_mul (P_pos x k) (by positivity),
      log_nat_pow, log_nat_pow] at h
  linarith

theorem log_P_ge (x k : ℕ) : k * log ↑(x + k) - k ≤ log (P x k) := by
  linarith [(log_P_error x k).2.1, (log_P_error x k).2.2]

theorem log_P_gap (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    log a + log (P x k) = log b + log (P y l) := by
  rw [← log_nat_mul ha (P_pos x k), eq, log_nat_mul hb (P_pos y l)]

theorem log_P_compare (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    k * log ↑(x + k) - (l * log ↑(y + l)) ≤ k + log b ∧
    l * log ↑(y + l) - (k * log ↑(x + k)) ≤ l + log a := by
  have h := log_P_gap ha hb eq
  exact ⟨by linarith [log_nat_nonneg a, log_P_ge x k, log_P_le y l],
    by linarith [log_nat_nonneg b, log_P_ge y l, log_P_le x k]⟩

theorem log_gcd_lower (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    log (P x k) - log b ≤ log (Nat.gcd (P x k) (P y l)) ∧
    log (P y l) - log a ≤ log (Nat.gcd (P x k) (P y l)) := by
  have hg := Nat.gcd_pos_of_pos_left (P y l) (P_pos x k)
  have h₁ := log_mono_nat (P_le_mul_gcd ha hb eq).1
  have h₂ := log_mono_nat (P_le_mul_gcd ha hb eq).2
  rw [log_nat_mul hb hg] at h₁
  rw [log_nat_mul ha hg] at h₂
  constructor <;> linarith

theorem log_radical_eq (n : ℕ) :
    log ↑(radical n : ℕ) = ∑ p ∈ n.primeFactors, log p := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod, log_prod]
  exact fun _ hp => Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'

theorem log_radical_le (n : ℕ) : log ↑(radical n : ℕ) ≤ log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact log_mono_nat (Nat.radical_le_self_iff.mpr hn.ne')

theorem log_simplePrimes_le (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    (∑ p ∈ simplePrimes (P x k * P y l), log p) ≤ log ↑(a * b) := by
  refine le_trans ?_ (log_radical_le _)
  rw [log_radical_eq]
  exact sum_le_sum_of_subset_of_nonneg (simplePrimes_subset ha hb eq)
    (fun _ _ _ => log_nat_nonneg _)

/-- The radical budget with a linear, explicit error. -/
theorem log_radical_budget (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    log ↑(radical (P y l) : ℕ) + k * log k ≤
      log (P y l) + k * (1 + log 4) + log b := by
  have h := log_mono_nat (factorial_mul_radical_le ha hb eq)
  rw [log_nat_mul (Nat.factorial_pos _) (Nat.radical_pos _),
    log_nat_mul (Nat.mul_pos hb (P_pos y l)) (by positivity),
    log_nat_mul hb (P_pos y l), log_nat_pow, Nat.cast_ofNat] at h
  linarith [log_factorial_lower k]

/-- Logarithmic contribution of primes at most the cutoff, with multiplicity. -/
noncomputable def smallWeight (k n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE k, (n.factorization p : ℝ) * log p

theorem smallWeight_mul (k : ℕ) (hm : 0 < m) (hn : 0 < n) :
    smallWeight k (m * n) = smallWeight k m + smallWeight k n := by
  simp only [smallWeight, Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply, Nat.cast_add,
    add_mul, sum_add_distrib]

theorem smallWeight_mono (k : ℕ) (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) :
    smallWeight k m ≤ smallWeight k n :=
  sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Nat.factorization_le_iff_dvd hm.ne' hn.ne').mpr h p))
    (log_nat_nonneg p)

theorem smallWeight_le (k n : ℕ) : smallWeight k n ≤ log n := by
  have h : log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p :=
    log_nat_eq_sum_factorization n
  rw [h, smallWeight]
  let s := Nat.primesLE k ∩ n.primeFactors
  have he : (∑ p ∈ s, (n.factorization p : ℝ) * log p) =
      ∑ p ∈ Nat.primesLE k, (n.factorization p : ℝ) * log p := by
    refine sum_subset inter_subset_left ?_
    intro p hp hn
    have hm : p ∉ n.primeFactors := fun h' => hn (mem_inter.mpr ⟨hp, h'⟩)
    have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hm
    simp [hz]
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg p))

theorem smallWeight_factorial (k : ℕ) : smallWeight k k.factorial = log k.factorial := by
  have he : k.factorial.primeFactors = Nat.primesLE k := by
    rw [← Nat.primeFactors_radical, radical_factorial, primeFactors_primorial]
  rw [smallWeight, ← he]
  exact (log_nat_eq_sum_factorization _).symm

theorem smallWeight_P_lower (hb : 0 < b) (eq : a * P x k = b * P y l) :
    log k.factorial - log b ≤ smallWeight k (P y l) := by
  have hd : k.factorial ∣ b * P y l := eq ▸ dvd_mul_of_dvd_right (factorial_dvd_P x k) _
  have h := smallWeight_mono k (Nat.factorial_pos _) (Nat.mul_pos hb (P_pos y l)) hd
  rw [smallWeight_factorial, smallWeight_mul k hb (P_pos y l)] at h
  linarith [smallWeight_le k b]

end Consecutive.Ratio
