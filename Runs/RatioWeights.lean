module

public import Runs.RatioPair
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.ModEq

/-! # Repeated factors in a long block

A prime p occurs in at most 1 + floor(l/p) of the l entries. The
factorial l! thus pays for all occurrences of each prime except its first,
when occurrences are counted once per entry. Multiplicities within each
entry are accounted for separately. -/

@[expose] public section

namespace Consecutive.Ratio

open Finset Real UniqueFactorizationMonoid

variable {p x k y l m n : ℕ}

theorem P_eq_Ioc (y l : ℕ) : P y l = ∏ i ∈ Ioc y (y+l), i := by
  induction l with
  | zero => simp [P]
  | succ l ih =>
    rw [P, prod_Icc_succ_top (by omega), ← P, ih, Nat.add_succ, prod_Ioc_succ_top (by omega)]

theorem hit_count_le (y l p : ℕ) :
    #{i ∈ Ioc y (y+l) | p ∣ i} ≤ l / p + 1 := by
  have h : (Ioc 0 (y+l)).filter (fun i => p ∣ i) =
      (Ioc 0 y).filter (fun i => p ∣ i) ∪ (Ioc y (y+l)).filter (fun i => p ∣ i) := by
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (by omega) (by omega)]
  have hd : Disjoint ((Ioc 0 y).filter (fun i => p ∣ i))
      ((Ioc y (y+l)).filter (fun i => p ∣ i)) := by
    refine disjoint_left.mpr ?_
    intro i h₁ h₂
    exact (mem_Ioc.mp (mem_filter.mp h₂).1).1.not_ge (mem_Ioc.mp (mem_filter.mp h₁).1).2
  have hc := congrArg Finset.card h
  rw [card_union_of_disjoint hd, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div] at hc
  have := Nat.add_div_le_div_add_div_add_one y l p
  omega

theorem div_le_factorization_factorial (l : ℕ) (hp : p.Prime) :
    l / p ≤ l.factorial.factorization p := by
  have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
    (Nat.factorial_dvd_factorial (Nat.mul_div_le l p)) p
  rw [Nat.factorization_factorial_mul hp] at h
  omega

/-- The product of the individual radicals counts primes once per entry. -/
noncomputable def termRadicals (y l : ℕ) : ℕ := ∏ i ∈ Ioc y (y+l), radical i

theorem termRadicals_pos (y l : ℕ) : 0 < termRadicals y l :=
  prod_pos fun _ _ => Nat.radical_pos _

theorem factorization_radical (hn : 0 < n) (hp : p.Prime) :
    (radical n).factorization p = if p ∣ n then 1 else 0 := by
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd]
    have hr : p ∈ (radical n).primeFactors := by
      rw [Nat.primeFactors_radical]
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩
    exact Nat.factorization_eq_one_of_squarefree squarefree_radical hp
      (Nat.dvd_of_mem_primeFactors hr)
  · rw [ite_eq_right hd]
    exact Nat.factorization_eq_zero_of_not_dvd fun h => hd (h.trans radical_dvd_self)

theorem factorization_termRadicals (y l : ℕ) (hp : p.Prime) :
    (termRadicals y l).factorization p = #{i ∈ Ioc y (y+l) | p ∣ i} := by
  rw [termRadicals, Nat.factorization_prod_apply (fun _ _ => (Nat.radical_pos _).ne')]
  calc
    _ = ∑ i ∈ Ioc y (y+l), if p ∣ i then 1 else 0 := by
      refine sum_congr rfl ?_
      intro i hi
      exact factorization_radical (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1) hp
    _ = _ := by simp

theorem termRadicals_dvd (y l : ℕ) :
    termRadicals y l ∣ l.factorial * radical (P y l) := by
  refine (Nat.factorization_prime_le_iff_dvd (termRadicals_pos y l).ne'
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.radical_pos _)).ne').mp ?_
  intro p hp
  rw [factorization_termRadicals y l hp, Nat.factorization_mul
    (Nat.factorial_ne_zero _) (Nat.radical_pos _).ne', Finsupp.add_apply,
    factorization_radical (P_pos y l) hp]
  split_ifs with hd
  · exact (hit_count_le y l p).trans (Nat.add_le_add_right (div_le_factorization_factorial l hp) _)
  · have he : (Ioc y (y+l)).filter (fun i => p ∣ i) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi h
      apply hd
      rw [P_eq_Ioc]
      exact h.trans (dvd_prod_of_mem (fun i => i) hi)
    simp [he]

theorem radical_P_dvd_termRadicals (y l : ℕ) : radical (P y l) ∣ termRadicals y l := by
  rw [P_eq_Ioc]
  exact radical_prod_dvd

/-- Sum of the logarithmic deficits of the individual entries. -/
noncomputable def sumDefect (y l : ℕ) : ℝ := ∑ i ∈ Ioc y (y+l), defect i

theorem sumDefect_eq (y l : ℕ) :
    sumDefect y l = log (P y l) - log (termRadicals y l) := by
  have hi (i : ℕ) (h : i ∈ Ioc y (y+l)) : (i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp h).1).ne'
  have hr (i : ℕ) (_ : i ∈ Ioc y (y+l)) : (↑(radical i : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.radical_pos _).ne'
  rw [sumDefect, P_eq_Ioc, termRadicals, Nat.cast_prod, Nat.cast_prod, log_prod hi, log_prod hr,
    ← sum_sub_distrib]
  rfl

theorem sumDefect_le (y l : ℕ) : sumDefect y l ≤ defect (P y l) := by
  rw [sumDefect_eq, defect]
  exact sub_le_sub_left (log_mono_nat (Nat.le_of_dvd (termRadicals_pos _ _)
    (radical_P_dvd_termRadicals _ _))) _

theorem defect_le_sumDefect (y l : ℕ) :
    defect (P y l) ≤ sumDefect y l + log l.factorial := by
  have h := log_mono_nat (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (Nat.radical_pos _))
    (termRadicals_dvd y l))
  rw [log_nat_mul (Nat.factorial_pos _) (Nat.radical_pos _)] at h
  rw [defect, sumDefect_eq]
  linarith

theorem sumDefect_add (y m n : ℕ) :
    sumDefect y (m+n) = sumDefect y m + sumDefect (y+m) n := by
  unfold sumDefect
  rw [← add_assoc, sum_Ioc_consecutive _ (show y ≤ y+m by omega) (show y+m ≤ y+m+n by omega)]

/-- Even counting primes separately in each entry, the primes at most k
cost at most log(l!) + k log 4 before additional powers are counted. -/
theorem smallWeight_termRadicals (y l k : ℕ) :
    smallWeight k (termRadicals y l) ≤ log l.factorial + k * log 4 := by
  have h := smallWeight_mono k (termRadicals_pos _ _)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.radical_pos _)) (termRadicals_dvd y l)
  rw [smallWeight_mul k (Nat.factorial_pos _) (Nat.radical_pos _)] at h
  refine h.trans (add_le_add (smallWeight_le _ _) ?_)
  have h₁ : smallWeight k (radical (P y l)) ≤ ∑ p ∈ Nat.primesLE k, log p := by
    apply sum_le_sum
    intro p hp
    have hv : ((radical (P y l)).factorization p : ℝ) ≤ 1 :=
      Nat.cast_le_one.mpr (squarefree_radical.natFactorization_le_one _)
    exact mul_le_of_le_one_left (log_nat_nonneg _) hv
  rw [← primeFactors_primorial, ← log_radical_eq] at h₁
  have h₂ := log_mono_nat (primorial_le_four_pow k)
  rw [log_nat_pow, Nat.cast_ofNat] at h₂
  exact h₁.trans ((log_radical_le _).trans h₂)

/-- The weight of primes repeated within one term, with all copies counted. -/
noncomputable def repeatWeight (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors with 2 ≤ n.factorization p, (n.factorization p : ℝ) * log p

theorem repeatWeight_le (n : ℕ) : repeatWeight n ≤ 2 * defect n := by
  have he : log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p :=
    log_nat_eq_sum_factorization n
  rw [repeatWeight, sum_filter, defect, he, log_radical_eq, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum ?_
  intro p hp
  have hlog := log_nat_nonneg p
  obtain ⟨hpp, hpn, hn⟩ := Nat.mem_primeFactors.mp hp
  have hv : 1 ≤ (n.factorization p : ℝ) :=
    Nat.one_le_cast.mpr ((hpp.dvd_iff_one_le_factorization hn).mp hpn)
  split_ifs with h
  · have hv' : 2 ≤ (n.factorization p : ℝ) := by exact_mod_cast h
    nlinarith
  · nlinarith

theorem sum_repeatWeight_le (y l : ℕ) :
    (∑ i ∈ Ioc y (y+l), repeatWeight i) ≤ 2 * sumDefect y l := by
  rw [sumDefect, mul_sum]
  exact sum_le_sum fun i _ => repeatWeight_le i

end Consecutive.Ratio
