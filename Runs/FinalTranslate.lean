module

public import Runs.FinalShape

/-! # Replacing a cancelling pair by an unbalanced one

If z=|Ax-By| exceeds T=(A+B)max(k,l), every common prime power
of the two *binomial* coefficients divides a term in (z−T,z+T].
This operation preserves a large logarithmic gcd after paying the two
factorials. It is independent of any fixed-ratio equality. -/

@[expose] public section

namespace Consecutive.Final

open Ratio Real Filter Finset

variable {A B k l x y : ℕ}

theorem apart_le_add (a b c d : ℕ) :
    apart (a+c) (b+d) ≤ apart a b + c + d := by unfold apart; omega

theorem apart_compare {a b c d T : ℕ} (h₁ : c < T) (h₂ : d < T)
    (ht : T < apart a b) :
    a+c ≠ b+d ∧ apart a b - T < apart (a+c) (b+d) ∧
    apart (a+c) (b+d) ≤ apart a b + T := by unfold apart at *; omega

theorem gcd_choose_dvd_translated (hA : 0 < A) (hB : 0 < B)
    (hk : 0 < k) (hl : 0 < l) (h : (A+B)*max k l < apart (A*x) (B*y)) :
    Nat.gcd ((x+k).choose k) ((y+l).choose l) ∣
      P (apart (A*x) (B*y) - (A+B)*max k l) (2*((A+B)*max k l)) := by
  let T := (A+B)*max k l
  let z := apart (A*x) (B*y)
  have hg := Nat.gcd_pos_of_pos_left ((y+l).choose l)
    (Nat.choose_pos (Nat.le_add_left k x))
  have hP := P_pos (z-T) (2*T)
  refine (Nat.factorization_prime_le_iff_dvd hg.ne' hP.ne').mp ?_
  intro p hp
  let v := (Nat.gcd ((x+k).choose k) ((y+l).choose l)).factorization p
  have hd := (hp.pow_dvd_iff_le_factorization hg.ne').mpr (le_refl v)
  obtain ⟨i,_,hik,hx⟩ := choose_has_multiple hp hk (hd.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨j,_,hjl,hy⟩ := choose_has_multiple hp hl (hd.trans (Nat.gcd_dvd_right _ _))
  have hm : 0 < max k l := hk.trans_le (le_max_left _ _)
  have h₁ : A*i < T :=
    (Nat.mul_le_mul_left A (hik.trans (le_max_left _ _))).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by omega) hm)
  have h₂ : B*j < T :=
    (Nat.mul_le_mul_left B (hjl.trans (le_max_right _ _))).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by omega) hm)
  obtain ⟨h₃,h₄,h₅⟩ := apart_compare h₁ h₂ h
  have h₆ := apart_dvd_of_ne h₃
    (show p^v ∣ A*x+A*i by rw [← Nat.mul_add]; exact dvd_mul_of_dvd_right hx _)
    (show p^v ∣ B*y+B*j by rw [← Nat.mul_add]; exact dvd_mul_of_dvd_right hy _)
  refine (hp.pow_dvd_iff_le_factorization hP.ne').mp ?_
  rw [P_eq_Ioc]
  refine h₆.trans (dvd_prod_of_mem (fun i => i) (mem_Ioc.mpr ⟨h₄,?_⟩))
  change T < z at h
  change apart _ _ ≤ z+T at h₅
  omega

theorem gcd_dvd_pay_factorials (x k y l : ℕ) :
    Nat.gcd (P x k) (P y l) ∣ k.factorial * l.factorial *
      Nat.gcd ((x+k).choose k) ((y+l).choose l) := by
  rw [P_eq_ascFactorial, P_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_factorial_mul_choose, ← Nat.gcd_mul_left]
  apply Nat.dvd_gcd
  · refine (Nat.gcd_dvd_left _ _).trans ?_
    exact mul_dvd_mul (dvd_mul_right _ _) dvd_rfl
  · refine (Nat.gcd_dvd_right _ _).trans ?_
    exact mul_dvd_mul (dvd_mul_left _ _) dvd_rfl

theorem log_gcd_translated (hA : 0 < A) (hB : 0 < B)
    (hk : 0 < k) (hl : 0 < l) (h : (A+B)*max k l < apart (A*x) (B*y)) :
    log (Nat.gcd (P x k) (P y l)) ≤ 2 * ↑(max k l) * log ↑(max k l) +
      log (Nat.gcd (P x k)
        (P (apart (A*x) (B*y) - (A+B)*max k l) (2*((A+B)*max k l)))) := by
  let T := (A+B)*max k l
  let z := apart (A*x) (B*y)
  have h₁ : Nat.gcd ((x+k).choose k) ((y+l).choose l) ∣
      Nat.gcd (P x k) (P (z-T) (2*T)) := by
    refine Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans ?_)
      (gcd_choose_dvd_translated hA hB hk hl h)
    rw [P_eq_ascFactorial,Nat.ascFactorial_eq_factorial_mul_choose]
    exact dvd_mul_left _ _
  have h₂ := (gcd_dvd_pay_factorials x k y l).trans (mul_dvd_mul_left _ h₁)
  have fg := Nat.gcd_pos_of_pos_left (P (z-T) (2*T)) (P_pos x k)
  have fk := Nat.factorial_pos k
  have fl := Nat.factorial_pos l
  have h₃ := log_mono_nat (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos fk fl) fg) h₂)
  rw [log_nat_mul (Nat.mul_pos fk fl) fg, log_nat_mul fk fl] at h₃
  have kup := (log_factorial_le k).trans (mul_le_mul (Nat.cast_le.mpr (le_max_left k l))
    (log_mono_nat (le_max_left k l)) (log_nat_nonneg _) (Nat.cast_nonneg _))
  have lup := (log_factorial_le l).trans (mul_le_mul (Nat.cast_le.mpr (le_max_right k l))
    (log_mono_nat (le_max_right k l)) (log_nat_nonneg _) (Nat.cast_nonneg _))
  unfold T z at h₃
  linarith only [h₃,kup,lup]

end Consecutive.Final
