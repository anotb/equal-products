module

public import Runs.FinalChooseGap

@[expose] public section

/-! # Lower bounds in every rational direction

Kummer's theorem, applied on both sides, localizes each shared
prime power to a single pair of positions. With the endpoints in
a fixed ratio, some linear differences can vanish identically.
These exceptional positions are never consecutive in the later
interval, so at most half of it is lost.
-/

namespace Consecutive.Final

open Ratio Real Finset

variable {a b x k y l A B p : ℕ}

/-- A positive representative of the absolute difference,
replacing a zero by one. -/
def apart (m n : ℕ) : ℕ := max 1 (m - n + (n - m))

theorem apart_pos (m n : ℕ) : 0 < apart m n := by unfold apart; omega

theorem apart_dvd_of_ne {m n u : ℕ} (hne : m ≠ n)
    (hm : u ∣ m) (hn : u ∣ n) : u ∣ apart m n := by
  have h : apart m n = m - n + (n - m) := by unfold apart; omega
  rw [h]
  exact Nat.dvd_add (Nat.dvd_sub hm hn) (Nat.dvd_sub hn hm)

def exceptional (A B y l : ℕ) : Finset ℕ :=
  (Icc 1 l).filter fun j => B < A ∧ A ∣ B * (y+j)

def exceptions (A B y l : ℕ) : ℕ :=
  ∏ j ∈ exceptional A B y l, (y+j)

theorem exceptional_card (hB : 0 < B) (A y l : ℕ) :
    2 * #(exceptional A B y l) ≤ l + 1 := by
  let S := exceptional A B y l
  have hdis : Disjoint S (S.image Nat.succ) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨j,hjS,rfl⟩ := mem_image.mp hj
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hjS).2
    have h₃ : A ∣ B*(y+j) + B := by
      rw [← Nat.mul_succ, ← Nat.add_succ]
      exact h₁.2
    exact h₁.1.not_ge (Nat.le_of_dvd hB ((Nat.dvd_add_iff_right h₂.2).mpr h₃))
  have hs : S ∪ S.image Nat.succ ⊆ Icc 1 (l+1) := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hi).1
      exact mem_Icc.mpr ⟨h₁,by omega⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hj).1
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h := card_le_card hs
  rw [card_union_of_disjoint hdis, card_image_of_injective _ Nat.succ_injective, Nat.card_Icc] at h
  change 2 * #S ≤ l+1
  omega

theorem exceptions_pos (A B y l : ℕ) : 0 < exceptions A B y l := by
  apply prod_pos
  intro j hj
  have := (mem_Icc.mp (mem_filter.mp hj).1).1
  omega

theorem log_exceptions_le (hB : 0 < B) (A y l : ℕ) :
    2 * log (exceptions A B y l) ≤ (l+1 : ℝ) * log ↑(y+l) := by
  have h : exceptions A B y l ≤ (y+l) ^ #(exceptional A B y l) :=
    prod_le_pow_card _ _ _ (fun _ hi => Nat.add_le_add_left ((mem_Icc.mp (mem_filter.mp hi).1).2) _)
  have hc : 2 * (#(exceptional A B y l) : ℝ) ≤ l + 1 := by
    exact_mod_cast exceptional_card hB A y l
  have h₁ := log_mono_nat h
  rw [log_nat_pow] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_right hc (log_nat_nonneg (y+l))]

/-- The possible nonzero linear forms, one factor for each offset.
The number of factors is O(k+l) for fixed A,B. -/
def offsetProduct (A B x k y l : ℕ) : ℕ :=
  ∏ t ∈ range (A*k + B*l + 1), apart (A*x+t) (B*(y+l))

theorem offsetProduct_pos (A B x k y l : ℕ) :
    0 < offsetProduct A B x k y l :=
  prod_pos fun _ _ => apart_pos _ _

theorem log_offsetProduct_le (A B x k y l : ℕ) :
    log (offsetProduct A B x k y l) ≤
      ↑(A*k+B*l+1) * (log (apart (A*x) (B*y)) + log ↑(A*k+B*l+1)) := by
  let T := A*k + B*l
  have h : offsetProduct A B x k y l ≤ (apart (A*x) (B*y) * (T+1)) ^ (T+1) := by
    unfold offsetProduct
    refine (prod_le_pow_card _ _ (apart (A*x) (B*y) * (T+1)) ?_).trans_eq ?_
    · intro t ht
      have ht' := mem_range.mp ht
      rw [Nat.mul_add B, Nat.mul_succ]
      have hT : T ≤ apart (A*x) (B*y) * T :=
        Nat.le_mul_of_pos_left _ (apart_pos _ _)
      unfold T apart at *
      omega
    · rw [card_range]
  have h₁ := log_mono_nat h
  rw [log_nat_pow, log_nat_mul (apart_pos _ _) (Nat.succ_pos _)] at h₁
  exact h₁


/-- A common divisor of two individual terms either comes from an
exceptional position or divides the product of nonzero offsets. -/
theorem term_dvd_exceptions_offset {d i j : ℕ} (hB : 0 < B) (hxy : x+k ≤ y)
    (hik : i ≤ k) (hj : 0 < j) (hjl : j ≤ l)
    (hx : d ∣ x+i) (hy : d ∣ y+j) (A : ℕ) :
    d ∣ exceptions A B y l * offsetProduct A B x k y l := by
  by_cases he : A*(x+i) = B*(y+j)
  · have hba : B < A := by
      by_contra! h
      have hh : A * (x+i) < B * (y+j) :=
        (Nat.mul_le_mul_right _ h).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hB)
      exact hh.ne he
    have he' : j ∈ exceptional A B y l :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hjl⟩,hba,he ▸ dvd_mul_right _ _⟩
    exact dvd_mul_of_dvd_left (hy.trans (dvd_prod_of_mem (fun t => y+t) he')) _
  let t := A*i + B*(l-j)
  have ht : t ∈ range (A*k + B*l + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.add_le_add (Nat.mul_le_mul_left A hik)
      (Nat.mul_le_mul_left B (Nat.sub_le l j))))
  have h₁ : A*x+t = A*(x+i)+B*(l-j) := by unfold t; ring
  have h₂ : B*(y+l) = B*(y+j) + B*(l-j) := by
    rw [← Nat.mul_add, Nat.add_assoc, Nat.add_sub_of_le hjl]
  have h₃ : d ∣ apart (A*x+t) (B*(y+l)) := by
    rw [h₁,h₂,show apart (A*(x+i)+B*(l-j)) (B*(y+j) + B*(l-j)) =
        apart (A*(x+i)) (B*(y+j)) by unfold apart; omega]
    exact apart_dvd_of_ne he (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  exact dvd_mul_of_dvd_right (h₃.trans
    (dvd_prod_of_mem (fun t => apart (A*x+t) (B*(y+l))) ht)) _

theorem gcd_choose_dvd_exceptions_offset (hB : 0 < B) (hk : 0 < k) (hl : 0 < l)
    (hxy : x+k ≤ y) (A : ℕ) :
    Nat.gcd ((x+k).choose k) ((y+l).choose l) ∣
      exceptions A B y l * offsetProduct A B x k y l := by
  have hg := Nat.gcd_pos_of_pos_left ((y+l).choose l)
    (Nat.choose_pos (Nat.le_add_left k x))
  have hp' := Nat.mul_pos (exceptions_pos A B y l) (offsetProduct_pos A B x k y l)
  refine (Nat.factorization_prime_le_iff_dvd hg.ne' hp'.ne').mp ?_
  intro p hp
  let h := (Nat.gcd ((x+k).choose k) ((y+l).choose l)).factorization p
  have hd := (hp.pow_dvd_iff_le_factorization hg.ne').mpr (le_refl h)
  obtain ⟨i,_,hik,hx⟩ := choose_has_multiple hp hk (hd.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨j,hj,hjl,hy⟩ := choose_has_multiple hp hl (hd.trans (Nat.gcd_dvd_right _ _))
  exact (hp.pow_dvd_iff_le_factorization hp'.ne').mp
    (term_dvd_exceptions_offset hB hxy hik hj hjl hx hy A)

/-- A finite divisibility bound for any fixed rational slope. -/
theorem ratio_dvd_exceptions_offset (hB : 0 < B) (hk : 0 < k) (hl : 0 < l)
    (hxy : x+k ≤ y) (eq : a * P x k = b * P y l) (A : ℕ) :
    (y+l).choose l ∣ a * k.factorial *
      (exceptions A B y l * offsetProduct A B x k y l) := by
  refine dvd_trans ?_ (mul_dvd_mul_left (a*k.factorial)
    (gcd_choose_dvd_exceptions_offset hB hk hl hxy A))
  rw [← Nat.gcd_mul_left]
  refine Nat.dvd_gcd ?_ (dvd_mul_left _ _)
  rw [mul_assoc, ← Nat.ascFactorial_eq_factorial_mul_choose, ← P_eq_ascFactorial,
    eq, P_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

end Consecutive.Final
