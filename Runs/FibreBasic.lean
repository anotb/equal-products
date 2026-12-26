module

public import Mathlib.RingTheory.Binomial
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Factorial clearing on a fibre

Write `N_m(x) = Ring.multichoose x m`. The sole hypothesis on the fibre
is `N_d(α+1) = a` with `a` in a specified subring. The argument works in
any commutative binomial ring, in particular in a rational polynomial
quotient even if the defining polynomial has repeated roots.
-/

@[expose] public section

namespace Consecutive.Fibre

open Polynomial

variable {R : Type*} [CommRing R] {S : Subring R}

/-- An integral multiple of an element in a subring is still in the subring. -/
lemma mul_mem_of_dvd {m n : ℕ} {y : R} (hm : (m : R) * y ∈ S) (h : m ∣ n) :
    (n : R) * y ∈ S := by
  obtain ⟨t, rfl⟩ := h
  rw [Nat.cast_mul, mul_comm (m : R), mul_assoc]
  exact S.mul_mem (natCast_mem S t) hm

/-- Two clearing factors can be replaced by their gcd using Bézout. -/
lemma gcd_mul_mem {m n : ℕ} {y : R} (hm : (m : R) * y ∈ S) (hn : (n : R) * y ∈ S) :
    (m.gcd n : R) * y ∈ S := by
  have h := congrArg (Int.cast : ℤ → R) (Nat.gcd_eq_gcd_ab m n)
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at h
  rw [h, add_mul, mul_comm (m : R), mul_comm (n : R), mul_assoc, mul_assoc (m.gcdB n : R)]
  exact S.add_mem (S.mul_mem (intCast_mem S _) hm) (S.mul_mem (intCast_mem S _) hn)

variable [BinomialRing R]

lemma factorial_mul_multichoose (x : R) (m : ℕ) :
    (m.factorial : R) * Ring.multichoose x m = (ascPochhammer R m).eval x := by
  rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    ascPochhammer_smeval_eq_eval]

lemma factorial_mul_multichoose_mem {x : R} (hx : x ∈ S) (m : ℕ) :
    (m.factorial : R) * Ring.multichoose x m ∈ S := by
  rw [factorial_mul_multichoose]
  induction m with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval]
    exact S.mul_mem ih (S.add_mem hx (natCast_mem S i))

/-- Cutting off the first `d` consecutive factors costs one binomial coefficient. -/
lemma split_multichoose (x : R) (d j : ℕ) :
    ((d + j).choose d : R) * Ring.multichoose x (d + j) =
      Ring.multichoose x d * Ring.multichoose (x + d) j := by
  have h := Ring.choose_add_smul_choose (x + d - 1) d j
  rw [nsmul_eq_mul] at h
  rw [Nat.choose_symm_add, Ring.multichoose_eq, Ring.multichoose_eq x d,
    Ring.multichoose_eq (x + d) j, mul_comm (Ring.choose (x + d - 1) d)]
  rw [show x + ↑d - 1 + ↑j = x + ↑d + ↑j - 1 by abel] at h
  rw [Nat.cast_add, ← add_assoc]
  exact h

/-- Integer translations preserve a simultaneous clearing factor. The two
directions of Pascal's identity avoid division for negative shifts. -/
lemma translate {b x : R} {m : ℕ} (h : ∀ i ≤ m, b * Ring.multichoose x i ∈ S)
    (v : ℤ) : b * Ring.multichoose (x + v) m ∈ S := by
  induction m generalizing v with
  | zero => simpa using h 0 le_rfl
  | succ m ih =>
    have hsmall := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    induction v using Int.induction_on with
    | zero => simpa only [Int.cast_zero, add_zero] using h (m + 1) le_rfl
    | succ i hi =>
      have ht := hsmall ((i : ℤ) + 1)
      rw [Int.cast_add, Int.cast_one, ← add_assoc] at ht ⊢
      rw [Ring.multichoose_succ_succ, mul_add]
      exact S.add_mem hi ht
    | pred i hi =>
      have ht := Ring.multichoose_succ_succ (x + ↑(-(i : ℤ)) - 1) m
      rw [sub_add_cancel] at ht
      rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, eq_sub_of_add_eq ht.symm, mul_sub]
      exact S.sub_mem hi (hsmall (-(i : ℤ)))

/-- After `⌊m/d⌋` reductions it suffices to pay a single `d!`. -/
def stage (d L m : ℕ) : ℕ := d.factorial * L ^ (m / d)

lemma stage_dvd {d L i j : ℕ} (hij : i ≤ j) : stage d L i ∣ stage d L j :=
  mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.div_le_div_right hij))

/-- Induction in the index. At each reduction the new translate can use
the same factor for every index up to the new smaller index. -/
lemma stage_mul_multichoose_mem {d N L : ℕ} {x : R} (hd : 0 < d)
    (hx : x ∈ S) (ha : Ring.multichoose x d ∈ S)
    (hL : ∀ j, d ≤ j → j ≤ N → j.choose d ∣ L) {m : ℕ} (hm : m ≤ N) :
    (stage d L m : R) * Ring.multichoose x m ∈ S := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases lt_or_ge m d with hlt | hge
    · exact mul_mem_of_dvd (factorial_mul_multichoose_mem hx m)
        ((Nat.factorial_dvd_factorial hlt.le).trans (dvd_mul_right _ _))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
    have ht : (stage d L j : R) * Ring.multichoose (x + d) j ∈ S := by
      have hh : ∀ i ≤ j, (stage d L j : R) * Ring.multichoose x i ∈ S :=
        fun i hi => mul_mem_of_dvd (ih i (by omega) (by omega)) (stage_dvd hi)
      simpa only [Int.cast_natCast] using translate hh (d : ℤ)
    have hc : ((stage d L j * (d + j).choose d : ℕ) : R) *
        Ring.multichoose x (d + j) ∈ S := by
      rw [Nat.cast_mul, mul_assoc, split_multichoose, mul_left_comm]
      exact S.mul_mem ha ht
    refine mul_mem_of_dvd hc ?_
    rw [stage, stage, Nat.add_div_left j hd, pow_succ, ← mul_assoc]
    exact mul_dvd_mul_left _ (hL _ hge hm)

/-- The optimized uniform factor clears all integer shifts, simultaneously. -/
theorem gcd_mul_multichoose_mem {d N L : ℕ} {x : R} (hd : 0 < d)
    (hx : x ∈ S) (ha : Ring.multichoose x d ∈ S)
    (hL : ∀ j, d ≤ j → j ≤ N → j.choose d ∣ L) {m : ℕ} (hm : m ≤ N) (v : ℤ) :
    (N.factorial.gcd (stage d L N) : R) * Ring.multichoose (x + v) m ∈ S := by
  apply translate
  intro i hi
  have hiN := hi.trans hm
  exact gcd_mul_mem
    (mul_mem_of_dvd (factorial_mul_multichoose_mem hx i) (Nat.factorial_dvd_factorial hiN))
    (mul_mem_of_dvd (stage_mul_multichoose_mem hd hx ha hL hiN) (stage_dvd hiN))

attribute [local instance] BinomialRing.toIsAddTorsionFree in
/-- Evaluate the defining equation without assuming a domain. -/
lemma multichoose_of_root {α a : R} {d : ℕ}
    (h : (ascPochhammer R d).eval (α + 1) = (d.factorial : R) * a) :
    Ring.multichoose (α + 1) d = a := by
  apply (nsmul_right_inj (Nat.factorial_ne_zero d)).mp
  rw [nsmul_eq_mul, nsmul_eq_mul, factorial_mul_multichoose, h]

end Consecutive.Fibre
