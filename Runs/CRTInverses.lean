module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Simultaneous bounded polynomial inverses

The Chinese remainder coefficients used for the common divisor have
degree less than the clearing exponent independently of the grid size.
The inverses can be formed at the full clearing exponent, in any
characteristic, without separately applying Frobenius.
-/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Polynomial Finset

variable {K ι : Type*} [Field K] [DecidableEq ι]
variable {I : Finset ι} {u : ι → K} {n : ℕ}

/-- Product of all the shifted factors but one. -/
def cofactor (I : Finset ι) (u : ι → K) (i : ι) : K[X] :=
  ∏ j ∈ I.erase i, (X + C (u j))

theorem cofactor_mul {i : ι} (hi : i ∈ I) :
    cofactor I u i * (X + C (u i)) = ∏ j ∈ I, (X + C (u j)) :=
  prod_erase_mul I (fun j => X + C (u j)) hi

omit [DecidableEq ι] in
private theorem shifts_coprime {i j : ι} (hu : Set.InjOn u ↑I)
    (hi : i ∈ I) (hj : j ∈ I) (h : i ≠ j) :
    IsCoprime (X + C (u i)) (X + C (u j)) := by
  have hne : -u i ≠ -u j := fun e => h (hu hi hj (neg_injective e))
  simpa only [map_neg, sub_neg_eq_add] using
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit

private theorem inverse_at (hu : Set.InjOn u ↑I) (hn : 0 < n)
    (i : ι) (hi : i ∈ I) :
    ∃ e : K[X], e.natDegree < n ∧ (X + C (u i)) ^ n ∣ e * cofactor I u i ^ n - 1 := by
  have hc : IsCoprime (cofactor I u i ^ n) ((X + C (u i)) ^ n) := by
    refine IsCoprime.pow (IsCoprime.prod_left fun j hj => ?_)
    exact shifts_coprime hu (mem_erase.mp hj).2 hi (mem_erase.mp hj).1
  obtain ⟨a, b, hab⟩ := hc
  let q := (X + C (u i)) ^ n
  have hq : q.natDegree = n := by simp [q, natDegree_pow]
  have hq1 : q ≠ 1 := fun h => hn.ne' (by simp [← hq, h])
  refine ⟨a %ₘ q, ?_, ?_⟩
  · exact (natDegree_modByMonic_lt a ((monic_X_add_C _).pow _) hq1).trans_eq hq
  · refine ⟨-(a /ₘ q * cofactor I u i ^ n + b), ?_⟩
    change a %ₘ q * cofactor I u i ^ n - 1 = q * _
    change a * cofactor I u i ^ n + b * q = 1 at hab
    rw [← hab, modByMonic_eq_sub_mul_div]
    ring

private theorem cofactor_degree (i : ι) (hi : i ∈ I) :
    (cofactor I u i).natDegree = I.card - 1 := by
  rw [cofactor, natDegree_prod_of_monic _ _ (fun j _ => monic_X_add_C _)]
  simp [card_erase_of_mem hi]

/-- A partition of unity with coefficient degree bounded by the common
multiplicity, independent of the size of the interval. -/
theorem bounded_inverses (hI : I.Nonempty) (hu : Set.InjOn u ↑I) (hn : 0 < n) :
    ∃ E : ι → K[X], (∀ i ∈ I, (E i).natDegree < n) ∧
      ∑ i ∈ I, E i * cofactor I u i ^ n = 1 := by
  classical
  choose! E hdeg hdvd using inverse_at hu hn
  let A := fun i => E i * cofactor I u i ^ n
  let L := fun i => (X + C (u i)) ^ n
  have hd : (∏ i ∈ I, L i) ∣ (∑ i ∈ I, A i) - 1 := by
    refine prod_dvd_of_coprime (fun i hi j hj hij =>
      (shifts_coprime hu hi hj hij).pow) ?_
    intro i hi
    rw [← sum_erase_add _ _ hi, add_sub_assoc]
    refine dvd_add (dvd_sum fun j hj => ?_) (hdvd i hi)
    apply dvd_mul_of_dvd_right
    exact pow_dvd_pow_of_dvd (dvd_prod_of_mem (fun q => X + C (u q))
      (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, hi⟩)) _
  have hprod : (∏ i ∈ I, L i).natDegree = I.card * n := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => (monic_X_add_C _).pow _)]
    simp [natDegree_pow]
  have hpos : 0 < I.card * n := Nat.mul_pos (card_pos.mpr hI) hn
  refine ⟨E, hdeg, sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hd ?_)⟩
  rw [hprod]
  refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ (by rwa [natDegree_one]))
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := I.card * n - 1) ?_)
    (Nat.sub_lt hpos Nat.one_pos)
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow, cofactor_degree i hi, mul_comm n, Nat.sub_mul, one_mul]
  have := hdeg i hi
  have he : n ≤ I.card * n := Nat.le_mul_of_pos_left _ (card_pos.mpr hI)
  omega

end Consecutive.WittGrid.CRT
