module

public import Runs.Fibre
public import Mathlib.Algebra.Polynomial.Eval.Subring
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Clearing all jets over a fibre

For a subring `S` of a binomial ring `R`, the polynomials whose `h`th
coefficient lands in `S` after multiplication by `L^h` form a subring.
The change of variable `X ↦ L X` makes integrality of these coefficients
a single ring membership assertion. This works for products of arbitrary
length with no extra powers of `L`.
-/

@[expose] public section

namespace Consecutive.Fibre

open Polynomial

variable {R : Type*} [CommRing R] {S : Subring R}

section Binomial

variable [BinomialRing R]

/-- Translating by any element whose first `m` binomials are integral
preserves a simultaneous clearing factor. -/
lemma add_multichoose_mem {x y b : R} {m : ℕ}
    (hx : ∀ i ≤ m, b * Ring.multichoose x i ∈ S)
    (hy : ∀ i ≤ m, Ring.multichoose y i ∈ S) :
    b * Ring.multichoose (x + y) m ∈ S := by
  rw [Ring.multichoose_eq, show x + y + ↑m - 1 = x + ↑m - 1 + y by abel,
    Ring.add_choose_eq _ (Commute.all _ _), Finset.mul_sum]
  apply S.sum_mem
  intro ij hij
  have hi := Finset.HasAntidiagonal.antidiagonal.fst_le hij
  have hj := Finset.HasAntidiagonal.antidiagonal.snd_le hij
  rw [← mul_assoc, Ring.choose, Ring.choose]
  apply S.mul_mem
  · have he : x + ↑m - 1 - ↑ij.1 + 1 = x + (↑((m : ℤ) - ij.1) : R) := by
      push_cast
      abel
    rw [he]
    exact translate (fun i h => hx i (h.trans hi)) _
  · have he : y - ↑ij.2 + 1 = y + (↑(1 - (ij.2 : ℤ)) : R) := by
      push_cast
      abel
    rw [he]
    have h : ∀ i ≤ ij.2, (1 : R) * Ring.multichoose y i ∈ S := by
      intro i hi
      rw [one_mul]
      exact hy i (hi.trans hj)
    simpa only [one_mul] using translate h (1 - (ij.2 : ℤ))

attribute [local instance] BinomialRing.toIsAddTorsionFree in
/-- Every `N_m(L z)` belongs to the subring for `m ≤ N` and
`L = lcm(1,…,N)`. The recurrence only divides by the current index. -/
lemma multichoose_lcmUpto_mul_mem {z : R} (hz : z ∈ S) {m N : ℕ} (hm : m ≤ N) :
    Ring.multichoose ((N.lcmUpto : R) * z) m ∈ S := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [Ring.multichoose_zero_right]; exact S.one_mem
    | succ j =>
      have ha : ∀ i ≤ j, (1 : R) * Ring.multichoose ((N.lcmUpto : R) * z) i ∈ S := by
        intro i hi
        rw [one_mul]
        exact ih i (Nat.lt_succ_of_le hi) (Nat.le_succ_of_le hi |>.trans hm)
      have hb : Ring.multichoose ((N.lcmUpto : R) * z + 1) j ∈ S := by
        simpa only [one_mul, Int.cast_one] using translate ha 1
      have hdiv : j + 1 ∣ N.lcmUpto :=
        Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hm⟩)
      obtain ⟨k, hk⟩ := hdiv
      suffices he : Ring.multichoose ((N.lcmUpto : R) * z) (j + 1) =
          (k : R) * z * Ring.multichoose ((N.lcmUpto : R) * z + 1) j by
        rw [he]
        exact S.mul_mem (S.mul_mem (natCast_mem S _) hz) hb
      apply (nsmul_right_inj (Nat.succ_ne_zero j)).mp
      have hsplit := split_multichoose ((N.lcmUpto : R) * z) 1 j
      rw [Nat.add_comm, Nat.choose_one_right, Ring.multichoose_one_right, Nat.cast_one] at hsplit
      rw [nsmul_eq_mul, nsmul_eq_mul, hsplit, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← hk]

end Binomial

/-- The weighted coefficient condition as a subring, so all ring expressions
in admissible probes are admissible. -/
noncomputable def jetSubring (S : Subring R) (L : ℕ) : Subring R[X] :=
  (mapRingHom S.subtype).range.comap (compRingHom (C (L : R) * X))

theorem mem_jetSubring_iff {L : ℕ} {p : R[X]} :
    p ∈ jetSubring S L ↔ ∀ h : ℕ, (L : R) ^ h * p.coeff h ∈ S := by
  rw [jetSubring, Subring.mem_comap, Polynomial.mem_map_range, S.range_subtype]
  change (∀ h : ℕ, (p.comp (C (L : R) * X)).coeff h ∈ S) ↔ _
  simp only [comp_C_mul_X_coeff]
  simp only [mul_comm]

theorem jetSubring_coeff_mem {L h J : ℕ} {p : R[X]} (hp : p ∈ jetSubring S L) (hh : h ≤ J) :
    (L : R) ^ J * p.coeff h ∈ S := by
  rw [← Nat.cast_pow]
  apply mul_mem_of_dvd _ (pow_dvd_pow L hh)
  rw [Nat.cast_pow]
  exact mem_jetSubring_iff.mp hp h

theorem C_mem_jetSubring {x : R} (hx : x ∈ S) (L : ℕ) : C x ∈ jetSubring S L := by
  apply mem_jetSubring_iff.mpr
  intro h
  cases h with
  | zero => simpa using hx
  | succ n => simp

theorem X_mem_jetSubring (S : Subring R) (L : ℕ) : (X : R[X]) ∈ jetSubring S L := by
  apply mem_jetSubring_iff.mpr
  intro h
  rw [coeff_X]
  split
  · rw [mul_one]
    exact S.pow_mem (natCast_mem S _) _
  · rw [mul_zero]
    exact S.zero_mem

variable [BinomialRing R] [BinomialRing R[X]]

omit [BinomialRing R] in
theorem multichoose_X_mem_jetSubring (S : Subring R) {N m : ℕ} (hm : m ≤ N) :
    Ring.multichoose (X : R[X]) m ∈ jetSubring S N.lcmUpto := by
  rw [jetSubring, Subring.mem_comap, Ring.map_multichoose]
  change Ring.multichoose (X.comp (C (N.lcmUpto : R) * X)) m ∈ _
  rw [X_comp, C_eq_natCast]
  apply multichoose_lcmUpto_mul_mem _ hm
  exact ⟨X, by simp⟩

/-- The full normalized Taylor polynomial satisfies the weighted condition. -/
theorem normalized_mem_jetSubring {d N m : ℕ} {α : R} (hd : 0 < d)
    (hα : α ∈ S) (ha : Ring.multichoose (α + 1) d ∈ S) (hm : m ≤ N) (v : ℤ) :
    normalized d N (C (α + v) + X) m ∈ jetSubring S N.lcmUpto := by
  unfold normalized
  split
  · exact one_mem _
  apply add_multichoose_mem
  · intro i hi
    have h := C_mem_jetSubring (clearing_mul_multichoose_mem hd hα ha (hi.trans hm) v)
      N.lcmUpto
    rw [map_mul, map_natCast, Ring.map_multichoose] at h
    exact h
  · exact fun _ hi => multichoose_X_mem_jetSubring S (hi.trans hm)

/-- A single power `L^J` works for all jets of order at most `J`. -/
theorem normalized_coeff_mem_adjoin {d N m h J : ℕ} {α : R} {a : ℤ}
    (hd : 0 < d)
    (hroot : (ascPochhammer R d).eval (α + 1) = (d.factorial : R) * (a : R))
    (hm : m ≤ N) (hh : h ≤ J) (v : ℤ) :
    (N.lcmUpto : R) ^ J * (normalized d N (C (α + v) + X) m).coeff h ∈
      Algebra.adjoin ℤ ({α} : Set R) := by
  apply Subalgebra.mem_toSubring.mp
  apply jetSubring_coeff_mem _ hh
  apply normalized_mem_jetSubring hd _ _ hm
  · exact Algebra.subset_adjoin (Set.mem_singleton α)
  · rw [multichoose_of_root hroot]
    exact intCast_mem _ _

end Consecutive.Fibre
