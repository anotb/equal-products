module

public import Runs.DetectPull

/-!
# Signed radix digits and exact correction of the units digit

All congruences are transported by ring homomorphisms. The construction
therefore works for integer lifts, polynomial representatives and their
images in finite rings.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Realize

variable {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Decode a finite digit string in increasing order of weight. -/
def read (θ : R) (u : Fin n → R) : R := ∑ i, u i * θ ^ i.val

theorem read_cons (θ a : R) (u : Fin n → R) :
    read θ (Fin.cons a u) = a + θ * read θ u := by
  simp [read, Fin.sum_univ_succ, pow_succ', Finset.mul_sum, mul_left_comm]

theorem map_read (f : R →+* S) (θ : R) (u : Fin n → R) :
    f (read θ u) = read (f θ) (fun i => f (u i)) := by
  simp only [read, map_sum, map_mul, map_pow]

private theorem exists_nat_digits {θ a : ℕ} (hθ : 0 < θ) (ha : a < θ ^ n) :
    ∃ u : Fin n → ℕ, read θ u = a ∧ ∀ i, u i < θ := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero] at ha
    exact ⟨Fin.elim0, by simp [read, show a = 0 by omega], fun i => Fin.elim0 i⟩
  | succ n ih =>
    have hq : a / θ < θ ^ n := by
      rw [Nat.div_lt_iff_lt_mul hθ, ← pow_succ]
      exact ha
    obtain ⟨u, hu, hb⟩ := ih hq
    refine ⟨Fin.cons (a % θ) u, ?_, ?_⟩
    · rw [read_cons, hu, Nat.mod_add_div]
    · intro i
      cases i using Fin.cases with
      | zero => simpa using Nat.mod_lt a hθ
      | succ i => simpa using hb i

/-- A fixed length suffices for signed digits of absolute value below θ. -/
theorem exists_digits {θ : ℕ} {a : ℤ} (hθ : 0 < θ) (ha : a.natAbs < θ ^ n) :
    ∃ u : Fin n → ℤ, read (θ : ℤ) u = a ∧ ∀ i, (u i).natAbs < θ := by
  obtain ⟨u, hu, hb⟩ := exists_nat_digits hθ ha
  have hu' : read (θ : ℤ) (fun i => (u i : ℤ)) = a.natAbs := by
    simpa only [read, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using
      congrArg (Nat.cast : ℕ → ℤ) hu
  rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with hp | hm
  · exact ⟨fun i => u i, hu'.trans hp.symm, fun i => by simpa using hb i⟩
  · refine ⟨fun i => -(u i : ℤ), ?_, fun i => by simpa using hb i⟩
    simp only [read, neg_mul, Finset.sum_neg_distrib]
    exact (congrArg Neg.neg hu').trans hm.symm

section Correction

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Add the exact deficit in the units slot. -/
def correct (θ v : A) (u : Fin n → A) (i : Fin n) :=
  u i + if i.val = 0 then v - read θ u else 0

theorem read_correct (hn : 0 < n) (θ v : A) (u : Fin n → A) :
    read θ (correct θ v u) = v := by
  let j : Fin n := ⟨0, hn⟩
  have hj (i : Fin n) : i.val = 0 ↔ i = j := by rw [Fin.ext_iff]
  unfold read correct
  simp only [add_mul, Finset.sum_add_distrib, hj, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, j, pow_zero, mul_one]
  exact add_sub_cancel _ _

theorem map_correct {f : A →+* B} {θ v : A} {u : Fin n → A}
    (h : f v = read (f θ) (fun i => f (u i))) (i : Fin n) :
    f (correct θ v u i) = f (u i) := by
  unfold correct
  split
  · simp only [map_add, map_sub, map_read, h, sub_self, add_zero]
  · rw [add_zero]

open MvPolynomial

theorem eval_digits {σ : Type*} (z : σ → A) (θ : σ) (u : Fin n → σ) :
    eval₂ (Int.castRingHom A) z (Detect.digits θ u) = read (z θ) (fun i => z (u i)) := by
  simp [Detect.digits, read, eval₂_sum, eval₂_mul, eval₂_pow]

end Correction

end Consecutive.Realize
