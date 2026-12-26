module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# A degree bound for shifted moments

This is the descending part of the leading-coefficient detector. It replaces the
calculation at negative powers in the Laurent expansion by a finite polynomial
identity. To delete a shift, multiply the weights by the difference from that
shift. This costs at most one degree on the remaining moments.
-/

public section

namespace Consecutive.Detect

open Polynomial Finset

variable {F ι : Type*} [Field F]

/-- The moment at the shifted indeterminates. -/
@[expose] noncomputable def moment (s : Finset ι) (v : ι → F) (u : ι → F[X]) (a : ℕ) : F[X] :=
  ∑ i ∈ s, u i * (X + C (v i)) ^ a

theorem erase_moment [DecidableEq ι] {s : Finset ι} {j : ι} (hj : j ∉ s)
    (v : ι → F) (u : ι → F[X]) (a : ℕ) :
    moment s v (fun i => u i * ((X + C (v j)) - (X + C (v i)))) a =
      (X + C (v j)) * moment (insert j s) v u a - moment (insert j s) v u (a+1) := by
  simp only [moment, sum_insert hj, mul_add, mul_sum]
  have hz : (X + C (v j)) * (u j * (X + C (v j)) ^ a) =
      u j * (X + C (v j)) ^ (a + 1) := by rw [pow_succ]; ring
  rw [hz, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [pow_succ]; ring

/-- If the next |s| moments each meet the degree bound with one degree of
slack per step, the initial moment meets the unrelaxed bound. The shifts
need not be distinct. -/
theorem moment_descent (s : Finset ι) (v : ι → F) (u : ι → F[X]) (a d : ℕ)
    (h : ∀ c : ℕ, 0 < c → c ≤ #s → (moment s v u (a + c)).natDegree ≤ d + c) :
    (moment s v u a).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on generalizing u d with
  | empty => simp [moment]
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj] at h
    have hs : (moment s v (fun i => u i * ((X + C (v j)) - (X + C (v i)))) a).natDegree ≤ d+1 := by
      apply ih
      intro c hc hc'
      rw [erase_moment hj, add_assoc]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_mul_le_of_le (natDegree_X_add_C _).le (h c hc (by omega))).trans
          (by omega)
      · exact (h (c+1) (by omega) (by omega)).trans (by omega)
    rw [erase_moment hj] at hs
    have hmul := natDegree_add_le_of_degree_le hs (h 1 (by omega) (by omega))
    rw [sub_add_cancel] at hmul
    by_cases hz : moment (insert j s) v u a = 0
    · simp [hz]
    rw [natDegree_mul (monic_X_add_C _).ne_zero hz, natDegree_X_add_C] at hmul
    omega

/-- Bounds for the top |s| moments control all lower moments. -/
theorem moment_lower (s : Finset ι) (v : ι → F) (u : ι → F[X]) {m d : ℕ}
    (htop : (moment s v u m).natDegree ≤ d + #s)
    (hband : ∀ b < m, m < b + #s → (moment s v u b).natDegree ≤ d) :
    ∀ b < m, (moment s v u b).natDegree ≤ d := by
  intro b hb
  generalize he : m - b = e
  induction e using Nat.strong_induction_on generalizing b with
  | h e ih =>
    by_cases h : m < b + #s
    · exact hband b hb h
    apply moment_descent
    intro c hc hc'
    by_cases hbc : b + c = m
    · rw [hbc]
      exact htop.trans (by omega)
    exact (ih (m - (b + c)) (by omega) (b + c) (by omega) rfl).trans (by omega)

end Consecutive.Detect
