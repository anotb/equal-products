module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Block bases for the projected powers

Ordinary Euclidean division by the largest block polynomial gives the
entire residual width in one step. Iterating gives a common table for
powers, rising factorials, or any other family with the prescribed degrees.
-/

@[expose] public section
noncomputable section
namespace Consecutive.Detect.Blocks

open Polynomial

variable {K : Type*} [Field K] {B L P n : ℕ}

private theorem div_lt {f g : K[X]} (hg : g.degree = ↑(L*B))
    (hf : f.degree < ↑((L+1)*B)) : (f / g).degree < ↑B := by
  have hne : g ≠ 0 := degree_ne_bot.mp (by rw [hg]; exact WithBot.coe_ne_bot)
  by_cases h : g.degree ≤ f.degree
  · by_contra! hq
    rw [← degree_add_div hne h, hg, Nat.add_mul, one_mul, Nat.cast_add] at hf
    exact hf.not_ge (add_le_add le_rfl hq)
  · rw [(Polynomial.div_eq_zero_iff hne).mpr (lt_of_not_ge h)]
    simp

theorem by_blocks {A : Fin L → K[X]} (hA : ∀ i, (A i).degree = ↑(i.val*B))
    (f : K[X]) (hf : f.degree < ↑(L * B)) :
    ∃ q : Fin L → K[X], f = ∑ i, q i * A i ∧ ∀ i, (q i).degree < ↑B := by
  induction L generalizing f with
  | zero =>
    have hz : f = 0 := by
      by_contra h
      rw [degree_eq_natDegree h] at hf
      simp at hf
    exact ⟨0, by simp [hz], fun i => Fin.elim0 i⟩
  | succ l ih =>
    let g := A (Fin.last l)
    have hg : g.degree = ↑(l*B) := hA (Fin.last l)
    have hne : g ≠ 0 := degree_ne_bot.mp (by rw [hg]; exact WithBot.coe_ne_bot)
    obtain ⟨q, hq, hb⟩ := ih (A := fun i : Fin l => A i.castSucc)
      (fun i => hA i.castSucc) (f % g) ((degree_mod_lt f hne).trans_eq hg)
    refine ⟨Fin.snoc q (f/g), ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← hq]
      exact (EuclideanDomain.mod_add_div' f g).symm
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact div_lt hg hf
    · rw [Fin.snoc_castSucc]
      exact hb j

/-- Work directly in the zeroth slot by composing each basis polynomial
with X^P. This removes the need to track a separate residue modulo P. -/
theorem power {A : Fin (L+1) → K[X]} (hA : ∀ i, (A i).degree = ↑(i.val*B))
    (hP : 0 < P) (hn : n < (L+1)*B*P) :
    ∃ q : Fin (L+1) → K[X],
      X ^ n = ∑ i, q i * (A i).comp (X ^ P) ∧
      ∀ i, (q i).degree < ↑(B*P) := by
  refine by_blocks (fun i => ?_) _ ?_
  · rw [degree_comp (by rw [degree_X_pow]; exact_mod_cast hP), degree_X_pow, hA i,
      ← Nat.cast_mul, mul_assoc]
  · rw [degree_X_pow, ← mul_assoc]
    exact_mod_cast hn

end Consecutive.Detect.Blocks
