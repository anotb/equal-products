module

public import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-! Passing from a prescribed congruence at the places over each rational
prime to the product modulus at arbitrary finite places. -/

@[expose] public section
noncomputable section

namespace Consecutive.Gamma

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {p b : ℕ} {S : Finset ℕ}

theorem residue_prime_iff (w : FinPlace K) (hp : p.Prime) :
    w.abv (p : K) < 1 ↔ w.resPrime.val = p := by
  rw [← w.prime_mem_iff _ hp, ← FinPlace.abv_lt_one_iff]
  simp

theorem residue_unit (w : FinPlace K) (hp : p.Prime) (hn : w.resPrime.val ≠ p) :
    w.abv (p : K) = 1 := by
  have he := (w.abv_eq_one_iff (p : 𝓞 K)).mpr (mt (w.prime_mem_iff _ hp).mp hn)
  simpa using he

/-- At a finite place only the residue characteristic can contribute. -/
theorem local_modulus (w : FinPlace K) (hS : ∀ p ∈ S, Nat.Prime p)
    (hw : w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) < 1) :
    w.resPrime.val ∈ S ∧
    w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) = w.abv ((w.resPrime.val : K)^b) := by
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_natCast, map_prod, map_pow] at hw ⊢
  have hm : w.resPrime.val ∈ S := by
    by_contra h
    have he : ∏ p ∈ S, w.abv (p : K) ^ b = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      rw [residue_unit w (hS p hp) (by rintro rfl; contradiction), one_pow]
    exact hw.ne he
  refine ⟨hm, Finset.prod_eq_single_of_mem _ hm ?_⟩
  intro p hp hne
  rw [residue_unit w (hS p hp) hne.symm, one_pow]

/-- A single local witness can simultaneously control all entries of a tensor. -/
theorem local_match {ι X : Type} (hS : ∀ p ∈ S, Nat.Prime p) {T : X → K} {V : ι → X → K}
    (h : ∀ p ∈ S, ∀ w : PPlace K p, ∃ i, ∀ x,
      w.val.abv (T x - V i x) ≤ w.val.abv ((p : K) ^ b)) :
    ∀ w : FinPlace K, w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) < 1 →
      ∃ i, ∀ x, w.abv (T x - V i x) ≤ w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) := by
  intro w hw
  obtain ⟨hp, he⟩ := local_modulus w hS hw
  rw [he]
  exact h _ hp ⟨w, rfl⟩

/-- General version allowing an arbitrary predicate on the place and precision.
This also handles a place-dependent linear map alongside the selected label. -/
theorem local_test (hS : ∀ p ∈ S, Nat.Prime p) {P : FinPlace K → ℝ → Prop}
    (h : ∀ p ∈ S, ∀ w : PPlace K p, P w.val (w.val.abv ((p : K) ^ b))) :
    ∀ w : FinPlace K, w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) < 1 →
      P w (w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K))) := by
  intro w hw
  obtain ⟨hp, he⟩ := local_modulus w hS hw
  rw [he]
  exact h _ hp ⟨w, rfl⟩

end Consecutive.Gamma
