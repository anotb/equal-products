module

public import Runs.PriceAmplify

/-! Choosing a short stack of groups. The geometric estimates bound the
price of the largest stack and one singleton. Penalizing cardinality
makes every possible insertion cheap at a maximizing set. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

variable {I : Type} [Finite I] [DecidableEq I]

theorem choose_groups (i₀ : I) (F : Finset I → ℝ) {lo hi δ : ℝ} (hδ : 0 < δ)
    (hlo : lo ≤ F {i₀}) (hhi : ∀ S, S.Nonempty → F S ≤ hi) :
    ∃ S : Finset I, S.Nonempty ∧ lo ≤ F S ∧ δ * (S.card - 1 : ℝ) ≤ hi - lo ∧
      ∀ i, F (insert i S) ≤ F S + δ := by
  let := Fintype.ofFinite I
  let t : Finset (Finset I) := Finset.univ.erase ∅
  have ht (A : Finset I) : A ∈ t ↔ A.Nonempty := by
    simp [t, Finset.nonempty_iff_ne_empty]
  have hsingle := (ht {i₀}).mpr (Finset.singleton_nonempty _)
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image t
    (fun A => F A - δ * A.card) ⟨_, hsingle⟩
  have hsingle' := hmax {i₀} hsingle
  rw [Finset.card_singleton, Nat.cast_one] at hsingle'
  refine ⟨S, (ht S).mp hS, ?_, ?_, fun i => ?_⟩
  · have h : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ((ht S).mp hS)
    linarith [mul_le_mul_of_nonneg_left h hδ.le]
  · linarith [hhi S ((ht S).mp hS)]
  · by_cases hiS : i ∈ S
    · rw [Finset.insert_eq_of_mem hiS]
      exact le_add_of_nonneg_right hδ.le
    have h := hmax (insert i S) ((ht _).mpr (Finset.insert_nonempty _ _))
    rw [Finset.card_insert_of_notMem hiS, Nat.cast_add, Nat.cast_one] at h
    linarith

theorem short_stack (i₀ : I) (F : Finset I → ℝ) {lo hi : ℝ} (k : ℕ) (hk : 0 < k)
    (hlo : lo ≤ F {i₀}) (hhi : ∀ S, S.Nonempty → F S ≤ hi) :
    ∃ S : Finset I, S.Nonempty ∧ lo ≤ F S ∧ (S.card : ℝ) ≤ 1 + 4 * k * (hi - lo) ∧
      ∀ i, F (insert i S) ≤ F S + 1 / (4 * k) := by
  obtain ⟨S, hS, hl, hcard, hf⟩ := choose_groups i₀ F
    (show 0 < 1 / (4 * k : ℝ) by positivity) hlo hhi
  refine ⟨S, hS, hl, ?_, hf⟩
  rw [one_div, inv_mul_le_iff₀ (by positivity)] at hcard
  linarith

end Consecutive.Price
