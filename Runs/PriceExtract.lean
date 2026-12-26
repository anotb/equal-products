module

public import Runs.PriceStack

/-! Extracting a helper stack by price. The local matrix is free to depend
on the place. In particular a single rational prime may use several
different root groups in the algebraic simulation. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost

variable {K I C X : Type} [Field K] [NumberField K] [Finite I] [Finite X]
  [Fintype C] [DecidableEq I] [DecidableEq C]
variable {s : Finset Plane} {M : Plane} {L : Layout Plane X} {H : ColdPrice K}

/-- The two input prices are a uniform geometric upper bound and one
singleton lower bound. An assignment of local column matrices is
needed only on the target part. -/
theorem extract_stack (hm : HeightPrice.Menu H) (hM : M ∈ s) (hL : L.supp ⊆ s)
    (U : I → C × X → K) (D : C × X → K) (i₀ : I)
    {lo hi : ℝ} (hlo : lo ≤ H.real (scene I C M L) (stack U {i₀} 0))
    (hhi : ∀ S, S.Nonempty → H.real (scene I C M L) (stack U S 0) ≤ hi)
    {h : ℝ} (m : ℤ) (n k : ℕ) (hk : 0 < k) (hh : 16 ≤ h)
    (hcard : 8 * log (Nat.card (Space I C X)) ≤ h)
    (d : 𝓞 K) (hd : d ≠ 0)
    (hU : ∀ i, Bound ((d : K) • U i) h)
    (hD : Bound ((d : K) • D) h)
    (hn : 1200 * k * (Flat.width s + 1) ≤ n)
    (hmass : 2 * (n * h) ≤ log |(m : ℝ)|)
    (hc : ∀ w : FinPlace K, w.abv m < 1 →
      ∃ i A, ∀ z, w.abv (D z - columns A (U i) z) ≤ w.abv m) :
    ∃ S : Finset I, S.Nonempty ∧ lo ≤ H.real (scene I C M L) (stack U S 0) ∧
      (S.card : ℝ) ≤ 1 + 4 * k * (hi - lo) ∧
      H.val (scene I C M L) (stack U S D) ≤
        ↑(H.real (scene I C M L) (stack U S 0) + 1 / (2 * k)) := by
  obtain ⟨S, hS, hl, hsize, hcheap⟩ := short_stack i₀
    (fun R => H.real (scene I C M L) (stack U R 0)) k hk hlo hhi
  refine ⟨S, hS, hl, hsize, small_increase hm ⟨_, hM⟩ (supp_scene I C hM hL)
    m n k hk hh hcard d hd (stack_bound S (fun i _ => hU i) hD) hn hmass ?_⟩
  intro w hw
  obtain ⟨i, A, hc'⟩ := hc w hw
  refine ⟨_, (one_more H M L U S i A).trans ?_, sub_stack_abv S U w hc'⟩
  exact (H.val_le_real _ _).trans (WithBot.coe_le_coe.mpr (hcheap i))

omit [NumberField K] [DecidableEq C] in
/-- Mark the position of the difference probe, as in section 8.
The price increase is at most half a unit for every length up to k.
This includes the degenerate case where the entire stack is zero. -/
theorem cost_of_difference (U : I → C × X → K) (S : Finset I) (D E : C × X → K)
    {k : ℕ} (hk : 0 < k)
    (hsmall : H.val (scene I C M L) (stack U S (D - E)) ≤
      ↑(H.real (scene I C M L) (stack U S 0) + 1 / (2 * k))) (r : ℕ) (hr : r ≤ k) :
    H.val (wave (scene I C M L) M r)
        (markedTensor r (stack U S 0) (spike I D - spike I E)) ≤
      ↑((r : ℝ) * H.real (scene I C M L) (stack U S 0) + 1/2) := by
  rw [← spike_sub]
  refine (marked_stack H M L U S (D - E) r).trans (WithBot.coe_le_coe.mpr ?_)
  have hreal : H.real (scene I C M L) (stack U S (D - E)) ≤
      H.real (scene I C M L) (stack U S 0) + 1 / (2 * k) := by
    by_cases hzero : stack U S (D - E) = 0
    · rw [hzero, H.real_zero]
      exact add_nonneg (H.real_nonneg _ _) (by positivity)
    rwa [H.val_eq_real _ hzero, WithBot.coe_le_coe] at hsmall
  refine (mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg r)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (r : ℝ) ≤ k := by exact_mod_cast hr
  linarith

end Consecutive.Price
