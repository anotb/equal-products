module

public import OAI.NumberTheory.ABC.Cost.Copy
public import OAI.NumberTheory.ABC.Cost.Switch
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-! Partial direct sums on five sites. The label can first be copied to
a fifth site without changing the support required of the tensor.
This extends the one-step argument of OpenAI's ABC.Cost.Copy. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Real (exp log)

open OAI.NumberTheory.ABC.Cost
open scoped Classical

variable {K I X : Type} [Field K] [Fintype I] [Nonempty I] [Finite X]

omit [Fintype I] [Finite X] in
theorem read_index {B : Layout Plane X} {Z : I → X → K} {s : Finset Plane}
    (hz : IsBlock s B Z) {a : Plane} (ha : a ∈ s) :
    ∃ f : X → I, B.At a f ∧ ∀ i x, Z i x ≠ 0 → f x = i := by
  let p (x : X) (i : I) := ∃ y : X, B.rel a x y ∧ Z i y ≠ 0
  refine ⟨fun x => Classical.epsilon (p x), ?_, ?_⟩
  · intro x y h
    have hxy : p x = p y := by
      funext i
      exact propext (exists_congr fun z => and_congr_left fun _ =>
        ⟨fun r => B.trans (B.symm h) r, fun r => B.trans h r⟩)
    exact congrArg Classical.epsilon hxy
  · intro i x hx
    obtain ⟨y, r, hy⟩ := Classical.epsilon_spec
      (show ∃ j, p x j from ⟨i, x, B.refl .., hx⟩)
    exact hz a ha _ _ y x (B.symm r) hy hx

/-- A second copy step, with support s fixed throughout. -/
theorem bonus_step {s t : Finset Plane} {a b c : Plane}
    (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ s)
    (hgain : Flat.width (insert c t) =
      Flat.width t + (dist a c + dist b c - dist a b) / 2)
    (previous : Bonus s (insert c t)) :
    Bonus s t := by
  intro K _ v p I X _ _ _ L Z d hs hz hd
  obtain ⟨f, hf, hfi⟩ := read_index hz ha
  obtain ⟨g, hg, hgi⟩ := read_index hz hb
  let new := L.prod (Layout.atom c I)
  let Y (i : I) := tmul (Z i) (fun j : I => if j = i then (1 : K) else 0)
  have hnew : new.supp ⊆ s := (Layout.supp_prod ..).trans
    (Set.union_subset hs ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hc)))
  have hblock : IsBlock (insert c t) new Y := by
    intro a' ha' i j x y r hx hy
    simp [Y] at hx hy
    rcases Finset.mem_insert.mp ha' with rfl | hx'
    · exact hx.1.symm.trans ((r.2 rfl).trans hy.1)
    · exact hz _ hx' _ _ _ _ r.1 hx.2 hy.2
  have hcost (i : I) : (d : WithBot ℝ) ≤ p.val new (Y i) := by
    rw [show new = L.prod (Layout.atom c I) from rfl]
    unfold Y
    rw [p.val_tmul, p.val_delta, add_zero]
    exact hd i
  have lower := previous p hnew hblock hcost
  let W : X × I → K := (∑ i, Z i) ∘ Prod.fst
  have hW : p.val new W ≤ p.val L (∑ i, Z i) := p.val_pull_le _ (fun _ _ _ h => h.1)
  have detect (x : X) (hx : (∑ i, Z i) x ≠ 0) : ∃ i, Z i x ≠ 0 := by
    by_contra! he
    exact hx (by simp [he])
  have diag : ∀ x : X × I, W x ≠ 0 → f x.1 = g x.1 := by
    intro x hx
    obtain ⟨i, hi⟩ := detect x.1 hx
    exact (hfi _ _ hi).trans (hgi _ _ hi).symm
  have hid : ∀ x : X × I, (∑ i, Y i) x = if f x.1 = x.2 then W x else 0 := by
    rintro ⟨x,j⟩
    simp only [Y, W, Finset.sum_apply, Function.comp_apply, tmul_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases he : f x = j
    · subst j
      rw [ite_eq_left rfl]
      exact (Finset.sum_eq_single_of_mem _ (Finset.mem_univ (f x))
        (fun i _ hi => by_contra fun hn => hi (hfi _ _ hn).symm)).symm
    · rw [ite_eq_right he]
      exact by_contra fun hn => he (hfi _ _ hn)
  have up := copy_filter_bound (L := new) (f := f ∘ Prod.fst) (g := g ∘ Prod.fst)
    (h := Prod.snd) p (fun _ _ h => hf _ _ h.1) (fun _ _ h => hg _ _ h.1)
    (fun _ _ h => h.2 rfl) diag hid
  rw [hgain, add_mul, ← add_assoc, WithBot.coe_add] at lower
  exact (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp
    (lower.trans (up.trans (add_le_add hW le_rfl)))

end Consecutive.Price
