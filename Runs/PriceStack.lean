module

public import Runs.PriceSelection
public import OAI.NumberTheory.ABC.Cost.MarkedTools

/-! Stacks with one site carrying both the block name and all
column indices. Unselected helper labels have zero entries. The
extra null slot permits erasing, copying and routing by local maps. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost

abbrev Tag (I : Type) := Option (Option I)
abbrev Space (I C X : Type) := Tag I × C × X

variable {K I C X : Type} [Field K]
variable {s : Finset Plane} {M : Plane} {L : Layout Plane X}

/-- All block and column names are held at M. X carries the remaining data. -/
def scene (I C : Type) (M : Plane) (L : Layout Plane X) : Layout Plane (Space I C X) :=
  (Layout.atom M (Tag I)).prod ((Layout.atom M C).prod L)

theorem supp_scene (I C : Type) (hm : M ∈ s) (hl : L.supp ⊆ s) :
    (scene I C M L).supp ⊆ s := by
  refine (Layout.supp_prod _ _).trans (Set.union_subset ?_ ?_)
  · exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr hm)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr hm)) hl)

/-- The first option is the null slot. Its other value splits into
the target slot and the helper slots. -/
def stack [DecidableEq I] (U : I → C × X → K) (S : Finset I) (D : C × X → K) :
    Space I C X → K
  | (none, _) => 0
  | (some none, z) => D z
  | (some (some i), z) => if i ∈ S then U i z else 0

def spike (I : Type) (D : C × X → K) : Space I C X → K
  | (some none, z) => D z
  | _ => 0

theorem spike_sub (I : Type) (D E : C × X → K) :
    spike I (D - E) = spike I D - spike I E := by
  funext x
  rcases x with ⟨_ | (_ | i), z⟩ <;> simp [spike]

def route (b : Bool) (t : Tag I) : Tag I :=
  match t with
  | none => none
  | some none => if b then t else none
  | some (some _) => if b then none else t

theorem route_local (I C : Type) (M : Plane) (L : Layout Plane X) :
    ((Layout.atom M Bool).prod (scene I C M L)).Local (scene I C M L)
      (fun (b,z) => (route b z.1,z.2)) := by
  rintro a ⟨b,t,u⟩ ⟨b',t',u'⟩ ⟨hb,ht,hu⟩
  refine ⟨fun e => ?_, hu⟩
  obtain rfl : b = b' := hb e
  obtain rfl : t = t' := ht e
  rfl

variable [DecidableEq I] [Finite I] [Finite C] [Finite X]

theorem marked_stack (H : ColdPrice K) (M : Plane) (L : Layout Plane X)
    (U : I → C × X → K) (S : Finset I) (D : C × X → K) (m : ℕ) :
    H.val (wave (scene I C M L) M m)
        (markedTensor m (stack U S 0) (spike I D)) ≤
      ↑((m : ℝ) * H.real (scene I C M L) (stack U S D)) := by
  refine markedTensor_price_le H m _ _ _ _ _ _ (route_local I C M L) ?_ ?_
  · rintro ⟨_ | (_ | i), z⟩ <;> simp [route, stack]
  · rintro ⟨_ | (_ | i), z⟩ <;> simp [route, stack, spike]

theorem price_projection (H : ColdPrice K) (M : Plane) (L : Layout Plane X)
    (U : I → C × X → K) (S : Finset I) (D : C × X → K) :
    H.val (scene I C M L) (stack U S 0) ≤ H.val (scene I C M L) (stack U S D) := by
  refine H.val_le_of_pull (f := fun z => (route false z.1,z.2)) ?_ ?_
  · exact (route_local I C M L).comp
      (((scene I C M L).local_const _ false).prod (scene I C M L).local_id)
  · rintro ⟨_ | (_ | i), z⟩ <;> simp [route, stack]

theorem price_projection_mono (H : ColdPrice K) (M : Plane) (L : Layout Plane X)
    (U : I → C × X → K) {S R : Finset I} (hr : S ⊆ R) (D : C × X → K) :
    H.val (scene I C M L) (stack U S D) ≤ H.val (scene I C M L) (stack U R D) := by
  let f : Tag I → Tag I
    | some (some i) => if i ∈ S then some (some i) else none
    | t => t
  refine H.val_le_of_pull (f := fun z => (f z.1,z.2)) ?_ ?_
  · exact fun _ _ _ h => ⟨fun e => congrArg f (h.1 e), h.2⟩
  · rintro ⟨_ | (_ | i), z⟩
    · rfl
    · rfl
    · by_cases h : i ∈ S
      · simp [f, stack, h, hr h]
      · simp [f, stack, h]

section Columns

variable [Fintype C] [DecidableEq C]

/-- Arbitrary linear action on the columns before the comparison. -/
def columns (A : C → C → K) (U : C × X → K) (x : C × X) : K :=
  ∑ c, U (c, x.2) * A x.1 c

def source (i : I) (S : Finset I) : Tag I → Tag I
  | none => none
  | some none => some (some i)
  | some (some j) => if j ∈ S then some (some j) else none

def entries (A : C → C → K) : Tag I → C → C → K
  | some none, c, t => A c t
  | _, c, t => if t = c then 1 else 0

theorem one_more (H : ColdPrice K) (M : Plane) (L : Layout Plane X)
    (U : I → C × X → K) (S : Finset I) (i : I) (A : C → C → K) :
    H.val (scene I C M L) (stack U S (columns A (U i))) ≤
      H.val (scene I C M L) (stack U (insert i S) 0) := by
  let f : Space I C X × C → Space I C X :=
    fun ((tag,_,x),t) => (source i S tag,t,x)
  let g : Space I C X × C → K := fun ((tag,c,_),t) => entries A tag c t
  have hf : ((scene I C M L).prod (.atom M C)).Local (scene I C M L) f := by
    rintro a ⟨⟨tag,c,x⟩,t⟩ ⟨⟨tag',c',x'⟩,t'⟩ ⟨⟨ht,_,hx⟩,ha⟩
    exact ⟨fun e => congrArg (source i S) (ht e), ha, hx⟩
  have hg : ((scene I C M L).prod (.atom M C)).At M g := by
    rintro ⟨⟨tag,c,x⟩,t⟩ ⟨⟨tag',c',x'⟩,t'⟩ ⟨⟨ht,hc,_⟩,ha⟩
    obtain rfl : tag = tag' := ht rfl
    obtain rfl : c = c' := hc rfl
    obtain rfl : t = t' := ha rfl
    rfl
  refine H.val_le_of_pull_contract (.atom M C) f g hf hg.pure (fun _ => trivAV_le_one _) ?_
  rintro ⟨_ | (_ | j), c, x⟩
  · simp [f, source, stack]
  · simp [f, g, source, entries, stack, columns]
  · by_cases hj : j ∈ S
    · simp [f, g, source, entries, stack, hj]
    · simp [f, g, source, entries, stack, hj]

end Columns

section Heights

variable [NumberField K]

omit [Finite I] [Finite C] [Finite X] in
theorem stack_bound (S : Finset I) {U : I → C × X → K} {D : C × X → K}
    {c : K} {h : ℝ} (hu : ∀ i ∈ S, Bound (c • U i) h)
    (hd : Bound (c • D) h) :
    Bound (c • stack U S D) h := by
  rintro v ⟨_ | (_ | j), z⟩
  · simp [stack, (Real.exp_pos _).le]
  · exact hd v z
  · by_cases hj : j ∈ S
    · simpa [stack, hj] using hu j hj v z
    · simp [stack, hj, (Real.exp_pos _).le]

omit [Finite I] [Finite C] [Finite X] [DecidableEq I] in
theorem spike_bound (I : Type) {D : C × X → K}
    {c : K} {h : ℝ} (hd : Bound (c • D) h) : Bound (c • spike I D) h := by
  rintro v ⟨_ | (_ | j), z⟩
  · simp [spike, (Real.exp_pos _).le]
  · exact hd v z
  · simp [spike, (Real.exp_pos _).le]

omit [Finite I] [Finite C] [Finite X] in
theorem sub_stack_abv (S : Finset I) (U : I → C × X → K) {D E : C × X → K}
    {m : ℤ} (w : FinPlace K) (hc : ∀ x, w.abv (D x - E x) ≤ w.abv m) :
    ∀ x, w.abv (stack U S D x - stack U S E x) ≤ w.abv m := by
  rintro ⟨_ | (_ | j), z⟩
  · simp [stack, w.abv.nonneg]
  · exact hc z
  · simp [stack, w.abv.nonneg]

omit [Finite I] [Finite C] [Finite X] [NumberField K] in
theorem stack_ne_zero {S : Finset I} (hs : S.Nonempty) {U : I → C × X → K}
    (hn : ∀ i, U i ≠ 0) (D : C × X → K) :
    stack U S D ≠ 0 := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨z, hz⟩ := Function.ne_iff.mp (hn i)
  refine Function.ne_iff.mpr ⟨(some (some i),z), ?_⟩
  simpa [stack, hi] using hz

end Heights

end Consecutive.Price
