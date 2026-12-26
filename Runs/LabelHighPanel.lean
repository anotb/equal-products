module

public import Runs.LabelPanels
public import Runs.HighLabelsPoints

/-! The unnormalized high grid and each of its simultaneous lifts
have exactly the same upper bounds on their two coordinate counts. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.HighLabels

variable {ι Λ K : Type} {len : Entry ι → ℕ} {a : Data ι}
  {d θ s : ℕ} {X : Bool → ℕ} {u : Λ → Bool → ℤ}
  {x : Λ → HighLabels.Col len → ℤ} {h : Bool → ℕ} {S : Finset ℕ}

abbrev Others (len : Entry ι → ℕ) := Option ((e : Entry ι) × Fin (len e))

def highPair (len : Entry ι → ℕ) : Pair (HighLabels.Col len) (Others len) where
  i := axis false
  j := axis true
  e := ⟨Sum.inr,Sum.inr_injective⟩
  ne := by simp [axis]
  hi := by simp [axis,Set.mem_range]
  hj := by simp [axis,Set.mem_range]
  cover := by
    rintro ((_ | _) | r)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨r,rfl⟩)

def axisMap (d s : ℕ) (i : Option (↥S)) (t : ℤ) :=
  match i with
  | none => t
  | some ℓ => multiple (ℓ.val^s) d t

lemma point_axis (F : Family a len d X u θ x) (i : Option (↥S)) (t : Λ) (b : Bool) :
    points a x S s (i,t) (axis b) = axisMap d s i (x t (axis b)) := by
  cases i with
  | none => rfl
  | some ℓ =>
    change multiple (ℓ.val^s) (readAll (x t) divSlot) (x t (axis b)) = _
    rw [F.divisor]
    rfl

lemma axis_injective (F : Family a len d X u θ x)
    (hu : Function.Injective u) (hb : ∀ t b, |u t b| ≤ (h b : ℤ))
    (hP : ∀ ℓ ∈ S, ℓ.Prime ∧ ¬ ℓ ∣ d ∧ ∀ b, 2 * h b < ℓ)
    (hs : 0 < s) (i : Option (↥S)) :
    Function.Injective (fun t b => points a x S s (i,t) (axis b)) := by
  have axes := F.axes hu hb
  intro r t hr
  apply axes.unique
  funext b
  cases i with
  | none => exact congrFun hr b
  | some ℓ =>
    obtain ⟨hp,hd,hw⟩ := hP ℓ.val ℓ.property
    apply (boxes_small (X := X) hw).inj b (axes.range r b) (axes.range t b)
    apply (ZMod.intCast_eq_intCast_iff ..).mpr
    have hx : a.lift (ℓ.val^s) (x r) (axis b) =
        a.lift (ℓ.val^s) (x t) (axis b) := congrFun hr b
    exact (F.lift_congr_one hp hd hs r _).trans
      (hx.symm ▸ (F.lift_congr_one hp hd hs t _).symm)

theorem highPanel (K : Type) [Field K] [CharZero K] (F : Family a len d X u θ x)
    (hu : Function.Injective u) (hb : ∀ t b, |u t b| ≤ (h b : ℤ))
    (hP : ∀ ℓ ∈ S, ℓ.Prime ∧ ¬ ℓ ∣ d ∧ ∀ b, 2 * h b < ℓ)
    (hs : 0 < s) (i : Option (↥S)) :
    (highPair len).Panel (fun t b => (points a x S s (i,t) b : K))
      (2*h false+1) (2*h true+1) := by
  let f : ℤ → K := fun z => (axisMap d s i z : K)
  have mem (b : Bool) (t : Λ) :
      (points a x S s (i,t) (axis b) : K) ∈ (boxes X h b).image f := by
    rw [point_axis F]
    exact Finset.mem_image_of_mem f ((F.axes hu hb).range t b)
  refine ⟨⟨(boxes X h false).image f, (boxes X h true).image f, mem false, mem true,
    Finset.card_image_le.trans_eq (boxes_card _),Finset.card_image_le.trans_eq (boxes_card _)⟩,?_⟩
  intro r t hr
  apply axis_injective F hu hb hP hs i
  funext b
  cases b
  · exact Int.cast_injective (α := K) (congrArg Prod.fst hr)
  · exact Int.cast_injective (α := K) (congrArg Prod.snd hr)

end Consecutive.Label
