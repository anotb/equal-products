module

public import Runs.PriceStack
public import OAI.NumberTheory.ABC.Cost.StackBoundProof
public import OAI.NumberTheory.ABC.Cost.Bonus
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-! The coupled evaluation tensor. The two evaluation vectors have their own
registers; derivative orders and transport rows are read at one site. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)


variable {N O V R D A B I K : Type}

abbrev Probe (N O V R K : Type) := N → O → V → V → R → K

/-- Convolution with the product of two ordinary evaluation jets. -/
def couple [CommRing K] [Fintype O] (W : N → Matrix (O × O) (V × V) K)
    (S : N → Matrix R O K) : Probe N O V R K :=
  fun i o v w r => ∑ o', W i (o,o') (v,w) * S i r o'

abbrev Col (N D O : Type) := N × D × O
abbrev Base (A D V B : Type) := A × D × V × V × B
abbrev Leg (A D V B R : Type) := Base A D V B × R

/-- Order of sites: input mask, input list, two evaluation tags, output mask. -/
def base {S : Type} (a l p t : S) (A D V B : Type) : Layout S (Base A D V B) :=
  (Layout.atom a A).prod ((Layout.atom l D).prod
    ((Layout.atom l V).prod ((Layout.atom p V).prod (.atom t B))))

def leg {S : Type} (a l p t : S) (A D V B R : Type) : Layout S (Leg A D V B R) :=
  (base a l p t A D V B).prod (.atom t R)

def shape (a l m p t : Plane) (I N D O A V B R : Type) :=
  Price.scene I (Col N D O) m (leg a l p t A D V B R)

lemma shape_supp {a l m p t : Plane} {s : Finset Plane}
    (ha : a ∈ s) (hl : l ∈ s) (hm : m ∈ s) (hp : p ∈ s) (ht : t ∈ s) :
    (shape a l m p t I N D O A V B R).supp ⊆ s := by
  refine Price.supp_scene _ _ hm ?_
  unfold leg base
  repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals assumption

/-- A group indexed by N. M has access to (i,y,o), independently of
the two evaluation vectors and the ordinary row. -/
def group [CommRing K] (mask : D → A) (out : D → B)
    (e : N → Matrix D D K) (z : Probe N O V R K) :
    Col N D O × Leg A D V B R → K
  | ((i,y,o),(a,x,v,w,b),r) =>
    if a = mask x ∧ b = out y then e i y x * z i o v w r else 0

lemma group_sub [CommRing K] (mask : D → A) (out : D → B)
    (e : N → Matrix D D K) (z z' : Probe N O V R K) :
    group mask out e (z-z') = group mask out e z - group mask out e z' := by
  funext ⟨⟨i,y,o⟩,⟨a,x,v,w,b⟩,r⟩
  simp only [group, Pi.sub_apply, mul_sub]
  split <;> simp

lemma couple_sub [CommRing K] [Fintype O] (W : N → Matrix (O × O) (V × V) K)
    (S S' : N → Matrix R O K) :
    couple W (S-S') = couple W S - couple W S' := by
  funext i o v w r
  simp [couple, mul_sub, Finset.sum_sub_distrib]

/-- Masked carrier, retaining a unit row to reuse the OpenAI stack theorem. -/
def carrier [Zero K] (mask : D → A) (out : D → B) (e : Matrix D D K) :
    StackBound.Shape A D D B Unit → K
  | ((a,x,y,b),_) => if a = mask x ∧ b = out y then e y x else 0

def reference (a l m p t : Plane) (A D B J U : Type) : ℝ :=
  StackBound.fee a l m t A D B + dist m t * log (Nat.card U) +
  Flat.width {l,m,p,t} * log (Nat.card J)

lemma carrier_lower [Field K] [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    [Fintype D] [Nonempty D] (H : PlanePrice (trivAV K)) {a l m t l' m' l₀ m₀ : Plane}
    (h : StackBound.Mirror a l m t l' m' l₀ m₀)
    {mask : D → A} {out : D → B} {e : Matrix D D K}
    (hm : StackBound.Balanced mask) (ho : StackBound.Balanced out)
    (he : StackBound.HasLeftInv e) :
    (↑(StackBound.fee a l m t A D B -
      2 * (StackBound.fee a l m t A D B - StackBound.fee a l₀ m₀ t A D B)) : WithBot ℝ) ≤
    H.val (StackBound.layout a l m t A D D B Unit) (carrier mask out e) := by
  have hc : StackBound.Copied (carrier mask out e) mask := by
    intro a x y b i
    simp only [carrier]
    split
    · exact fun _ => by tauto
    · simp
  have hb : StackBound.Block (carrier mask out e) mask out e (1 : Matrix Unit Unit K)
      (fun y _ => y) := by
    refine ⟨?_, hm, ho, rfl, he, ⟨1, ?_⟩⟩
    · rintro a x y ⟨⟩ b ⟨⟩; simp [carrier]
    · rw [one_mul]; ext ⟨⟩ ⟨⟩; simp
  simpa [StackBound.benchmark] using
    (StackBound.stackBound H a l m t _ _ hc).2 h hb

end Consecutive.Label
