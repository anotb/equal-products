module

public import Runs.RankFirst

/-!
# Selecting the helper labels

The price stack retains slots for all simulation groups. Only the
selected nonempty set S appears in the rank estimate. Targets occupy a
different, single slot and the remaining slots carry zeroes.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence MatrixApprox Tensor
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open Consecutive.Price Consecutive.Price.Placement Consecutive.Label
open scoped Classical

variable {F G N X O α U δ H B V : Type} {n : ℕ} [Field F] [Fintype O]

def coupled (m : X → α) (l : X → δ)
    (R : N → Fin n → Matrix X X F) (W : N → Matrix (O × O) (U × U) F)
    (P : N → Matrix H O F) :=
  group (fun x => m ∘ x) (fun y => l ∘ y)
    (fun i => piKronecker (R i)) (couple W P)

def isTarget (G : Type) : Tag G → Bool
  | some none => true
  | _ => false

def isGroup [DecidableEq G] (S : Finset G) : Tag G → Bool
  | some (some i) => decide (i ∈ S)
  | _ => false

def pickGroup [DecidableEq G] {S : Finset G} (hs : S.Nonempty) : Tag G → N → ↥S × N
  | some (some i), z =>
    if h : i ∈ S then (⟨i,h⟩,z) else (⟨hs.choose,hs.choose_spec⟩,z)
  | _, z => (⟨hs.choose,hs.choose_spec⟩,z)

def chosen {A : Type} (S : Finset G) (T : G → N → A) : ↥S × N → A :=
  fun i => T i.1.val i.2

lemma target_eq (m : X → α) (l : X → δ) (R : N → Fin n → Matrix X X F)
    (W : N → Matrix (O × O) (U × U) F) (P : N → Matrix H O F) :
    spike G (coupled m l R W P) =
      rawStack (isTarget G) (fun _ => id) m l R W P := by
  funext j
  rcases j with ⟨_ | (_ | i), ⟨k,y,o⟩, ⟨a,x,u,v,e⟩, r⟩ <;>
    simp [spike,rawStack,isTarget,coupled,group,piKronecker_apply]

lemma helper_eq [DecidableEq G] {S : Finset G} (hs : S.Nonempty)
    (m : X → α) (l : X → δ) (R : G → N → Fin n → Matrix X X F)
    (W : G → N → Matrix (O × O) (U × U) F) (P : G → N → Matrix H O F) :
    stack (fun i => coupled m l (R i) (W i) (P i)) S 0 =
      rawStack (isGroup S) (pickGroup hs) m l (chosen S R) (chosen S W) (chosen S P) := by
  funext j
  rcases j with ⟨_ | (_ | i), ⟨k,y,o⟩, ⟨a,x,u,v,e⟩, r⟩
  · simp [stack,rawStack,isGroup]
  · simp [stack,rawStack,isGroup]
  · by_cases hi : i ∈ S <;>
      simp [hi,stack,rawStack,isGroup,pickGroup,chosen,coupled,group,couple,piKronecker_apply]

variable {I : Type}

lemma raw_zero (on : Tag G → Bool) (pick : Tag G → N → I)
    (m : X → α) (l : X → δ) (R : I → Fin n → Matrix X X F)
    (W : I → Matrix (O × O) (U × U) F) :
    rawStack on pick m l R W (0 : I → Matrix H O F) = 0 := by
  funext ⟨t,⟨k,y,o⟩,⟨a,x,u,v,e⟩,r⟩
  simp [rawStack,couple]

lemma scale_raw (c : F) (on : Tag G → Bool) (pick : Tag G → N → I)
    (m : X → α) (l : X → δ) (R : I → Fin n → Matrix X X F)
    (W : I → Matrix (O × O) (U × U) F) (P : I → Matrix H O F) :
    c • rawStack on pick m l R W P = rawStack on pick m l R W (c • P) := by
  funext ⟨t,⟨k,y,o⟩,⟨a,x,u,v,e⟩,r⟩
  simp only [rawStack,couple,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
  split
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  · exact mul_zero _

open OAI.NumberTheory.ABC.Cost.Restore
open scoped Kronecker

omit [Fintype O] in
lemma scale_robust [Fintype H] [Fintype V] {β : ℝ}
    {D : Matrix (Channels n B × H) (Channels n V × H) F} {π : Matrix B V F}
    {plus : Fin n → Matrix V B F} {P Q : Matrix H O F}
    (rob : Robust β D π plus P Q) (c : F) : Robust β D π plus (c • P) (c • Q) := by
  intro g J hJ hg
  rw [Matrix.kronecker_smul, Matrix.mul_smul, rob _ _ hJ hg, Matrix.kronecker_smul]

end Consecutive.Rank
