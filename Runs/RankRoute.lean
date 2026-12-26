module

public import Runs.RankRead
public import OAI.NumberTheory.ABC.Cost.UpperMatrix

/-!
# The discrepancy after reading a stack

At the collapsed placement there are just two readers. All corrections,
including probe insertion and selection of the derivative order, are
local operations on this two-site layout. This is the analogue with
two evaluation registers of OpenAI's `ABC.Cost.Restore.test_error`.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence MatrixApprox Tensor
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open Consecutive.Price Consecutive.Price.Placement Consecutive.Label
open scoped Classical

variable {F I G N X O α U δ H B V : Type} {n : ℕ}
variable [Field F] [Fintype O] [Fintype V] [Fintype H]

abbrev CutMat (n : ℕ) (I X O U B V F : Type) :=
  Matrix (Right n I X V (O × O)) (Left n X B (U × U)) F

def routed (on : Tag G → Bool) (pick : Tag G → N → I) (m : X → α) (l : X → δ)
    (P : I → Matrix H O F) (D : Readers n δ B V H F) (M : CutMat n I X O U B V F) :
    Read n G N X O α U δ H B → F
  | ((t,(i,y,o),(a,x,u,v,e),r),p,q) =>
    if on t ∧ a = m ∘ x ∧ e = l ∘ y then
      ∑ w, ∑ h, ∑ o', M (pick t i,y,w,o,o') (x,p,u,v) *
          (D e (q,r) (w,h) * P (pick t i) h o')
    else 0

variable {on : Tag G → Bool} {pick : Tag G → N → I} {m : X → α} {l : X → δ}
  {R : I → Fin n → Matrix X X F} {f : α → Matrix V B F}
  {g : I → Fin n → δ → Matrix V B F} {W : I → Matrix (O × O) (U × U) F}
  {P Q : I → Matrix H O F} {D : Readers n δ B V H F} {π : Matrix B V F} {β : ℝ}

theorem test_error [DecidableEq B] (hβ : 0 ≤ β)
    (hf : ∀ a, π * f a = 1) (hg : ∀ i j e, π * g i j e = 1)
    (hd : ∀ e i, Robust β (D e) π (fun j => g i j (e j)) (P i) (Q i)) :
    runTest (inlet (feedPacket f)) (outlet (readPacket D))
        (rawStack on pick m l R W P) -
        tmul (rawStack on pick m l R W Q) (wire (Channels n B) F) =
      routed on pick m l P D (cut β m l R f g W) := by
  funext ⟨⟨t,⟨i,y,o⟩,⟨a,x,u,v,e⟩,r⟩,p,q⟩
  simp only [Pi.sub_apply, runTest_apply, inlet, outlet, rawStack, routed, tmul_apply,
    feedPacket, readPacket]
  by_cases h : on t ∧ a = m ∘ x ∧ e = l ∘ y
  · simp only [ite_eq_left h]
    obtain ⟨-,rfl,rfl⟩ := h
    exact decode_convolution (minus := f ∘ m ∘ x) hβ
      (fun _ => hf _) (fun _ => hg ..) (hd (l ∘ y) (pick t i)) p q r
      (fun o' => W (pick t i) (o,o') (u,v)) (∏ j, R (pick t i) j (y j) (x j))
  · simp [h]

end Consecutive.Rank
