module

public import Runs.RankRoute

/-!
# Price of the readout error when the five sites collapse to two

The label and all auxiliary summation indices are on the same side
of the cut. In particular the number of labels contributes only through
`TagBound`, with no charge for sending a label across the cut.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence MatrixApprox Tensor
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open Consecutive.Price Consecutive.Price.Placement Consecutive.Label
open scoped Classical

variable {F I G N X O α U δ H B V : Type} {n : ℕ}
variable [Field F] [Fintype O] [Fintype V] [Fintype H] [Fintype I] [Fintype X]
    [Fintype B] [Fintype U] [Finite G] [Finite N] [Finite α] [Finite δ]

abbrev paid (p : Placement) (n : ℕ) (G N X O α U δ H B : Type) :=
  p.output G (Col N (Channels n X) O) (Channels n α) (Channels n X) U
    (Channels n δ) H (Channels n B)

theorem cheap_route (price : UpperPrice F) (s : Stage)
    (on : Tag G → Bool) (pick : Tag G → N → I) (m : X → α) (l : X → δ)
    (P : I → Matrix H O F) (D : Readers n δ B V H F)
    {M : CutMat n I X O U B V F} {t : ℝ} (h : LowRank (Real.exp t) M) :
    price.Cheap (paid s.first n G N X O α U δ H B)
      (routed on pick m l P D M) (s.a * t) := by
  have hc := price.matrix_of_rank_le s.M s.L h
  rw [dist_comm, s.dist_LM] at hc
  let Y := Read n G N X O α U δ H B
  let Z := Channels n V × H × O
  let add := Layout.atom s.M Z
  let aux := (paid s.first n G N X O α U δ H B).prod add
  let pull : Y × Z → Right n I X V (O × O) × Left n X B (U × U) :=
    fun ⟨⟨⟨t,⟨i,y,o⟩,⟨_,x,u,v,_⟩,_⟩,p,_⟩,w,_,o'⟩ =>
      ((pick t i,y,w,o,o'),x,p,u,v)
  let bleft : Y × Z → F :=
    fun ⟨⟨⟨_,_,⟨a,x,_,_,_⟩,_⟩,_⟩,_⟩ =>
      if a = m ∘ x then 1 else 0
  let bright : Y × Z → F :=
    fun ⟨⟨⟨t,⟨i,y,_⟩,⟨_,_,_,_,e⟩,r⟩,_,q⟩,w,h,o'⟩ =>
      if on t ∧ e = l ∘ y then D e (q,r) (w,h) * P (pick t i) h o' else 0
  have hl : aux.At s.L bleft := by
    rintro ⟨⟨⟨_,_,⟨a,x,_,_,_⟩,_⟩,_⟩,_⟩ ⟨⟨⟨_,_,⟨a',x',_,_,_⟩,_⟩,_⟩,_⟩
      ⟨⟨⟨_,_,⟨⟨ha,hx,_⟩,_⟩⟩,_⟩,_⟩
    obtain rfl : a = a' := ha rfl
    obtain rfl : x = x' := hx rfl
    rfl
  have hr : aux.At s.M bright := by
    rintro ⟨⟨⟨t,z,⟨_,_,_,_,e⟩,r⟩,_,q⟩,w⟩ ⟨⟨⟨t',z',⟨_,_,_,_,e'⟩,r'⟩,_,q'⟩,w'⟩
      ⟨⟨⟨ht,hz,⟨⟨_,_,_,_,he⟩,hr⟩⟩,_,hq⟩,hw⟩
    obtain rfl : t = t' := ht rfl
    obtain rfl : z = z' := hz rfl
    obtain rfl : e = e' := he rfl
    obtain rfl : r = r' := hr rfl
    obtain rfl : q = q' := hq rfl
    obtain rfl : w = w' := hw rfl
    rcases z with ⟨i,y,o⟩
    rcases w with ⟨v,h,o'⟩
    rfl
  refine hc.of_pull_contract add pull _ ?_ (hl.pure.mul hr.pure) ?_
  · rintro site ⟨⟨⟨t,z,⟨_,x,u,v,_⟩,_⟩,p,_⟩,w⟩ ⟨⟨⟨t',z',⟨_,x',u',v',_⟩,_⟩,p',_⟩,w'⟩
      ⟨⟨⟨ht,hz,⟨⟨_,hx,hu,hv,_⟩,_⟩⟩,hp,_⟩,hw⟩
    constructor
    · intro e
      obtain rfl : t = t' := ht e
      obtain rfl : z = z' := hz e
      obtain rfl : w = w' := hw e
      rcases z with ⟨i,y,o⟩
      rcases w with ⟨v,h,o'⟩
      rfl
    · intro e
      obtain rfl : x = x' := hx e
      obtain rfl : p = p' := hp e
      obtain rfl : u = u' := hu e
      obtain rfl : v = v' := hv e
      rcases z with ⟨i,y,o⟩
      rcases z' with ⟨i',y',o'⟩
      rcases w with ⟨v,h,j⟩
      rcases w' with ⟨v',h',j'⟩
      rfl
  · rintro ⟨⟨t,⟨i,y,o⟩,⟨a,x,u,v,e⟩,r⟩,p,q⟩
    simp only [Z,Fintype.sum_prod_type,routed,pull,bleft,bright]
    by_cases ht : on t <;> by_cases ha : a = m ∘ x <;> by_cases he : e = l ∘ y <;>
      simp [ht,ha,he]

end Consecutive.Rank
