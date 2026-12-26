module

public import Runs.RankSaving
public import Runs.LabelTensor
public import Runs.PriceCore
public import OAI.NumberTheory.ABC.Cost.RestoreDecoder

/-!
# Decoding the column and the pair of evaluation vectors

The robust decoder acts on the *uncoupled* columns. Its input at
ordinary order o is a linear combination of all columns, with
coefficients given by the two evaluation factors. The output error
is exactly the same combination of decoded tails.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence MatrixApprox Tensor
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open Consecutive.Price Consecutive.Price.Placement Consecutive.Label
open scoped Kronecker Classical

abbrev Channels (n : ℕ) (X : Type) := Fin n → X

abbrev Block (n : ℕ) (G N X O α U δ H : Type) :=
  Raw G (Col N (Channels n X) O) (Channels n α) (Channels n X) U (Channels n δ) H

abbrev Read (n : ℕ) (G N X O α U δ H B : Type) :=
  Block n G N X O α U δ H × Channels n B × Channels n B

abbrev Readers (n : ℕ) (δ B V H F : Type) :=
  Channels n δ → Matrix (Channels n B × H) (Channels n V × H) F

variable {F I G N X O α U δ H B V : Type} {n : ℕ}
variable [Field F] [Fintype O]

def rawStack (on : Tag G → Bool) (pick : Tag G → N → I) (m : X → α) (l : X → δ)
    (R : I → Fin n → Matrix X X F) (W : I → Matrix (O × O) (U × U) F)
    (P : I → Matrix H O F) : Block n G N X O α U δ H → F
  | (t,(i,y,o),(a,x,u,v,e),r) =>
    if on t ∧ a = m ∘ x ∧ e = l ∘ y then
      (∏ j, R (pick t i) j (y j) (x j)) * couple W P (pick t i) o u v r
    else 0

def feedPacket (f : α → Matrix V B F) (a : Channels n α)
    (p : Channels n B) (v : Channels n V) : F :=
  piKronecker (f ∘ a) v p

def readPacket (D : Readers n δ B V H F) (e : Channels n δ) (r : H)
    (q : Channels n B) (v : Channels n V) (h : H) : F :=
  D e (q,r) (v,h)

variable [Fintype V] [Fintype H]

omit [Fintype O] in
lemma decode_column [DecidableEq B]
    {β : ℝ} (hβ : 0 ≤ β)
    {D : Matrix (Channels n B × H) (Channels n V × H) F} {π : Matrix B V F}
    {minus plus : Fin n → Matrix V B F}
    (hm : ∀ j, π * minus j = 1) (hp : ∀ j, π * plus j = 1)
    {P Q : Matrix H O F}
    (rob : Robust β D π plus P Q)
    (p q : Channels n B) (r : H) (o : O) :
    (∑ v, ∑ h, D (q,r) (v,h) * (piKronecker minus v p * P h o))
      - Q r o * wire (Channels n B) F (p,q) =
    ∑ v, ∑ h, D (q,r) (v,h) * (tail β minus plus v p * P h o) := by
  have he := congrArg (fun A => A (q,r) (p,o)) (decode_minus hβ hm hp rob)
  simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply] at he
  rw [he, add_comm, wire, eq_comm (a := p), mul_comm (Q r o)]
  simp

lemma decode_convolution [DecidableEq B]
    {β : ℝ} (hβ : 0 ≤ β)
    {D : Matrix (Channels n B × H) (Channels n V × H) F} {π : Matrix B V F}
    {minus plus : Fin n → Matrix V B F}
    (hm : ∀ j, π * minus j = 1) (hp : ∀ j, π * plus j = 1)
    {P Q : Matrix H O F}
    (rob : Robust β D π plus P Q)
    (p q : Channels n B) (r : H) (w : O → F) (c : F) :
    (∑ v, ∑ h, D (q,r) (v,h) * (piKronecker minus v p * (c * ∑ o, w o * P h o)))
      - (c * ∑ o, w o * Q r o) * wire (Channels n B) F (p,q) =
    ∑ v, ∑ h, ∑ o, (c * tail β minus plus v p * w o) * (D (q,r) (v,h) * P h o) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  conv_lhs =>
    lhs
    arg 2
    ext h
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  conv_rhs =>
    arg 2
    ext v
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Channels n V))) (t := (Finset.univ : Finset O))]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm]
  have hh := congrArg (fun z => c * w o * z) (decode_column hβ hm hp rob p q r o)
  simp only [mul_sub, Finset.mul_sum] at hh
  refine Eq.trans ?_ (Eq.trans hh ?_)
  · refine congrArg₂ (· - ·)
      (Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun h _ => ?_))) ?_ <;> ring
  · refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun h _ => ?_
    ring

end Consecutive.Rank
