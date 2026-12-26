module

public import Runs.RankCheap

/-!
# The two-site endpoint of the discrepancy argument

A uniform rank saving for the activated error. The same inequality
applies to a target group or a stack of selected helper groups.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence MatrixApprox Tensor
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open Consecutive.Price Consecutive.Price.Placement Consecutive.Label
open Real (log)

variable {F I G N X O α U δ H B V : Type} {n : ℕ}
variable [Field F] [Fintype O] [Fintype V] [Fintype H] [Fintype I] [Fintype X]
    [Fintype B] [Fintype U] [Finite G] [Finite N] [Finite α] [Finite δ]
    [Nonempty X] [Nonempty B] [DecidableEq B]

variable {on : Tag G → Bool} {pick : Tag G → N → I} {m : X → α} {l : X → δ}
  {R : I → Fin n → Matrix X X F} {f : α → Matrix V B F}
  {g : I → Fin n → δ → Matrix V B F} {W : I → Matrix (O × O) (U × U) F}
  {P Q : I → Matrix H O F} {D : Readers n δ B V H F} {π : Matrix B V F}
  {β lam κ k Ns c : ℝ}

theorem cheap_first (price : UpperPrice F) (s : Stage) (x z : ℝ)
    (sc : Scale n β lam κ k) (hc : s.a * β * lam = 100*c)
    (hb : TagBound W n k Ns)
    (hs : HasSplit lam κ k
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j)))
    (hf : ∀ a, π * f a = 1) (hg : ∀ i j e, π * g i j e = 1)
    (hd : ∀ e i, Robust β (D e) π (fun j => g i j (e j)) (P i) (Q i)) :
    price.Cheap (paid s.first n G N X O α U δ H B)
      (runTest (inlet (feedPacket f)) (outlet (readPacket D))
        (rawStack on pick m l R W P) -
        tmul (rawStack on pick m l R W Q) (wire (Channels n B) F))
      (s.first.ref x (n * log (Nat.card X)) z (log Ns) (n * log (Nat.card B)) -
        25 * (c * (n*k))) := by
  rw [test_error sc.hβ hf hg hd]
  refine (cheap_route price s on pick m l P D (saved_cut sc hb hs)).mono ?_
  rw [s.first_ref,budget]
  exact le_of_eq (by linear_combination - (↑n*k/4)*hc)

end Consecutive.Rank
