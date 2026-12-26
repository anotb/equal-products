module

public import Runs.RankSelect
public import Runs.PriceSecond

/-!
# The target and helper bounds for the two-tests interface

The reduction map and denominator-clearing scalars enter only through
the two input equalities. Either scalar may vanish in the residue field.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence MatrixApprox Tensor
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open Consecutive.Price Consecutive.Price.Placement Consecutive.Label
open Real (log)

variable {F G N X O α U δ H B V : Type} {n : ℕ}
variable [Field F] [Fintype O] [Fintype V] [Fintype H] [Fintype X] [Fintype B]
    [Fintype U] [Finite G] [Fintype N] [Finite α] [Finite δ]
    [Nonempty X] [Nonempty B] [DecidableEq B]
variable {m : X → α} {l : X → δ} {f : α → Matrix V B F}
    {D : Readers n δ B V H F} {π : Matrix B V F}
    {β lam κ k Ns c : ℝ}

theorem log_channels (n : ℕ) (A : Type) [Fintype A] :
    log (Nat.card (Channels n A)) = n * log (Nat.card A) := by
  simp only [Channels, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow]

theorem test_target (price : UpperPrice F) (s : Stage) (x z : ℝ)
    {R : N → Fin n → Matrix X X F} {g : N → Fin n → δ → Matrix V B F}
    {W : N → Matrix (O × O) (U × U) F} {P : N → Matrix H O F}
    {Z : Block n G N X O α U δ H → F} {a : F}
    (hZ : Z = a • spike G (coupled m l R W P))
    (sc : Scale n β lam κ k) (hc : s.a * β * lam = 100*c)
    (hb : TagBound W n k Ns)
    (hs : HasSplit lam κ k
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j)))
    (hf : ∀ a, π * f a = 1) (hg : ∀ i j e, π * g i j e = 1)
    (hd : ∀ e i, Robust β (D e) π (fun j => g i j (e j)) (P i) (P i)) :
    price.Cheap (paid s.first n G N X O α U δ H B)
      (runTest (inlet (feedPacket f)) (outlet (readPacket D)) Z -
        tmul Z (wire (Channels n B) F))
      (s.first.ref x (log (Nat.card (Channels n X))) z (log Ns)
        (log (Nat.card (Channels n B))) - 25 * (c * (n*k))) := by
  rw [hZ,target_eq,scale_raw,log_channels,log_channels]
  exact cheap_first price s x z sc hc hb hs hf hg (fun e i => scale_robust (hd e i) a)

theorem test_helpers [DecidableEq G]
    (price : UpperPrice F) (s : Stage) (x z : ℝ)
    {R : G → N → Fin n → Matrix X X F} {g : G → N → Fin n → δ → Matrix V B F}
    {W : G → N → Matrix (O × O) (U × U) F} {P : G → N → Matrix H O F}
    {Y : Block n G N X O α U δ H → F} {a : F} {S : Finset G} (hne : S.Nonempty)
    (hY : Y = a • stack (fun i => coupled m l (R i) (W i) (P i)) S 0)
    (sc : Scale n β lam κ k) (hc : s.a * β * lam = 100*c)
    (hb : TagBound (chosen S W) n k Ns)
    (hs : HasSplit lam κ k
      (fun i j => Transport.discrepancy (f ∘ m)
        (chosen S g i j ∘ l) (chosen S R i j)))
    (hf : ∀ a, π * f a = 1) (hg : ∀ i v j e, π * g i v j e = 1)
    (hd : ∀ e i v, Robust β (D e) π (fun j => g i v j (e j)) (P i v) 0) :
    price.Cheap (paid s.first n G N X O α U δ H B)
      (runTest (inlet (feedPacket f)) (outlet (readPacket D)) Y)
      (s.first.ref x (log (Nat.card (Channels n X))) z (log Ns)
        (log (Nat.card (Channels n B))) - 25 * (c * (n*k))) := by
  rw [hY, helper_eq hne, scale_raw, log_channels, log_channels]
  have h := cheap_first (on := isGroup S) (pick := pickGroup hne)
    (P := a • chosen S P) (Q := 0) (D := D)
    price s x z sc hc hb hs hf (fun i j e => hg ..)
    (fun e i => by simpa [chosen] using scale_robust (hd e i.1.val i.2) a)
  rw [raw_zero] at h
  have hz : tmul (0 : Block n G N X O α U δ H → F) (wire (Channels n B) F) = 0 := by
    ext
    simp
  rwa [hz, sub_zero] at h

end Consecutive.Rank
