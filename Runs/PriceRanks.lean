module

public import Runs.PriceObstruction
public import Runs.RankTests

/-! The low-rank certificates at the collapsed endpoint supply a
full arithmetic recovery trial. A single decoder is used on the entire
selected helper stack and the target stack. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.Transcendence.MatrixApprox
open Consecutive.Label Consecutive.Rank

variable {K G N X O α U δ H B V : Type} {n p : ℕ} [Field K] [NumberField K] [Fact p.Prime]
variable [Fintype O] [Fintype V] [Fintype H] [Fintype X] [Fintype B]
    [Fintype U] [Finite G] [Fintype N] [Finite α] [Finite δ]
    [Nonempty X] [Nonempty B] [DecidableEq B] [DecidableEq G]

variable {m : X → α} {l : X → δ} {f : α → Matrix V B (ZMod p)}
    {D : Readers n δ B V H (ZMod p)} {π : Matrix B V (ZMod p)}
    {β lam κ k Ns c : ℝ}

def Trial.of_tests (s : Stage) (x z σ : ℝ)
    (red : 𝓞 K →+* ZMod p) (Y Z : Block n G N X O α U δ H → 𝓞 K)
    {R : N → Fin n → Matrix X X (ZMod p)} {g : N → Fin n → δ → Matrix V B (ZMod p)}
    {W : N → Matrix (O × O) (U × U) (ZMod p)} {P : N → Matrix H O (ZMod p)}
    {R' : G → N → Fin n → Matrix X X (ZMod p)}
    {g' : G → N → Fin n → δ → Matrix V B (ZMod p)}
    {W' : G → N → Matrix (O × O) (U × U) (ZMod p)}
    {P' : G → N → Matrix H O (ZMod p)} {a b : ZMod p}
    {S : Finset G} (hne : S.Nonempty)
    (hY : red ∘ Y = a • stack (fun i => coupled m l (R' i) (W' i) (P' i)) S 0)
    (hZ : red ∘ Z = b • spike G (coupled m l R W P))
    (sc : Rank.Scale n β lam κ k) (hc : s.a * β * lam = 100*c)
    (hb : TagBound W n k Ns) (hb' : TagBound (chosen S W') n k Ns)
    (hs : HasSplit lam κ k
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j)))
    (hs' : HasSplit lam κ k
      (fun i j => Transport.discrepancy (f ∘ m)
        (chosen S g' i j ∘ l) (chosen S R' i j)))
    (hf : ∀ a, π * f a = 1) (hg : ∀ i j e, π * g i j e = 1)
    (hg' : ∀ i v j e, π * g' i v j e = 1)
    (hd : ∀ e i, Robust β (D e) π (fun j => g i j (e j)) (P i) (P i))
    (hd' : ∀ e i v, Robust β (D e) π (fun j => g' i v j (e j)) (P' i v) 0)
    (haspect : n * log (Nat.card V) ≤ n * log (Nat.card B) + σ) :
    Trial s Y Z x (log (Nat.card (Channels n X))) z (log Ns) σ (c * (n*k)) p where
  red := red
  F := Channels n B
  W := Channels n V
  f := feedPacket f
  d := readPacket D
  aspect := by rwa [log_channels, log_channels]
  old Q := test_helpers Q s x z hne hY sc hc hb' hs' hf hg' hd'
  fresh Q := test_target Q s x z hZ sc hc hb hs hf hg hd

end Consecutive.Price
