module

public import Runs.PriceAdmits
public import Runs.LabelIntegral

/-! Apply the geometric estimates to an integral transport readout.
The two old and new stacks use the very same helper and target groups
as in the local comparison. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Transport (Box)
open OAI.NumberTheory.Transcendence.MatrixApprox
open Consecutive.Rank Consecutive.Decode
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open Filter

attribute [local instance] s_ne_zero

namespace Readout

variable {P : ProbeParameters} {K : Type} [Field K] [NumberField K] {T : ℕ}
  {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
  {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}
variable (r : PrimeTransport.Readers P T v E)
variable {O U H : Type} [Fintype O] [DecidableEq O] [Fintype U] [Fintype H]
    [Finite P.I] [Fintype P.Target] [DecidableEq P.Target]

open Label

variable {C F J Y : Type} [Fintype C] [Nonempty C] [Fintype F] [Nonempty F]
  [Fintype J] [Nonempty J] [Finite Y] [Nonempty Y] [Nonempty P.Target]

omit [NumberField K] [Finite P.I] [Fintype P.Target] [DecidableEq P.Target] [Nonempty P.Target] in
theorem minus_size :
    log (Nat.card (Channels P.σ.n (Box P.s r.b.start))) ≤ P.X := by
  rw [log_channels, Nat.card_eq_fintype_card]
  exact mul_le_mul_of_nonneg_left r.b.size_minus (Nat.cast_nonneg _)

omit [NumberField K] [Finite P.I] [Fintype P.Target] [DecidableEq P.Target] [Nonempty P.Target] in
theorem plus_size :
    log (Nat.card (Channels P.σ.n (Box P.s r.b.hub))) ≤ P.σ.cmask * P.X := by
  rw [log_channels, Nat.card_eq_fintype_card, ProbeParameters.X, mul_left_comm]
  exact mul_le_mul_of_nonneg_left r.b.size_plus (Nat.cast_nonneg _)

def aux (W : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (i : Helpers P) :=
  probe W S i.val false - probe W S i.val true

omit [DecidableEq O] [DecidableEq P.Target] in
theorem geometric (p : ColdPrice K) (g : Stage)
    (W : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K))
    (Q Q₀ : Supply C F U H K) {c f : ℝ}
    (hG : 0 < g.G) (ht : g.t^2 ≤ 1) (hg : g.G/2 = P.σ.cmask)
    (hc : log (Nat.card C) ≤ log (Nat.card (P.Target × J)) + c)
    (hf : log (Nat.card F) ≤ log (Nat.card Y) + f)
    (hz : ∀ i, Q.spans (Integral.probeMap coefficient (aux W S i)))
    (hz₀ : Q₀.spans (Integral.probeMap coefficient (probe W S P.star false)))
    (hs : ∀ i, ∃ L : Reader P.Target J Y O U H K,
      L.good (Integral.probeMap coefficient (aux W S i)))
    (hs₀ : ∃ L : Reader P.Target J Y O U H K,
      L.good (Integral.probeMap coefficient (probe W S P.star false))) :
    Five p g (helpersField r W S) (targetField r W S false) (P.Target × J) Y P.X
      (fee g c f) := by
  have hX : 0 ≤ P.X := by unfold ProbeParameters.X Scale.B; positivity
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := fun _ _ h => Subtype.ext h
  exact integral_bounds coefficient hinj p g Q Q₀ r.b.minus r.b.plus
    (fun i : Helpers P => carrier r i.val) (carrier r P.star)
    (aux W S) (probe W S P.star false) hG ht hX (minus_size r)
    (hg.symm ▸ plus_size r) hc hf r.b.minus_even r.b.plus_even
    (fun i t j => r.A.det_ne i.val (t,j)) (fun t j => r.A.det_ne P.star (t,j))
    hz hz₀ hs hs₀

end Readout

end Consecutive.Price
