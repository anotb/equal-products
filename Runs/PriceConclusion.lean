module

public import Runs.PriceImpossible
public import Runs.LabelReadout
public import Runs.RankReduce

/-! Finite incompatibility of a simultaneous certificate, transport
and geometric readout. The inputs are the probe
arrays and sizes, with no price or rank inequality as an input. -/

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
variable {U H : Type} [Fintype U] [Fintype H]
    [Finite P.I] [Fintype P.Target] [DecidableEq P.Target]

open OAI.NumberTheory.Transcendence.PolyAction
open scoped Classical

variable {Axis σ C F J Y : Type} [Fintype Axis] [Finite σ] {M : Fin P.σ.n → Axis → ℤ}
  [Fintype C] [Nonempty C] [Fintype F] [Nonempty F] [Fintype J] [Nonempty J]
  [Finite Y] [Nonempty Y] [Nonempty P.Target] {a b u k : ℕ}

theorem incompatible
    (W : Tags P (Mon σ k) U (𝓞 K)) (S : Rows P H (Mon σ k) (𝓞 K))
    (mom : Polar.Moments M)
    (z : P.I × P.Target → Axis → 𝓞 K)
    (expr : ∀ i t j, v i (t,j) = ∑ x, (M j x : 𝓞 K) * z (i,t) x)
    (cert : Certified T S z) (i₀ : Helpers P)
    (dims : Rank.IntegralDims P σ W a b u (Nat.card (P.Target × J)))
    {c f : ℝ} (Q : Label.Supply C F U H K)
    (read : Label.Accept W S Q J Y)
    (hc : log (Nat.card C) ≤ log (Nat.card (P.Target × J)) + c)
    (hf : log (Nat.card F) ≤ log (Nat.card Y) + f)
    (hfee : Label.fee (Numeric.scene P.σ) c f ≤ P.σ.n)
    {primes : Finset ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    (mass : exp (500 * P.X) * weight P T ≤ (P.prec T : ℝ) * ∑ p ∈ primes, log p)
    (matchCols : Matches P T E primes W S)
    {x : ℝ} {d : ℤ} (bud : Entries T W S x d)
    (size : Numeric.Adequate P T (Nat.card (Full r (Mon σ k) U H))) :
    False := by
  apply impossible r J Y W S mom z expr cert i₀ _ (Label.fee_nonneg ..) hfee _
    hp mass matchCols bud size
  · intro A hA
    refine .of_forall fun p _ red => ?_
    exact ⟨dims.target red, dims.helpers red A hA⟩
  · obtain ⟨-, hg, -, ht, he, -⟩ := Numeric.geom P.σ
    exact fun p => geometric r p (Numeric.scene P.σ) W S Q Q
      (zero_lt_one.trans_le hg) ht he hc hf read.hz read.hz₀ read.hs read.hs₀

end Readout

end Consecutive.Price
