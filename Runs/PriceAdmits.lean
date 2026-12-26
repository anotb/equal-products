module

public import Runs.PriceTrials
public import Runs.GammaCertificate

/-! Select certificate primes only after all other data are fixed.
The projection and the split hold for every chosen reduction. -/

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

variable {Axis : Type} [Fintype Axis] {M : Fin P.σ.n → Axis → ℤ}

abbrev coefficient : 𝓞 K →+* K := algebraMap _ _

abbrev helpersField (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (i : Helpers P) :=
  coefficient ∘ difference r J S i.val

abbrev targetField (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (a : Bool) :=
  coefficient ∘ payload r J S P.star a

theorem admits (g : Stage) (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K))
    (mom : Polar.Moments M)
    (z : P.I × P.Target → Axis → 𝓞 K)
    (expr : ∀ i t j, v i (t,j) = ∑ x, (M j x : 𝓞 K) * z (i,t) x)
    (cert : Certified T S z)
    (A : Finset (Helpers P)) (hA : A.Nonempty) {Ns c : ℝ}
    (tags : SmallTags J Ns A) (hc : g.a * P.σ.beta * P.σ.lam = 100*c)
    (x u : ℝ) :
    g.Admits (stack (helpersField r J S) A 0) (spike (Helpers P) (targetField r J S false))
      x (log (Nat.card (Channels P.σ.n r.b.D))) u (log Ns) (P.σ.n * P.σ.S^5) (c * P.X) := by
  refine ⟨old r J S A, fresh r J S, 1, 1, one_ne_zero, one_ne_zero, ?_, ?_, ?_⟩
  · rw [old, Integral.map_helper, one_smul]
  · rw [fresh, Integral.map_target, one_smul]
  · obtain ⟨e, he⟩ := eventual_trials r g J S mom z expr cert A hA tags hc x u
    refine ⟨e, ((Consecutive.Gamma.frequently_witt K P.s).and_eventually he).mono ?_⟩
    rintro p ⟨⟨hp, ⟨φ⟩⟩, tr⟩
    exact ⟨hp, tr φ⟩

end Readout

end Consecutive.Price
