module

public import Runs.PriceArithmetic
public import Runs.TransportReaders
public import Runs.RankScale

/-! Transport matrices and the common reader as inputs to the
rank calculation. The maps used to reduce the integral stacks are the
same as the maps used to reduce the ordinary probes. -/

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

variable {P : ProbeParameters} {K : Type} [Field K] {T : ℕ}
  {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
  {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}

abbrev Helpers (P : ProbeParameters) := {i : P.I // i ≠ P.star}

abbrev Tags (P : ProbeParameters) (O U K : Type) :=
  P.I → P.Target → Matrix (O × O) (U × U) K

abbrev Rows (P : ProbeParameters) (H O K : Type) :=
  P.I × P.Target → Bool → Matrix H O K

variable (r : PrimeTransport.Readers P T v E)

abbrev Cell (O U H : Type) :=
  Integral.Entry P.σ.n P.Target r.b.D O (Box P.s r.b.start) U (Box P.s r.b.hub) H

abbrev Full (O U H : Type) :=
  Block P.σ.n (Helpers P) P.Target r.b.D O (Box P.s r.b.start) U (Box P.s r.b.hub) H

abbrev carrier (i : P.I) (t : P.Target) (j : Fin P.σ.n) := r.A.total i (t,j)

variable {O U H : Type} [Fintype O]

def probe (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (i : P.I) (a : Bool) :=
  Label.couple (J i) (fun t => S (i,t) a)

def payload (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (i : P.I) (a : Bool) :
    Cell r O U H → 𝓞 K :=
  Integral.block r.b.minus r.b.plus (carrier r i) (probe J S i a)

def difference (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (i : P.I) :
    Cell r O U H → 𝓞 K :=
  Integral.block r.b.minus r.b.plus (carrier r i) (probe J S i false - probe J S i true)

theorem difference_eq (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (i : P.I) :
    difference r J S i = payload r J S i false - payload r J S i true :=
  Label.group_sub (fun x => r.b.minus ∘ x) (fun y => r.b.plus ∘ y)
    (fun t => piKronecker (carrier r i t)) (probe J S i false) (probe J S i true)

def old (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (A : Finset (Helpers P)) :
    Full r O U H → 𝓞 K :=
  Integral.helper A (fun i => difference r J S i.val)

def fresh (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) :
    Full r O U H → 𝓞 K :=
  Integral.target (Helpers P) (payload r J S P.star false)

variable {F : Type} [Field F]

def tagsMap (J : Tags P O U (𝓞 K)) (φ : 𝓞 K →+* F) : Tags P O U F :=
  fun i t => (J i t).map φ

def rowsMap (S : Rows P H O (𝓞 K)) (φ : 𝓞 K →+* F) : Rows P H O F :=
  fun t a => (S t a).map φ

def routeMap (φ : 𝓞 K →+* F) (i : P.I) (t : P.Target) (j : Fin P.σ.n) :=
  (carrier r i t j).map φ

theorem old_map (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (A : Finset (Helpers P))
    (φ : 𝓞 K →+* F) :
    φ ∘ old r J S A =
      stack (fun i : Helpers P => coupled r.b.minus r.b.plus (routeMap r φ i.val)
        (tagsMap J φ i.val) (fun t => rowsMap S φ (i.val,t) false - rowsMap S φ (i.val,t) true))
        A 0 := by
  rw [old, Integral.map_helper]
  exact congrArg (fun z => stack z A 0) (funext fun i => Integral.map_difference ..)

theorem fresh_map (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K))
    (φ : 𝓞 K →+* F) :
    φ ∘ fresh r J S =
      spike (Helpers P) (coupled r.b.minus r.b.plus (routeMap r φ P.star)
        (tagsMap J φ P.star) (fun t => rowsMap S φ (P.star,t) false)) := by
  rw [fresh, Integral.map_target, payload, probe, Integral.map_coupled]
  rfl

end Readout

end Consecutive.Price
