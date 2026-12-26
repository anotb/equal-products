module

public import Runs.PriceSupply
public import Runs.GammaLocal

/-! A family of local congruence witnesses gives the single global
modulus required by the price comparison. Several places over one
rational prime may use different helper groups. -/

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

def modulus (P : ProbeParameters) (T : ℕ) (primes : Finset ℕ) : ℤ :=
  ∏ p ∈ primes, (p : ℤ)^(P.prec T)

def delta (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) (i : P.I) :=
  probe J S i false - probe J S i true

/-- A congruence of the coupled ordinary column arrays, including
an optional change of Taylor base. -/
def Matches (P : ProbeParameters) (T : ℕ)
    (E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop) (primes : Finset ℕ)
    (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) : Prop :=
  ∀ p ∈ primes, ∀ w : PPlace K p, ∃ i : Helpers P,
    (∀ a b, E i.val (P.prec T) a b → w.val.abv ((b : K) - a) ≤ w.val.abv ((p : K)^(P.prec T))) ∧
    ∃ A : P.Target → O → O → K, ∀ j o u u' h,
      w.val.abv ((delta J S P.star j o u u' h : K) -
        Integral.applyCols A (Integral.probeMap coefficient (delta J S i.val)) j o u u' h)
      ≤ w.val.abv ((p : K)^(P.prec T))

omit [Finite P.I] [Fintype U] [Fintype H] [DecidableEq O] [NumberField K] [Fintype P.Target] [DecidableEq P.Target] in
theorem target_diff (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K)) :
    targetField r J S false - targetField r J S true =
      coefficient ∘ difference r J S P.star := by
  rw [difference_eq]
  funext x
  exact (map_sub coefficient _ _).symm

omit [Finite P.I] [Fintype U] [Fintype H] [DecidableEq O] in
theorem global_match {primes : Finset ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    {J : Tags P O U (𝓞 K)} {S : Rows P H O (𝓞 K)}
    (h : Matches P T E primes J S) :
    ∀ w : FinPlace K, w.abv (modulus P T primes) < 1 →
      ∃ i A, ∀ z, w.abv ((targetField r J S false - targetField r J S true) z -
        columns A (helpersField r J S i) z) ≤ w.abv (modulus P T primes) := by
  rw [target_diff]
  refine Gamma.local_test (K := K) (b := P.prec T) (P := fun w ρ =>
    ∃ i A, ∀ z, w.abv ((coefficient ∘ difference r J S P.star) z -
      columns A (helpersField r J S i) z) ≤ ρ) hp ?_
  intro p hpr w
  obtain ⟨i, hi, A, hA⟩ := h p hpr w
  refine ⟨i, Integral.blockColumns A, ?_⟩
  have ht : (((p : ℤ)^(P.prec T) : ℤ) : K) = (p : K)^(P.prec T) := by simp
  rw [← ht]
  refine Integral.transfer_columns w.val _ r.b.minus r.b.plus
    (carrier r P.star) (carrier r i.val) (delta J S P.star) (delta J S i.val) A ?_ ?_
  · intro t j x y
    rw [ht]
    exact hi _ _ (r.cong i.val i.property (t,j) x y)
  · rw [ht]
    exact hA

end Readout

end Consecutive.Price
