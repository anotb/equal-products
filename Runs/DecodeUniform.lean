module

public import Runs.TransportPlan
public import Runs.PriceFee
public import Runs.LabelRates
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Choosing the same transport scale for every permitted axis type

The ordinary digit lengths may vary. Their total number is bounded by
an integer chosen beforehand. Both the number of channels and the
geometric cost bounds can be chosen uniformly at that stage.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open Consecutive.IntegerProxy.PrimeTransport
open Consecutive.Price OAI.NumberTheory.ABC Real Filter

/-- One fee bound for all the possible numbers of untagged variables. -/
def feeCut (S cost ρ δ : ℝ) (d : ℕ) : ℕ :=
  (Finset.range (d+1)).sup (fun i =>
    Numeric.channelFloor S (log 18) (Label.basisCost (Fin i) cost ρ δ 1))

theorem feeCut_le {σ : Scale} {cost ρ δ : ℝ} {d : ℕ}
    (h : feeCut σ.S cost ρ δ d ≤ σ.n) (Z : Type) (hz : Nat.card Z ≤ d) :
    Numeric.channelFloor σ.S (log 18) (Label.basisCost Z cost ρ δ 1) ≤ σ.n := by
  have he : Label.basisCost Z cost ρ δ 1 =
      Label.basisCost (Fin (Nat.card Z)) cost ρ δ 1 := by
    rw [Label.basisCost,Label.basisCost,toll,toll,Nat.card_fin]
  rw [he]
  exact le_trans (Finset.le_sup (s := Finset.range (d+1))
    (f := fun i => Numeric.channelFloor σ.S (log 18) (Label.basisCost (Fin i) cost ρ δ 1))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hz))) h

/-- The common scale and channel count. Its sign matrix is chosen only
after the coordinate type has been specified. -/
structure Uniform (s d : ℕ) (S K cost ρ δ C ζ : ℝ) where
  scale : Scale
  level : scale.S = S
  axes : d ≤ scale.n
  digit : exp K ≤ scale.n
  fee : feeCut scale.S cost ρ δ d ≤ scale.n
  degree : C ≤ scale.Cstar
  radius : scale.rho ≤ ρ/2
  saving : scale.zeta ≤ ζ
  choice (Axis : Type) [Fintype Axis] (h : Fintype.card Axis ≤ d) :
    ∃ R : Tuning Axis, R.σ = scale ∧ R.s = s ∧ R.K = K

variable {s d : ℕ} {S K c ρ δ C ζ : ℝ}

namespace Uniform

theorem choose (s : ℕ) (hs : 10^6 ≤ s)
    (hρ : 0 < ρ) (hζ : 0 < ζ) (C : ℝ) :
    ∀ᶠ S : ℝ in atTop, ∀ᶠ K : ℝ in atTop,
      ∀ (d n₀ : ℕ) (c δ : ℝ), ∃ u : Uniform s d S K c ρ δ C ζ, n₀ ≤ u.scale.n := by
  have hsizing : ∀ᶠ S : ℝ in atTop, C ≤ S^2 ∧ 1/S^3 ≤ ρ/2 ∧ 1/S ≤ ζ := by
    have hp : 0 < ρ/2 := by positivity
    scl only [hp,hζ]
  filter_upwards [hsizing,eventually_ge_atTop (10^10:ℝ),eventually_ge_atTop (s:ℝ)]
    with S hx hS hs'
  filter_upwards [eventually_ge_atTop (exp (exp (exp S)))] with K hk
  intro d n₀ c δ
  let Q := 2 ^ (1 + n₀ + d + feeCut S c ρ δ d + ⌈exp K⌉₊)
  have hQ : 1 + n₀ + d + feeCut S c ρ δ d + ⌈exp K⌉₊ < Q := Nat.lt_two_pow_self
  have h : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) _
  have hr : exp K ≤ (↑(Q^2) : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (show ⌈exp K⌉₊ ≤ Q^2 by omega))
  let σ : Scale := ⟨S,hS,Q^2,by omega⟩
  refine ⟨⟨σ,rfl,show d ≤ Q^2 by omega,hr,show feeCut S c ρ δ d ≤ Q^2 by omega,
    hx.1,hx.2.1,hx.2.2,?_⟩,show n₀ ≤ Q^2 by omega⟩
  intro Axis _ hd
  obtain ⟨M,hM,mom⟩ := Polar.signs Q (by omega) ⟨_,rfl⟩ Axis (Q^2)
    (by omega) (dvd_refl _)
  exact ⟨⟨σ,s,hs,hs',K,hk,hr,M,hM,mom⟩,rfl,rfl,rfl⟩

end Uniform
end Consecutive.Decode
