module

public import Runs.CRTFibreEntries
public import Runs.RankPlan
public import Runs.LabelModels
public import Runs.PriceFee

/-!
# Fixed-length readout plan

This instantiates the one-axis interpolation layout with exactly the
tags and rows used in the joint arithmetic estimates. The observation
bound and all dimension charges refer to this same layout.
-/

@[expose] public section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

open NumberField OAI.NumberTheory.Transcendence.Arith
open Consecutive.IntegerProxy Consecutive.Price
namespace Binomial
variable {σ K : Type} [Field K] [NumberField K] [Fintype σ] [DecidableEq σ]
variable {P : ProbeParameters} [Fintype P.Target] [DecidableEq P.Target] [Nonempty P.Target]
variable {T J j B N : ℕ} {q : σ} {v : σ → ℝ} {Γ g c β ρ δ : ℝ}
variable {x : P.I × P.Target → σ → 𝓞 K}
variable {z : P.I × P.Target → Option σ → 𝓞 K}
variable {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ}
variable {M : MvPolynomial σ K} {a : ℝ} {d : ℤ}

def axis (q : σ) : Label.Axis σ {z : σ // z ≠ q} where
  i := q
  e := Function.Embedding.subtype _
  hi := by
    rintro ⟨z,h⟩
    exact z.property h
  cover u := by
    by_cases h : u = q
    · exact Or.inl h
    · exact Or.inr ⟨⟨u,h⟩,rfl⟩

abbrev width (Λ : Type) [Fintype Λ] (j : ℕ) := Fintype.card Λ * (j+1)

def channelCost (q : σ) (c ρ δ : ℝ) :=
  Label.basisCost {z : σ // z ≠ q} c ρ δ 1

open scoped Classical
/-- Assemble the exact parameters and both readout bounds into the
object ruled out by the eventual obstruction. -/
theorem plan_of_axis {Z : Type} [Fintype Z] (ax : Label.Axis σ Z)
    (pl : Decode.Plan Γ g c β ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (hv' : ∀ i, v i ≤ 1)
    (hT : 1 ≤ ρ*T) (hJ : J = ⌊ρ*T⌋₊) (hj : j = J/2)
    (hd : 0 < δ) (hi : δ ≤ Fintype.card P.Target * v ax.i)
    (he : ∀ t, δ ≤ v (ax.e t))
    (hb : Fintype.card P.Target * v ax.i ≤ β)
    (hx : ∀ i, Function.Injective (fun l => x (i,l) ax.i))
    (hB : 0 < B) (hL : width P.Target j ≤ N*T)
    (hm : ∀ t, ∀ e ∈ Decode.sets hv Γ g c T t, e ax.i < N*T)
    (A : Rank.FibrePair.Model ax.i B N T j J (width P.Target j)
      (Decode.sets hv Γ g c T) M x)
    (hc : Readout.Certified T A.S z)
    (hs : Readout.Matches P T E primes A.W A.S)
    (hp : Readout.Entries T A.W A.S a d)
    (hn : Numeric.channelFloor P.σ.S (log 18) (Label.basisCost Z c ρ δ 1) ≤ P.σ.n)
    (h₁ : Nat.card (Mon σ J) ≤ T^(2*Fintype.card σ))
    (h₂ : Nat.card (Fin (width P.Target j)) ≤ T^3)
    (h₃ : Nat.card (Row (Decode.sets hv Γ g c T)) ≤ T^(2*Fintype.card σ+1)) :
    Nonempty (Readout.Plan P T z E primes (2*Fintype.card σ) 3 (2*Fintype.card σ+1)) := by
  have ht : 0 < T := Nat.pos_of_ne_zero (fun e => by norm_num [e] at hT)
  have hpan : ∀ i, ax.Panel (Rank.FibrePair.coords x i) (Fintype.card P.Target) := by
    intro i
    apply Label.Axis.Panel.of_inj
    exact fun _ _ h => hx i (Subtype.ext h)
  obtain ⟨Q,hQ⟩ := ax.supply (K := K) (P := P) (m := Fintype.card P.Target) (M := M)
    (W := A.W) (S := A.S) (B := B) (N := N) (T := T) (k := J) (j := j)
    (x := Rank.FibrePair.coords (P := P) x) pl hΓ hv hv' hT hJ hj hd hi
    he hb hpan hB hL hm (Label.coupled_model (Γ := Γ) (g := g) (c := c) hv A hB ht hm)
  have hr : 0 < Label.radix c ρ δ := Label.radix_pos pl hd
  have : NeZero (Label.radix c ρ δ) := ⟨hr.ne'⟩
  have : NeZero (Label.radix c ρ δ * (j+1)) := ⟨by positivity⟩
  have : NeZero (width P.Target j) := ⟨by unfold width; positivity⟩
  have : NeZero (3 * width P.Target j) := ⟨by unfold width; positivity⟩
  have hdim : width P.Target j = Nat.card P.Target * (j+1) := by
    rw [Nat.card_eq_fintype_card]
  have hcharge := Label.single_cost (N := P.Target) j Nat.card_eq_fintype_card.symm
  have hbasis := Label.basis_charge Z c ρ δ 1 j
  have hfee := Numeric.channel_floor (c:=log 18) (f:=Label.basisCost Z c ρ δ 1) P.σ hn
  have hplan := A.plan hB ht hL hdim (by omega)
  have : NeZero (Label.singleSide j) := ⟨Nat.succ_ne_zero _⟩
  exact ⟨Readout.Plan.mk σ (Fin (width P.Target j))
    (Row (Decode.sets hv Γ g c T)) J A.W A.S hc (width P.Target j) 1 1
    (Fin (Label.singleSide j)) (Label.Rest Z j) (Fin (3 * width P.Target j))
    (Label.FibreCount Z c ρ δ 1 j)
    hplan Q hQ (log 18) (Label.basisCost Z c ρ δ 1) hcharge hbasis hfee hs a d hp h₁ h₂ h₃⟩

end Binomial

end Consecutive.IntegerProbe
