module

public import Runs.LabelSizes
public import Runs.RankFibreCouple

/-! Equality of the integral and field-valued probes. This checks the
same denominator normalization in geometry and scalar arithmetic. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.Price Consecutive.Price.Readout Consecutive.IntegerProxy
open MvPolynomial NumberField OAI.NumberTheory.Transcendence.PolyAction

variable {K σ U : Type} {P : ProbeParameters} [Field K] [Fintype σ]
  {q : σ} {B N T L j k : ℕ} {M : MvPolynomial σ K}
  {v : σ → ℝ} {Γ g c : ℝ} {I : Bool → Finset (σ →₀ ℕ)}

theorem coupled_model [CharZero K]
    {x : P.I × P.Target → σ → 𝓞 K} (hv : ∀ i, 0 < v i)
    (A : Rank.FibrePair.Model q B N T j k L (Decode.sets hv Γ g c T) M x)
    (hB : 0 < B) (hT : 0 < T)
    (hm : ∀ t, ∀ i ∈ Decode.sets hv Γ g c T t, i q < N*T) :
    Coupled A.W A.S j (Rank.FibrePair.coords x) (Rank.FibrePair.vec K q B T L)
      (Decode.sets hv Γ g c T) (Decode.multiplier M T k)
      (Fibre.rowChange K q B N T k (Decode.sets hv Γ g c T)) := by
  intro i a
  rw [A.ordinary]
  apply congrArg (couple (Rank.FibrePair.columns q B T j k L x i))
  funext t
  exact (Fibre.rowChange_mul_probe hv (Decode.budget Γ g c T)
    (Nat.cast_ne_zero.mpr hB.ne') (Nat.cast_ne_zero.mpr (Nat.factorial_pos N).ne')
    hT hm k k _ _ a).symm

theorem coupled_plain [DecidableEq σ]
    {x : P.I → P.Target → σ → K} {w : U → MvPolynomial σ K}
    {W : Tags P (Mon σ k) U (𝓞 K)}
    {S : Rows P (Decode.Row I) (Mon σ k) (𝓞 K)}
    (hw : tagsMap W coefficient = Rank.allTags P j k w x)
    (hr : ∀ i a, rowsMap S coefficient i a =
      Decode.probe k I (Decode.multiplier M T k) (x i.1 i.2) a) :
    Coupled W S j x w I (Decode.multiplier M T k) 1 := by
  intro i a
  rw [probe,Integral.map_couple]
  change couple (tagsMap W coefficient i) (fun t => rowsMap S coefficient (i,t) a) = _
  simp only [hw,hr,Matrix.one_mul]

end Consecutive.Label
