module

public import Runs.LabelPanels

/-! Weighted-degree specializations of the two geometric estimates. -/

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

variable {K σ Z : Type} {P : ProbeParameters}
  [Field K] [CharZero K] [Fintype σ] [DecidableEq σ] [Fintype Z]
  [DecidableEq P.Target] {j k T m n B N : ℕ}
  {M : MvPolynomial σ K} {x : P.I → P.Target → σ → K}
  {v : σ → ℝ} {Γ g c β ρ δ : ℝ}

theorem Pair.supply (p : Pair σ Z)
    (plan : Decode.Plan Γ g c β ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (hv' : ∀ i, v i ≤ 1)
    (hT : 1 ≤ ρ*T) (hK : k = ⌊ρ*T⌋₊) (hj : j = k/2)
    (hd : 0 < δ) (hi : δ ≤ m * v p.i) (hy : δ ≤ n * v p.j)
    (he : ∀ z, δ ≤ v (p.e z)) (hb : m * v p.i + n * v p.j ≤ β)
    (hx : ∀ i, p.Panel (x i) m n)
    {W : Tags P (Mon σ k) (Box (m*(j+1)) (n*(j+1))) (𝓞 K)}
    {S : Rows P (Decode.Row (Decode.sets hv Γ g c T)) (Mon σ k) (𝓞 K)}
    (hC : Coupled W S j x (grid (X p.i) (X p.j)) (Decode.sets hv Γ g c T)
      (Decode.multiplier M T k) 1) :
    ∃ Q : Supply (Fin (nPair m n j)) (FibreCount Z c ρ δ (radix c ρ δ) j)
      (Box (m*(j+1)) (n*(j+1))) (Decode.Row (Decode.sets hv Γ g c T)) K,
      Accept W S Q (Fin (side j * side j)) (Rest Z j) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h,hd.not_ge] at hi)
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h,hd.not_ge] at hy)
  have hk : j = ⌊ρ*T⌋₊ / 2 := by rw [hj, hK]
  have hle : j ≤ k := by omega
  refine p.accept (by positivity) (by positivity) hC ?_
    (fun i => (hx i).inj) (fun i => ((hx i).separated hv).mono hb) hv'
    (covers_short plan hv hT hK hle)
    (row_rate plan hΓ hv hd hk _ hi) (row_rate plan hΓ hv hd hk _ hy)
    (other_rate plan hΓ hv hd hk p.e he) hle
  intro i
  obtain ⟨d,f,h₁,h₂,hd',hf⟩ := (hx i).support
  exact ⟨d,f,h₁,h₂,Nat.mul_le_mul_right _ hd',Nat.mul_le_mul_right _ hf⟩

theorem Axis.supply (p : Axis σ Z)
    (plan : Decode.Plan Γ g c β ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (hv' : ∀ i, v i ≤ 1)
    (hT : 1 ≤ ρ*T) (hK : k = ⌊ρ*T⌋₊) (hj : j = k/2)
    (hd : 0 < δ) (hi : δ ≤ m * v p.i) (he : ∀ z, δ ≤ v (p.e z))
    (hb : m * v p.i ≤ β) (hx : ∀ i, p.Panel (x i) m)
    (hB : 0 < B) (hL : m*(j+1) ≤ N*T)
    (hm : ∀ t, ∀ e ∈ Decode.sets hv Γ g c T t, e p.i < N*T)
    {W : Tags P (Mon σ k) (Fin (m*(j+1))) (𝓞 K)}
    {S : Rows P (Decode.Row (Decode.sets hv Γ g c T)) (Mon σ k) (𝓞 K)}
    (hC : Coupled W S j x (Rank.FibrePair.vec K p.i B T (m*(j+1)))
      (Decode.sets hv Γ g c T) (Decode.multiplier M T k)
      (Fibre.rowChange K p.i B N T k (Decode.sets hv Γ g c T))) :
    ∃ Q : Supply (Fin (3*(m*(j+1)))) (FibreCount Z c ρ δ 1 j)
      (Fin (m*(j+1))) (Decode.Row (Decode.sets hv Γ g c T)) K,
      Accept W S Q (Fin (singleSide j)) (Rest Z j) := by
  have hm' : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h,hd.not_ge] at hi)
  have hT' : 0 < T := Nat.pos_of_ne_zero (fun h => by norm_num [h] at hT)
  have hk : j = ⌊ρ*T⌋₊ / 2 := by rw [hj, hK]
  have hle : j ≤ k := by omega
  refine p.accept (Nat.cast_ne_zero.mpr hB.ne') (Nat.cast_ne_zero.mpr (Nat.factorial_pos N).ne')
    hT' hL (by positivity) hC ?_ (fun i => (hx i).inj)
    (fun i => ((hx i).separated hv).mono hb) hv'
    (covers_short plan hv hT hK hle) hm (row_rate plan hΓ hv hd hk _ hi)
    (other_rate plan hΓ hv hd hk p.e he) hle
  intro i
  obtain ⟨d,h₁,hd'⟩ := (hx i).support
  exact ⟨d,h₁,Nat.mul_le_mul_right _ hd'⟩

end Consecutive.Label
