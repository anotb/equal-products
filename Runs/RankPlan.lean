module

public import Runs.RankMovingCert
public import Runs.RankFibreCert
public import Runs.LabelScheme

/-! The exact tag-reference dimensions used by the readout plan. -/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open Consecutive.Label Consecutive.Fibre Consecutive.Price Consecutive.Price.Readout
open Consecutive.IntegerProxy OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial NumberField

variable {P : ProbeParameters} [Fintype P.Target] [Nonempty P.Target]
    {σ K : Type} [Field K] [Fintype σ] {j J k l : ℕ}

def Moving.plan (K : Type) [Field K] (x : P.I × P.Target → σ → ℤ)
    (u v : σ) (hn : k*l = Nat.card P.Target) (hJ : J+1 ≤ 2*(j+1)) :
    IntegralDims P σ
      (Moving.columns K j J x (grid (a := k*(j+1)) (b := l*(j+1)) (X u) (X v)))
      (k*(j+1)) (l*(j+1)) 2 (Nat.card (P.Target × Fin (side j * side j))) := by
  classical
  rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,Nat.cast_mul,
    Nat.cast_mul,←pow_two]
  rw [Nat.card_eq_fintype_card] at hn
  exact Moving.dims (S := {u,v}) (X := X u) (Y := X v)
    (by rw [vars_X]; simp) (by rw [vars_X]; simp)
    ((Finset.card_insert_le u {v}).trans (by simp)) (Uniform.pair hn hJ)

variable [CharZero K] {q : σ} {B N T L : ℕ} {x : P.I × P.Target → σ → 𝓞 K}
  {M : MvPolynomial σ K} {I : Bool → Finset (σ →₀ ℕ)}

def FibrePair.Model.plan (A : FibrePair.Model q B N T j J L I M x)
    (hB : 0 < B) (hT : 0 < T) (hL : L ≤ N*T) (hl : L = Nat.card P.Target * (j+1))
    (hj : J+1 ≤ 2*(j+1)) :
    IntegralDims P σ A.W L 1 1 (Nat.card (P.Target × Fin (singleSide j))) := by
  rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,Nat.cast_mul]
  rw [Nat.card_eq_fintype_card] at hl
  exact A.dims hB hT hL hl hj

end Consecutive.Rank
