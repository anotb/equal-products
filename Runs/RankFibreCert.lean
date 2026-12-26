module

public import Runs.RankFibreCouple
public import Runs.DecodeCertified

/-! Passing the compensated ordinary columns to the finite obstruction.
The target and helper rank estimates are simultaneous at each prime. -/

@[expose] public section
noncomputable section

namespace Consecutive.Rank.FibrePair.Model

open Consecutive.Label Consecutive.Fibre Consecutive.Price Consecutive.Price.Readout
open Consecutive.IntegerProxy OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial NumberField

variable {P : ProbeParameters} {σ K : Type} [Field K] {q : σ} {B N T L J j : ℕ}
  {x : P.I × P.Target → σ → 𝓞 K} {M : MvPolynomial σ K}
  {I : Bool → Finset (σ →₀ ℕ)}

def full (A : Model q B N T j J L I M x) :
    Rows P (Decode.Row I) (Mon σ J) (𝓞 K) :=
  fun i a => Matrix.of fun r o =>
    ((N.lcmUpto ^ (J - o.val.degree) : ℕ) : 𝓞 K) * A.S i a r o

theorem full_eq (A : Model q B N T j J L I M x) (i : P.I × P.Target) (a : Bool) :
    (A.full i a).map coefficient = binomialProbe q B N T J J I
      (Decode.multiplier M T J) (coefficient ∘ x i) a := by
  ext r o
  rw [full,Matrix.map_apply,Matrix.of_apply,map_mul,map_natCast,Nat.cast_pow,
    ← scaled_rows]
  exact congrArg ((weight K N J o) * ·) (congrArg (fun Z => Z r o) (A.rows_eq i a))

theorem certified [DecidableEq P.Target] [Fintype σ] [DecidableEq σ]
    (A : Model q B N T j J L I M x) {Axis : Type} {z : P.I × P.Target → Axis → 𝓞 K}
    (h : Certified T A.full z) : Certified T A.S z :=
  h.compensate (fun o => N.lcmUpto^(J-o.val.degree))
    (fun _ => Nat.pow_pos (Nat.lcmUpto_pos _)) (fun _ _ _ _ => rfl)

theorem small [Fintype P.Target] [Nonempty P.Target] [CharZero K] [Fintype σ]
    (A : Model q B N T j J L I M x)
    (hB : 0 < B) (hT : 0 < T) (hL : L ≤ N*T) (hl : L = Fintype.card P.Target * (j+1))
    (hj : J+1 ≤ 2*(j+1)) {S : Finset (Helpers P)}
    (hS : (S.card : ℝ) ≤ Real.exp (101*P.X)) :
    SmallTags A.W ((Fintype.card P.Target:ℝ)*(j/6+1:ℕ)) S :=
  (A.dims hB hT hL hl hj).small hS

end Consecutive.Rank.FibrePair.Model
