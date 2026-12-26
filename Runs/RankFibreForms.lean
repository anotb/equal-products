module

public import Runs.RankColumns
public import Runs.FibreTranslate
public import Runs.DecodeTransfer

/-!
# Splitting one ordinary denominator between two registers

At total order m the ordinary column needs a factor L^m. The two
evaluation vectors use the remaining L^(J-m). This allocation gives
integral matrices individually and recovers exactly the original
coupled probe, with only one payment of L^J.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank.FibrePair

open Consecutive.Label Consecutive.Fibre
open OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial

variable {σ K Λ : Type} [Field K] {q : σ} {B N T L J : ℕ}

/-- The evaluation polynomial in one register. -/
def vec (K : Type) [Field K] (q : σ) (B T L : ℕ) : Fin L → MvPolynomial σ K :=
  fun v => tag K q B T v.val

def vecFamily (K : Type) [Field K] (q : σ)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hL : L ≤ N * T) :
    Family (vec K q B T L) L 1 1 := by
  classical
  refine Family.one (X := X q) (S := {q}) (by simp) (by simp)
    (tagChange K B T L) ?_
  intro i
  rw [tagChange_eval₂ C (X q) hB hN hT hL]
  rw [vec, tag, liftUniv, Polynomial.aeval_def, algebraMap_eq]

def weight (K : Type) [Field K] (N J : ℕ) (o : Mon σ J) : K :=
  (N.lcmUpto : K) ^ (J - o.val.degree)

def pieces (q : σ) (B N T J L : ℕ) (x : Λ → σ → K) :
    Λ → Matrix (Mon σ J × Mon σ J) (Fin L × Fin L) K :=
  fun i => rowScale (fun p => weight K N J p.2) (tags J (vec K q B T L) x i)

def rows (q : σ) (B N T J : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (M : MvPolynomial σ K) (z : σ → K) (t : Bool) :
    Matrix (Decode.Row I) (Mon σ J) K :=
  Matrix.of fun r o => if r.1 = t then
    (N.lcmUpto : K) ^ o.val.degree * coeff o.val
      (translate z (M ^ blockExponent T J t * basisMonomial K q B T r.2.val)) else 0

theorem scaled_rows (q : σ) (B N T J : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (M : MvPolynomial σ K) (z : σ → K) (t : Bool) (r : Decode.Row I) (o : Mon σ J) :
    weight K N J o * rows q B N T J I M z t r o =
      binomialProbe q B N T J J I (Decode.multiplier M T J) z t r o := by
  rw [weight,rows,Matrix.of_apply,binomialProbe,Matrix.of_apply]
  split
  · rw [← mul_assoc,← pow_add,Nat.sub_add_cancel o.le]
    cases t <;> simp [blockExponent,Decode.multiplier]
  · exact mul_zero _

theorem pieces_rows [Finite σ] (q : σ) (B N T J L : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (M : MvPolynomial σ K) (x : Λ → σ → K) (t : Bool) :
    couple (pieces q B N T J L x) (fun i => rows q B N T J I M (x i) t) =
      couple (tags J (vec K q B T L) x)
        (fun i => binomialProbe q B N T J J I (Decode.multiplier M T J) (x i) t) := by
  funext i o v w r
  unfold couple
  refine Finset.sum_congr rfl fun o' _ => ?_
  rw [pieces,rowScale,Matrix.of_apply,mul_comm (weight ..),mul_assoc,scaled_rows]

theorem couple_eq [Finite σ] (q : σ) (B N T J L : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (M : MvPolynomial σ K) (x : Λ → σ → K) (t : Bool)
    (i : Λ) (o : Mon σ J) (v w : Fin L) (r : Decode.Row I) :
    couple (pieces q B N T J L x) (fun i => rows q B N T J I M (x i) t) i o v w r =
      coupledProbe q B N T J J I M (x i) t v.val w.val r o := by
  rw [pieces_rows]
  let p := M ^ blockExponent T J t * basisMonomial K q B T r.2.val
  let y := vec K q B T L
  have he := congrFun (congrFun (congrFun (congrFun (congrFun
    (couple_tags J y x (fun _ (_ : Unit) => p)) i) o) v) w) ()
  simp only [couple, Matrix.of_apply, jetProbe] at he
  rw [coupledProbe,Matrix.of_apply]
  by_cases h : r.1 = t
  · rw [ite_eq_left h,probeEntry]
    have hp : Decode.multiplier M T J t = M ^ blockExponent T J t := by
      cases t <;> simp [blockExponent, Decode.multiplier]
    unfold couple
    simp only [binomialProbe,Matrix.of_apply,ite_eq_left h,hp]
    rw [show M ^ blockExponent T J t * freeProduct K q B T r.2.val v.val w.val =
      y v * y w * p by unfold y p vec freeProduct; ring]
    rw [← he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm .. |>.symm
  · simp [couple, binomialProbe,h]

end Consecutive.Rank.FibrePair
