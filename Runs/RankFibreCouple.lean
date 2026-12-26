module

public import Runs.RankFibreModel
public import Runs.CRTFibreMatch

/-! The two separately integral registers recover the precise univariate
probe, before and after padding. The ordinary tag matrix is unchanged
over the number field after moving the diagonal back to the probe. -/

@[expose] public section
noncomputable section

namespace Consecutive.Rank.FibrePair.Model

open Consecutive.Label Consecutive.Fibre Consecutive.Price Consecutive.Price.Readout
open Consecutive.IntegerProxy OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial NumberField

variable {P : ProbeParameters} {σ K : Type} [Field K] {q : σ} {B N T L J j : ℕ}
  {x : P.I × P.Target → σ → 𝓞 K} {M : MvPolynomial σ K}
  {I : Bool → Finset (σ →₀ ℕ)} [Fintype σ]

theorem ordinary (A : Model q B N T j J L I M x) (i : P.I) (b : Bool) :
    Integral.probeMap coefficient (Readout.probe A.W A.S i b) =
      couple (columns q B T j J L x i)
        (fun t => binomialProbe q B N T J J I (Decode.multiplier M T J) (coords x i t) b) := by
  rw [Readout.probe, Integral.map_couple]
  change couple (tagsMap A.W coefficient i) (fun t => rowsMap A.S coefficient (i,t) b) = _
  rw [A.tags_eq]
  funext t o u v r
  unfold couple
  refine Finset.sum_congr rfl fun o' _ => ?_
  simp only [A.rows_eq,rowScale,Matrix.of_apply,scale]
  rw [mul_comm (weight ..),mul_assoc,scaled_rows]
  rfl

theorem coupled (A : Model q B N T j J L I M x)
    (i : P.I) (a : Bool) (t : P.Target) (o : Mon σ J) (u v : Fin L) (r : Decode.Row I) :
    coefficient (Readout.probe A.W A.S i a t o u v r) =
      if i = P.star ∧ j < o.val.degree then 0 else
        coupledProbe q B N T J J I M (coords x i t) a u.val v.val r o := by
  change Integral.probeMap coefficient (Readout.probe A.W A.S i a) t o u v r = _
  have he := couple_eq q B N T J L I M (coords x i) a t o u v r
  rw [pieces_rows] at he
  rw [A.ordinary,columns,allTags]
  by_cases h : i = P.star
  · rw [ite_eq_left h, keep_couple]
    by_cases ht : o.val.degree ≤ j
    · simpa [ht,not_lt.mpr ht] using he
    · simp [ht, h,lt_of_not_ge ht]
  · rw [ite_eq_right h,ite_eq_right (fun g => h g.1)]
    exact he

theorem on_fibre {n b m : ℕ} {D Y : MvPolynomial σ ℤ}
    (A : Model q B N T j J L I (multiplier K q B n b m D Y) x) :
    IntegerProbe.Binomial.OnFibre j A.W A.S q B N T n b m D Y x :=
  fun i a t o u v r => A.coupled i a t o u v r

end Consecutive.Rank.FibrePair.Model
