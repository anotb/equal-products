module

public import Runs.RankTagBounds
public import Runs.RankTests

/-!
# Padding target orders

The helper and target formats agree even if only the shorter target
jets enter the price comparison. The projection acts on the order at M.
A robust reader on the full ordinary probe needs no change.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence MatrixApprox Tensor PolyAction
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open Consecutive.Price Consecutive.Price.Placement Consecutive.Label
open MvPolynomial
open scoped Classical Kronecker

variable {N O V R K σ : Type} [Field K]
variable {J n : ℕ} {B Ns : ℝ}

def keepOrders {K : Type} [Zero K] (d : O → Prop) (W : N → Matrix (O × O) (V × V) K) :
    N → Matrix (O × O) (V × V) K :=
  fun i => Matrix.of fun p q => if d p.1 then W i p q else 0

def keepColumns {K : Type} [Zero K] (d : O → Prop) (P : Matrix R O K) : Matrix R O K :=
  Matrix.of fun h o => if d o then P h o else 0

def padded {K : Type} [Zero K] (j : ℕ) (P : Probe N (Mon σ J) V R K) : Probe N (Mon σ J) V R K :=
  fun i o v w h => if o.val.degree ≤ j then P i o v w h else 0

variable [Fintype O] [Fintype V] [Fintype N]

theorem TagBound.keep {W : N → Matrix (O × O) (V × V) K}
    (h : TagBound W n B Ns) (d : O → Prop) :
    TagBound (keepOrders d W) n B Ns := by
  obtain ⟨hp,hw,v,hv,hc,hi⟩ := h
  refine ⟨hp,?_,v,hv,hc,fun i => ?_⟩
  · let a : N × O × O → K := fun p => if d p.2.1 then 1 else 0
    have he : vcat (keepOrders d W) = Matrix.diagonal a * vcat W := by
      ext ⟨i,o,t⟩ z
      by_cases hx : d o <;> simp [vcat,a,keepOrders,hx]
    rw [he]
    exact hw.mul_left _
  · let a : O × O → K := fun p => if d p.1 then 1 else 0
    have he : keepOrders d W i = Matrix.diagonal a * W i := by
      ext ⟨o,t⟩ z
      by_cases hx : d o <;> simp [a,keepOrders,hx]
    rw [he]
    exact (hi i).mul_left _

omit [Fintype N] [Fintype V] in
theorem keep_couple {K : Type} [CommRing K] (d : O → Prop) (W : N → Matrix (O × O) (V × V) K)
    (P : N → Matrix R O K) :
    couple (keepOrders d W) P =
      fun i o v w r => if d o then couple W P i o v w r else 0 := by
  funext i o v w r
  by_cases h : d o <;> simp [h,couple,keepOrders]

omit [Fintype N] [Fintype V] [Fintype O] in
theorem padded_tags [Finite σ] (j J : ℕ) (w : V → MvPolynomial σ K) (x : N → σ → K)
    (r : N → R → MvPolynomial σ K) :
    couple (keepOrders (fun m => m.val.degree ≤ j) (tags J w x))
      (fun i => Matrix.of fun z m => coeff m.val (translate (x i) (r i z))) =
      padded j (jetProbe J x w r) := by
  rw [keep_couple, couple_tags]
  funext i o v v' h
  by_cases ho : o.val.degree ≤ j <;> simp [padded,ho]

omit [Fintype N] [Fintype V] [Fintype O] in
theorem padded_tags_columns [Finite σ] (j J : ℕ) (w : V → MvPolynomial σ K)
    (x : N → σ → K) (r : N → R → MvPolynomial σ K) :
    couple (keepOrders (fun m => m.val.degree ≤ j) (tags J w x))
      (fun i => keepColumns (fun m => m.val.degree ≤ j)
        (Matrix.of fun z m => coeff m.val (translate (x i) (r i z)))) =
      padded j (jetProbe J x w r) := by
  rw [← padded_tags,keep_couple,keep_couple]
  funext i o v v' h
  by_cases hm : o.val.degree ≤ j
  · rw [ite_eq_left hm,ite_eq_left hm]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h' : m.val ≤ o.val
    · simp [keepColumns,(Finsupp.degree_mono h').trans hm]
    · simp [tags,h']
  · simp [hm]

omit [Fintype N] [Fintype V] [Fintype O] in
theorem keep_robust {b W : Type} [Fintype W] [Fintype R] {β : ℝ}
    {D : Matrix (Channels n b × R) (Channels n W × R) K} {π : Matrix b W K}
    {plus : Fin n → Matrix W b K} {P Q : Matrix R O K}
    (rob : Robust β D π plus P Q) (d : O → Prop) :
    Robust β D π plus (keepColumns d P) (keepColumns d Q) := by
  intro g A hA hg
  ext r p
  by_cases he : d p.2
  · simpa only [Matrix.mul_apply, Matrix.kroneckerMap_apply, keepColumns,
      Matrix.of_apply, ite_eq_left he] using
        congrArg (fun M => M r p) (rob g A hA hg)
  · simp [Matrix.mul_apply,Matrix.kroneckerMap_apply,keepColumns,he]

end Consecutive.Rank
