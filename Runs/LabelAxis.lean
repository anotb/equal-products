module

public import Runs.LabelTest
public import Runs.RankFibreForms

/-! Both coupled binomial tags at the moving-coordinate endpoint. -/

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
  [DecidableEq P.Target] {j k B N T L a l : ℕ}
  {I : Bool → Finset (σ →₀ ℕ)} {M : MvPolynomial σ K}
  {x : P.I → P.Target → σ → K}
  {W : Tags P (Mon σ k) (Fin L) (𝓞 K)}
  {S : Rows P (Decode.Row I) (Mon σ k) (𝓞 K)} {v : σ → ℝ} {b : ℝ}

/- The degree constraint for a changed tag only needs to hold in the
coefficient field. No estimate of the inverse matrix is used. -/
omit [Fintype σ] [DecidableEq σ] [CharZero K] in
theorem vec_eq (i : σ) (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hL : L ≤ N*T) :
    Rank.FibrePair.vec K i B T L =
      extend (Fibre.tagChange K B T L) (fun r => X i ^ r.val) := by
  funext r
  unfold Rank.FibrePair.vec extend
  rw [Fibre.tagChange_eval₂ C (X i) hB hN hT hL]
  rw [Fibre.tag,Fibre.liftUniv,Polynomial.aeval_def,MvPolynomial.algebraMap_eq]

theorem Axis.accept (p : Axis σ Z)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hL : L ≤ N*T) (hLpos : 0 < L)
    (hC : Coupled W S j x (Rank.FibrePair.vec K p.i B T L) I
      (Decode.multiplier M T k) (Fibre.rowChange K p.i B N T k I))
    (hgrid : ∀ i, ∃ d : Finset K, (∀ t, x i t p.i ∈ d) ∧ d.card * (j+1) ≤ L)
    (hinj : ∀ i, Function.Injective (fun t => x i t p.i))
    (hx : ∀ i, Decode.Separated (x i) v b) (hv : ∀ t, v t ≤ 1)
    (hcov : Decode.Covers (I false) v (Decode.selectorCost b j))
    (hm : ∀ t, ∀ m ∈ I t, m p.i < N*T)
    (ha : ∀ r : Decode.Row I, r.2.val p.i < a*L)
    (hl : ∀ r : Decode.Row I, ∀ z, r.2.val (p.e z) < l)
    (hj : j ≤ k) :
    ∃ Q : Supply (Fin (3*L)) (Fibres Bool Z a 1 l) (Fin L) (Decode.Row I) K,
      Accept W S Q (Fin (singleSide j)) (Rest Z j) := by
  rw [vec_eq _ hB hN hT hL] at hC
  let D := Fibre.tagChange K B T L
  let E : Matrix (Fin L) (Fin L) K := D⁻¹
  let G := Fibre.rowChange K p.i B N T k I
  let d := fun (i : Fin (3*L)) (r : Fin L) => (i.val : K) ^ r.val
  have hD : E * D = 1 := Fibre.tagChange_inv_mul hB hN hT hL
  have hG : G⁻¹ * G = 1 := Fibre.rowChange_inv_mul hB hN hT hm k
  let s := single j p.i p.e p.hi
  have hinv := invert_basis hD (fun i => X p.i ^ i.val)
  have hc : Function.Injective (fun i : Fin (3*L) => (i.val : K)) :=
    fun _ _ h => Fin.ext (Nat.cast_injective (R := K) h)
  refine ⟨supply (evalExt D d) (basisRows E G (p.rows hLpos ha hl)), ?_⟩
  refine hC.test hG s ((Triple.axis (X p.i) hc).extend_basis D) ?_ ?_ hx hv hcov rfl hj
  · intro i
    have h := p.rep hLpos ha hl
      (fun _ : P.Target => Decode.multiplier M T k)
      (fun _ => blockChoice P i)
    exact (h.rows G).basis (extend D (fun i => X p.i ^ i.val)) E hinv
  · intro i
    obtain ⟨_,hd,hcard⟩ := hgrid i
    exact (single_tags p.i p.e p.hi hd (hinj i) hcard).basis E (fun _ => hinv)

end Consecutive.Label
