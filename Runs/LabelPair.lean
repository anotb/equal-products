module

public import Runs.LabelTest

/-! The two-coordinate geometric estimate, including simultaneous
ordinary target and helper labels. -/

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
  [DecidableEq P.Target] {j k T m n a b l : ℕ}
  {I : Bool → Finset (σ →₀ ℕ)} {M : MvPolynomial σ K}
  {x : P.I → P.Target → σ → K}
  {W : Tags P (Mon σ k) (Box m n) (𝓞 K)}
  {S : Rows P (Decode.Row I) (Mon σ k) (𝓞 K)}
  {v : σ → ℝ} {β : ℝ}

omit [CharZero K] [Fintype σ] [DecidableEq σ] in
lemma change_id {R : Type} [Fintype R] [DecidableEq R] (r : R → MvPolynomial σ K) :
    change 1 r = r := by
  funext t
  simp [change,lin, Matrix.one_apply,apply_ite]

theorem Pair.accept (p : Pair σ Z) (hm : 0 < m) (hn : 0 < n)
    (hC : Coupled W S j x (grid (X p.i) (X p.j)) I
      (Decode.multiplier M T k) 1)
    (hgrid : ∀ i, ∃ d f : Finset K, (∀ t, x i t p.i ∈ d) ∧
      (∀ t, x i t p.j ∈ f) ∧ d.card * (j+1) ≤ m ∧ f.card * (j+1) ≤ n)
    (hinj : ∀ i, Function.Injective (fun t => (x i t p.i, x i t p.j)))
    (hx : ∀ i, Decode.Separated (x i) v β) (hv : ∀ t, v t ≤ 1)
    (hcov : Decode.Covers (I false) v (Decode.selectorCost β j))
    (ha : ∀ r : Decode.Row I, r.2.val p.i < a*m)
    (hb : ∀ r : Decode.Row I, r.2.val p.j < b*n)
    (hl : ∀ r : Decode.Row I, ∀ z, r.2.val (p.e z) < l)
    (hj : j ≤ k) :
    ∃ Q : Supply (Fin (3*m*(3*n))) (Fibres Bool Z a b l)
      (Box m n) (Decode.Row I) K,
      Accept W S Q (Fin (side j * side j)) (Rest Z j) := by
  let s := double j p.i p.j p.ne p.e p.hi p.hj
  have hc : Function.Injective (fun i : Fin (3*m*(3*n)) => (i.val : K)) :=
    fun _ _ h => Fin.ext (Nat.cast_injective (R := K) h)
  refine ⟨supply (fun (i : Fin (3*m*(3*n))) v => (i.val : K)^encode (3*m) v)
    (p.rows hm hn ha hb hl), ?_⟩
  refine hC.test (one_mul _) s (box_triple (X p.i) (X p.j) hc) ?_ ?_ hx hv hcov rfl hj
  · intro i
    unfold polyRow
    simp only [change_id]
    exact p.rep hm hn ha hb hl (fun _ : P.Target => Decode.multiplier M T k)
      (fun _ => blockChoice P i)
  · intro i
    obtain ⟨_,_,hd,hf,h₁,h₂⟩ := hgrid i
    exact double_tags p.i p.j p.ne p.e p.hi p.hj hd hf (hinj i) h₁ h₂

end Consecutive.Label
