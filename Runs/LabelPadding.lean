module

public import Runs.LabelScheme

/-! Different cutoffs for targets and helpers. Padding is local at M.
For the lower bound only a restriction of the columns is used. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {K N V R O O' J U σ : Type} [Field K]

def Reader.lift [Fintype O] (g : O → O') (S : Reader N J U O V R K) :
    Reader N J U O' V R K where
  evalL := S.evalL
  evalP := S.evalP
  evalT := S.evalT
  evalM := fun n j u o' => ∑ o, if g o = o' then S.evalM n j u o else 0

lemma Reader.good.lift [Fintype O] [Fintype V] [Fintype R] [Fintype O']
    {S : Reader N J U O V R K} {z : Probe N O V R K} {z' : Probe N O' V R K}
    (hs : S.good z) (g : O → O') (hh : ∀ n o v w r, z' n (g o) v w r = z n o v w r) :
    (S.lift g).good z' := by
  intro n j u i h k u'
  rw [← hs n j u i h k u']
  unfold Reader.lift
  simp only [Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  conv_lhs =>
    arg 2; ext o; arg 2; ext v; arg 2; ext w
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext o; arg 2; ext v
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext o
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_eq_single (g o)]
  · simp [hh]
  · intro o' _ ho'
    simp [Ne.symm ho']
  · simp

lemma Supply.spans.pull [Fintype J] [Fintype U]
    {w : Supply J U V R K} {z : Probe N O V R K} {z' : Probe N O' V R K}
    (hw : w.spans z)
    (hh : ∀ n o', (∀ v p r, z' n o' v p r = 0) ∨
      ∃ o, ∀ v p r, z' n o' v p r = z n o v p r) :
    w.spans z' := by
  intro n o'
  rcases hh n o' with h|⟨o,h⟩
  · exact ⟨0, by simp [h,Supply.eval]⟩
  · obtain ⟨c,hc⟩ := hw n o
    exact ⟨c, fun v p r => (h v p r).trans (hc v p r)⟩

def pad (k : ℕ) {k' : ℕ} (z : Probe N (Mon σ k') V R K) : Probe N (Mon σ k') V R K :=
  fun n o v w r => if o.val.degree ≤ k then z n o v w r else 0

variable {k k' : ℕ} {x : N → σ → K} {w : V → MvPolynomial σ K}
  {r : N → R → MvPolynomial σ K}

lemma padded_reader [Finite σ] [Fintype V] [Fintype R]
    {S : Reader N J U (Mon σ k) V R K} (hs : S.good (jetProbe k x w r))
    (h : k ≤ k') : ∃ T : Reader N J U (Mon σ k') V R K,
      T.good (pad k (jetProbe k' x w r)) := by
  let g : Mon σ k → Mon σ k' := fun o => ⟨o.val,o.le.trans h⟩
  exact ⟨S.lift g,hs.lift g (fun n o v v' i => by simp [pad, g, o.le, jetProbe])⟩

lemma padded_span [Fintype J] [Fintype U] {W : Supply J U V R K}
    (hs : W.spans (jetProbe k x w r)) : W.spans (pad k (jetProbe k' x w r)) := by
  apply hs.pull
  intro n o
  by_cases he : o.val.degree ≤ k
  · exact Or.inr ⟨⟨o.val,he⟩,by simp [pad,jetProbe,he]⟩
  · exact Or.inl (by simp [pad,he])

end Consecutive.Label
