module

public import Runs.LabelPadding
public import Runs.PriceMirror
public import Runs.PricePlacement
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-! The five price inequalities used by the arithmetic comparison. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.Price

variable {A D B I N O V R K J U C F : Type} [Field K]

abbrev level (p : Placement) (A D B J U : Type) :=
  p.ref (log (Nat.card A)) (log (Nat.card D))
    (log (Nat.card B) + log (Nat.card U)) (log (Nat.card J)) 0

lemma level_eq (p : Placement) (A D B J U : Type) :
    level p A D B J U = reference p.A p.L p.M p.P p.T A D B J U := by
  unfold level Placement.ref reference StackBound.fee Placement.evals
  ring

def charge (p : Placement) (c f : ℝ) :=
  Flat.width p.evals * c + dist p.M p.T * f

def fee (g : Stage) (c f : ℝ) :=
  max 0 (max (charge g.base c f) (charge g.second c f))

lemma fee_nonneg (g : Stage) (c f : ℝ) : 0 ≤ fee g c f := le_max_left ..

lemma level_mono (H : ColdPrice K) (p : Placement) (A D B : Type)
    {c f : ℝ} (hc : log (Nat.card C) ≤ log (Nat.card J) + c)
    (hf : log (Nat.card F) ≤ log (Nat.card U) + f) :
    level p A D B C F ≤ level p A D B J U + charge p c f := by
  have h₁ := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ Flat.width p.evals from H.width_nonneg _ (by simp [Placement.evals]))
  have h₂ := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ dist p.M p.T from dist_nonneg)
  unfold level Placement.ref charge
  linarith only [h₁,h₂]

/-- Indexing all auxiliaries by I does not enter the geometric loss. -/
def Five [DecidableEq I] [Finite I] [Finite N] [Finite D] [Finite O] [Finite A]
    [Finite V] [Finite B] [Finite R] (H : ColdPrice K) (g : Stage)
    (Y : I → Col N D O × Leg A D V B R → K)
    (Z : Col N D O × Leg A D V B R → K) (J U : Type) (χ ε : ℝ) : Prop :=
  (∀ i,
    (↑(level g.base A D B J U - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.raw I (Col N D O) A D V B R) (stack Y {i} 0)) ∧
  (∀ S, S.Nonempty → H.val (g.base.raw I (Col N D O) A D V B R) (stack Y S 0) ≤
      ↑(level g.base A D B J U + ε)) ∧
  ((↑(level g.base A D B J U - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.raw I (Col N D O) A D V B R) (spike I Z)) ∧
  (∀ S, S.Nonempty → H.val (g.second.raw I (Col N D O) A D V B R) (stack Y S 0) ≤
      ↑(level g.second A D B J U + ε)) ∧
  H.val (g.second.raw I (Col N D O) A D V B R) (spike I Z) ≤
    ↑(level g.second A D B J U + ε)

variable [Fintype C] [Nonempty C] [Fintype F] [Nonempty F]
  [Finite A] [Nonempty A] [Fintype D] [Nonempty D] [Finite B] [Nonempty B]
  [Finite I] [DecidableEq I] [Fintype N]
  [Fintype O] [Fintype V] [Fintype R]

lemma upper_helpers (H : ColdPrice K) (p : Placement)
    (W : Supply C F V R K) (mask : D → A) (out : D → B)
    (e : I → N → Matrix D D K) (z : I → Probe N O V R K)
    (S : Finset I) (hz : ∀ i, W.spans (z i)) :
    H.val (p.raw I (Col N D O) A D V B R)
        (stack (fun i => group mask out (e i) (z i)) S 0) ≤
      ↑(level p A D B C F) := by
  rw [level_eq]
  have hzero : group mask out (0 : N → Matrix D D K) (0 : Probe N O V R K) = 0 := by
    funext ⟨⟨_,_,_⟩,⟨_,_,_,_,_⟩,_⟩
    simp [group]
  have up := upper_stack H.toPrice p.A p.L p.M p.P p.T W mask out e z 0 0 S
    (fun i _ => hz i) W.zero
  rw [hzero] at up
  exact up

lemma upper_target (H : ColdPrice K) (p : Placement)
    (W : Supply C F V R K) (mask : D → A) (out : D → B)
    (e₀ : N → Matrix D D K) (z₀ : Probe N O V R K)
    (hz₀ : W.spans z₀) :
    H.val (p.raw I (Col N D O) A D V B R)
      (spike I (group mask out e₀ z₀)) ≤ ↑(level p A D B C F) := by
  rw [level_eq]
  have up := upper_stack H.toPrice p.A p.L p.M p.P p.T W mask out
    (0 : I → N → Matrix D D K) 0 e₀ z₀ ∅ (by simp) hz₀
  have heq (Y : I → Col N D O × Leg A D V B R → K) (Z : Col N D O × Leg A D V B R → K) :
      stack Y ∅ Z = spike I Z := by
    funext x
    rcases x with ⟨_ | (_ | i), z⟩ <;> simp [stack,spike]
  rw [heq] at up
  exact up

variable [Nonempty N] [Fintype J] [Nonempty J] [Finite U] [Nonempty U]

theorem bounds (H : ColdPrice K) (g : Stage)
    (W W₀ : Supply C F V R K)
    (mask : D → A) (out : D → B)
    (e : I → N → Matrix D D K) (e₀ : N → Matrix D D K)
    (z : I → Probe N O V R K) (z₀ : Probe N O V R K)
    {χ c f : ℝ}
    (hG : 0 < g.G) (ht : g.t ^ 2 ≤ 1) (hχ : 0 ≤ χ)
    (hA : log (Nat.card A) ≤ χ) (hB : log (Nat.card B) ≤ g.G/2 * χ)
    (hc : log (Nat.card C) ≤ log (Nat.card (N × J)) + c)
    (hf : log (Nat.card F) ≤ log (Nat.card U) + f)
    (hm : StackBound.Balanced mask) (ho : StackBound.Balanced out)
    (he : ∀ i n, StackBound.HasLeftInv (e i n))
    (he₀ : ∀ n, StackBound.HasLeftInv (e₀ n))
    (hz : ∀ i, W.spans (z i)) (hz₀ : W₀.spans z₀)
    (hs : ∀ i, ∃ S : Reader N J U O V R K, S.good (z i))
    (hs₀ : ∃ S : Reader N J U O V R K, S.good z₀) :
    Five H g (fun i => group mask out (e i) (z i)) (group mask out e₀ z₀)
        (N × J) U χ (fee g c f) := by
  have low : (↑(level g.base A D B (N × J) U - 7*g.gap*χ) : WithBot ℝ) ≤
      ↑(reference g.A g.L g.M g.P g.T A D B (N × J) U -
        2 * (StackBound.fee g.A g.L g.M g.T A D B -
             StackBound.fee g.A g.flat.L g.flat.M g.T A D B)) := by
    rw [level_eq, WithBot.coe_le_coe]
    exact sub_le_sub le_rfl (g.mirror_fee _ _ _ hG ht hχ hA hB)
  have up (p : Placement) (hp : charge p c f ≤ fee g c f) :
      (↑(level p A D B C F) : WithBot ℝ) ≤
      ↑(level p A D B (N × J) U + fee g c f) :=
    WithBot.coe_le_coe.mpr ((level_mono H p A D B hc hf).trans (add_le_add le_rfl hp))
  have hbase := up g.base ((le_max_left ..).trans (le_max_right ..))
  have hsecond := up g.second ((le_max_right ..).trans (le_max_right ..))
  refine ⟨?_,fun S _ => (upper_helpers H _ W mask out e z S hz).trans hbase,
    ?_,fun S _ => (upper_helpers H _ W mask out e z S hz).trans hsecond,
    (upper_target H _ W₀ mask out e₀ z₀ hz₀).trans hsecond⟩
  · intro i
    obtain ⟨S,hS⟩ := hs i
    refine low.trans (lower_selected H.toPrice g.eval_bonus g.mirror hS
      mask out (e i) hm ho (he i) _ (some (some i)) ?_)
    intro x
    simp [stack]
  · obtain ⟨S,hS⟩ := hs₀
    exact low.trans (lower_selected H.toPrice g.eval_bonus g.mirror hS
      mask out e₀ hm ho he₀ _ (some none) (fun _ => rfl))

end Consecutive.Label
