module

public import Runs.FibreHelpers
public import Runs.CRTBinomial
public import Runs.DecodeMap

/-! # Evaluation of a binomial probe at any infinite place -/

@[expose] public section
noncomputable section

namespace Consecutive.Fibre

open Realize Detect Final.Fixed IntegerProbe Real NumberField
open OAI.NumberTheory.Transcendence.PolyAction

variable {K : Type} [Field K]

theorem embedding_entry {σ : Type} {I : Bool → Finset (σ →₀ ℕ)} {q : σ}
    {B N T J n b m L : ℕ} {D Y : MvPolynomial σ ℤ} {x : σ → K}
    {alt : Bool} {a c : Fin L} {r : Decode.Row I} {v : Mon σ J} (w : InfinitePlace K) :
    w (Binomial.entry K q B N T J n b m D Y x alt a c r v) =
      ‖coupledProbe q B N T J J I (multiplier ℂ q B n b m D Y)
        (w.embedding ∘ x) alt a.val c.val r v‖ := by
  have he := Decode.map_coupled w.embedding q B N T J J I
    (multiplier K q B n b m D Y) x alt a.val c.val
  rw [Decode.map_fixed] at he
  rw [← w.norm_embedding_eq, ← he]
  rfl

namespace Margins

variable {p : Params} {T J N U j L R : ℕ} {P : Prices T J} {ω ξ E χ H : ℝ}
    {x : Slot (code p ω P.M L R) → K}
    {I : Bool → Finset (Slot (code p ω P.M L R) →₀ ℕ)}
    (h : Margins p P N U j ω)
include h

theorem helper_at_infinity (w : InfinitePlace K) (hξ : 1 ≤ ξ) (hE : 0 ≤ E)
    (hx : TranslationCost .x p.B₀ (U * p.k) (w.embedding ∘ x) (slotWeight _ 0 ξ) E)
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight (code p ω P.M L R) (xWeight p P.M) ω) i ≤ P.budget t)
    (hb : helperBudget P.D P.R ω p.b p.m U p.k ξ E ≤ exp (-140 * χ) * H)
    (alt : Bool) (a c : Fin (registerWidth p P.g j)) (r : Decode.Row I)
    (v : Mon (Slot (code p ω P.M L R)) J) :
    w (Binomial.entry K .x p.B₀ (U * p.k) T J p.n p.b p.m
      (digitPoly _ .D) (digitPoly _ .Y) x alt a c r v) ≤ exp (exp (-140 * χ) * (T * H)) := by
  rw [embedding_entry]
  apply (h.helper_bound hξ hE hx hI alt a c r v).trans
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg T)]

end Margins

end Consecutive.Fibre
