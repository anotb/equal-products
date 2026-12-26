module

public import Runs.PriceNumbers
public import OAI.NumberTheory.ABC.Cost.UpperRecovery

/-! The residue-field position test with several old blocks and
several simultaneous targets. The five-site geometry is applied
before taking the single integral recovery focus. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Placement

/-- The same price supports both the arithmetic estimate and the
one-sided residue comparison, for each fixed number field. -/
theorem exists_recovery (K : Type) [Field K] [NumberField K] :
    ∃ H : ColdPrice K, HeightPrice.Menu H ∧ Recovery H := by
  obtain ⟨H, hm, hp⟩ := exists_price K
  exact ⟨H, hm, recovery_of_productFormulaAt H hp⟩

namespace Stage

variable (g : Stage)
variable {K k I C A D V B R F W : Type} [Field K] [NumberField K] [Field k]
  [Finite I] [Finite C] [Finite A] [Finite D] [Finite V] [Finite B]
  [Fintype R] [Finite F] [Nonempty F] [Fintype W]
variable {H : ColdPrice K} {P : UpperPrice k} {red : 𝓞 K →+* k}

/-- A test with the claimed two error costs forces the numerical
inequality that will be precluded by the parameter choices. -/
theorem activation_cost
    {U Z : Raw I C A D V B R → 𝓞 K} {x y z b χ u h σ ε fee w : ℝ} {n : ℕ}
    (ha : g.a ≤ 1/20) (hx : 0 < χ) (hfee : 0 ≤ fee)
    (hu : H.val (g.base.raw I C A D V B R) (algebraMap _ K ∘ U) = ↑u)
    (hu' : u ≤ g.base.ref x y z b 0 + h)
    (hz : (↑(g.base.ref x y z b 0 - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.raw I C A D V B R) (algebraMap _ K ∘ Z))
    (hmark : ∀ r : ℕ, 1 ≤ r → r ≤ positions χ →
      H.val (wave (g.base.raw I C A D V B R) g.M r)
        (markedTensor r (algebraMap _ K ∘ U) (algebraMap _ K ∘ Z)) ≤
      ↑((r : ℝ) * u + fee))
    (hrec : P.Recovers w n H red
      (focal (g.base.packed I C A D V B R) g.M g.A g.T (positions χ))
      (focus (positions χ) (pack U) (pack Z)))
    (hw : width g.sites ≤ w)
    (hn : Nat.card (FocusIdx (positions χ) (Core I C A D V B × R)) * Nat.card F ^ 2 ≤ n)
    (haspect : log (Nat.card W) ≤ log (Nat.card F) + σ)
    (herr : 100 * g.gap * χ ≤ ε)
    (htest : HasTest P g.A g.T F W (g.base.packed I C A D V B R)
      (pack (red ∘ U)) (pack (red ∘ Z)) (g.base.ref x y z b (log (Nat.card F)) - ε)) :
    83 * g.gap * χ ≤ g.overhead fee h σ := by
  have hm (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ positions χ) :
      H.val (wave (g.base.packed I C A D V B R) g.M r)
        (markedTensor r (algebraMap _ K ∘ pack U) (algebraMap _ K ∘ pack Z)) ≤
      ↑((r : ℝ) * u + fee) :=
    (pack_marked H g.base (algebraMap _ K ∘ U) (algebraMap _ K ∘ Z) r).le.trans
      (hmark r hr hr')
  have hU : H.val (g.base.packed I C A D V B R) (algebraMap _ K ∘ pack U) = ↑u :=
    (pack_val H g.base (algebraMap _ K ∘ U)).trans hu
  have hZ : (↑(g.base.ref x y z b 0 - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.packed I C A D V B R) (algebraMap _ K ∘ pack Z) :=
    hz.trans (pack_val H g.base (algebraMap _ K ∘ Z)).symm.le
  have hcomp := activation (positions_ge hx) g.A_mem g.M_mem g.T_mem g.position_bonus
    ⟨g.base.core I C A D V B, rfl⟩ (g.base.packed_supp ..) hU hZ hfee hm hrec hw hn htest
  have he : g.base.ref x y z b (log (Nat.card F)) =
      g.base.ref x y z b 0 + dist g.A g.T * log (Nat.card F) := by
    simp [Placement.ref, base]
  rw [he] at hcomp
  exact g.necessary hx.le ha hu' haspect herr hcomp

end Stage

end Consecutive.Price
