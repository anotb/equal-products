module

public import Runs.PriceActivation

/-! The only characteristic-dependent size in the two tests is the
packet dimension. A fixed numbering of the marker positions suffices
for both polynomial size estimates in one-sided recovery. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Placement Filter

variable {K I C A D V B R : Type} [Field K] [NumberField K]
  [Finite I] [Finite C] [Finite A] [Finite D] [Finite V] [Finite B] [Fintype R]

/-- Data at the collapsed endpoint. Its two inequalities come from
the two matrix-rank bounds at that placement. -/
structure Trial (g : Stage) (U Z : Raw I C A D V B R → 𝓞 K)
    (x y z b σ ε : ℝ) (p : ℕ) [Fact p.Prime] where
  red : 𝓞 K →+* ZMod p
  F : Type
  W : Type
  [fintypeW : Fintype W]
  [finiteF : Finite F]
  [nonemptyF : Nonempty F]
  f : A → F → W → ZMod p
  d : B → R → F → W → R → ZMod p
  aspect : log (Nat.card W) ≤ log (Nat.card F) + σ
  old (P : UpperPrice (ZMod p)) :
    P.Cheap (g.first.output I C A D V B R F) (runTest (inlet f) (outlet d) (red ∘ U))
      (g.first.ref x y z b (log (Nat.card F)) - 25*ε)
  fresh (P : UpperPrice (ZMod p)) :
    P.Cheap (g.first.output I C A D V B R F)
      (runTest (inlet f) (outlet d) (red ∘ Z) - tmul (red ∘ Z) (wire F (ZMod p)))
      (g.first.ref x y z b (log (Nat.card F)) - 25*ε)

attribute [instance] Trial.fintypeW Trial.finiteF Trial.nonemptyF

def Available (g : Stage) (U Z : Raw I C A D V B R → 𝓞 K)
    (x y z b σ ε : ℝ) : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop,
    ∃ (_ : Fact p.Prime) (q : Trial g U Z x y z b σ ε p), Nat.card q.F ≤ p ^ e

namespace Stage

variable (g : Stage)
variable {H : ColdPrice K}

theorem recovered_cost
    {U Z : Raw I C A D V B R → 𝓞 K} {x y z b χ u h σ ε fee : ℝ}
    (ha : g.a ≤ 1/20) (hx : 0 < χ) (hfee : 0 ≤ fee)
    (hu : H.val (g.base.raw I C A D V B R) (algebraMap _ K ∘ U) = ↑u)
    (hu' : u ≤ g.base.ref x y z b 0 + h)
    (hz : (↑(g.base.ref x y z b 0 - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.raw I C A D V B R) (algebraMap _ K ∘ Z))
    (hmark : ∀ r : ℕ, 1 ≤ r → r ≤ positions χ →
      H.val (wave (g.base.raw I C A D V B R) g.M r)
        (markedTensor r (algebraMap _ K ∘ U) (algebraMap _ K ∘ Z)) ≤
      ↑((r : ℝ) * u + fee))
    (hrec : Recovery H)
    (hsecondU : H.val (g.second.raw I C A D V B R) (algebraMap _ K ∘ U) ≤
      ↑(g.second.ref x y z b 0 + h))
    (hsecondZ : H.val (g.second.raw I C A D V B R) (algebraMap _ K ∘ Z) ≤
      ↑(g.second.ref x y z b 0 + h))
    (herr : 100 * g.gap * χ ≤ ε)
    (hwire : (2 + g.a + 2*g.G) * σ ≤ 20*ε)
    (hcost : h + width g.second.sites * log 2 + g.a * log 2 ≤ 3*ε)
    (hav : Available g U Z x y z b σ ε) :
    83 * g.gap * χ ≤ g.overhead fee h σ := by
  obtain ⟨e, he⟩ := hav
  let X := Core I C A D V B × R
  let m := positions χ
  let w := max g.a (width g.sites)
  have hr := hrec (focal (g.base.packed I C A D V B R) g.M g.A g.T m)
    (focus m (pack U) (pack Z)) w (1 + e * 2)
  obtain ⟨p, ⟨hp, r, hrank⟩, hs, hf, hz'⟩ := (he.and_eventually (hr.and
    ((eventually_ge_atTop (Nat.card (FocusIdx m X))).and
      (eventually_ge_atTop (Nat.card (Raw I C A D V B R)))))).exists
  obtain ⟨P, hP⟩ := hs r.red
  have hfoc : Nat.card (FocusIdx m X) * Nat.card r.F ^ 2 ≤ p^(1 + e * 2) := by
    rw [pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul hf (Nat.pow_le_pow_left hrank 2)
  have hout : Nat.card (Output I C A D V B R r.F) ≤ p^(1 + e * 2) := by
    simp only [Output, Nat.card_prod, pow_add, pow_one, pow_mul, pow_two] at hz' ⊢
    exact Nat.mul_le_mul hz' (Nat.mul_le_mul hrank hrank)
  have h0 : 0 ≤ ε := herr.trans' (mul_nonneg
    (mul_nonneg (by norm_num) g.gap_nonneg) hx.le)
  have hw0 : 0 ≤ width g.second.sites := H.width_nonneg _ (by unfold Placement.sites; simp)
  have test := g.two_tests hP.mid (le_max_left ..) hout r.f r.d
    (hP.reduce hsecondU) (hP.reduce hsecondZ) (r.old P) (r.fresh P) h0 hw0 r.aspect hwire hcost
  exact g.activation_cost ha hx hfee hu hu' hz hmark hP (le_max_right ..) hfoc
    r.aspect herr test

end Stage

end Consecutive.Price
