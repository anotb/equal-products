module

public import Runs.PriceTrial

/-! Independent denominators for the helper stack and the distinguished
probe. All positions give the same overall scalar, hence also one
common integral representative for the recovery focus. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Placement

variable {K X : Type} [Field K] [NumberField K]

/-- Lift an integral field-valued tensor to the ring of integers. -/
def asIntegral (Z : X → K) {a : ℝ} (h : Bound Z a) : X → 𝓞 K :=
  fun x => ⟨Z x, (FinPlace.isIntegral_iff _).mpr fun w => h.fin w x⟩

@[simp] theorem coe_asIntegral (Z : X → K) {a : ℝ} (h : Bound Z a) :
    algebraMap _ K ∘ asIntegral Z h = Z := rfl

omit [NumberField K] in
theorem marked_scaled [Finite X] (H : ColdPrice K) (L : Layout Plane X) (M : Plane)
    {U Z T Y : X → K} {d c : K} (hd : d ≠ 0) (hc : c ≠ 0)
    (ht : T = d • U) (hy : Y = c • Z) (n : ℕ) :
    H.val (wave L M n) (markedTensor n T Y) = H.val (wave L M n) (markedTensor n U Z) := by
  rw [ht, hy, scale_marked, val_smul (mul_ne_zero hc (pow_ne_zero _ hd))]

namespace Stage

variable (g : Stage)
variable {I C A D V B R : Type} [Finite I] [Finite C] [Finite A] [Finite D]
  [Finite V] [Finite B] [Fintype R]
variable {H : ColdPrice K}

/-- Some integral representatives work. They need not be primitive. -/
def Admits (U Z : Raw I C A D V B R → K) (x y z b σ ε : ℝ) : Prop :=
  ∃ (T Y : Raw I C A D V B R → 𝓞 K) (d c : K), d ≠ 0 ∧ c ≠ 0 ∧
    algebraMap _ K ∘ T = d • U ∧ algebraMap _ K ∘ Y = c • Z ∧
    Available g T Y x y z b σ ε

theorem price_mismatch
    {U Z : Raw I C A D V B R → K} {x y z b χ u h σ ε fee : ℝ}
    (ha : g.a ≤ 1/20) (hx : 0 < χ) (hfee : 0 ≤ fee)
    (hu : H.val (g.base.raw I C A D V B R) U = ↑u)
    (hu' : u ≤ g.base.ref x y z b 0 + h)
    (hz : (↑(g.base.ref x y z b 0 - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.raw I C A D V B R) Z)
    (hmark : ∀ r : ℕ, 1 ≤ r → r ≤ positions χ →
      H.val (wave (g.base.raw I C A D V B R) g.M r) (markedTensor r U Z) ≤
      ↑((r : ℝ) * u + fee))
    (hrec : Recovery H)
    (hsecondU : H.val (g.second.raw I C A D V B R) U ≤ ↑(g.second.ref x y z b 0 + h))
    (hsecondZ : H.val (g.second.raw I C A D V B R) Z ≤ ↑(g.second.ref x y z b 0 + h))
    (herr : 100 * g.gap * χ ≤ ε)
    (hwire : (2 + g.a + 2*g.G) * σ ≤ 20*ε)
    (hcost : h + width g.second.sites * log 2 + g.a * log 2 ≤ 3*ε)
    (hav : g.Admits U Z x y z b σ ε) :
    83 * g.gap * χ ≤ g.overhead fee h σ := by
  obtain ⟨T, Y, d, c, hd, hc, ht, hy, had⟩ := hav
  apply g.recovered_cost (H := H) (u := u) ha hx hfee _ hu' _ _ hrec
    _ _ herr hwire hcost had
  · rwa [ht, val_smul hd]
  · rwa [hy, val_smul hc]
  · intro r hr hr'
    rw [marked_scaled H _ _ hd hc ht hy]
    exact hmark r hr hr'
  · rwa [ht, val_smul hd]
  · rwa [hy, val_smul hc]

end Stage

end Consecutive.Price
