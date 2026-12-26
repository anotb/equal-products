module

public import Runs.GammaCertificate
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Coefficients
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Simultaneous specialization of all nonzero scales and finite conditions. -/

@[expose] public section
noncomputable section

namespace Consecutive.Gamma

open Filter NumberField OAI.NumberTheory.ABC.Witt
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

variable {K : Type} [Field K] [NumberField K] {s : ℕ} [NeZero s]

omit [NumberField K] in
theorem mod_four_of_square_root {p : ℕ} [hp : Fact p.Prime] (h2 : 2 < p)
    (φ : 𝓞 K →+* W p s (ZMod p)) {u : 𝓞 K} (hu : u^2 = -1) : p % 4 = 1 := by
  let r := W.base.comp φ
  have hx : (r u)^2 = -1 := by rw [← map_pow, hu, map_neg, map_one]
  have hs : IsSquare (-1 : ZMod p) := ⟨r u, hx.symm.trans (pow_two _)⟩
  have h3 := ZMod.exists_sq_eq_neg_one_iff.mp hs
  have ho := hp.out.eq_two_or_odd
  omega

/-- One reduction suffices simultaneously at every label. All finitely many
prescribed nonzero entries remain units, and p is 1 modulo 4. -/
theorem specialize {I : Type} [Finite I] {u : 𝓞 K} (hu : u ^ 2 = -1)
    (z : I → 𝓞 K) (hz : ∀ i, z i ≠ 0)
    {P : ∀ p : ℕ, [Fact p.Prime] → (𝓞 K →+* W p s (ZMod p)) → Prop}
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)), P p φ) :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (e : K →+* ℚ_[p]),
      let φ := wittReduction s e
      p % 4 = 1 ∧ (∀ i, IsUnit (φ (z i))) ∧ P p φ := by
  have hm : ∀ᶠ p : ℕ in atTop, ∀ i, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)),
      IsUnit (φ (z i)) := eventually_all.mpr fun i => eventually_witt_isUnit (hz i) s
  refine ((frequently_padic K).and_eventually
    ((eventually_gt_atTop 2).and (hm.and h))).mono ?_
  rintro p ⟨⟨hp, ⟨e⟩⟩, h2, hφ, hP⟩
  exact ⟨hp, e, mod_four_of_square_root h2 (wittReduction s e) hu,
    fun i => hφ i _, hP _⟩

end Consecutive.Gamma
