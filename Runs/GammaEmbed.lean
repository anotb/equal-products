module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

@[expose] public section

/-! Extending a good transport to a common number field preserves its
rank and height bounds. -/

noncomputable section

namespace Consecutive.Gamma

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

variable {s t : ℕ} [NeZero t] {E K : Type} [Field E] [Field K]
    {ι : Type} [Fintype ι] {P : Family s t} {h δ : ℝ}

/-- Every reduction and every infinite place of the larger number field
restricts to one in the smaller number field. -/
theorem good_map (f : E →+* K) (g : 𝓞 E →+* 𝓞 K) (hg : ∀ x, (g x : K) = f x)
    {x y : ι → G s (𝓞 E)} {U : Matrix ι ι (𝓞 E)} (hU : Good E P x y U h δ) :
    Good K P (Unitriangular.map g ∘ x) (Unitriangular.map g ∘ y) (U.map g) h δ := by
  have hinj : Function.Injective g := by
    intro a b he
    apply RingOfIntegers.coe_injective
    apply f.injective
    rw [← hg, ← hg, he]
  constructor
  · intro _
    change (g.mapMatrix U).det ≠ 0
    rw [← g.map_det]
    exact (map_ne_zero_iff g hinj).mpr hU.det_ne
  · intro v i
    simpa only [Matrix.map_apply, hg, InfinitePlace.comap_apply] using hU.row (v.comap f) i
  · filter_upwards [hU.leaks] with p hp _ ψ a
    have hm : (U.map g).map (residue K ψ) = U.map (residue E (ψ.comp g)) := rfl
    rw [hm]
    simp only [Function.comp_apply, ← Unitriangular.map_comp]
    exact hp (ψ.comp g) a

end Consecutive.Gamma
