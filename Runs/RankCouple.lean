module

public import Runs.RankTags
public import Runs.LabelExpansion

/-! The ordinary column of a product is the convolution of the tag
matrix and the uncoupled probe. This is an identity of Hasse coefficients. -/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction Finset
open Consecutive.Label

variable {σ K N V R : Type} [CommRing K] [Finite σ]

theorem couple_tags (J : ℕ) (w : V → MvPolynomial σ K) (x : N → σ → K)
    (r : N → R → MvPolynomial σ K) :
    couple (tags J w x) (fun i => Matrix.of fun z m => coeff m.val (translate (x i) (r i z))) =
      jetProbe J x w r := by
  classical
  funext i o u v z
  simp only [couple, tags, Matrix.of_apply, jetProbe, ite_mul, zero_mul,
    ← Finset.sum_filter]
  conv_rhs => rw [map_mul, coeff_mul_apply]
  refine Finset.sum_bij (fun m _ => (o.val - m.val, m.val)) ?_ ?_ ?_ ?_
  · intro m h
    exact mem_antidiagonal.mpr (tsub_add_cancel_of_le (mem_filter.mp h).2)
  · intro m _ m' _ h
    exact Mon.val_injective (congrArg Prod.snd h)
  · rintro ⟨a,b⟩ hp
    have he : a + b = o.val := mem_antidiagonal.mp hp
    have hb : b ≤ o.val := he ▸ le_add_self
    refine ⟨⟨b,(Finsupp.degree_mono hb).trans o.le⟩,
      mem_filter.mpr ⟨mem_univ _,hb⟩,?_⟩
    exact Prod.ext (by change o.val - b = a; rw [← he, add_tsub_cancel_right]) rfl
  · intros
    rfl

end Consecutive.Rank
