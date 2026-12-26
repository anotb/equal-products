module

public import Runs.FlatGroup
public import OAI.NumberTheory.Transcendence.Arith.Place.Padic

@[expose] public section

/-!
# Realized helpers at the finite places

Each finite place over ℓ selects an embedding of the group's field into the
common number field. Only embeddings realized in this way are retained.
Their number is at most the fibre degree, regardless of the absolute degree
or ramification of the common field.
-/

noncomputable section

open Polynomial NumberField IntermediateField
open Consecutive.Fibre
open OAI.NumberTheory.Transcendence.Arith (PPlace)

namespace Consecutive.Flat

variable {ℓ s d : ℕ} [hℓ : Fact ℓ.Prime] {x a r t : ℤ} {z : ℤ_[ℓ]}
  {K : Type*} [Field K] [NumberField K]

/-- The two embeddings into the normalized completion at v. -/
abbrev Assigned (z : ℤ_[ℓ]) (v : PPlace K ℓ) :=
  Realization z (algebraMap K v.place.Completion) (algebraMap ℚ_[ℓ] v.place.Completion)

theorem Place.assigned (h : Place ℓ d s x a r t z)
    (hsplit : (fibrePolynomial K d a).Splits) (v : PPlace K ℓ) : Nonempty (Assigned z v) :=
  h.realization _ _ hsplit

namespace Assigned

variable {v : PPlace K ℓ}

/-- Exact equality of the two absolute values, including at ramified places. -/
theorem abv (ρ : Assigned z v) (u : 𝓞 (GroupField z)) :
    v.val.abv (ρ.integers u : K) = ‖integralEmbedding (inclusion z) u‖ := by
  rw [← v.abv_place, ← v.place.norm_algebraMap, ρ.integral_commutes,
    norm_algebraMap', PadicInt.norm_def]

/-- A zero mod ℓ^b for an integral coefficient transfers to the local bound
used by the joint price comparison in the ambient field. -/
theorem abv_le (ρ : Assigned z v) {b : ℕ} {u : 𝓞 (GroupField z)}
    (hu : groupReduction z b u = 0) :
    v.val.abv (ρ.integers u : K) ≤ v.val.abv ((ℓ : K) ^ b) := by
  obtain ⟨y, hy⟩ := toZModPow_zero_iff.mp hu
  rw [abv, hy, norm_mul, norm_pow, PadicInt.norm_p, map_pow, v.abv_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)

theorem abv_sub_le (ρ : Assigned z v) {b : ℕ} {u w : 𝓞 (GroupField z)}
    (hu : groupReduction z b u = groupReduction z b w) :
    v.val.abv ((ρ.integers u : K) - (ρ.integers w : K)) ≤ v.val.abv ((ℓ : K) ^ b) := by
  have ht := ρ.abv_le (b := b) (u := u - w) (by rw [map_sub, hu, sub_self])
  rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_sub] at ht
  exact ht

theorem norm_offset (ρ : Assigned z v) (h : Place ℓ d s x a r t z) :
    v.val.abv ((ρ.integers h.beta : K) - r) = (ℓ : ℝ)⁻¹ := by
  have eq : (ρ.integers h.beta : K) - r =
      (↑(ρ.integers (h.beta - (r : 𝓞 (GroupField z)))) : K) := by
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
      map_sub, map_intCast, map_sub, map_intCast]
  rw [eq, abv, map_sub, h.beta_image, map_intCast]
  obtain ⟨u, hu⟩ := h.offset.1
  have hunit : IsUnit u := by
    by_contra hn
    obtain ⟨w, hw⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
    apply h.offset.2
    exact ⟨w, by rw [hu, hw, sq, mul_assoc]⟩
  rw [hu, norm_mul, PadicInt.isUnit_iff.mp hunit, mul_one, PadicInt.norm_p]

end Assigned


/-- Embeddings realized at some place above ℓ. This finite set may be
smaller than the set of all roots of the defining equation. -/
def Place.embeddings (h : Place ℓ d s x a r t z) (L : Type*) [Field L] [NumberField L] :
    Finset (GroupField z →ₐ[ℚ] L) := by
  classical
  have := h.numberField
  exact Finset.univ.filter fun i => ∃ (v : PPlace L ℓ) (ρ : Assigned z v), ρ.hom = i

theorem Place.mem_embeddings (h : Place ℓ d s x a r t z) {i : GroupField z →ₐ[ℚ] K} :
    i ∈ h.embeddings K ↔ ∃ (v : PPlace K ℓ) (ρ : Assigned z v), ρ.hom = i := by
  classical
  simp only [Place.embeddings, Finset.mem_filter, Finset.mem_univ, true_and]

theorem Place.cover (h : Place ℓ d s x a r t z)
    (hsplit : (fibrePolynomial K d a).Splits) (v : PPlace K ℓ) :
    ∃ ρ : Assigned z v, ρ.hom ∈ h.embeddings K := by
  obtain ⟨ρ⟩ := h.assigned hsplit v
  exact ⟨ρ, h.mem_embeddings.mpr ⟨v, ρ, rfl⟩⟩

/-- One group per realized root suffices, even if many places select the
same root. The degree d bounds the number of groups per prime. -/
theorem Place.embeddings_card (h : Place ℓ d s x a r t z) :
    (h.embeddings K).card ≤ d := by
  classical
  let F := fibrePolynomial K d a
  have hc : F.roots.toFinset.card ≤ d :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' F).trans
      (natDegree_fibrePolynomial K d a).le)
  refine le_trans (Finset.card_le_card_of_injOn
    (fun i : GroupField z →ₐ[ℚ] K => i (generator z)) ?_ ?_) hc
  · intro i _
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (monic_fibrePolynomial K h.degree_pos a).ne_zero).mpr
    have hm := congrArg i.toRingHom h.generator_root
    rw [map_atRoot, map_zero, atRoot, map_fibrePolynomial] at hm
    exact hm
  · intro i _ j _ he
    apply IntermediateField.adjoin_algHom_ext
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst w
    exact he

end Consecutive.Flat
