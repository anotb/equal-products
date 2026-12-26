module

public import Runs.GammaLocal
public import Runs.FlatLabels

@[expose] public section

/-! Congruences at all places selecting the same embedding at a given prime. -/

noncomputable section

namespace Consecutive.Gamma

open NumberField Consecutive.Flat
open OAI.NumberTheory.Transcendence.Arith (PPlace FinPlace)

variable {K : Type} [Field K] [NumberField K] {p b : ℕ} [Fact p.Prime]
    {z : ℤ_[p]}

/-- Compare at every finite place realizing the selected embedding. -/
def TestsAt (z : ℤ_[p]) (i : GroupField z →ₐ[ℚ] K)
    (b : ℕ) (helper reference : 𝓞 K) : Prop :=
  ∀ (v : PPlace K p) (ρ : Assigned z v), ρ.hom = i →
    v.val.abv ((reference : K) - (helper : K)) ≤ v.val.abv ((p : K)^b)

theorem tests_of_red (i : GroupField z →ₐ[ℚ] K)
    (u v : 𝓞 (GroupField z)) (he : groupReduction z b u = groupReduction z b v) :
    TestsAt z i b (RingOfIntegers.mapRingHom i.toRingHom u)
      (RingOfIntegers.mapRingHom i.toRingHom v) := by
  intro w ρ hρ
  subst i
  exact Assigned.abv_sub_le ρ he.symm

/-- One local witness controls every entry simultaneously. -/
theorem tests_for_product {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p)
    {X I : Type} (target : X → 𝓞 K) (helper : I → X → 𝓞 K)
    (cover : ∀ p : ℕ, ∀ hp' : p ∈ S, let _ : Fact p.Prime := ⟨hp p hp'⟩
      ∀ w : PPlace K p, ∃ (i : I) (z : ℤ_[p]) (ρ : Assigned z w),
        ∀ x, TestsAt z ρ.hom b (helper i x) (target x)) :
    ∀ w : FinPlace K, w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) < 1 →
      ∃ i, ∀ x, w.abv ((target x : K) - (helper i x : K)) ≤
        w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) := by
  apply local_match (T := fun x => (target x : K)) (V := fun i x => (helper i x : K)) hp
  intro p h w
  let : Fact p.Prime := ⟨hp p h⟩
  obtain ⟨i, z, ρ, hρ⟩ := cover p h w
  exact ⟨i, fun x => hρ x w ρ rfl⟩

end Consecutive.Gamma
