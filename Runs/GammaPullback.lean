module

public import Runs.GammaIntegral

@[expose] public section

/-! Repeating a corrected ride on a common even-fiber index preserves
identity reduction because the same reindexing acts at both ends. -/

noncomputable section

namespace Consecutive.Gamma.Correction

open NumberField OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (EvenFibers Box)
open OAI.LinearAlgebra

variable {s t M : ℕ} [NeZero t] {K R : Type} [Field K] [CommRing R] [Algebra (𝓞 K) R]
    {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {φ : 𝓞 K →+* ZMod M} {P : Family s t} {x y : ι → G s R} {h δ : ℝ}

theorem FixedRide.pullback (r : FixedRide φ P x y h δ) {f : κ → ι} (hf : EvenFibers f) :
    FixedRide φ P (x ∘ f) (y ∘ f) h δ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : FixedRide φ P (fun i : ι × Fin d => x i.1) (fun i => y i.1) h δ :=
    FixedRide.columns fun _ => r
  have eq : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [eq]
  exact u.reindex e

theorem FixedRide.enlarge {f : κ → ι} (r : FixedRide φ P (x ∘ f) (y ∘ f) h δ)
    (hf : EvenFibers f) {g : τ → ι} (hg : EvenFibers g)
    (hd : Fintype.card κ ∣ Fintype.card τ) :
    FixedRide φ P (x ∘ g) (y ∘ g) h δ := by
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hg.exists_perm (hf.comp ha)
  rw [funext he]
  exact (r.pullback ha).reindex e

/-- Use the central ride on any larger common list with equally many copies
of each mask. -/
theorem FixedRide.on_masks [NeZero s] {N B ρ m ν : ℕ} {L : ℝ} {c : R} {f : ℤ →+* R}
    (r : FixedRide φ P (expanded s L N B ρ m ν f)
      (central s c * expanded s L N B ρ m ν f ·) h δ)
    {g : τ → Box s L} (hg : EvenFibers g) (hd : length s L N B ρ m ν ∣ Fintype.card τ) :
    FixedRide φ P (fun i => Unitriangular.map f (g i).val)
      (fun i => central s c * Unitriangular.map f (g i).val) h δ :=
  FixedRide.enlarge (x := fun z : Box s L => Unitriangular.map f z.val)
    (y := fun z : Box s L => central s c * Unitriangular.map f z.val)
    (f := projection (s := s) (L := L) (N := N) (B := B) (r := ρ) (m := m) (ν := ν))
    r projection_even hg hd

end Consecutive.Gamma.Correction
