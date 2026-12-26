module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Reindexing

@[expose] public section

/-! Algebraic transports with fixed reduction to the identity. The same index
permutation must be used at the two ends when reindexing. -/

noncomputable section

namespace Consecutive.Gamma.Correction

open NumberField Matrix OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

variable {s t M : ℕ} [NeZero t] {K R : Type} [Field K] [CommRing R] [Algebra (𝓞 K) R]
    {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A transport witness with identity reduction at the specified place. -/
def FixedTrip (φ : 𝓞 K →+* ZMod M) (P : Family s t) (x y : ι → G s R) (h δ : ℝ) : Prop :=
  ∃ U, Good K P x y U h δ ∧ ∀ [DecidableEq ι], U.map φ = 1

/-- A transport in each direction with the specified reduction. -/
structure FixedRide (φ : 𝓞 K →+* ZMod M) (P : Family s t) (x y : ι → G s R) (h δ : ℝ) :
    Prop where
  forward : FixedTrip φ P x y h δ
  backward : FixedTrip φ P y x h δ

variable {φ : 𝓞 K →+* ZMod M} {P : Family s t} {x y z : ι → G s R} {h h' δ δ' : ℝ}

namespace FixedTrip

theorem mk [i : DecidableEq ι] {U : Matrix ι ι (𝓞 K)}
    (hg : Good K P x y U h δ) (he : U.map φ = 1) : FixedTrip φ P x y h δ := by
  refine ⟨U, hg, ?_⟩
  intro i'
  obtain rfl : i' = i := Subsingleton.elim _ _
  exact he

theorem trip (r : FixedTrip φ P x y h δ) : Trip K P x y h δ := by
  obtain ⟨U, hg, _⟩ := r
  exact ⟨U, hg⟩

theorem mono (r : FixedTrip φ P x y h δ) (hh : h ≤ h') (hd : δ ≤ δ') :
    FixedTrip φ P x y h' δ' := by
  obtain ⟨U, hg, he⟩ := r
  exact ⟨U, hg.mono hh hd, he⟩

theorem trans (r : FixedTrip φ P x y h δ) (r' : FixedTrip φ P y z h' δ') :
    FixedTrip φ P x z (h + h') (δ + δ') := by
  classical
  obtain ⟨U, hu, he⟩ := r
  obtain ⟨V, hv, hf⟩ := r'
  exact mk (hu.trans hv) (by rw [Matrix.map_mul, hf, he, one_mul])

theorem reindex (r : FixedTrip φ P x y h δ) (e : κ ≃ ι) :
    FixedTrip φ P (x ∘ e) (y ∘ e) h δ := by
  classical
  obtain ⟨U, hu, he⟩ := r
  apply mk (hu.reindex e e)
  change (U.map φ).submatrix e e = 1
  rw [he, Matrix.submatrix_one_equiv]

theorem translate (r : FixedTrip φ P x y h δ) (g : G s R) :
    FixedTrip φ P (g * x ·) (g * y ·) h δ := by
  obtain ⟨U, hu, he⟩ := r
  exact ⟨U, hu.leftTranslate g, he⟩

theorem columns {u v : ι × κ → G s R}
    (r : ∀ k, FixedTrip φ P (fun i => u (i,k)) (fun i => v (i,k)) h δ) :
    FixedTrip φ P u v h δ := by
  classical
  choose U hu he using r
  apply mk (Good.blockDiagonal hu)
  rw [Matrix.blockDiagonal_map _ _ (map_zero _)]
  have eq : (fun k => (U k).map φ) = (1 : κ → Matrix ι ι (ZMod M)) := funext fun k => he k
  rw [eq, Matrix.blockDiagonal_one]

theorem batch {u v : ι × κ → G s R}
    (r : ∀ i, FixedTrip φ P (fun k => u (i,k)) (fun k => v (i,k)) h δ) :
    FixedTrip φ P u v h δ := by
  have swapped : FixedTrip φ P (u ∘ Prod.swap) (v ∘ Prod.swap) h δ := columns r
  exact swapped.reindex (Equiv.prodComm _ _)

theorem agree (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ δ * Fintype.card ι) :
    FixedTrip φ P x y 0 δ := by
  classical
  exact mk (Good.one P hxy) (Matrix.map_one _ (map_zero _) (map_one _))

end FixedTrip

namespace FixedRide

theorem ride (r : FixedRide φ P x y h δ) : Ride K P x y h δ :=
  ⟨r.forward.trip, r.backward.trip⟩

theorem mono (r : FixedRide φ P x y h δ) (hh : h ≤ h') (hd : δ ≤ δ') :
    FixedRide φ P x y h' δ' :=
  ⟨r.forward.mono hh hd, r.backward.mono hh hd⟩

theorem symm (r : FixedRide φ P x y h δ) : FixedRide φ P y x h δ :=
  ⟨r.backward, r.forward⟩

theorem trans (r : FixedRide φ P x y h δ) (r' : FixedRide φ P y z h' δ') :
    FixedRide φ P x z (h + h') (δ + δ') := by
  refine ⟨r.forward.trans r'.forward, ?_⟩
  rw [add_comm h, add_comm δ]
  exact r'.backward.trans r.backward

theorem reindex (r : FixedRide φ P x y h δ) (e : κ ≃ ι) :
    FixedRide φ P (x ∘ e) (y ∘ e) h δ :=
  ⟨r.forward.reindex e, r.backward.reindex e⟩

theorem translate (r : FixedRide φ P x y h δ) (g : G s R) :
    FixedRide φ P (g * x ·) (g * y ·) h δ :=
  ⟨r.forward.translate g, r.backward.translate g⟩

theorem columns {u v : ι × κ → G s R}
    (r : ∀ k, FixedRide φ P (fun i => u (i,k)) (fun i => v (i,k)) h δ) :
    FixedRide φ P u v h δ :=
  ⟨FixedTrip.columns (fun k => (r k).forward), FixedTrip.columns (fun k => (r k).backward)⟩

theorem batch {u v : ι × κ → G s R}
    (r : ∀ i, FixedRide φ P (fun k => u (i,k)) (fun k => v (i,k)) h δ) :
    FixedRide φ P u v h δ :=
  ⟨FixedTrip.batch (fun i => (r i).forward), FixedTrip.batch (fun i => (r i).backward)⟩

theorem agree (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ δ * Fintype.card ι) :
    FixedRide φ P x y 0 δ := by
  refine ⟨FixedTrip.agree hxy, FixedTrip.agree ?_⟩
  simpa only [ne_comm (a := y _)] using hxy

end FixedRide

end Consecutive.Gamma.Correction
