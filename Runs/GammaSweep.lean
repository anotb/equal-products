module

public import Runs.GammaNodes

@[expose] public section

/-! One sweep along a family of curves, followed by the central two-sweep diagram. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {s t m ν : ℕ}
    {R : Type} [CommRing R] {K : Type} [Field K] [Algebra (𝓞 K) R]
    [NeZero t] {P : Family s t} {δ ε cost loss : ℝ}

/-- Parallel transports for a fixed second index. -/
theorem ride_columns {x y : ι × κ → G s R}
    (h : ∀ k, Ride K P (fun i => x (i,k)) (fun i => y (i,k)) cost loss) :
    Ride K P x y cost loss := by
  have swapped : Ride K P (x ∘ Prod.swap) (y ∘ Prod.swap) cost loss := Ride.batch h
  exact swapped.reindex (Equiv.prodComm ι κ)

/-- Slots at integer nodes, indexed by the pair of labels and the Taylor coordinate. -/
def samples (m ν : ℕ) (f : ℤ →+* R) (h : ι → G s ℤ) (p : κ → ℤ[X])
    (Q : ℤ[X]) (x : R) (a : (ι × κ) × Fin m × Fin ν) : G s R :=
  points f h p Q (x + a.2.1.val) a.1

def repeated (m ν : ℕ) (g : ι × κ → G s R) : (ι × κ) × Fin m × Fin ν → G s R :=
  g ∘ Prod.fst

variable {h : ι → G s ℤ} {p : κ → ℤ[X]} {Q : ℤ[X]}

theorem insert_nodes (f : ℤ →+* R) (x : R)
    (hm : ∀ j : Fin m,
      Match (nodeEquiv s Q (j.val : ℤ) ∘ labels h p) (labels h p) δ) :
    Ride K P (repeated m ν (points f h p Q x)) (samples m ν f h p Q x) 0 δ := by
  apply ride_columns
  intro j
  apply Ride.of_match
  change Match (points f h p Q x) (points f h p Q (x + j.1.val)) δ
  rw [points_node]
  exact ((hm j.1).map (realize f Q x)).symm

theorem along_nodes (f : ℤ →+* R) (η : R) (h : ι → G s ℤ)
    (lines : ∀ k, Ride K P
      (fun j : Fin m × Fin ν => mask s ((p k + Q).map f) (j.1.val : R))
      (fun j => mask s ((p k + Q).map f) (η + j.1.val)) cost loss) :
    Ride K P (samples m ν f h p Q 0) (samples m ν f h p Q η) cost loss := by
  apply Ride.batch
  intro a
  simpa only [samples, zero_add, points, Function.comp_apply, labels, realize] using
    (lines a.2).leftTranslate (Unitriangular.map f (h a.1))

theorem sweep (f : ℤ →+* R) (η : R)
    (hm : ∀ j : Fin m,
      Match (nodeEquiv s Q (j.val : ℤ) ∘ labels h p) (labels h p) δ)
    (lines : ∀ k, Ride K P
      (fun j : Fin m × Fin ν => mask s ((p k + Q).map f) (j.1.val : R))
      (fun j => mask s ((p k + Q).map f) (η + j.1.val)) cost loss) :
    Ride K P (repeated m ν (points f h p Q 0)) (repeated m ν (points f h p Q η))
      cost (2 * δ + loss) := by
  have along := along_nodes f η h lines
  have r := ((insert_nodes f 0 hm).trans along).trans (insert_nodes f η hm).symm
  exact r.mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem insert_initial (f : ℤ →+* R)
    (hm : ∀ k, Match (fun i => h i * mask s (p k) 0) h ε) :
    Ride K P (repeated m ν (fun a : ι × κ => Unitriangular.map f (h a.1)))
      (repeated m ν (points f h p 0 0)) 0 ε := by
  apply Ride.pullback (f := Prod.fst) _ EvenFibers.fst
  apply ride_columns
  intro k
  apply Ride.of_match
  simpa only [points, Function.comp_apply, realize, labels, add_zero, map_mul, mask_map, map_zero]
    using ((hm k).map (Unitriangular.map f)).symm

variable [NeZero s] {η b : R}

omit [Fintype ι] [Fintype κ] in
theorem points_endpoints (f : ℤ →+* R) (h : ι → G s ℤ) (p : κ → ℤ[X])
    (h0 : X ^ s ∣ Q) (hx : (X - C η) ^ s ∣ Q.map f - C b) :
    points f h p Q 0 = points f h p 0 0 ∧
    points f h p Q η = fun a => central s ((-(s.factorial : R)) ^ (s-1) * b) *
      points f h p 0 η a := by
  have h0' : (X : R[X]) ^ s ∣ Q.map f := by simpa using map_dvd (mapRingHom f) h0
  constructor
  · funext a
    simp only [points, Function.comp_apply, realize, labels, add_zero, Polynomial.map_add,
      mask_add_zero_of_dvd _ h0']
  · funext a
    simp only [points, Function.comp_apply, realize, labels, add_zero, Polynomial.map_add,
      mask_add_of_dvd _ hx, ← mul_assoc, central_comm s _ (Unitriangular.map f (h a.1))]

/-- Compose the two sweeps, using the second one backwards and translated
by the central end value. No increase in the repetition count occurs. -/
theorem shuttle_of_sweeps [Nonempty ι] [Nonempty κ] [NeZero m] [NeZero ν]
    (f : ℤ →+* R) (h0 : X ^ s ∣ Q) (hx : (X - C η) ^ s ∣ Q.map f - C b)
    (hm : ∀ k, Match (fun i => h i * mask s (p k) 0) h ε)
    (viaQ : Ride K P (repeated m ν (points f h p Q 0))
      (repeated m ν (points f h p Q η)) cost loss)
    (via0 : Ride K P (repeated m ν (points f h p 0 0))
      (repeated m ν (points f h p 0 η)) cost loss) :
    Shuttle K P (fun i => Unitriangular.map f (h i))
      (fun i => central s ((-(s.factorial : R)) ^ (s-1) * b) * Unitriangular.map f (h i))
      (2 * cost) (2 * ε + 2 * loss) (Fintype.card ((ι × κ) × Fin m × Fin ν)) := by
  obtain ⟨e0, eη⟩ := points_endpoints f h p h0 hx
  rw [e0, eη] at viaQ
  have first : Ride K P (repeated m ν (fun a : ι × κ => Unitriangular.map f (h a.1)))
      (repeated m ν (points f h p 0 0)) 0 ε := insert_initial f hm
  have back := (first.trans via0).symm.leftTranslate
    (central s ((-(s.factorial : R)) ^ (s-1) * b))
  have all := (first.trans viaQ).trans back
  have even : EvenFibers (fun a : (ι × κ) × Fin m × Fin ν => a.1.1) :=
    EvenFibers.fst.comp EvenFibers.fst
  exact Shuttle.of_ride even even (all.mono (le_of_eq (by ring)) (le_of_eq (by ring)))

end Consecutive.Gamma
