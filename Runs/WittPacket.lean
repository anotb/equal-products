module

public import Runs.WittNormalize
public import Runs.CRTContact
public import Runs.ProjFixed

/-!
# Simultaneous contact and projection

The nonzero polynomial, contact multipliers and base projection refer
to the same input, derivative convention and coordinate order.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

variable {p m b C W₀ e D E k l : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {dx dy : ℝ} {I J H T : Finset ℤ} {f : WP Bool (m+1) K}
  {B : MvPolynomial Bool K}

def marks (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] (I J : Finset ℤ)
    (x : ↥I × ↥J) : Bool → W p (m+1) K :=
  point p (m+1) K x.1 x.2

def admissible (p : ℕ) (a : Bool × Fin (m+1) →₀ ℕ) : Prop :=
  weight (wt p) a ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p:ℝ)^m

structure Packet (p : ℕ) [Fact p.Prime] (b C W₀ D E e : ℕ) (dx dy : ℝ)
    (I J : Finset ℤ) (f : WP Bool (m+1) K) (B : MvPolynomial Bool K) : Prop where
  ne : f ≠ 0
  bounds : TwoBounds p dx dy C f
  contact : ∀ a, admissible p a → ∃ L, Contact (p:=p) b W₀ dx dy I J f a L
  projected : Projected p D E e f B

theorem TwoBounds.shifted {c : ℝ} (hf : TwoBounds p dx dy c f)
    (r : Bool → ℤ) (a : Bool × Fin (m+1) →₀ ℕ) :
    TwoBounds p dx dy c (atShift p r (invDeriv p a f)) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · exact (((hf.deg v hv).invDeriv_scaled a).mono
      (sub_le_self _ (weight_nonneg (scaledWt_nonneg p hv) _))).shift_scaled hv _
  · exact ((hf.en.energy_invDeriv a).mono
      (sub_le_self _ (weight_nonneg (energy_nonneg p) _))).shift_energy _

variable [CharP K p]

theorem Witness.packet [PerfectRing K p] {a : ℕ}
    (hf : Witness b C dx dy (marks p m K I J) f)
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hu : Set.InjOn (Int.cast : ℤ → K) ↑I) (hv : Set.InjOn (Int.cast : ℤ → K) ↑J)
    (hx : 0 ≤ dx) (hy : 0 ≤ dy) (hC : C ≤ a)
    (hx' : dx ≤ k * (a : ℝ)) (hy' : dy ≤ l * (a : ℝ))
    (hp : Projection.cap m a < p) :
    ∃ B, Packet p b C (CRT.bound m b C) (k * Projection.cap m a)
      (l * Projection.cap m a) (Projection.cap m a) dx dy I J f B := by
  obtain ⟨B,hB⟩ := hf.projected hC hx' hy' hp
  refine ⟨B, hf.ne, TwoBounds.of_rows hf.degX hf.degY hf.en, ?_, hB⟩
  exact fun _ ht => CRT.contact hI hJ hu hv hx hy
    ⟨hf.degX,hf.degY,hf.en⟩ (fun i hi j hj => hf.localOrder (⟨i,hi⟩,⟨j,hj⟩)) ht

theorem Packet.centered (h : Packet p b C W₀ D E e dx dy I J f B)
    (r : Bool → ℤ) (hH : H ⊆ I.image (r false + ·)) (hT : T ⊆ J.image (r true + ·))
    (a : Bool × Fin (m+1) →₀ ℕ) (ha : admissible p a) :
    TwoBounds p dx dy C (atShift p r (invDeriv p a f)) ∧
    ∃ L, Centered (p:=p) b W₀ (dx+2*W₀*I.card) (dy+2*W₀*J.card)
      H T (atShift p r (invDeriv p a f)) L := by
  obtain ⟨L,hL⟩ := h.contact a ha
  exact ⟨h.bounds.shifted r a,hL.center r hH hT⟩

theorem Packet.normalized (h : Packet p b C W₀ D E e dx dy I J f B)
    (r : Bool → ℤ) (hH : H ⊆ I.image (r false + ·)) (hT : T ⊆ J.image (r true + ·))
    (a : Bool × Fin (m+1) →₀ ℕ) (ha : admissible p a) (κ : Bool → W p (m+1) K) :
    TwoBounds p dx dy C (atShift p r (invDeriv p a f)) ∧
    ∃ L, SixContact b W₀ (dx+2*W₀*I.card) (dy+2*W₀*J.card)
      H T κ (atShift p r (invDeriv p a f)) L := by
  obtain ⟨h',L,hL⟩ := h.centered r hH hT a ha
  exact ⟨h',_,hL.normalize κ⟩

end Consecutive.WittGrid
