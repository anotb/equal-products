module

public import Runs.ProjRect

/-!
# Lifting an ordinary detector to the Witt derivatives

The detector only needs the projected B and its bidegree. This file
handles the coefficients uniformly over translated summands.
-/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)
open scoped Polynomial

variable {K : Type} [Field K] {p m D z e k l b C₀ : ℕ}
  {g f : WP Bool (m+1) K} {B : MvPolynomial Bool K} {dx dy : ℝ}

structure TwoBounds (p : ℕ) (dx dy e : ℝ) (g : WP Bool (m+1) K) : Prop where
  deg : ∀ v : Bool → ℝ, (∀ i, 0 ≤ v i) →
    Deg (scaledWt p v) ((dx * v false + dy * v true) * (p:ℝ)^m) g
  en : Deg (energy p) (e * (p:ℝ)^m) g

namespace TwoBounds
variable {u x y c : ℝ}

theorem of_rows (hx : Deg (row p false) (dx * (p:ℝ)^m) g)
    (hy : Deg (row p true) (dy * (p:ℝ)^m) g)
    (he : Deg (energy p) (u * (p:ℝ)^m) g) : TwoBounds p dx dy u g :=
  ⟨fun _ => scaled_of_rows hx hy, he⟩

theorem rows (h : TwoBounds p dx dy u g) :
    Deg (row p false) (dx * (p:ℝ)^m) g ∧ Deg (row p true) (dy * (p:ℝ)^m) g := by
  constructor
  · simpa [row] using h.deg (fun j => if j = false then 1 else 0) (fun j => by split <;> simp)
  · simpa [row] using h.deg (fun j => if j = true then 1 else 0) (fun j => by split <;> simp)

theorem mono (h : TwoBounds p dx dy u g) (hx : dx ≤ x) (hy : dy ≤ y) (hu : u ≤ c) :
    TwoBounds p x y c g :=
  ⟨fun v hv => (h.deg v hv).mono (by have := hv false; have := hv true; gcongr),
   h.en.mono (by gcongr)⟩

theorem mul (h : TwoBounds p dx dy u g) (h' : TwoBounds p x y c f) :
    TwoBounds p (dx+x) (dy+y) (u+c) (g*f) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · rw [add_mul dx, add_mul dy, add_add_add_comm, add_mul]
    exact (h.deg v hv).mul (h'.deg v hv)
  · rw [add_mul]
    exact h.en.mul h'.en

theorem bases (hx : B.degreeOf false ≤ k) (hy : B.degreeOf true ≤ l) :
    TwoBounds p k l 0 (toBases p m B) :=
  of_rows (toBases_deg hx) (toBases_deg hy) (by rw [zero_mul]; exact toBases_en _)

theorem bases_mul (h : TwoBounds p D z e g) (hx : B.degreeOf false ≤ k)
    (hy : B.degreeOf true ≤ l) :
    TwoBounds p (↑(k+D : ℕ)) (↑(l+z : ℕ)) e (toBases p m B * g) := by
  simpa only [Nat.cast_add, zero_add] using (bases hx hy).mul h
end TwoBounds

variable [Fact p.Prime] [CharP K p]

/-- One projected polynomial, uniform in the integer shift. -/
structure Projected (p : ℕ) [Fact p.Prime] (D z e : ℕ) (f : WP Bool (m+1) K)
    (B : MvPolynomial Bool K) : Prop where
  ne : B ≠ 0
  degX : B.degreeOf false ≤ D
  degY : B.degreeOf true ≤ z
  coefficients : ∃ (S : Finset (Bool × Fin (m+1) →₀ ℕ))
      (u : (Bool → ℤ) → (Bool × Fin (m+1) →₀ ℕ) → WP Bool (m+1) K),
    (∀ t ∈ S, weight (wt p) t ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p : ℝ)^m) ∧
    (∀ r t, TwoBounds p D z e (u r t)) ∧
    ∀ r : Bool → ℤ,
      toBases p m (Elim.move (r false : K) (r true : K) B) =
      ∑ t ∈ S, u r t * atShift p r (invDeriv p t f)

theorem Witness.projected [PerfectRing K p] {ι : Type} {a : ℕ}
    {Z : ι → Bool → W p (m+1) K} (hf : Witness b C₀ dx dy Z f)
    (hC : C₀ ≤ a) (hx : dx ≤ k * (a : ℝ)) (hy : dy ≤ l * (a : ℝ))
    (hp : Projection.cap m a < p) :
    ∃ B, Projected p (k * Projection.cap m a) (l * Projection.cap m a)
      (Projection.cap m a) f B := by
  obtain ⟨B,S,u,hn,hx',hy',ht,hux,huy,hue,he⟩ := hf.project_shift hC hx hy hp
  refine ⟨B, hn, hx', hy', S, u, ht, fun r t => ?_, he⟩
  rw [Nat.cast_mul, Nat.cast_mul]
  exact TwoBounds.of_rows (hux r t) (huy r t) (hue r t)

omit [CharP K p] in
/-- Lift any polynomial identity whose factors are integer translates of B. -/
theorem Projected.lift {ι : Type*} [Fintype ι] (hB : Projected p D z e f B)
    (r : ι → Bool → ℤ) {T : MvPolynomial Bool K} {Q : ι → MvPolynomial Bool K}
    (hT : T = ∑ j, Q j * Elim.move (r j false : K) (r j true : K) B)
    (hx : ∀ j, (Q j).degreeOf false ≤ k) (hy : ∀ j, (Q j).degreeOf true ≤ l) :
    ∃ S : Finset (Bool × Fin (m+1) →₀ ℕ),
      ∃ u : (ι × ↥S) → WP Bool (m+1) K,
      (∀ t ∈ S, weight (wt p) t ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p : ℝ)^m) ∧
      (∀ i, TwoBounds p (↑(k+D : ℕ)) (↑(l+z : ℕ)) e (u i)) ∧
      toBases p m T = ∑ i, u i * atShift p (r i.1) (invDeriv p i.2.val f) := by
  obtain ⟨S,v,ht,hv,he⟩ := hB.coefficients
  refine ⟨S, fun i => toBases p m (Q i.1) * v (r i.1) i.2.val, ht,
    fun i => (hv _ _).bases_mul (hx _) (hy _), ?_⟩
  rw [hT, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, he, Finset.mul_sum]
  simpa only [mul_assoc, Finset.attach_eq_univ] using
    (Finset.sum_attach S (fun t =>
      toBases p m (Q j) * (v (r j) t * atShift p (r j) (invDeriv p t f)))).symm

end Consecutive.WittGrid
