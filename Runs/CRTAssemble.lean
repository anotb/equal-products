module

public import Runs.CRTInverses
public import OAI.NumberTheory.ABC.Witt.Basic
public import OAI.NumberTheory.ABC.Witt.JetBasic
import Mathlib.Tactic.Ring

/-!
# Reassembling two systems of cleared jet identities

The two univariate partitions of unity can be evaluated at arbitrary
scalar polynomials. In the application these are the two base slots.
Therefore the additional degree cost is at most the common clearing
exponent in each vector, and the energy cost is exactly zero.
-/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset OAI.NumberTheory.ABC.Witt MvPolynomial

variable {K ι κ σ : Type*} [Field K] [DecidableEq ι] [DecidableEq κ]
variable {I : Finset ι} {J : Finset κ} {u : ι → K} {v : κ → K} {n : ℕ}
variable {p s : ℕ} [Fact p.Prime]

/-- A bounded partition for a single list of marks. -/
structure Partition (I : Finset ι) (u : ι → K) (n : ℕ) where
  E : ι → Polynomial K
  deg : ∀ i ∈ I, (E i).natDegree < n
  total : ∑ i ∈ I, E i * cofactor I u i ^ n = 1

def partition (hI : I.Nonempty) (hu : Set.InjOn u ↑I) (hn : 0 < n) :
    Partition I u n :=
  let h := bounded_inverses hI hu hn
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩

section General

variable {R : Type*} [CommRing R] [Algebra K R]
variable (A : Partition I u n) (B : Partition J v n)

theorem Partition.at_point (x : R) :
    ∑ i ∈ I, Polynomial.aeval x (A.E i) * Polynomial.aeval x (cofactor I u i) ^ n = 1 := by
  simpa only [map_sum, map_mul, map_pow, map_one] using congrArg (Polynomial.aeval x) A.total

/-- Sum the local representatives with product coefficients. -/
def combine (x y : R) (L : ι → κ → R) : R :=
  ∑ i ∈ I, ∑ j ∈ J, (Polynomial.aeval x (A.E i) * Polynomial.aeval y (B.E j)) * L i j

theorem combine_cleared (x y f : R) :
    combine A B x y (fun i j =>
      (Polynomial.aeval x (cofactor I u i) * Polynomial.aeval y (cofactor J v j)) ^ n * f) = f := by
  let U := fun i => Polynomial.aeval x (A.E i) * Polynomial.aeval x (cofactor I u i) ^ n
  let V := fun j => Polynomial.aeval y (B.E j) * Polynomial.aeval y (cofactor J v j) ^ n
  calc
    _ = (∑ i ∈ I, U i) * (∑ j ∈ J, V j) * f := by
      unfold combine
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [mul_pow]
      unfold U V
      ring
    _ = f := by rw [show ∑ i ∈ I, U i = 1 from A.at_point x,
      show ∑ j ∈ J, V j = 1 from B.at_point y, one_mul, one_mul]

theorem combine_fixed (x y g : R) (L : ι → κ → R) :
    combine A B x y (fun i j => g * L i j) = g * combine A B x y L := by
  simp only [combine, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

end General

variable (A : Partition I u n) (B : Partition J v n)

theorem assemble {x y g f : WP σ s K} {L : ι → κ → WP σ s K}
    {z : σ → W p s K} {d : ℝ}
    (h : ∀ i ∈ I, ∀ j ∈ J,
      Jet z d ((Polynomial.aeval x (cofactor I u i) *
        Polynomial.aeval y (cofactor J v j)) ^ n * f) (g * L i j)) :
    Jet z d f (g * combine A B x y L) := by
  convert Jet.sum (a := fun i => ∑ j ∈ J,
    (Polynomial.aeval x (A.E i) * Polynomial.aeval y (B.E j)) *
      ((Polynomial.aeval x (cofactor I u i) * Polynomial.aeval y (cofactor J v j)) ^ n * f))
    (b := fun i => ∑ j ∈ J,
      (Polynomial.aeval x (A.E i) * Polynomial.aeval y (B.E j)) * (g * L i j))
    (t := I) (fun i hi => Jet.sum (fun j hj =>
      (h i hi j hj).mul_left (Polynomial.aeval x (A.E i) * Polynomial.aeval y (B.E j)))) using 1
  · exact (combine_cleared A B x y f).symm
  · exact (combine_fixed A B x y g L).symm

omit [DecidableEq ι] [DecidableEq κ] in
theorem aeval_degree {x : MvPolynomial σ K} {w : σ → ℝ} {d : ℝ}
    (hx : Deg w d x) (hd : 0 ≤ d) (P : Polynomial K) (hP : P.natDegree < n) :
    Deg w (n * d) (Polynomial.aeval x P) := by
  rw [P.as_sum_support_C_mul_X_pow, map_sum]
  refine Deg.sum fun i hi => ?_
  rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  refine ((hx.pow i).C_mul _).mono (mul_le_mul_of_nonneg_right ?_ hd)
  exact Nat.cast_le.mpr ((Polynomial.le_natDegree_of_mem_supp _ hi).trans hP.le)

theorem combine_degree {x y : MvPolynomial σ K} {w : σ → ℝ}
    {D dx dy : ℝ} {L : ι → κ → MvPolynomial σ K}
    (hx : Deg w dx x) (hy : Deg w dy y) (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (hL : ∀ i ∈ I, ∀ j ∈ J, Deg w D (L i j)) :
    Deg w (n * dx + n * dy + D) (combine A B x y L) := by
  refine Deg.sum fun i hi => Deg.sum fun j hj => ?_
  exact ((aeval_degree hx hdx _ (A.deg i hi)).mul
    (aeval_degree hy hdy _ (B.deg j hj))).mul (hL i hi j hj)

variable [NeZero s]

omit [Fact p.Prime] in
theorem combine_energy {x y : σ} {D : ℝ} {L : ι → κ → WP σ s K}
    (hL : ∀ i ∈ I, ∀ j ∈ J, Deg (energy p) D (L i j)) :
    Deg (energy p) D (combine A B (X (x, 0)) (X (y, 0)) L) := by
  have hx : Deg (energy p) 0 (X (x, 0) : WP σ s K) := Deg.X (by simp [energy])
  have hy : Deg (energy p) 0 (X (y, 0) : WP σ s K) := Deg.X (by simp [energy])
  simpa using combine_degree A B hx hy le_rfl le_rfl hL

omit [Fact p.Prime] in
theorem combine_scaled {x y : σ} {D : ℝ} {L : ι → κ → WP σ s K}
    {r : σ → ℝ} (hrx : 0 ≤ r x) (hry : 0 ≤ r y)
    (hL : ∀ i ∈ I, ∀ j ∈ J, Deg (scaledWt p r) D (L i j)) :
    Deg (scaledWt p r) (n * r x + n * r y + D)
      (combine A B (X (x, 0)) (X (y, 0)) L) := by
  have hx : Deg (scaledWt p r) (r x) (X (x, 0) : WP σ s K) :=
    Deg.X (by simp [scaledWt, wt])
  have hy : Deg (scaledWt p r) (r y) (X (y, 0) : WP σ s K) :=
    Deg.X (by simp [scaledWt, wt])
  exact combine_degree A B hx hy hrx hry hL

end Consecutive.WittGrid.CRT
