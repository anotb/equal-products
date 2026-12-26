module

public import Runs.PriceBonus
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-! The geometry of the two evaluation registers. A general trapezoid
identity gives the exact widths at the three placements. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Real (exp log)

open OAI.NumberTheory.ABC.Cost MeasureTheory Flat Flat.Cap
open scoped RealInnerProductSpace

namespace Geometry

abbrev pt := Scene.pt

theorem dist_horiz {x y t : ℝ} (h : x ≤ y) :
    dist (pt x t) (pt y t) = y - x := by
  rw [Scene.dist_pt, sub_self]
  simpa using Real.sqrt_sq (sub_nonneg.mpr h)

theorem shadow_horiz {x y : ℝ} (h : x ≤ y) (t : ℝ) (v : Plane)
    (hv : 0 ≤ v 0) : ⟪pt x t, v⟫ ≤ ⟪pt y t, v⟫ := by
  simp [pt, Scene.pt, PiLp.inner_apply, Fin.sum_univ_two]
  exact mul_le_mul_of_nonneg_left h hv

theorem shadow_horiz_neg {x y : ℝ} (h : x ≤ y) (t : ℝ) (v : Plane)
    (hv : v 0 ≤ 0) : ⟪pt y t, v⟫ ≤ ⟪pt x t, v⟫ := by
  simp [pt, Scene.pt, PiLp.inner_apply, Fin.sum_univ_two]
  exact mul_le_mul_of_nonpos_left h hv

/-- A point on a horizontal side does not affect width. -/
theorem width_along {s : Finset Plane} {x y z t : ℝ}
    (hx : pt x t ∈ s) (hy : pt y t ∈ s) (hz : z ∈ Set.Icc x y) :
    width (insert (pt z t) s) = width s := by
  rw [width_eq, width_eq]
  refine congrArg (fun f : Plane → ℝ => Real.sqrt (2 * Real.pi) * ∫ v, f v ∂μ) ?_
  funext v
  rw [ins ⟨_, hx⟩, max_eq_right]
  rcases le_total 0 (v 0) with hv | hv
  · exact (shadow_horiz hz.2 t v hv).trans (le_support hy v)
  · exact (shadow_horiz_neg hz.1 t v hv).trans (le_support hx v)

/-- Two horizontal sides, with no assumptions on how their horizontal
projections overlap. The same calculation covers degenerate sides. -/
theorem trapezoid {x y u v : ℝ} (hxy : x ≤ y) (huv : u ≤ v) (z t : ℝ) :
    width {pt x z, pt u t, pt v t, pt y z} =
      (dist (pt x z) (pt u t) + (v - u) + dist (pt v t) (pt y z) + (y - x)) / 2 := by
  let A := pt x z
  let L := pt u t
  let M := pt v t
  let T := pt y z
  have hs (q : Plane) :
      Cap.support {A, L, M, T} q + Cap.support {A, M} q =
      Cap.support {A, M, T} q + Cap.support {A, M, L} q := by
    rw [show ({A, L, M, T} : Finset Plane) = {L, T, A, M} by ext; simp; tauto]
    rw [show ({A, M, T} : Finset Plane) = {T, A, M} by ext; simp; tauto]
    rw [show ({A, M, L} : Finset Plane) = {L, A, M} by ext; simp; tauto]
    rw [ins (Finset.insert_nonempty ..), ins (Finset.insert_nonempty ..),
      ins (Finset.insert_nonempty ..)]
    rcases le_total 0 (q 0) with h | h
    · have he : ⟪L, q⟫ ≤ Cap.support {A, M} q :=
        (shadow_horiz huv t q h).trans (le_support (by simp [M]) q)
      rw [max_eq_right (he.trans (le_max_right ..)), max_eq_right he]
    · have he : ⟪T, q⟫ ≤ Cap.support {A, M} q :=
        (shadow_horiz_neg hxy z q h).trans (le_support (by simp [A]) q)
      rw [max_eq_right he, add_comm]
  have h : width {A, L, M, T} + dist A M = width {A, M, T} + width {A, M, L} := by
    rw [← width_pair, width_eq, width_eq, width_eq, width_eq, ← mul_add, ← mul_add,
      ← integral_add (Cap.integrable _) (Cap.integrable _),
      ← integral_add (Cap.integrable _) (Cap.integrable _)]
    exact congrArg _ (integral_congr_ae (.of_forall hs))
  rw [width_triangle, width_triangle, perim3, perim3, dist_comm M L, dist_comm T A,
    dist_comm L A, show dist L M = v - u from dist_horiz huv,
    show dist A T = y - x from dist_horiz hxy] at h
  change width {A, L, M, T} = (dist A L + (v-u) + dist M T + (y-x)) / 2
  linarith only [h]

end Geometry

end Consecutive.Price
