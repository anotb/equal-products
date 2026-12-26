module

public import Runs.GammaCorrect
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition
public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

@[expose] public section

/-! Effect of the correction on relative discrepancy rank. -/

noncomputable section

namespace Consecutive.Gamma.Correction

open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport.Hermite
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport (discrepancy discrepancy_apply discrepancy_mul)

variable {m ν b M p : ℕ} [Fact p.Prime] {V : Type} {P : Packet V p}
    {x y : Slot m ν → V} {cost C : ℝ}
    {U W : Matrix (Slot m ν) (Slot m ν) (ZMod p)}

/-- The masks at a node are identical for every Taylor order. -/
def ConstantAtNodes (x : Slot m ν → V) : Prop :=
  ∀ i j : Slot m ν, i.1 = j.1 → x i = x j

theorem discrepancy_node (P : Packet V p) (hx : ConstantAtNodes x) (hU : NodeLocal U) :
    discrepancy (P.F ∘ x) (P.F ∘ x) U = 0 := by
  ext i j
  by_cases h : i.1.1 = j.1.1
  · simp [discrepancy_apply, hx _ _ h]
  · simp [discrepancy_apply, hU _ _ h]

theorem leaks_left (h : Leaks P x y U cost) (hy : ConstantAtNodes y) (hW : NodeLocal W) :
    Leaks P x y (W * U) cost := by
  rw [Leaks, discrepancy_mul _ (P.F ∘ y), discrepancy_node P hy hW, Matrix.zero_mul, add_zero]
  exact LowRank.mul_left h _

theorem leaks_right (h : Leaks P x y U cost) (hx : ConstantAtNodes x) (hW : NodeLocal W) :
    Leaks P x y (U * W) cost := by
  rw [Leaks, discrepancy_mul _ (P.F ∘ x), discrepancy_node P hx hW, Matrix.mul_zero, zero_add]
  exact LowRank.mul_right h _

theorem bad_card (m ν b : ℕ) (V : Type) [Fintype V] :
    Fintype.card {i : Slot m ν × V // ν < i.1.2.val + b} ≤ m * b * Fintype.card V := by
  let g : {i : Slot m ν × V // ν < i.1.2.val + b} → (Fin m × Fin b) × V :=
    fun i => ((i.val.1.1, ⟨ν - 1 - i.val.1.2.val, by have := i.property; omega⟩), i.val.2)
  have hi : Function.Injective g := by
    intro i j e
    simp only [g, Prod.mk.injEq, Fin.mk.injEq] at e
    exact Subtype.ext (Prod.ext (Prod.ext e.1.1 (Fin.ext (by omega))) e.2)
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective g hi

/-- Replacing an arbitrary suffix of at most b orders per node costs at most
b/ν times the packet-to-input dimension ratio. -/
theorem leaks_patch (h : Leaks P x y U cost) (hν : 0 < ν)
    (hd : (Fintype.card P.V : ℝ) ≤ C * Fintype.card P.B)
    (he : ∀ i j : Slot m ν, i.2.val + b ≤ ν → W i j = U i j) :
    Leaks P x y W (cost + (b : ℝ) / ν * C) := by
  let D := discrepancy (P.F ∘ x) (P.F ∘ y) W - discrepancy (P.F ∘ x) (P.F ∘ y) U
  have hbad : LowRank ((b : ℝ) / ν * C * Fintype.card (Slot m ν) * Fintype.card P.B) D := by
    refine (LowRank.of_rows (fun i => ν < i.1.2.val + b) ?_).mono ?_
    · intro i j hi
      simp only [D, Matrix.sub_apply, discrepancy_apply, he _ _ (le_of_not_gt hi), sub_self]
    · apply (Nat.cast_le.mpr (bad_card m ν b P.V)).trans
      rw [Nat.cast_mul, Nat.cast_mul, show Fintype.card (Slot m ν) = m * ν by simp [Slot],
        Nat.cast_mul]
      apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (m : ℝ) * b)).trans
      exact le_of_eq (by field_simp)
  rw [Leaks, add_mul, add_mul]
  have hs := LowRank.add h hbad
  simpa only [D, add_sub_cancel] using hs

theorem leaks_corrected {R : Type} [CommRing R] (φ : R →+* ZMod M)
    (ρ : R →+* ZMod p) {u : R}
    (hunit : IsUnit (matrix (m := m) (ν := ν) (0 : ZMod M)).det)
    (hx : ConstantAtNodes x) (hy : ConstantAtNodes y)
    (h : Leaks P x y (matrix (ρ u)) cost) (hν : 0 < ν)
    (hd : (Fintype.card P.V : ℝ) ≤ C * Fintype.card P.B) :
    Leaks P x y ((corrected m ν b φ u).map ρ) (cost + (b : ℝ) / ν * C) := by
  have hmix : Leaks P x y ((mixed (m := m) (ν := ν) φ u).map ρ) cost := by
    rw [mixed, Matrix.map_mul, Matrix.map_mul, matrix_map]
    have hl : NodeLocal (mix (m := m) (ν := ν) (φ u)) := mix_off _
    exact leaks_right (leaks_left h hy ((hl.lift R).map ρ)) hx ((normalize_local hunit).map ρ)
  apply leaks_patch hmix hν hd
  intro i j hi
  simp [corrected, patch, hi]

end Consecutive.Gamma.Correction
