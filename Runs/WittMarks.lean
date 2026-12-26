module

public import Runs.WittPacket
public import Mathlib.Data.Int.Interval

/-!
# Integer mark sets and translated intervals
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid
open Finset

def outer (k : ℕ) : Finset ℤ := Icc (-(10*k : ℤ)) (10*k)
def inner (k : ℕ) : Finset ℤ := Icc (-(2*k : ℤ)) (2*k)
def wide (k : ℕ) : Finset ℤ := Icc (-(6*k : ℤ)) (6*k)
def positive (l : ℕ) : Finset ℤ := Icc 1 l

variable {K : Type} [Field K] {k l p : ℕ} {i : ℤ}

theorem outer_nonempty (k : ℕ) : (outer k).Nonempty :=
  ⟨0,mem_Icc.mpr (by omega)⟩

theorem positive_nonempty (hl : 0 < l) : (positive l).Nonempty :=
  ⟨1,mem_Icc.mpr (by omega)⟩

@[simp] theorem outer_card (k : ℕ) : (outer k).card = 20*k+1 := by
  rw [outer,Int.card_Icc]
  omega

@[simp] theorem positive_card (l : ℕ) : (positive l).card = l := by
  rw [positive,Int.card_Icc]
  omega

theorem outer_le (hk : 0 < k) : (outer k).card ≤ 21*k := by
  rw [outer_card]
  omega

theorem wide_iff : i ∈ wide k ↔ -(6*k : ℤ) ≤ i ∧ i ≤ 6*k := mem_Icc

theorem inner_cover (h : i ∈ wide k) : inner k ⊆ (outer k).image (i + ·) := by
  rw [wide_iff] at h
  intro a ha
  rw [inner, mem_Icc] at ha
  exact mem_image.mpr ⟨a-i, mem_Icc.mpr (by omega), by omega⟩

theorem positive_cover (l : ℕ) : positive l ⊆ (positive l).image (0 + ·) := by
  intro i hi
  exact mem_image.mpr ⟨i,hi,zero_add i⟩

variable [CharP K p]

theorem outer_inj (hp : 20*k < p) : Set.InjOn (Int.cast : ℤ → K) ↑(outer k) := by
  intro i hi j hj he
  have hu := mem_Icc.mp (show i ∈ outer k from hi)
  have hv := mem_Icc.mp (show j ∈ outer k from hj)
  have h : i + 10*(k : ℤ) = j + 10*(k : ℤ) := by
    apply CharP.intCast_injOn_Ico K p
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · simp only [Int.cast_add, he]
  exact add_right_cancel h

theorem positive_inj (hp : l < p) : Set.InjOn (Int.cast : ℤ → K) ↑(positive l) := by
  intro i hi j hj he
  have hu := mem_Icc.mp (show i ∈ positive l from hi)
  have hv := mem_Icc.mp (show j ∈ positive l from hj)
  exact CharP.intCast_injOn_Ico K p ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ he

end Consecutive.WittGrid
