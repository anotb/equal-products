module

public import Runs.FinalDimension
public import Runs.FibreScale
public import Runs.DetectScale

/-! # Fixed parameters before digit and fibre precision are chosen -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

/-- These parameters depend only on the length which stays fixed.
The symbol z is the fixed capacity of the second coordinate. -/
structure Frame (l : ℕ) where
  m : ℕ
  A : ℕ
  b : ℕ
  C₀ : ℕ
  W₀ : ℕ
  z : ℕ
  many : 10^6 ≤ m
  P : FixedParameters l m A b C₀ W₀ z

variable {l : ℕ}

theorem frame_exists (hl : 0 < l) : Nonempty (Frame l) := by
  obtain ⟨m,A,b,C,W,z,hm,hp⟩ := fixed_parameters_large hl
  exact ⟨⟨m,A,b,C,W,z,hm,hp⟩⟩

namespace Frame

variable (f : Frame l)

def g (_ : Frame l) : ℝ := gap l
def N := leadingScale f.z
def L := firstCount f.g f.N f.z
def J := secondCount f.g f.z
def R := entryAllowance f.L f.J l f.b + 3
def C := fixedCap f.A f.b l f.N f.z f.C₀ f.W₀ f.R
def U := cutoffScale f.N f.L f.C f.g
def dim (ω : ℝ) := dimCap f.L f.J l f.b f.z f.N ω
def digits (ω : ℝ) := limitLen f.L f.J l f.b f.z f.N ω
def prec (ω : ℝ) : Prop :=
  0 < ω ∧ 6*((denExp f.m f.W₀ : ℝ)+f.b+f.z+1)*ω ≤ f.g

def B (ε : ℝ) (k : ℕ) := Fibre.clearing (Fibre.fibreDegree ε k) (f.U*k)

def inst (ω ε : ℝ) (b₀ x k y : ℕ) : Params :=
  parameter x k y l b₀ (f.B ε k) f.b f.z ω

def len (p : Params) (ω M : ℝ) := code p ω M f.L f.J

theorem gpos (hl : 0 < l) : 0 < f.g := gap_pos hl

theorem Rge : 100 ≤ f.R :=
  (allowance_big _ _ _ _).trans (le_add_of_nonneg_right (by norm_num))

theorem cap_ge : 1 ≤ f.C := by
  have hR : 0 ≤ f.R := by linarith only [f.Rge]
  unfold C fixedCap cap
  have h₁ : (0:ℝ) ≤ 2*f.b + f.N + (f.z : ℝ) := by positivity
  have h₂ : (0:ℝ) ≤ 2*f.A + 42*f.W₀ + 2*f.W₀*l + 3*f.W₀*f.R + 1 := by positivity
  linarith only [h₁,h₂,hR,Nat.cast_nonneg (α:=ℝ) f.z,Nat.cast_nonneg (α:=ℝ) f.C₀,
    Nat.cast_nonneg (α:=ℝ) f.W₀]

theorem Cpos : 0 < f.C := zero_lt_one.trans_le f.cap_ge

theorem Upos : 0 < f.U := cutoffScale_pos ..

theorem Bpos (ε : ℝ) (k : ℕ) : 0 < f.B ε k := Fibre.clearing_pos _ _

theorem rho_pos (hl : 0 < l) : 0 < rhoLimit f.C f.g :=
  rhoLimit_pos f.Cpos.le (f.gpos hl)

theorem precision (hl : 0 < l) (η : ℝ) (hη : 0 < η) :
    ∃ ω : ℝ, f.prec ω ∧ ω ≤ η := by
  obtain ⟨ω,hω,hω',hs⟩ := choose_precision (m:=f.m) (W:=f.W₀) (b:=f.b) (z:=f.z) hl η hη
  exact ⟨ω,⟨hω,hs⟩,hω'⟩

theorem epsilon {ω : ℝ} (hp : f.prec ω) (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧ ε ≤ η ∧ f.U*ε ≤ ω/8 := by
  have hU : (0:ℝ) < f.U := Nat.cast_pos.mpr f.Upos
  have ho := hp.1
  let ε := min (1/4) (min η (ω/8/f.U))
  have he : 0 < ε := by unfold ε; positivity
  have h₁ : ε ≤ 1/4 := min_le_left _ _
  have h₂ : ε ≤ min η (ω/8/f.U) := min_le_right _ _
  exact ⟨ε,he,by linarith only [h₁],h₂.trans (min_le_left _ _),
    (le_div_iff₀' hU).mp (h₂.trans (min_le_right _ _))⟩

end Frame

end Consecutive.Final.Fixed
