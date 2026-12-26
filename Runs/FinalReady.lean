module

public import Runs.FinalFrame

/-! # A calibrated detector, ordinary label space and common divisor -/

@[expose] public section
noncomputable section

namespace Consecutive.Final.Fixed

open Ratio Real Filter Realize Detect WittGrid

variable {l : ℕ}

abbrev Index (f : Frame l) (p : Params) := Fin (2 * radius f.g p.k + 1)

abbrev Label (f : Frame l) (p : Params) (ω M : ℝ) := Slot (f.len p ω M)

structure Ready (f : Frame l) (p : Params) (ω M : ℝ) : Prop where
  length : p.l = l
  power : p.b = f.b
  projected : p.m = f.z
  regime : Regime p f.N ω f.g M
  precision : f.prec ω
  large : 51 ≤ p.k
  degree : f.z ≤ p.k
  many : 16 ≤ f.g*p.k
  unit : 70*p.k ≤ ω*M
  small : 1 ≤ ω*p.k

namespace Ready

variable {f : Frame l} {p : Params} {ω M : ℝ}

variable (r : Ready f p ω M)
include r

theorem setup :
    FixedSetup p f.m f.A f.C₀ f.W₀ f.N (f.len p ω M)
      (xWeight p M) (yWeight p M) ω (gain p M) f.g (residual p M ω) f.R f.R := by
  have hpf : FixedParameters p.l f.m f.A p.b f.C₀ f.W₀ p.m := by
    rw [r.length,r.power,r.projected]
    exact f.P
  have hb : 6*((denExp f.m f.W₀:ℝ)+p.b+p.m+1)*ω ≤ f.g := by
    rw [r.power,r.projected]
    exact r.precision.2
  have hN : f.N = leadingScale p.m := by rw [r.projected]; rfl
  have h := r.regime.setup hpf hb r.large (r.projected.symm ▸ r.degree) hN
  dsimp only at h
  have hL : firstCount f.g f.N p.m = f.L := by rw [r.projected]; rfl
  have hJ : secondCount f.g p.m = f.J := by rw [r.projected]; rfl
  have hR : allowance p f.L f.J = f.R := by
    unfold allowance
    rw [r.length,r.power]
    rfl
  rw [hL,hJ,hR] at h
  exact h

theorem cap_eq : fixedC p f.A f.C₀ f.W₀ f.N f.R = f.C := by
  unfold fixedC
  rw [r.length,r.power,r.projected]
  rfl

theorem cutoff_eq : r.setup.cutoff = f.U*p.k := by
  rw [FixedSetup.cutoff,r.cap_eq]
  rfl

omit r in
theorem len_pos (e : Entry f.L f.J) : 0 < f.len p ω M e := lengths_pos _

theorem digits (e : Entry f.L f.J) : f.len p ω M e ≤ f.digits ω := by
  have h := r.regime.code_bound e
  rw [r.length,r.power,r.projected] at h
  exact h

theorem dim : Fintype.card (Label f p ω M) ≤ f.dim ω := slot_card_le r.digits

theorem count_lower : 4*f.g^2 ≤ Fintype.card (Index f p)*xWeight p M := by
  have hg := r.regime.gpos
  have hc := Regime.count_lower (p:=p) r.many
  rw [Fintype.card_fin]
  linarith only [mul_le_mul_of_nonneg_right hc r.regime.x_nonneg,
    mul_le_mul_of_nonneg_left r.regime.xlower hg.le]

theorem count_upper : Fintype.card (Index f p)*xWeight p M ≤ 2 := by
  rw [Fintype.card_fin]
  exact r.regime.count_bound

theorem offset_bound (i : Index f p) : |offset i| ≤ (p.k:ℤ) := by
  refine (offset_abs _).trans ?_
  have := r.regime.radius_small
  omega

theorem target :
    ∃ t : Index f p → Label f p ω M → ℤ, ∀ i, Realize.Target p (offset i) (t i) := by
  obtain ⟨T,hT⟩ := r.regime.targets f.L f.J
  exact ⟨fun i => T (offset i),fun i => hT _ (r.offset_bound i)⟩

theorem target_bound {i : Index f p} {t : Label f p ω M → ℤ}
    (ht : Realize.Target p (offset i) t) (j : Label f p ω M) :
    log ((t j).natAbs) ≤ 2*ω*M :=
  r.regime.actual_log r.unit r.small (r.offset_bound i) ht j

theorem common (i : Index f p) :
    shared p f.g ∣ p.D^p.b*p.t₀ (offset i) ∧
    log (p.t₀ (offset i)) ≤ (lead p M+ω)*M ∧
    (fixedΓ p (xWeight p M) (yWeight p M) (gain p M)-f.g)*M ≤ log (shared p f.g) :=
  r.regime.divisor (offset_abs i)

end Ready

end Consecutive.Final.Fixed
