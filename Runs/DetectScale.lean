module

public import Runs.DetectCertificates

/-!
# Uniform constants for the fixed detector

All widths are chosen in the order used in the arithmetic argument. The
upper bound on ρ and the coefficient of k in the factorial cutoff depend
only on the capacity and the saving. The upper bound on the number of
slots may also depend on the digit precision.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open Consecutive.WittGrid Consecutive.Realize Consecutive.Final

theorem fixed_parameters_large {l : ℕ} (hl : 0 < l) :
    ∃ m A b C₀ W₀ a, 10^6 ≤ m ∧ FixedParameters l m A b C₀ W₀ a := by
  obtain ⟨m,A,b,C₀,W₀,a,hm,hA,hb,hC,ha,h⟩ := fixed_detector_large hl
  exact ⟨m,A,b,C₀,W₀,a,hm,(show 0 < 10^6 by norm_num).trans_le hm,hA,hb,hC,ha,h⟩

def rhoLimit (c g : ℝ) := min (1/4) (min (g / (3*(c+1))) (g/8))

theorem rhoLimit_pos {c g : ℝ} (hc : 0 ≤ c) (hg : 0 < g) : 0 < rhoLimit c g := by
  unfold rhoLimit; positivity

/-- The common bound U k for the ordinary factorial indices and table.
The first argument L here is the horizontal table index, not its cardinal. -/
def cutoffScale (N L : ℕ) (c g : ℝ) := N + L + 5 + ⌈(c+2)/(32*g)⌉₊

theorem cutoffScale_pos (N L : ℕ) (c g : ℝ) : 0 < cutoffScale N L c g := by
  unfold cutoffScale; omega

theorem cutoffScale_large (N L : ℕ) (c : ℝ) {g : ℝ} (hg : 0 < g) :
    c + 2 < cutoffScale N L c g * (32*g) := by
  apply (div_lt_iff₀ (by positivity : 0 < 32*g)).mp
  apply lt_of_le_of_lt (Nat.le_ceil _)
  rw [Nat.cast_lt]
  unfold cutoffScale
  omega

variable {Λ : Type} [Fintype Λ] {δ : Λ → ℤ} {k : ℕ}

theorem offset_count (hδ : ∀ i, |δ i| ≤ (k:ℤ)) (hi : Function.Injective δ) :
    Fintype.card Λ ≤ 2*k+1 := by
  let j : Λ → Fin (2*k+1) := fun i => ⟨(δ i + k).toNat, by have := abs_le.mp (hδ i); omega⟩
  have hj : Function.Injective j := by
    intro a b h
    apply hi
    have h' := congrArg Fin.val h
    dsimp only [j] at h'
    have ha := abs_le.mp (hδ a)
    have hb := abs_le.mp (hδ b)
    omega
  simpa using Fintype.card_le_of_injective j hj

namespace FixedSetup

variable {P : Params} {m A C₀ W₀ N L J T j : ℕ} {len : Entry L J → ℕ}
  {wx wy ω Δ g rs qs R ρ : ℝ}
  (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
include h

theorem cap_pos : 0 < fixedC P A C₀ W₀ N R :=
  zero_lt_one.trans_le (h.budget.capped C₀).key

theorem plan (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit (fixedC P A C₀ W₀ N R) g) :
    Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) 3 ρ := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  have hc := h.cap_pos
  refine ⟨hc.le,by norm_num,h.budget.saving,by linarith [h.budget.small],h.gamma_low,hρ,h₁,?_,?_⟩
  · have ha := (le_div_iff₀ (by positivity)).mp h₃
    linarith
  · linarith

theorem three (hd : ∀ i, |δ i| ≤ (P.k:ℤ)) (hi : Function.Injective δ) :
    Fintype.card Λ ≤ 3 * P.k := by
  have := h.budget.pos
  have := offset_count hd hi
  omega

theorem separator (hd : ∀ i, |δ i| ≤ (P.k:ℤ)) (hi : Function.Injective δ) :
    Fintype.card Λ * wx ≤ 3 := by
  have hc := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (h.three hd hi)) h.x_pos.le
  rw [Nat.cast_mul,Nat.cast_ofNat] at hc
  linarith [h.budget.xupper]

/-- A single cutoff, fixed before choosing the digit strings or the prime. -/
def cutoff (_h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R) : ℕ :=
  cutoffScale N L (fixedC P A C₀ W₀ N R) g * P.k

theorem cutoff_degree : fixedC P A C₀ W₀ N R + 2 < h.cutoff*wx := by
  apply (cutoffScale_large N L _ h.budget.saving).trans_le
  rw [cutoff, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h.budget.xlower (Nat.cast_nonneg _)

theorem cutoff_n : P.n ≤ h.cutoff := by
  apply h.budget.upper.trans
  exact Nat.mul_le_mul_right _ (by unfold cutoffScale; omega)

theorem cutoff_center : 4 * P.k + 1 ≤ h.cutoff := by
  have := h.budget.pos
  apply le_trans (b := 5*P.k) (by omega)
  exact Nat.mul_le_mul_right _ (by unfold cutoffScale; omega)

theorem cutoff_table : L * P.Bx ≤ h.cutoff := by
  have hle : P.Bx * wx ≤ P.k * wx := by
    linarith [h.budget.xb,h.budget.saving,h.budget.xlower]
  have hbx : P.Bx ≤ P.k := Nat.cast_le.mp ((mul_le_mul_iff_left₀ h.x_pos).mp hle)
  exact Nat.mul_le_mul (by unfold cutoffScale; omega) hbx

theorem cutoff_tags (hd : ∀ i, |δ i| ≤ (P.k:ℤ)) (hi : Function.Injective δ)
    (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit (fixedC P A C₀ W₀ N R) g)
    (hT : 1 ≤ ρ*T) (hj : j = ⌊ρ*T⌋₊ / 2) :
    Fintype.card Λ * (j+1) ≤ h.cutoff*T := by
  obtain ⟨h₁,h₂,_⟩ := (h.plan hρ hr).sizes hT (rfl : ⌊ρ*T⌋₊ = _)
  exact Nat.mul_le_mul ((h.three hd hi).trans (by linarith [h.cutoff_center])) (by omega)

end FixedSetup

end Consecutive.Detect
