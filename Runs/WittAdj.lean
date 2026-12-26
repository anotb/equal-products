module

public import Runs.WittSix
public import OAI.NumberTheory.ABC.Witt.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# A polynomial numerator for a Witt inverse

For a Witt variable Z of length s, the vector adj Z satisfies
Z adj Z = [Z₀]^s. The identity is global, with no unit assumption.
The degree in Z is at most s − 1. Energy does not increase.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid.Clearing

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five Six

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
  {R K : Type} [CommRing R] [Field K]

def adj (Z : W p s R) : W p s R :=
  ∑ i ∈ Finset.range s, W.teich (W.base Z)^i * (W.teich (W.base Z)-Z)^(s-1-i)

theorem adj_mul [CharP R p] (Z : W p s R) :
    adj Z * Z = W.teich (W.base Z)^s := by
  let T : W p s R := W.teich (W.base Z)
  have h := geom_sum₂_mul T (T-Z) s
  have hn : (T-Z)^s = 0 := W.pow_s_eq_zero (by simp [T])
  rwa [sub_sub_cancel, hn, sub_zero] at h

theorem adj_deg (v : Six → ℝ) :
    WDeg (scaledWt p v) (((s:ℝ)-1) * v unit)
      (adj (wx (p:=p) (s:=s) (R:=K) unit)) := by
  have hb : WDeg (scaledWt p v) (v unit)
      (W.teich (W.base (wx (p:=p) (s:=s) (R:=K) unit)) : W p s (WP Six s K)) :=
    WDeg.teich WDeg.wx_scaled.slot_zero
  refine WDeg.sum fun i hi => ?_
  have he : (i : ℝ) + ↑(s-1-i : ℕ) = (s : ℝ) - 1 := by
    rw [← Nat.cast_add]
    have h := Finset.mem_range.mp hi
    rw [show i+(s-1-i)=s-1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  rw [← he, add_mul]
  exact (hb.pow _).mul ((hb.sub WDeg.wx_scaled).pow _)

theorem adj_energy [CharP K p] :
    WEnergy (energy p) (adj (wx (p:=p) (s:=s) (R:=K) unit)) := by
  have hb : WEnergy (energy p)
      (W.teich (W.base (wx (p:=p) (s:=s) (R:=K) unit)) : W p s (WP Six s K)) := by
    apply WEnergy.of_deg_zero
    apply WDeg.teich
    rw [base_wx]
    exact Deg.X (by simp [energy])
  exact WEnergy.sum fun _ _ => (hb.pow _).mul ((hb.sub WEnergy.wx).pow _)

/-- Replace both quotients by a constant times their original variable
times a shared Witt vector V, eventually either adj Z or a local inverse. -/
def replace (κ : Bool → W p s K) (V : W p s (WP Six s K)) :
    Five → W p s (WP Six s K)
  | coord i => wx (five (coord i))
  | common => wx (five common)
  | aux i => V * (W.map C (κ i) * wx (five (aux i)))

def scaledCost (v : Six → ℝ) (s : ℕ) (i : Five) : ℝ :=
  v (five i) + ((s:ℝ) * v unit) * (match i with | aux _ => 1 | _ => 0)

theorem replace_deg (κ : Bool → W p s K) (v : Six → ℝ) (hv : ∀ i, 0 ≤ v i) (i : Five) :
    WDeg (scaledWt p v) (scaledCost v s i)
      (replace κ (adj (wx unit)) i) := by
  cases i with
  | coord j =>
    simp only [replace,scaledCost,mul_zero,add_zero]
    exact WDeg.wx_scaled
  | common =>
    simp only [replace,scaledCost,mul_zero,add_zero]
    exact WDeg.wx_scaled
  | aux j =>
    simp only [replace,scaledCost,mul_one]
    rw [add_comm, ← zero_add (v (five (aux j)))]
    refine WDeg.mul ((adj_deg v).mono ?_) (WDeg.map_C.mul WDeg.wx_scaled)
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (hv _)

theorem replace_energy [CharP K p] (κ : Bool → W p s K) (i : Five) :
    WEnergy (energy p) (replace κ (adj (wx unit)) i) := by
  cases i with
  | coord _ | common => exact WEnergy.wx
  | aux _ => exact adj_energy.mul (WEnergy.map_C.mul WEnergy.wx)

end Consecutive.WittGrid.Clearing
