module

public import Runs.EndpointPair
public import Runs.EndpointReady

@[expose] public section

noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

variable {k U : ℕ} {H ξ : ℝ}

theorem log_envelope (g : Good k U H ξ) {d : ℕ} (hd : d ≤ 16*k) :
    Real.log d ≤ H := by
  rcases eq_or_ne d 0 with h | h
  · subst d
    simp
    exact zero_le_one.trans g.hH
  · have h₁ := Real.log_le_log (by positivity : (0:ℝ) < d) (Nat.cast_le.mpr hd)
    linarith [g.hlog]

theorem short_budget (g : Good k U H ξ) :
    U * Real.log U ≤ (k:ℝ)/H := by
  have hh : 0 < H := lt_of_lt_of_le zero_lt_one g.hH
  have h₁ : (U:ℝ) ≤ k := (le_mul_of_one_le_right (Nat.cast_nonneg U)
    (one_le_pow₀ g.hH (n:=2))).trans g.hshort
  have h₂ : U ≤ 16*k := (Nat.cast_le.mp h₁).trans (by omega)
  rw [le_div_iff₀ hh]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_envelope g h₂)
    (Nat.cast_nonneg _)) hh.le).trans ?_
  simpa [mul_assoc,sq] using g.hshort

def cost (k : ℕ) (H : ℝ) (d : ℕ) : ℝ := 12 * ((k:ℝ)/d) / H^12

theorem first_budget (g : Good k U H ξ) (V : ℕ) :
    Real.log ((16*k:ℕ):ℝ) * (∑ d ∈ Ioc 0 (min V (16*k)), cost k H d) ≤ 12*k/H := by
  have hh : 0 < H := lt_of_lt_of_le zero_lt_one g.hH
  have hh' : ∑ d ∈ Ioc 0 (min V (16*k)), (d:ℝ)⁻¹ ≤ H := by
    have h := (harmonic_le_one_add_log _).trans g.hlog
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
    simp only [Rat.cast_inv, Rat.cast_natCast] at h
    refine le_trans ?_ h
    apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => by positivity)
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hd
    exact mem_Icc.mpr ⟨by omega,(le_min_iff.mp h₂).2⟩
  have he : (∑ d ∈ Ioc 0 (min V (16*k)), cost k H d) =
      (12*(k:ℝ)/H^12) * ∑ d ∈ Ioc 0 (min V (16*k)), (d:ℝ)⁻¹ := by
    rw [mul_sum]
    exact sum_congr rfl (fun d _ => by unfold cost; rw [div_eq_mul_inv]; ring)
  rw [he]
  have hlog := log_envelope g (le_refl (16*k))
  refine (mul_le_mul hlog (mul_le_mul_of_nonneg_left hh' (by positivity))
    (by positivity) hh.le).trans ?_
  field_simp
  exact le_mul_of_one_le_left (Nat.cast_nonneg k) (one_le_pow₀ g.hH)

theorem final_budget (g : Good k U H ξ) {s t : ℝ}
    (hs : s ≤ 32*k/H)
    (ht : t ≤ U * Real.log U +
      2 * Real.log ((16*k:ℕ):ℝ) * (∑ d ∈ Ioc 0 (min U (16*k)), cost k H d) +
      Real.log ((16*k:ℕ):ℝ) * (∑ d ∈ Ioc 0 (min (U*U) (16*k)), cost k H d) + s) :
    t ≤ 69*k/H := by
  have h₁ := short_budget g
  have h₂ := first_budget g U
  have h₃ := first_budget g (U*U)
  rw [div_eq_mul_inv] at hs h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,hs,ht]

end Consecutive.Endpoint

end
