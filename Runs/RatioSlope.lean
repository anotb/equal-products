module

public import Runs.RatioRamification
public import Runs.RatioLower

/-! # A strict inequality of degrees bounds the common output

At a common value z, the logarithmic heights of the two auxiliary factors
contribute their respective degree ratios times log z, up to bounded
errors. If the sum exceeds one, no sufficiently large triple survives. -/

@[expose] public section

namespace Consecutive.Ratio.Transfer

open Filter Real Polynomial Consecutive.Extrema

variable {f g B : ℚ[X]}

private theorem value_ge_output (f : ℚ[X]) {x z : ℕ} (he : f.eval (x : ℚ) = z) :
    z ≤ value (clear f) x := by
  obtain ⟨d,hd,hmap⟩ := clear_spec f
  have h := rational_eval (clear f) x
  rw [hmap, eval_mul, eval_C, he] at h
  have hz : d * (z : ℤ) = (clear f).eval (x : ℤ) := by exact_mod_cast h
  rw [value, ← hz, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hd)

private theorem height_fraction (A : ℚ[X]) (hf : 0 < f.natDegree) :
    ∃ K : ℝ, ∀ᶠ x : ℕ in atTop, ∀ z : ℕ, f.eval (x : ℚ) = z →
      ((A.natDegree : ℝ)/f.natDegree)*log z ≤ A.natDegree * log x + K := by
  have hf' : (0 : ℝ) < f.natDegree := Nat.cast_pos.mpr hf
  obtain ⟨L,hL⟩ := log_value_bounds (clear_ne_zero (ne_zero_of_natDegree_gt hf))
  refine ⟨((A.natDegree : ℝ)/f.natDegree)*L, ?_⟩
  filter_upwards [hL] with x hx
  intro z hz
  have h := (log_mono_nat (value_ge_output f hz)).trans hx.2.2
  rw [clear_degree] at h
  have h' := mul_le_mul_of_nonneg_left h
    (show (0 : ℝ) ≤ (A.natDegree : ℝ)/f.natDegree by positivity)
  rwa [mul_add, ← mul_assoc, div_mul_cancel₀ _ hf'.ne'] at h'

theorem no_large_solution (hs : Slope f g B) (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) :
    ∃ N : ℕ, ∀ x y z : ℕ, N ≤ x → N ≤ y → N ≤ z →
      f.eval (x : ℚ) = z → g.eval (y : ℚ) = z → False := by
  obtain ⟨A,T,hA,hd,hc,hd',hslope⟩ := separated_factors hs
  let u := (A.natDegree : ℝ)/f.natDegree
  let v := (B.natDegree : ℝ)/g.natDegree
  have hsum : 1 < u + v := by
    have hf' : (0 : ℝ) < f.natDegree := Nat.cast_pos.mpr hf
    have hg' : (0 : ℝ) < g.natDegree := Nat.cast_pos.mpr hg
    unfold u v
    rw [div_add_div _ _ hf'.ne' hg'.ne', lt_div_iff₀ (mul_pos hf' hg'), one_mul,
      mul_comm (A.natDegree : ℝ)]
    exact_mod_cast hslope
  let ε := (u+v-1)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨K,N₀,hK⟩ := joint_height hA hs.sep hd hs.dvd hc hd' ε hε
  obtain ⟨L,hL⟩ := height_fraction A hf
  obtain ⟨M,hM⟩ := height_fraction B hg
  have hlog := log_k_tendsto.eventually (eventually_gt_atTop ((K+L+M)/ε))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop N₀).and (hL.and (hM.and hlog)))
  refine ⟨N, fun x y z hx hy hz hfx hgy => ?_⟩
  have h₁ := hK x y z (hN x hx).1 (hN y hy).1 (hN z hz).1 hfx hgy
  have h₂ := (hN x hx).2.1 z hfx
  have h₃ := (hN y hy).2.2.1 z hgy
  have h₄ := (div_lt_iff₀ hε).mp (hN z hz).2.2.2
  change u * log z ≤ _ at h₂
  change v * log z ≤ _ at h₃
  unfold ε at h₁ h₄
  linarith only [h₁,h₂,h₃,h₄]

end Consecutive.Ratio.Transfer
