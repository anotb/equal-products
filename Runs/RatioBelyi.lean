module

public import Runs.RatioGrowth
public import OAI.NumberTheory.Vojta.Unbounded.BelyiPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # A radical estimate for a polynomial containing arbitrary algebraic marks

Take the two polynomials R, E furnished by the upstream Belyi theorem.
The product R(R-1) divides a power of E, and deg E = deg R + 1.
The ordinary integer abc bound at the fixed gap obtained by clearing the
denominators of R controls the radical of the integral multiple of E. -/

@[expose] public section

namespace Consecutive.Ratio.Transfer

open Polynomial Filter Real UniqueFactorizationMonoid

private theorem abs_gap (d : ℤ) (hd : d ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ u : ℤ, d.natAbs < u.natAbs →
      log u.natAbs ≤ K + (1+δ) * log ↑(radical (u.natAbs * (u-d).natAbs) : ℕ) := by
  obtain ⟨K,hK⟩ := abc_gap d.natAbs (Int.natAbs_pos.mpr hd) δ hδ
  refine ⟨K, fun u hu => ?_⟩
  have h : u.natAbs + d.natAbs = (u-d).natAbs ∨ (u-d).natAbs + d.natAbs = u.natAbs := by
    omega
  rcases h with h | h
  · have h₁ := hK u.natAbs (by omega)
    rw [h] at h₁
    exact (log_mono_nat (by omega : u.natAbs ≤ (u-d).natAbs)).trans h₁
  · have h₁ := hK (u-d).natAbs (by omega)
    rwa [h, mul_comm (u-d).natAbs u.natAbs] at h₁

private theorem log_radical_of_power {u v d e : ℕ} (hv : 0 < v) (hd : 0 < d)
    (h : u ∣ d * v ^ e) : log ↑(radical u : ℕ) ≤ log d + log ↑(radical v : ℕ) := by
  have h₁ : radical u ∣ d * radical v :=
    (radical_dvd_radical h (by positivity)).trans
      (radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self radical_pow_dvd))
  rw [← log_nat_mul hd (Nat.radical_pos _)]
  exact log_mono_nat (Nat.le_of_dvd (Nat.mul_pos hd (Nat.radical_pos _)) h₁)

private theorem belyi_dvd {R E : ℚ[X]} {e : ℕ} (hd : R*(R-1) ∣ E^e)
    {d : ℤ} (hd₀ : d ≠ 0) (he : (clear R).map (algebraMap ℤ ℚ) = C (d : ℚ)*R) :
    ∃ c : ℕ, 0 < c ∧ ∀ z : ℕ,
      value (clear R) z * ((clear R).eval (z : ℤ)-d).natAbs ∣ c * value (clear E) z ^ e := by
  have h₁ : ((clear R)*((clear R)-C d)).map (algebraMap ℤ ℚ) =
      (R*(R-1)) * C (d : ℚ)^2 := by
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, he]
    change _ * (C (d : ℚ)*R - C (d : ℚ)) = _
    ring
  have hu : IsUnit (C (d : ℚ)^2 : ℚ[X]) :=
    ((isUnit_iff_ne_zero.mpr (by exact_mod_cast hd₀ : (d : ℚ) ≠ 0)).map C).pow _
  have h₂ : ((clear R)*((clear R)-C d)).map (algebraMap ℤ ℚ) ∣
      (((clear E)^e).map (algebraMap ℤ ℚ)).comp X := by
    rw [h₁, comp_X, Polynomial.map_pow]
    exact ((associated_mul_unit_left _ _ hu).dvd.trans hd).trans
      (pow_dvd_pow_of_dvd (clear_associated E).symm.dvd e)
  obtain ⟨c,hc,hc'⟩ := values_dvd_of_comp h₂
  refine ⟨c,hc,fun z => ?_⟩
  have h₃ := hc' z z (by simp)
  simpa only [value_mul, value_pow, value, eval_sub, eval_C, eval_mul, eval_pow, Int.natAbs_mul,
    Int.natAbs_pow] using h₃

private theorem belyi_log_bound {R E : ℚ[X]} {e : ℕ} (hR : 0 < R.natDegree)
    (hE : E.natDegree = R.natDegree + 1) (hd : R*(R-1) ∣ E^e) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ᶠ z : ℕ in atTop,
      log (value (clear R) z) ≤ K + (1+δ) * log ↑(radical (value (clear E) z) : ℕ) := by
  obtain ⟨d,hd₀,he⟩ := clear_spec R
  obtain ⟨c,hc,hc'⟩ := belyi_dvd hd hd₀ he
  obtain ⟨K,hK⟩ := abs_gap d hd₀ δ hδ
  have hr : 0 < (clear R).natDegree := by rw [clear_degree]; exact hR
  have ht : 0 < (clear E).natDegree := by rw [clear_degree,hE]; omega
  refine ⟨K + (1+δ)*log c, ?_⟩
  filter_upwards [(value_tendsto hr).eventually (eventually_gt_atTop (d.natAbs : ℝ)),
    (value_tendsto ht).eventually (eventually_gt_atTop 0)] with z hz hz'
  have h₁ := hK ((clear R).eval (z : ℤ)) (Nat.cast_lt.mp hz)
  have h₂ := log_radical_of_power (Nat.cast_pos.mp hz') hc (hc' z)
  unfold value at *
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+δ by positivity)]

theorem belyi_defect {R E : ℚ[X]} {e : ℕ} (hR : 0 < R.natDegree)
    (hE : E.natDegree = R.natDegree + 1) (hd : R*(R-1) ∣ E^e) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ᶠ z : ℕ in atTop, defect (value (clear E) z) ≤ (1+ε)*log z + K := by
  have hE' : 0 < E.natDegree := by omega
  let δ := ε / (E.natDegree : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : δ*(E.natDegree : ℝ) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨K,hK⟩ := belyi_log_bound hR hE hd δ hδ
  obtain ⟨L,hL⟩ := log_value_bounds (clear_ne_zero (ne_zero_of_natDegree_gt hR))
  obtain ⟨M,hM⟩ := log_value_bounds (clear_ne_zero (ne_zero_of_natDegree_gt hE'))
  refine ⟨K + L + (1+δ)*M, ?_⟩
  filter_upwards [hK,hL,hM] with z hz hz' hz''
  have h₁ := hz'.2.1
  have h₂ := hz''.2.2
  rw [clear_degree] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left ((log_radical_le _).trans h₂) hδ.le
  have h₄ : (E.natDegree : ℝ) = R.natDegree + (1:ℝ) := by exact_mod_cast hE
  unfold defect
  linarith only [h₁,h₂,h₃,hz,congrArg (fun r => r*log z) hδε,congrArg (fun r => r*log z) h₄]

/-- One polynomial for all prescribed algebraic points, with only one
logarithmic unit of deficit. -/
theorem exists_cover (S : Finset (AlgebraicClosure ℚ)) :
    ∃ E : ℚ[X], E ≠ 0 ∧ (∀ u ∈ S, aeval u E = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ z : ℕ in atTop,
        defect (value (clear E) z) ≤ (1+ε)*log z + K := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  obtain ⟨R,E,hR,hE,_,hd,hs⟩ := OAI.NumberTheory.Vojta.Unbounded.exists_belyi S
  exact ⟨E, ne_zero_of_natDegree_gt (show 0 < E.natDegree by omega), hs, belyi_defect hR hE hd⟩

end Consecutive.Ratio.Transfer
