module

public import Runs.FibreArch
public import Runs.FibreScale

/-!
# Uniform height estimates on polynomially bounded fibres

Here `H` can grow arbitrarily quickly relative to `k`. Only a lower
bound `k log k ≤ H` is used. Constants controlling the shifts and the
right hand side may be fixed after the degree exponent.
-/

@[expose] public section

namespace Consecutive.Fibre

open Real Filter Polynomial

lemma mul_log_le_two_mul {k : ℕ} {H : ℝ} (hk : 1 ≤ k) (hH : 0 < H)
    (h : (k : ℝ) * log k ≤ H) : (k : ℝ) * log H ≤ 2 * H := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hH hk')) hk'.le
  rw [Real.log_div hH.ne' hk'.ne', mul_sub (k : ℝ) (H / k), mul_div_cancel₀ _ hk'.ne'] at h₁
  linarith

/-- All three scale estimates for the helper degree, with a common
arbitrarily small error and uniformly in both size parameters. -/
theorem eventually_degree_cost {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ (x H : ℝ), 1 ≤ x → 0 < H → k * log k ≤ H →
      (fibreDegree ε k : ℝ) * log x ≤ δ * (k * log x) ∧
      (fibreDegree ε k : ℝ) * log H ≤ δ * H ∧
      (k : ℝ) / fibreDegree ε k * log H ≤ δ * H := by
  filter_upwards [eventually_ge_atTop 1, eventually_fibreDegree_le hε
    (show 0 < δ / 2 by positivity), (tendsto_fibreDegree hε').eventually_ge_atTop
    (2 / δ)] with k hk hu hl
  intro x H hx hH h
  have hd := (fibreDegree_bounds hε.le hε'.le hk).1
  have hd' : 0 < (fibreDegree ε k : ℝ) := by exact_mod_cast hd
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h₁ := mul_log_le_two_mul hk hH h
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hu.trans
      (mul_le_mul_of_nonneg_right (by linarith) hk'.le)) (Real.log_nonneg hx)
  · apply (mul_le_mul_iff_right₀ hk').mp
    have h₂ := mul_le_mul_of_nonneg_left h₁ hd'.le
    have h₃ := mul_le_mul_of_nonneg_right hu hH.le
    linarith only [h₂, h₃]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd']
    have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hl) hH.le
    linarith only [h₁, h₂]

/-- Bound the common logarithmic expression for the representatives and
Taylor polynomials, uniformly in the integer shifts and the fibre value. -/
theorem eventually_log_expression_le {ε δ C₁ C₂ : ℝ} {U : ℕ}
    (hU : 0 < U) (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ) (h₂ : 0 ≤ C₂) :
    ∀ᶠ k : ℕ in atTop, ∀ (H : ℝ) (a v : ℤ) (m : ℕ), 0 < H → k * log k ≤ H →
      ‖v‖ ≤ C₁ * k → log⁺ ‖a‖ ≤ C₂ * log H → m ≤ U * k →
      log (clearing (fibreDegree ε k) (U * k) : ℝ) + (2 * fibreDegree ε k + ‖v‖ + m) +
        (m : ℝ) / fibreDegree ε k * log⁺ ‖a‖ ≤ (U * ε + δ) * H := by
  have hδ' : 0 < δ / 3 := by positivity
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, eventually_log_clearing_le hU hε hε' hδ',
    hlog.eventually_ge_atTop ((2 + C₁ + U) / (δ / 3)),
    (tendsto_fibreDegree (show ε < 1 by linarith)).eventually_ge_atTop (2 * U * C₂ / (δ / 3))]
    with k hk hc hl hd
  intro H a v m hH hkH hv ha hm
  obtain ⟨hd₀, hd₁, _⟩ := fibreDegree_bounds hε.le (by linarith) hk
  have hd₀' : 0 < (fibreDegree ε k : ℝ) := by exact_mod_cast hd₀
  have hd₁' : (fibreDegree ε k : ℝ) ≤ k := by exact_mod_cast hd₁
  have hm' : (m : ℝ) ≤ U * (k : ℝ) := by exact_mod_cast hm
  have hc' := mul_le_mul_of_nonneg_left hkH (show 0 ≤ U * ε + δ / 3 by positivity)
  have hmain : 2 * (fibreDegree ε k : ℝ) + ‖v‖ + m ≤ δ / 3 * H := by
    change (2 + C₁ + U) / (δ / 3) ≤ log k at hl
    have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ').mp hl) (Nat.cast_nonneg k)
    have h₃ := mul_le_mul_of_nonneg_left hkH hδ'.le
    linarith only [h₁, h₃, hd₁', hv, hm']
  have htail : (m : ℝ) / fibreDegree ε k * log⁺ ‖a‖ ≤ δ / 3 * H := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd₀']
    have h₁ := mul_le_mul hm' ha Real.posLog_nonneg (by positivity)
    have h₃ := mul_le_mul_of_nonneg_left (mul_log_le_two_mul hk hH hkH)
      (show 0 ≤ U * C₂ by positivity)
    have h₄ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ').mp hd) hH.le
    linarith only [h₁, h₃, h₄]
  linarith only [hc, hc', hmain, htail]

/-- Uniform form of the coefficient and embedding estimates for all
permitted indices and integer shifts at once. -/
theorem eventually_simultaneous_log_bounds {ε δ C₁ C₂ : ℝ} {U : ℕ}
    (hU : 0 < U) (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ) (h₂ : 0 ≤ C₂) :
    ∀ᶠ k : ℕ in atTop, ∀ (H : ℝ) (a v : ℤ) (m : ℕ), 0 < H → k * log k ≤ H →
      ‖v‖ ≤ C₁ * k → log⁺ ‖a‖ ≤ C₂ * log H → m ≤ U * k →
      let d := fibreDegree ε k
      let B := (U * ε + δ) * H
      (∃ r : ℤ[X], r.natDegree < d ∧
        r.map (algebraMap ℤ ℚ) =
          normalized d (U * k) (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a ∧
        log⁺ (coeffNorm r) ≤ B) ∧
      ∀ β : ℂ, (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ) →
        log⁺ (coeffNorm (normalized d (U * k) (C (β + v) + X) m)) ≤ B ∧
        log⁺ ‖normalized d (U * k) (β + v) m‖ ≤ B := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_log_expression_le (C₁ := C₁) hU hε hε' hδ h₂] with k hk h
  intro H a v m hH hkH hv ha hm
  have hd := (fibreDegree_bounds hε.le (by linarith) hk).1
  have hu := h H a v m hH hkH hv ha hm
  obtain ⟨⟨r, hr, he, hbound⟩, ht⟩ := simultaneous_log_bounds hd hm a v
  exact ⟨⟨r, hr, he, hbound.trans hu⟩, fun β hβ =>
    ⟨(ht β hβ).1.trans hu, (ht β hβ).2.trans hu⟩⟩

end Consecutive.Fibre
