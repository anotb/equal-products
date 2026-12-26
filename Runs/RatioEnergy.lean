module

public import Runs.EndpointScale
public import Runs.RatioMoment

/-! # Weighted Cauchy inequality for the bilinear reciprocal sum -/

@[expose] public section

namespace Consecutive.Endpoint

open Finset ComplexConjugate Real Consecutive.Ratio.Circle

variable {k U : ℕ} {H ξ : ℝ}

private theorem harmonic_mass (g : Good k U H ξ) :
    (∑ d ∈ Ioc U (16*k), (d : ℝ)⁻¹) ≤ H := by
  have h := (harmonic_le_one_add_log _).trans g.hlog
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simp only [Rat.cast_inv, Rat.cast_natCast] at h
  refine le_trans ?_ h
  apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => by positivity)
  intro d hd
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hd
  exact mem_Icc.mpr ⟨by omega,h₂⟩

private theorem weighted_cauchy (g : Good k U H ξ) (a F : ℕ → ℂ)
    (ha : ∀ d ∈ Ioc U (16*k), ‖a d‖ ≤ H) :
    ‖∑ d ∈ Ioc U (16*k), a d * F d‖^2 ≤
      H^3 * ∑ d ∈ Ioc U (16*k), (d:ℝ) * ‖F d‖^2 := by
  let D := Ioc U (16*k)
  let f (d : ℕ) := ‖a d‖ / √(d:ℝ)
  let h (d : ℕ) := √(d:ℝ) * ‖F d‖
  have h₀ : ‖∑ d ∈ D, a d * F d‖ ≤ ∑ d ∈ D, f d * h d := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl ?_)
    intro d hd
    have hd' : 0 < d := (Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1
    unfold f h
    rw [norm_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have h₁ : (∑ d ∈ D, f d ^ 2) ≤ H^3 := by
    calc
      _ ≤ ∑ d ∈ D, H^2 * (d:ℝ)⁻¹ := by
        apply sum_le_sum
        intro d hd
        unfold f
        rw [div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha d hd) _) (by positivity)
      _ = H^2 * (∑ d ∈ D, (d:ℝ)⁻¹) := (mul_sum ..).symm
      _ ≤ H^2 * H := mul_le_mul_of_nonneg_left (harmonic_mass g) (sq_nonneg _)
      _ = _ := by ring
  have h₂ : (∑ d ∈ D, h d ^ 2) = ∑ d ∈ D, (d:ℝ) * ‖F d‖^2 := by
    refine sum_congr rfl ?_
    intro d _
    unfold h
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have h₃ := (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans (sum_mul_sq_le_sq_mul_sq D f h)
  rw [h₂] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))

private theorem kernel_sum {D : Finset ℕ} {K : ℝ} (hK : 0 ≤ K) (hH : 1 ≤ H)
    (h : (∑ i ∈ D, (i:ℝ)⁻¹) ≤ H) :
    (∑ i ∈ D, ∑ j ∈ D, (K/((i:ℝ)*j) + if i=j then K/i else 0)) ≤ 2*K*H^2 := by
  have hs : (∑ i ∈ D, ∑ j ∈ D, (K/((i:ℝ)*j) + if i=j then K/i else 0)) =
      K*(∑ i ∈ D, (i:ℝ)⁻¹)^2 + K*(∑ i ∈ D, (i:ℝ)⁻¹) := by
    rw [sq,sum_mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [sum_add_distrib,mul_sum]
    simp [hi,div_eq_mul_inv,mul_comm]
  rw [hs]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ ∑ i ∈ D, (i:ℝ)⁻¹ by positivity) h 2) hK
  have h₂ := mul_le_mul_of_nonneg_left (h.trans (show H ≤ H^2 by nlinarith)) hK
  linarith only [h₁,h₂]

private theorem correlation_factor (D : Finset ℕ) (b w : ℕ → ℂ) (i j : ℕ) :
    corr D (fun d => (d:ℝ)) (fun i d => b i * w (d*i)) i j =
      (b i * conj (b j)) * (∑ d ∈ D, (d:ℂ)*w (d*i)*conj (w (d*j))) := by
  rw [corr,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [map_mul,Complex.ofReal_natCast]
  ring

theorem energy_bound (g : Good k U H ξ) (a b w : ℕ → ℂ)
    (ha : ∀ d ∈ Ioc U (16*k), ‖a d‖ ≤ H)
    (hb : ∀ i ∈ Ioc U (16*k), ‖b i‖ ≤ H)
    (h : ∀ i ∈ Ioc U (16*k), ∀ j ∈ Ioc U (16*k),
      ‖∑ d ∈ Ioc U (16*k), (d:ℂ)*w (d*i)*conj (w (d*j))‖ ≤
        256*(k:ℝ)^2/H^12/((i:ℝ)*j) + if i=j then 256*(k:ℝ)^2/H^12/i else 0) :
    ‖∑ d ∈ Ioc U (16*k), a d * ∑ i ∈ Ioc U (16*k), b i*w (d*i)‖ ≤ 32*k/H := by
  let D := Ioc U (16*k)
  let K := 256*(k:ℝ)^2/H^12
  let χ (i d : ℕ) := b i * w (d*i)
  have hH : 0 < H := zero_lt_one.trans_le g.hH
  have hK : 0 ≤ K := by unfold K; positivity
  have hc : moment D (fun d => (d:ℝ)) D χ ≤ H^2 * (2*K*H^2) := by
    have hpos : 0 ≤ moment D (fun d => (d:ℝ)) D χ :=
      sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rw [← Complex.norm_of_nonneg hpos, moment_sum]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (kernel_sum hK g.hH (harmonic_mass g))
      (sq_nonneg _))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro j hj
    unfold χ
    rw [correlation_factor,norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul ((mul_le_mul (hb i hi) (hb j hj) (norm_nonneg _) hH.le).trans_eq
      (sq _).symm) (h i hi j hj) (norm_nonneg _) (sq_nonneg _)
  have hs := weighted_cauchy g a (fun d => ∑ i ∈ D, χ i d) ha
  have hu := hs.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  refine hu.trans ?_
  unfold K
  have h₁ := one_le_pow₀ g.hH (n := 3)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (k:ℝ))]

end Consecutive.Endpoint
