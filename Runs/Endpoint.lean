module

public import Runs.EndpointBudget
public import Runs.EndpointInteger
public import Runs.RatioEnergy
public import OAI.NumberTheory.EgyptianFractions.VaughanDecomposition

@[expose] public section

/-! # A uniform prime-weighted reciprocal estimate

Apply Vaughan's identity on (4k,16k]. For the long convolution use
Cauchy with weights 1/d on the divisor side and d on the phase side.
Two distinct frequencies after expansion have spacing at least
|ξ| / max(i,j)², so one reciprocal estimate controls every pair. -/

noncomputable section

namespace Consecutive.Endpoint

open Finset Filter OAI.Problem337.Vaughan
open scoped ArithmeticFunction.vonMangoldt Real

variable {k U : ℕ} {H ξ : ℝ}

theorem rectangle (k U : ℕ) (ξ : ℝ) (a b : ℕ → ℂ) :
    (∑ d ∈ (hyperbola (16*k)).filter (fun d => U < d.1 ∧ U < d.2),
      a d.1 * b d.2 * window k ξ (d.1*d.2)) =
    ∑ d ∈ Ioc U (16*k), a d * ∑ i ∈ Ioc U (16*k), b i * window k ξ (d*i) := by
  let D := Ioc U (16*k)
  have he : (hyperbola (16*k)).filter (fun d => U < d.1 ∧ U < d.2) =
      (D ×ˢ D).filter (fun d => d.1*d.2 ≤ 16*k) := by
    ext ⟨d,i⟩
    simp only [mem_filter, mem_hyperbola, D, mem_product, mem_Ioc]
    have hd : 0 < i → d ≤ d*i := fun h => Nat.le_mul_of_pos_right _ h
    have hi : 0 < d → i ≤ d*i := fun h => Nat.le_mul_of_pos_left _ h
    omega
  rw [he, sum_filter, sum_product]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  dsimp only
  split_ifs with h
  · rw [mul_assoc]
  · simp [window,h]

theorem typeII (g : Good k U H ξ) :
    ‖∑ d ∈ (hyperbola (16*k)).filter (fun d => U < d.1 ∧ U < d.2),
      (typeIICoefficient U d.1 : ℂ) * (Λ d.2 : ℂ) * window k ξ (d.1*d.2)‖ ≤
      32*k/H := by
  let a : ℕ → ℂ := fun d => (typeIICoefficient U d : ℂ)
  let b : ℕ → ℂ := fun i => (Λ i:ℂ)
  rw [rectangle k U ξ a b]
  refine energy_bound g a b (window k ξ) ?_ ?_ (weight_kernel g)
  · intro d hd
    have h := mem_Ioc.mp hd
    rw [show a d = (typeIICoefficient U d : ℂ) by rfl,
      Complex.norm_real, Real.norm_eq_abs]
    exact (abs_typeIICoefficient_le_divisors_card U d).trans
      (g.htau d (mem_Ioc.mpr ⟨by omega,h.2⟩))
  · intro i hi
    rw [show b i = (Λ i:ℂ) by rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans (log_envelope g (mem_Ioc.mp hi).2)

theorem weighted_estimate (g : Good k U H ξ) :
    ‖∑ n ∈ Ioc (4*k) (16*k), (Λ n:ℂ) * Complex.exp (2 * Real.pi * Complex.I * ξ / n)‖
        ≤ 69*k/H := by
  rw [← window_mangoldt]
  refine final_budget g (typeII g)
    (norm_vonMangoldt_sum_le (16*k) U U (window k ξ) (cost k H) (cost k H)
      (fun n _ => window_le k ξ n) ?_ ?_)
  · intro t ht R hR
    obtain ⟨ht, ht'⟩ := mem_Ioc.mp ht
    have h := (le_min_iff.mp ht').1
    exact window_typeI g ht (h.trans (Nat.le_mul_of_pos_right _ (ht.trans_le h))) R hR
  · intro t ht
    obtain ⟨ht, ht'⟩ := mem_Ioc.mp ht
    exact window_typeI g ht (le_min_iff.mp ht').1 _ le_rfl

theorem mangoldtLaw : MangoldtLaw := by
  intro C hC ε hε
  filter_upwards [ready integerLaw hC (69/ε)] with k hk
  intro ξ hξ hξ'
  obtain ⟨U,H,hH,g⟩ := hk
  have hg := g ξ hξ hξ'
  refine (weighted_estimate hg).trans ?_
  have hh : 0 < H := lt_of_lt_of_le zero_lt_one hg.hH
  rw [div_le_iff₀ hh]
  have h := (div_le_iff₀ hε).mp hH
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k)]

end Consecutive.Endpoint

end
