module

public import Runs.EndpointWeights

@[expose] public section

noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

open scoped ComplexConjugate

variable {k U i j L R : ℕ} {H ξ Z : ℝ}

theorem trivial_weight (L R : ℕ) (Z : ℝ) :
    ‖∑ d ∈ Ioc L R, (d:ℂ)*phase (Z / d)‖ ≤ (R:ℝ)^2 := by
  refine (weighted_majorant L R _ R ?_).trans (by rw [sq])
  intro a
  refine (norm_sum_le _ _).trans ?_
  simp only [phase_norm, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
  exact Nat.cast_le.mpr (Nat.sub_le _ _)

theorem cast_upper (k i : ℕ) :
    ((16*k/i:ℕ):ℝ) ≤ 16*((k:ℝ)/i) := by
  rw [← mul_div_assoc]
  exact_mod_cast (Nat.cast_div_le (m:=16*k) (n:=i) (α:=ℝ))

theorem wdiagonal (g : Good k U H ξ) (hi : U < i) :
    ‖∑ d ∈ Ioc U (16*k), (d:ℂ)*window k ξ (d*i)*conj (window k ξ (d*i))‖ ≤
      256*(k:ℝ)^2/H^12/i := by
  have hi' : 0 < i := by omega
  have hh : 0 < H := lt_of_lt_of_le zero_lt_one g.hH
  have he : H^12 ≤ (i:ℝ) := g.hcut.trans (Nat.cast_le.mpr hi.le)
  rw [window_cut k U ξ hi' hi', min_self]
  refine (trivial_weight _ _ _).trans ((pow_le_pow_left₀ (by positivity)
    (cast_upper k i) 2).trans ?_)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg (k:ℝ))]

theorem woffdiag (g : Good k U H ξ) (hi : U < i) (hj : U < j) (hne : i ≠ j) :
    ‖∑ d ∈ Ioc U (16*k), (d:ℂ)*window k ξ (d*i)*conj (window k ξ (d*j))‖ ≤
      256*(k:ℝ)^2/H^12/((i:ℝ)*j) := by
  have hi' : 0 < i := by omega
  have hj' : 0 < j := by omega
  let t := max i j
  have ht : 0 < t := by unfold t; omega
  let L := max U (max (4*k/i) (4*k/j))
  let R := min (16*k/i) (16*k/j)
  have hL : 4*k/t ≤ L :=
    (Nat.div_le_div_left (le_max_left _ _) hi').trans ((le_max_left _ _).trans (le_max_right _ _))
  have hR : R ≤ 16*k/t := by
    dsimp [R,t]
    rcases le_total i j with h|h
    · rw [max_eq_right h]; exact min_le_right _ _
    · rw [max_eq_left h]; exact min_le_left _ _
  have hh : 0 < H := lt_of_lt_of_le zero_lt_one g.hH
  rw [window_cut k U ξ hi' hj']
  by_cases h : L < R
  · have ht' : (U+1)*t ≤ 16*k := by
      apply (Nat.le_div_iff_mul_le ht).mp
      exact ((le_max_left U _).trans_lt h).trans_le hR
    have hw := g.hII i j hi hj hne ht'
    have hr : (R:ℝ) ≤ 16*((k:ℝ)/t) :=
      (Nat.cast_le.mpr hR).trans (cast_upper _ _)
    refine (weighted_majorant L R _ _ (fun a => hw (max L a) R
      (hL.trans (le_max_left _ _)) hR)).trans ?_
    refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
    have hp : (i:ℝ) * j ≤ (t:ℝ)^2 := by
      rw [sq]
      dsimp [t]
      gcongr <;> omega
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity :
      0 ≤ 256*(k:ℝ)^2/H^12) (by positivity) hp)
    field_simp
    nlinarith [sq_nonneg (k:ℝ)]
  · rw [show Ioc L R = ∅ from Ioc_eq_empty_of_le (le_of_not_gt h), sum_empty, norm_zero]
    positivity

theorem weight_kernel (g : Good k U H ξ) :
    ∀ i ∈ Ioc U (16*k), ∀ j ∈ Ioc U (16*k),
      ‖∑ d ∈ Ioc U (16*k), (d:ℂ)*window k ξ (d*i)*conj (window k ξ (d*j))‖ ≤
        256*(k:ℝ)^2/H^12/((i:ℝ)*j) + if i = j then 256*(k:ℝ)^2/H^12/i else 0 := by
  intro i hi j hj
  split_ifs with h
  · subst j
    exact (wdiagonal g (mem_Ioc.mp hi).1).trans (le_add_of_nonneg_left (by positivity))
  · rw [add_zero]
    exact woffdiag g (mem_Ioc.mp hi).1 (mem_Ioc.mp hj).1 h

end Consecutive.Endpoint

end
