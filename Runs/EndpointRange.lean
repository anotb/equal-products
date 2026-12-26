module

public import Runs.EndpointBasic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

def OnDyad (A δ T C : ℝ) : Prop :=
  ∀ U : ℝ, T ≤ U → ∀ (Z : ℝ) (L R : ℕ), U ^ ((3:ℝ)/2) ≤ |Z| → |Z| ≤ U ^ C →
      U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
      ‖∑ n ∈ Icc L R, phase (Z / (n : ℝ))‖ ≤ A * U ^ (1 - δ)

def ShellBound (k t : ℕ) (H Z : ℝ) : Prop :=
  ∀ L R : ℕ, 4*k/t ≤ L → R ≤ 16*k/t →
    ‖∑ d ∈ Ioc L R, phase (Z / (d : ℝ))‖ ≤ 12 * ((k:ℝ)/t) / H^12

theorem dyad_estimate {k t m L R : ℕ} {A δ T C H Z : ℝ}
    (hd : OnDyad A δ T C) (hc : 4 ≤ C) (hδ : 0 < δ)
    (hk : 0 < k) (ht : 0 < t) (hm : 4 ≤ m) (hm' : m ≤ 8)
    (hh : 0 < H) (hT : T ≤ (k:ℝ)/t) (hA : A * H^12 ≤ ((k:ℝ)/t)^δ)
    (hlo : (8 * ((k:ℝ)/t)) ^ ((3:ℝ)/2) ≤ |Z|)
    (hhi : |Z| ≤ ((k:ℝ)/t)^C)
    (hL : m*k/t ≤ L) (hR : R ≤ 2*m*k/t) :
    ‖∑ n ∈ Ioc L R, phase (Z / (n : ℝ))‖ ≤ m * ((k:ℝ)/t) / H^12 := by
  let U := (m:ℝ) * ((k:ℝ)/t)
  have hm₀ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have h₁ : (k:ℝ)/t ≤ U := le_mul_of_one_le_left (by positivity) hm₀
  have h₂ : U ≤ 8 * ((k:ℝ)/t) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm') (by positivity)
  have h₃ : 0 < U := lt_of_lt_of_le (by positivity) h₁
  have h₄ : U ≤ ((L+1:ℕ):ℝ) := by
    have hl := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_of_le hL)
    dsimp [U]
    rw [← mul_div_assoc]
    exact le_of_lt ((div_lt_iff₀ (by positivity : 0 < (t:ℝ))).mpr (by exact_mod_cast hl))
  have h₅ : (R:ℝ) ≤ 2*U := by
    have hr := (Nat.le_div_iff_mul_le ht).mp hR
    dsimp [U]
    rw [← mul_assoc, ← mul_div_assoc]
    exact (le_div_iff₀ (by positivity : 0 < (t:ℝ))).mpr (by exact_mod_cast hr)
  rw [show Ioc L R = Icc (L+1) R by ext i; simp only [mem_Ioc, mem_Icc]; omega]
  refine (hd U (hT.trans h₁) Z (L+1) R
    ((Real.rpow_le_rpow h₃.le h₂ (by norm_num)).trans hlo)
    (hhi.trans (Real.rpow_le_rpow (by positivity) h₁ (by linarith))) h₄ h₅).trans ?_
  have he := hA.trans (Real.rpow_le_rpow (by positivity) h₁ hδ.le)
  change A * U ^ (1-δ) ≤ U/H^12
  rw [Real.rpow_sub h₃, Real.rpow_one]
  field_simp
  exact he

theorem shell_estimate {k t : ℕ} {A δ T C H Z : ℝ}
    (hd : OnDyad A δ T C) (hc : 4 ≤ C) (hδ : 0 < δ)
    (hk : 0 < k) (ht : 0 < t) (hh : 0 < H)
    (hT : T ≤ (k:ℝ)/t) (hA : A * H^12 ≤ ((k:ℝ)/t)^δ)
    (hlo : (8 * ((k:ℝ)/t)) ^ ((3:ℝ)/2) ≤ |Z|)
    (hhi : |Z| ≤ ((k:ℝ)/t)^C) : ShellBound k t H Z := by
  intro L R hL hR
  let s := 8*k/t
  have he : Ioc L R = Ioc L (min R s) ∪ Ioc (max L s) R := by
    ext i
    simp only [mem_Ioc, mem_union]
    omega
  have hs : Disjoint (Ioc L (min R s)) (Ioc (max L s) R) := by
    simp only [disjoint_left, mem_Ioc]; intros; omega
  rw [he, sum_union hs]
  refine (norm_add_le _ _).trans ((add_le_add
    (dyad_estimate (m:=4) hd hc hδ hk ht (by decide) (by decide) hh hT hA hlo hhi hL
      (min_le_right R s))
    (dyad_estimate (m:=8) hd hc hδ hk ht (by decide) (by decide) hh hT hA hlo hhi
      (le_max_right L s) hR)).trans ?_)
  push_cast
  exact le_of_eq (by ring)

end Consecutive.Endpoint

end
