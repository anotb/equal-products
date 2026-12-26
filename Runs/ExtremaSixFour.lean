module

public import Runs.ExtremaCentre
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Consecutive.Extrema

open Polynomial Finset

variable {a b k l i j : ℕ}

theorem der_eval_succ (a k : ℕ) (x : ℝ) :
    aeval x (poly a (k+1)).derivative =
    aeval x (poly a k).derivative * (x+k+1) + aeval x (poly a k) := by
  have h : poly a (k+1) = poly a k * (X + C (((k+1:ℕ):ℚ))) := by
    rw [poly, poly, prod_Icc_succ_top (by omega), mul_assoc]
  rw [h, derivative_mul, derivative_X_add_C, mul_one, map_add, map_mul, map_add, aeval_X, aeval_C]
  simp [add_assoc]

theorem eval_zero (a : ℕ) (x : ℝ) : aeval x (poly a 0) = (a:ℝ) := by
  simp [aeval_poly_real]

theorem der_eval_zero (a : ℕ) (x : ℝ) : aeval x (poly a 0).derivative = 0 := by
  simp [poly]

theorem eval_four (a : ℕ) (x : ℝ) :
    16 * aeval x (poly a 4) = a * (((2*x+5)^2-1)*((2*x+5)^2-9)) := by
  rw [eval_succ a 3, eval_succ a 2, eval_succ a 1, eval_succ a 0, eval_zero]
  push_cast
  ring

theorem derivative_four (a : ℕ) (x : ℝ) :
    2 * aeval x (poly a 4).derivative = a * (2*x+5) * ((2*x+5)^2-5) := by
  rw [der_eval_succ a 3, der_eval_succ a 2, der_eval_succ a 1,
    der_eval_succ a 0, der_eval_zero]
  simp only [eval_succ a 2, eval_succ a 1, eval_succ a 0, eval_zero]
  push_cast
  ring

theorem eval_six (a : ℕ) (x : ℝ) :
    64 * aeval x (poly a 6) =
      a * (((2*x+7)^2-1)*((2*x+7)^2-9)*((2*x+7)^2-25)) := by
  rw [eval_succ a 5, eval_succ a 4, eval_succ a 3, eval_succ a 2,
    eval_succ a 1, eval_succ a 0, eval_zero]
  push_cast
  ring

theorem derivative_six (a : ℕ) (x : ℝ) :
    16 * aeval x (poly a 6).derivative =
      a * (2*x+7) * (3*((2*x+7)^2)^2-70*(2*x+7)^2+259) := by
  rw [der_eval_succ a 5, der_eval_succ a 4, der_eval_succ a 3, der_eval_succ a 2,
    der_eval_succ a 1, der_eval_succ a 0, der_eval_zero]
  simp only [eval_succ a 4, eval_succ a 3, eval_succ a 2,
    eval_succ a 1, eval_succ a 0, eval_zero]
  push_cast
  ring

theorem four_rational (hb : 0 < b) {y : ℝ} (hy : y ∈ (poly b 4).derivative.rootSet ℝ) :
    ∃ q : ℚ, aeval y (poly b 4) = q := by
  have h := derivative_four b y
  rw [(mem_rootSet.mp hy).2, mul_zero, eq_comm, mul_eq_zero, mul_eq_zero] at h
  have h' := eval_four b y
  rcases h with (h|h)|h
  · exact False.elim ((by positivity : (b:ℝ) ≠ 0) h)
  · rw [h] at h'
    refine ⟨9 * (b:ℚ) / 16, ?_⟩
    push_cast; linarith
  · rw [show (2*y+5)^2 = 5 by linarith] at h'
    refine ⟨-(b:ℚ), ?_⟩
    push_cast; linarith

private theorem no_rational_quadratic (q : ℚ) :
    3 * (q:ℝ)^2 - 70 * q + 259 ≠ 0 := by
  intro h
  have hq : IsSquare ((7:ℕ) : ℚ) := by
    refine ⟨(3*q-35)/8, Rat.cast_injective (α := ℝ) ?_⟩
    push_cast
    linear_combination -3/64 * h
  obtain ⟨n, hn⟩ := Rat.isSquare_natCast_iff.mp hq
  rcases le_or_gt n 2 with h' | h'
  · nlinarith
  · nlinarith

theorem six_rational_centre (ha : 0 < a) {x : ℝ}
    (hx : x ∈ (poly a 6).derivative.rootSet ℝ) {q : ℚ}
    (h : aeval x (poly a 6) = q) : x = node 6 3 := by
  have hd := derivative_six a x
  rw [(mem_rootSet.mp hx).2, mul_zero, eq_comm, mul_eq_zero, mul_eq_zero] at hd
  rcases hd with (hd|hd)|hd
  · exact False.elim ((by positivity : (a:ℝ) ≠ 0) hd)
  · have he := even_center (by decide : 2 ≤ 6) (by decide)
    norm_num at he
    linarith
  let t : ℝ := (2*x+7)^2
  change 3*t^2-70*t+259 = 0 at hd
  have h' := eval_six a x
  rw [h] at h'
  change 64 * (q:ℝ) = a * ((t-1)*(t-9)*(t-25)) at h'
  have hq : t = (( (7040 * (a:ℚ) - 576 * q) / (896 * a) : ℚ) : ℝ) := by
    push_cast
    have ha' : (a:ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination 9 * h' + a * (3*t-35) * hd
  rw [hq] at hd
  exact False.elim (no_rational_quadratic _ hd)

theorem six_four (ha : 0 < a) (hb : 0 < b) :
    4 ≤ (unmatched (poly a 6) (poly b 4) (poly b 4).derivative).ncard := by
  have hs : hits a 6 (values (poly b 4) (poly b 4).derivative) ⊆ {3} := by
    rintro i ⟨hi, v, hv, he⟩
    obtain ⟨q, hq⟩ := four_rational hb hv
    have hc := six_rational_centre ha (node_critical ha hi) (he.symm.trans hq)
    exact node_injective 6 hi (show 3 ∈ Ico 1 6 by decide) hc
  have hu := hits_bound ha 6 (poly b 4) (poly b 4).derivative
  have hle := Set.ncard_le_ncard hs
  rw [Set.ncard_singleton] at hle
  omega

end Consecutive.Extrema

end
