module

public import Runs.EndpointScale

@[expose] public section

noncomputable section

namespace Consecutive.Endpoint

open Finset Filter
open scoped ArithmeticFunction.vonMangoldt Real

open scoped ComplexConjugate

def window (k : ℕ) (ξ : ℝ) (m : ℕ) : ℂ :=
  if 4*k < m ∧ m ≤ 16*k then phase (ξ / m) else 0

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem window_le (k : ℕ) (ξ : ℝ) (m : ℕ) : ‖window k ξ m‖ ≤ 1 := by
  unfold window
  split_ifs <;> simp [phase_norm]

theorem phase_exp (ξ : ℝ) (n : ℕ) :
    phase (ξ / n) = Complex.exp (2 * Real.pi * Complex.I * ξ / n) := by
  unfold phase
  congr 1
  push_cast
  ring

theorem phase_sub (x y : ℝ) : phase x * conj (phase y) = phase (x-y) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem window_mangoldt (k : ℕ) (ξ : ℝ) :
    ∑ n ∈ Ioc 0 (16*k), (Λ n:ℂ)*window k ξ n =
      ∑ n ∈ Ioc (4*k) (16*k), (Λ n:ℂ)*Complex.exp (2 * Real.pi * Complex.I * ξ / n) := by
  rw [show Ioc (4*k) (16*k) = (Ioc 0 (16*k)).filter (fun n => 4*k < n ∧ n ≤ 16*k) by
      ext i; simp only [mem_filter, mem_Ioc]; omega, sum_filter]
  apply sum_congr rfl
  intro n _
  unfold window
  split_ifs <;> simp [phase_exp]

variable {k U i j t : ℕ} {H ξ Z : ℝ}

theorem window_cut (k U : ℕ) (ξ : ℝ) (hi : 0 < i) (hj : 0 < j) :
    (∑ d ∈ Ioc U (16*k), (d:ℂ)*window k ξ (d*i)*conj (window k ξ (d*j))) =
    ∑ d ∈ Ioc (max U (max (4*k/i) (4*k/j))) (min (16*k/i) (16*k/j)),
      (d:ℂ)*phase ((ξ/i - ξ/j)/d) := by
  have hr : Ioc (max U (max (4*k/i) (4*k/j))) (min (16*k/i) (16*k/j)) =
      (Ioc U (16*k)).filter (fun d =>
        (4*k < d*i ∧ d*i ≤ 16*k) ∧ (4*k < d*j ∧ d*j ≤ 16*k)) := by
    ext d
    simp only [mem_Ioc, mem_filter, max_lt_iff, le_min_iff, Nat.div_lt_iff_lt_mul hi,
      Nat.div_lt_iff_lt_mul hj, Nat.le_div_iff_mul_le hi, Nat.le_div_iff_mul_le hj]
    have : d ≤ d*i := Nat.le_mul_of_pos_right d hi
    omega
  rw [hr, sum_filter]
  apply sum_congr rfl
  intro d _
  unfold window
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇
  all_goals try simp
  all_goals try tauto
  rw [mul_assoc, phase_sub, div_mul_eq_div_div_swap,
    div_mul_eq_div_div_swap, div_sub_div_same]

theorem weight_identity (L R : ℕ) (f : ℕ → ℂ) :
    (∑ d ∈ Ioc L R, (d:ℂ)*f d) =
      ∑ a ∈ range R, ∑ d ∈ Ioc (max L a) R, f d := by
  have he (a : ℕ) : Ioc (max L a) R = (Ioc L R).filter (a < ·) := by
    ext d; simp only [mem_Ioc, mem_filter]; omega
  simp_rw [he, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have he' : (range R).filter (· < d) = range d := by
    have h := (mem_Ioc.mp hd).2
    ext a; simp only [mem_range, mem_filter]; omega
  rw [← sum_filter, he', sum_const, card_range, nsmul_eq_mul]

theorem weighted_majorant (L R : ℕ) (f : ℕ → ℂ) (B : ℝ)
    (hw : ∀ a : ℕ, ‖∑ d ∈ Ioc (max L a) R, f d‖ ≤ B) :
    ‖∑ d ∈ Ioc L R, (d:ℂ)*f d‖ ≤ R * B := by
  rw [weight_identity]
  refine (norm_sum_le_of_le (n:=fun _ => B) (range R) (fun a _ => hw a)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

theorem window_typeI (g : Good k U H ξ) (ht : 0 < t) (ht' : t ≤ U*U)
    (R : ℕ) (hR : R ≤ 16*k/t) :
    ‖∑ d ∈ Ioc 0 R, window k ξ (t*d)‖ ≤ 12 * ((k:ℝ)/t) / H^12 := by
  have he : ∑ d ∈ Ioc 0 R, window k ξ (t*d) =
      ∑ d ∈ Ioc (4*k/t) R, phase ((ξ/t)/d) := by
    have hu : Ioc (4*k/t) R = (Ioc 0 R).filter (fun d => 4*k < t*d ∧ t*d ≤ 16*k) := by
      ext d
      have hm : d ≤ R → d*t ≤ 16*k := fun e => (Nat.le_div_iff_mul_le ht).mp (e.trans hR)
      rw [mem_Ioc, mem_filter, mem_Ioc, Nat.div_lt_iff_lt_mul ht, mul_comm t d]
      have hm' : 4*k < d*t → 0 < d := fun e => Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt e)
      omega
    rw [hu, sum_filter]
    apply sum_congr rfl
    intro d _
    rw [window, Nat.cast_mul, div_div]
  rw [he]
  exact g.hI t ht ht' _ _ le_rfl hR

end Consecutive.Endpoint

end
