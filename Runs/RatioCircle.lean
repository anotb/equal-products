module

public import Runs.EndpointBasic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Two arcs for detecting a one-sided prime divisor

For 4k < p ≤ 16k the arc 15/16 < {x/p} < 1 forces a multiple in
the lower block. The arc 0 ≤ {y/p} < 3/4 excludes a multiple in any
upper block of length at most k. -/

@[expose] public section

namespace Consecutive.Ratio.Circle

open Consecutive.Endpoint Real ComplexConjugate

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_exp (t : ℝ) : phase t = Complex.exp ((t : ℂ)*(2*π*Complex.I)) := by
  unfold phase
  congr 1
  push_cast
  ring

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  rw [phase_exp, phase_exp, phase_exp, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  rw [phase, ← Complex.exp_conj, phase]
  congr 1
  simp [map_ofNat]

theorem phase_pow (t : ℝ) (n : ℕ) : phase t ^ n = phase (n*t) := by
  rw [phase_exp, phase_exp, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_assoc (n : ℂ) (t : ℂ)]

theorem phase_sub (s t : ℝ) : phase (s-t) = phase s * conj (phase t) := by
  rw [sub_eq_add_neg, phase_add, phase_conj]

theorem phase_int (n : ℤ) : phase (n : ℝ) = 1 := by
  rw [phase_exp, Complex.ofReal_intCast, Complex.exp_int_mul_two_pi_mul_I]

theorem phase_eq_one (s : ℝ) : phase s = 1 ↔ ∃ n : ℤ, s = (n : ℝ) := by
  constructor
  · rw [phase_exp, Complex.exp_eq_one_iff]
    rintro ⟨n,hn⟩
    refine ⟨n, Complex.ofReal_injective ?_⟩
    rw [Complex.ofReal_intCast]
    exact mul_right_cancel₀ (show (2*π*Complex.I : ℂ) ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))
        Complex.I_ne_zero) hn
  · rintro ⟨n,rfl⟩
    exact phase_int _

theorem phase_fract (x t : ℝ) : phase (Int.fract x - t) = phase (x-t) := by
  have he : x - t = (Int.fract x - t) + (⌊x⌋ : ℝ) := by linarith [Int.fract_add_floor x]
  rw [he, phase_add, phase_int, mul_one]

theorem phase_window (a t b : ℝ) (ht : 0 < t) (ht' : t < 1) (ha : a < t) (hb : t < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, ‖phase (x-t) - 1‖ < δ → Int.fract x ∈ Set.Ioo a b := by
  let F (u : ℝ) := ‖phase (u-t) - 1‖
  have hf : Continuous F := by unfold F phase; fun_prop
  have hpos : ∀ u ∈ Set.Icc (0:ℝ) 1 \ Set.Ioo a b, 0 < F u := by
    rintro u ⟨⟨hu,hu'⟩,hnot⟩
    refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    intro h
    obtain ⟨n,hn⟩ := (phase_eq_one _).mp h
    have hlow : (-1:ℤ) < n := by exact_mod_cast (by linarith : (-1:ℝ) < n)
    have hhigh : n < (1:ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    have : n = 0 := by omega
    rw [this, Int.cast_zero] at hn
    exact hnot ⟨by linarith, by linarith⟩
  obtain ⟨δ,hδ,h⟩ := (isCompact_Icc.diff isOpen_Ioo).exists_forall_le' hf.continuousOn hpos
  refine ⟨δ,hδ,fun x hx => ?_⟩
  by_contra hbad
  have he := h (Int.fract x) ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,hbad⟩
  unfold F at he
  rw [phase_fract] at he
  exact hx.not_ge he

theorem two_windows :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ,
      ‖phase (x-31/32) - 1‖ < δ → ‖phase (y-1/2) - 1‖ < δ →
      15/16 < Int.fract x ∧ Int.fract y < 3/4 := by
  obtain ⟨d,hd,h⟩ := phase_window (15/16) (31/32) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨e,he,h'⟩ := phase_window 0 (1/2) (3/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨min d e, lt_min hd he, fun x y hx hy =>
    ⟨(h x (lt_of_lt_of_le hx (min_le_left _ _))).1,
     (h' y (lt_of_lt_of_le hy (min_le_right _ _))).2⟩⟩

end Consecutive.Ratio.Circle
