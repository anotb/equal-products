module

public import Runs.RatioMoment
public import Runs.RatioPrimeWindow
public import Runs.FinalFrequency

/-! # Fourier coefficients for the translated reciprocal phases -/

@[expose] public section

namespace Consecutive.Ratio.Circle

open Finset Filter Real ComplexConjugate Consecutive.Endpoint

noncomputable section

def signal (x : ℕ) (t : ℝ) (p : ℕ) : ℂ := phase ((x:ℝ)/p - t)

def modes (x y : ℕ) := characters (signal x (31/32)) (signal y (1/2))

def frequency (i j : ℕ × ℕ) (x y : ℕ) : ℝ :=
  ((i.1:ℝ)-j.1)*x + ((i.2:ℝ)-j.2)*y

theorem corr_norm (k x y : ℕ) (i j : ℕ × ℕ) :
    ‖corr (window k) (fun p => log p) (modes x y) i j‖ =
      ‖∑ p ∈ window k, (log p : ℂ) * phase (frequency i j x y / p)‖ := by
  let t := ((j.1:ℝ)-i.1)*(31/32) + ((j.2:ℝ)-i.2)*(1/2)
  have h : corr (window k) (fun p => log p) (modes x y) i j =
      phase t * (∑ p ∈ window k, (log p : ℂ) * phase (frequency i j x y / p)) := by
    rw [corr,mul_sum]
    apply sum_congr rfl
    intro p _
    rw [mul_left_comm (phase t), ← phase_add]
    congr 1
    simp only [modes, characters, signal, phase_pow, ← phase_add, ← phase_sub]
    congr 1
    unfold frequency t
    ring
  rw [h, norm_mul,phase_norm,one_mul]

variable {a b : ℕ}

theorem eventual_correlation (law : MangoldtLaw) (ha : 0 < a) (hb : 0 < b)
    (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ i ∈ rect N N, ∀ j ∈ rect N N, i ≠ j →
      ∀ x y l : ℕ, 0 < l → l ≤ k → x+k ≤ y → log ↑(y+l) ≤ C*log k →
      a * P x k = b * P y l →
      ‖corr (window k) (fun p => log p) (modes x y) i j‖ ≤ ε*k := by
  apply (eventually_all_finset _).mpr
  intro i _
  apply (eventually_all_finset _).mpr
  intro j _
  by_cases he : i = j
  · exact Eventually.of_forall fun _ h => (h he).elim
  have hn : (i.1:ℤ) - j.1 ≠ 0 ∨ (i.2:ℤ) - j.2 ≠ 0 := by
    by_contra! h
    exact he (Prod.ext (by omega) (by omega))
  obtain ⟨D,hD,hfreq⟩ := Consecutive.Final.frequency_bounds ha hb C hC _ _ hn
  filter_upwards [hfreq, window_cancel law D hD ε hε] with k hk h
  intro _ x y l hl hlk hxy hlo eq
  have hξ := hk x y l hl hlk hxy hlo eq
  push_cast at hξ
  rw [corr_norm]
  exact h _ hξ.1 hξ.2

theorem eventually_prime_hit (law : MangoldtLaw) (ha : 0 < a) (hb : 0 < b)
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ x y l : ℕ, 0 < l → l ≤ k → x+k ≤ y →
      log ↑(y+l) ≤ C*log k → a * P x k = b * P y l →
      ∃ p ∈ window k, 15/16 < Int.fract ((x:ℝ)/p) ∧ Int.fract ((y:ℝ)/p) < 3/4 := by
  obtain ⟨δ,hδ,hwindow⟩ := two_windows
  obtain ⟨N,hN⟩ := exists_nat_gt (24 / δ^2)
  have hN' : 24 < δ^2 * N := (div_lt_iff₀' (by positivity : 0 < δ^2)).mp hN
  have hn : (0 : ℝ) < N := lt_trans (by positivity) hN
  let ε := (2*(N:ℝ)^2)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [eventual_correlation law ha hb C hC ε hε N,
    window_mass_lower, eventually_gt_atTop 0] with k hc hm hk
  intro x y l hl hlk hxy hlo eq
  have hm' : 0 < ∑ p ∈ window k, log p := (Nat.cast_pos.mpr hk).trans_le hm
  have hw : ∀ p ∈ window k, 0 ≤ log p := fun p _ => log_nat_nonneg p
  have hτ : 2 * (N : ℝ)^2 * (ε*k) ≤ ∑ p ∈ window k, log p := by
    unfold ε
    rwa [mul_inv_cancel_left₀ (by positivity)]
  obtain ⟨p,hp,hp₁,hp₂⟩ := simultaneous_hit (u := signal x (31/32)) (v := signal y (1/2))
    (fun _ _ => phase_norm _) (fun _ _ => phase_norm _) hw hm' hδ hN'
    (by positivity : 0 ≤ ε*k) hτ (fun i hi j hj hij => hc i hi j hj hij x y l hl hlk hxy hlo eq)
  exact ⟨p,hp,hwindow _ _ hp₁ hp₂⟩

end

end Consecutive.Ratio.Circle
