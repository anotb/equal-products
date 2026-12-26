module

public import Runs.GammaTransport

@[expose] public section

/-! Finite cost and size inequalities for synchronizing a whole family.
The upper parameter W can be shared by all simulation primes. -/

noncomputable section

namespace Consecutive.Gamma

open Real Filter Correction
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (Box)

variable {s N A m ν r b B ℓ W q : ℕ} {L a σ c H : ℝ}

theorem copies_le (hσ : 0 < σ) (h1 : σ ≤ 1) (q : ℕ) : Hermite.copies σ q ≤ q := by
  apply (Nat.cast_le (α := ℝ)).mp
  exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) h1)

theorem nodes_le (hσ : 0 < σ) (h : 0 < N) :
    (Hermite.nodes σ N : ℝ) ≤ (2 / σ^2 + 1) * N := by
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  exact add_le_add_right (by exact_mod_cast h) _

/-- With all other inputs fixed, the list length is eventually bounded by q². -/
theorem length_poly (s : ℕ) (L : ℝ) (N B r m : ℕ) (hσ : 0 < σ) (h1 : σ ≤ 1) :
    ∀ᶠ q : ℕ in atTop, length s L N B r m (Hermite.copies σ q) ≤ q^2 := by
  let C := Fintype.card (Box s L) * Fintype.card (CoeffBox N B r) * m
  filter_upwards [eventually_ge_atTop C] with q hq
  rw [length_eq, ← coeffBox_card, ← mul_assoc, sq]
  exact Nat.mul_le_mul hq (copies_le hσ h1 q)

theorem uniform_ratio (h2 : 2 ≤ W) (hA : A ≤ W) (hN : N+1 ≤ W) (hm : m ≤ W) :
    ratioBound A N m ≤ W^6 := by
  calc
    _ ≤ W * W * W^2 * (W * W) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 hA) (Nat.pow_le_pow_left hN _))
        (Nat.mul_le_mul (Nat.le_of_succ_le hN) hm)
    _ = W^6 := by ring

theorem uniform_mask (hs : s+2 ≤ W) (hA : A ≤ W) (hm : m ≤ W) (hB : 0 < B) :
    A * s^2 * 2 * (s+2) * maskBound s N B (W^6) m ≤
      W ^ (5 + s*s + 6*N + s) * B := by
  have h2 : 2 ≤ W := by omega
  have hW : 0 < W := by omega
  have hs' : s ≤ W := by omega
  have ha : A * s^2 * 2 * (s+2) ≤ W^5 := by
    calc
      _ ≤ W * W^2 * W * W :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.pow_le_pow_left hs' _)) h2) hs
      _ = _ := by ring
  have hf : s.factorial ^ s ≤ W ^ (s*s) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left hs' _)) _
  have ht : max (B * (W^6)^N) (m^s) ≤ B * W^(6*N) * W^s := by
    apply max_le
    · rw [← pow_mul]
      exact Nat.le_mul_of_pos_right _ (pow_pos hW _)
    · exact (Nat.pow_le_pow_left hm _).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos hB (pow_pos hW _)))
  apply (Nat.mul_le_mul ha (Nat.mul_le_mul hf ht)).trans
  rw [pow_add, pow_add, pow_add]
  exact le_of_eq (by ring)

/-- A uniform choice r=W⁶ works whenever the prime and degree windows fit W. -/
theorem uniform_widths (hs : s+2 ≤ W) (hA : 0 < A) (hA' : A ≤ W)
    (hN : N+1 ≤ W) (hm : m ≤ W) (hB : 0 < B)
    (hL : log B + ((5 + s*s + 6*N + s : ℕ) : ℝ) * log W ≤ L) :
    Widths s L N B (W^6) m A := by
  have hW : 0 < W := by omega
  have hl : 0 ≤ log W := log_nonneg (by exact_mod_cast hW)
  have hb : 0 ≤ log B := log_nonneg (by exact_mod_cast hB)
  refine ⟨le_trans (by positivity) hL, hA, pow_pos hW _, uniform_ratio (by omega) hA' hN hm, ?_⟩
  apply le_trans _ (Real.exp_le_exp.mpr hL)
  rw [← Real.log_pow, exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity),
    mul_comm (B : ℝ)]
  exact_mod_cast uniform_mask (N := N) hs hA' hm hB

/-- Explicit linear-in-q row-cost estimate. -/
theorem rowCost_linear (hℓ : 0 < ℓ) (hH : 0 ≤ H) (hq : (ν : ℝ) ≤ σ * q)
    (hb : (b : ℝ) ≤ c * q) :
    2 * layerCost m ν (ℓ^b) H ≤
      q * (20 * m * σ * (log (2 + m) + H) + 4 * (m * σ + c * log ℓ)) := by
  have hl : 0 ≤ log ℓ := log_nonneg (by exact_mod_cast hℓ)
  have hm : 0 ≤ log (2 + (m : ℝ)) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hu : log (1 + (m : ℝ)*ν) ≤ (m : ℝ)*ν :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq (by ring))
  apply (mul_le_mul_of_nonneg_left (layerCost_le m ν b H hℓ) (by norm_num : (0:ℝ) ≤ 2)).trans
  calc
    _ ≤ 2 * (10 * m * (σ * q) * (log (2 + m) + H) +
        2 * (m * (σ * q) + c * q * log ℓ)) := by
      have hn : 0 ≤ σ * q := (Nat.cast_nonneg _).trans hq
      gcongr
      exact hu.trans (mul_le_mul_of_nonneg_left hq (by positivity))
    _ = _ := by ring

theorem loss_le (hσ : 0 < σ) (hq : 1 ≤ σ * q) (hb : (b : ℝ) ≤ c * q)
    (ha : 0 < a) :
    10 / (A : ℝ) + 2 * layerLoss s (Hermite.copies σ q) b a σ ≤
      10 / A + 20 * (s : ℝ)^3 * σ / a + 4 * c / σ * (8 * (s : ℝ)^2 / a) ^ (s^3 : ℕ) := by
  have hv : σ * q / 2 ≤ Hermite.copies σ q := (Nat.div_two_lt_floor hq).le
  have hp : (0 : ℝ) < q := pos_of_mul_pos_right (zero_lt_one.trans_le hq) hσ.le
  have hb' : (b : ℝ) / Hermite.copies σ q ≤ 2 * c / σ := by
    calc
      _ ≤ (b : ℝ) / (σ * q / 2) := by gcongr
      _ ≤ (c * q) / (σ * q / 2) := by gcongr
      _ = 2 * c / σ := by field_simp
  unfold layerLoss interpolationLoss
  calc
    _ ≤ 10 / (A : ℝ) + 2 * (10 * (s : ℝ)^3 * σ / a +
        2 * c / σ * (8 * (s : ℝ)^2 / a) ^ (s^3 : ℕ)) := by gcongr
    _ = _ := by ring

end Consecutive.Gamma
