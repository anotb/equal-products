module

public import Runs.ProjNorm
public import Runs.FinalShape

/-! Along a high pair the logarithm of the ordinary multiplier norm is o(M). -/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.Detect Consecutive.Elim Consecutive.Final Real Filter
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {ι : Type}

theorem mZero_exp {A k l N b : ℕ} (len : Entry ι → ℕ) (hA : 0 < A)
    (hlen : 0 < len divSlot) (hle : 2*A+N ≤ max k l) :
    let u := (↑(max k l) : ℝ)
    ‖mZero len b (movingLeading A k l N)‖ ≤
      exp (b * log (len divSlot) + 2 * Direction.cap A * N * (u * log u)) := by
  let v := max k l
  have h1 : 1 ≤ v := by unfold v; omega
  have h2 : (2*A+N) * v ≤ v ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hle
  have h3 : 2*A + N*v ≤ v^2 := by
    rw [add_mul] at h2
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h1) _).trans h2
  have hu : (0:ℝ) < v := Nat.cast_pos.mpr h1
  have hv : 2 * (A:ℝ) + N * v ≤ (v:ℝ)^2 := by exact_mod_cast h3
  dsimp only
  refine (mZero_norm len hA).trans ?_
  rw [exp_add, exp_nat_mul, exp_log (Nat.cast_pos.mpr hlen)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hv (Direction.cap A * N * v)).trans ?_
  change ((v:ℝ)^2)^(Direction.cap A * N * v) ≤
    exp (2 * Direction.cap A * N * ((v:ℝ) * log v))
  rw [show 2 * (Direction.cap A : ℝ) * N * ((v:ℝ) * log v) =
      ↑(Direction.cap A * N * v : ℕ) * (2 * log v) by push_cast; ring,
    exp_nat_mul, ← Nat.cast_ofNat (n:=2) (R:=ℝ), exp_nat_mul, exp_log hu]

theorem mZero_small {x k y l : ℕ → ℕ} {M : ℕ → ℝ} (hs : PairShape x k y l M)
    {A : ℕ} (N b : ℕ) (len : Entry ι → ℕ) (hA : 0 < A)
    (hlen : 0 < len divSlot) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖mZero len b (movingLeading A (k n) (l n) N)‖ ≤ exp (ε * M n) := by
  let C : ℝ := 2 * Direction.cap A * N
  have hC : 0 ≤ C := by unfold C; positivity
  let d := (b:ℝ) * log (len divSlot)
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (Nat.one_le_cast.mpr hlen))
  filter_upwards [hs.max_tendsto.eventually (eventually_ge_atTop (2*A+N)),
    hs.small_const d (ε/2) (by positivity), hs.small (ε/2/(C+1)) (by positivity)]
    with n hn hd' hs'
  refine (mZero_exp len hA hlen hn).trans (exp_le_exp.mpr ?_)
  have h1 : 1 ≤ (↑(max (k n) (l n)) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have h2 := mul_le_mul_of_nonneg_left h1 hd
  rw [mul_one, mul_comm] at h2
  rw [div_mul_eq_mul_div] at hs'
  have h3 := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hs'
  have h4 := mul_nonneg (zero_le_one.trans h1) (log_nonneg h1)
  change d + C * _ ≤ _
  linarith only [h2, hd', h3, h4]

end Consecutive.HighLabels
