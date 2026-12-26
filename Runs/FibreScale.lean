module

public import Runs.FibreBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The floor degree and the size of the clearing factor

The coefficient of `ε k log k` is `U`, with all remaining terms absorbed
into any positive multiple of `k log k` for sufficiently large `k`.
-/

@[expose] public section

namespace Consecutive.Fibre

open Real Filter

/-- Degree chosen for the helper polynomial. -/
noncomputable def fibreDegree (ε : ℝ) (k : ℕ) : ℕ := ⌊(k : ℝ) ^ (1 - ε)⌋₊

theorem fibreDegree_bounds {ε : ℝ} {k : ℕ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hk : 1 ≤ k) :
    0 < fibreDegree ε k ∧ fibreDegree ε k ≤ k ∧
      (k : ℝ) ^ (1 - ε) ≤ 2 * fibreDegree ε k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < fibreDegree ε k :=
    Nat.floor_pos.mpr (Real.one_le_rpow hk' (sub_nonneg.mpr hε'))
  refine ⟨hd, Nat.floor_le_of_le ?_, ?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hk' (sub_le_self 1 hε)).trans_eq (Real.rpow_one _)
  · have h₁ : (1 : ℝ) ≤ fibreDegree ε k := by exact_mod_cast hd
    have h₂ : (k : ℝ) ^ (1 - ε) < fibreDegree ε k + (1 : ℝ) := Nat.lt_floor_add_one _
    linarith

lemma rpow_complement {k : ℕ} (hk : 1 ≤ k) (ε : ℝ) :
    (k : ℝ) ^ (1 - ε) * (k : ℝ) ^ ε = k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [← Real.rpow_add hk', sub_add_cancel, Real.rpow_one]

theorem tendsto_fibreDegree {ε : ℝ} (hε : ε < 1) :
    Tendsto (fun k : ℕ => (fibreDegree ε k : ℝ)) atTop atTop := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hε)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_atTop.2
  intro b
  filter_upwards [h.eventually_ge_atTop (b + 1)] with k hk
  change b + 1 ≤ (k : ℝ) ^ (1 - ε) at hk
  have hf : (k : ℝ) ^ (1 - ε) < fibreDegree ε k + (1 : ℝ) := Nat.lt_floor_add_one _
  linarith

theorem eventually_fibreDegree_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, (fibreDegree ε k : ℝ) ≤ δ * k := by
  have h := (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, h.eventually_ge_atTop (1 / δ)] with k hk hk'
  change 1 / δ ≤ (k : ℝ) ^ ε at hk'
  have h₁ := (div_le_iff₀' hδ).mp hk'
  have h₂ : (fibreDegree ε k : ℝ) ≤ (k : ℝ) ^ (1 - ε) := Nat.floor_le (by positivity)
  apply h₂.trans
  calc
    _ ≤ (δ * (k : ℝ) ^ ε) * (k : ℝ) ^ (1 - ε) :=
      le_mul_of_one_le_left (by positivity) h₁
    _ = δ * k := by rw [mul_assoc, mul_comm ((k : ℝ) ^ ε), rpow_complement hk]

theorem eventually_le_fibreDegree_sq {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1 / 2) (U : ℕ) :
    ∀ᶠ k : ℕ in atTop, U * k ≤ fibreDegree ε k ^ 2 := by
  have h := (tendsto_rpow_atTop (show 0 < 1 - 2 * ε by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, h.eventually_ge_atTop (4 * U)] with k hk hh
  change 4 * (U : ℝ) ≤ (k : ℝ) ^ (1 - 2 * ε) at hh
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h₁ := (fibreDegree_bounds hε (by linarith) hk).2.2
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ : (k : ℝ) ^ (1 - 2 * ε) * k = ((k : ℝ) ^ (1 - ε)) ^ 2 := by
    rw [sq, ← Real.rpow_add hk', show 1 - ε + (1 - ε) = (1 - 2 * ε) + 1 by ring,
      Real.rpow_add hk', Real.rpow_one]
  have h₄ := mul_le_mul_of_nonneg_right hh hk'.le
  rw [h₃] at h₄
  have h₅ : (U : ℝ) * k ≤ (fibreDegree ε k : ℝ) ^ 2 := by linarith
  exact_mod_cast h₅

theorem log_ratio_le {ε : ℝ} {k U : ℕ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hk : 1 ≤ k) (hU : 0 < U) :
    log ((U : ℝ) * k / fibreDegree ε k) ≤ log (2 * U) + ε * log k := by
  obtain ⟨hd, _, hpow⟩ := fibreDegree_bounds hε hε' hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd' : 0 < (fibreDegree ε k : ℝ) := by exact_mod_cast hd
  have h : (U : ℝ) * k / fibreDegree ε k ≤ 2 * U * (k : ℝ) ^ ε := by
    rw [div_le_iff₀ hd']
    calc
      (U : ℝ) * k = U * ((k : ℝ) ^ (1 - ε) * (k : ℝ) ^ ε) := by rw [rpow_complement hk]
      _ ≤ U * (2 * fibreDegree ε k * (k : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
      _ = _ := by ring
  apply (Real.log_le_log (by positivity) h).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hk']


/-- For fixed `ε`, the floor and all lower-order terms cost at most
`δ k log k` for any chosen `δ > 0` and all sufficiently large `k`. -/
theorem eventually_log_clearing_le {ε δ : ℝ} {U : ℕ} (hU : 0 < U)
    (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      log (clearing (fibreDegree ε k) (U * k) : ℝ) ≤
        (U * ε + δ) * k * log k := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, eventually_le_fibreDegree_sq hε.le hε' U,
    eventually_fibreDegree_le hε (show 0 < δ / 4 by positivity),
    hlog.eventually_ge_atTop (2 * U * (22 + log (2 * U)) / δ)] with k hk hsq hdδ hlog'
  change 2 * U * (22 + log (2 * U)) / δ ≤ log k at hlog'
  have hε₁ : ε ≤ 1 := by linarith
  obtain ⟨hd, hdk, _⟩ := fibreDegree_bounds hε.le hε₁ hk
  have hdk' : (fibreDegree ε k : ℝ) ≤ k := by exact_mod_cast hdk
  have hle : fibreDegree ε k ≤ U * k := hdk.trans (Nat.le_mul_of_pos_left k hU)
  apply (log_clearing_le hd hle hsq).trans
  have h₁ := Real.log_le_log (by positivity) hdk'
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * (fibreDegree ε k : ℝ) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hdδ (Real.log_natCast_nonneg k)
  have h₄ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hlog') (Nat.cast_nonneg k)
  have h₅ := mul_le_mul_of_nonneg_left (log_ratio_le hε.le hε₁ hk hU)
    (show 0 ≤ (U : ℝ) * k by positivity)
  rw [Nat.cast_mul]
  linarith only [h₂, h₃, h₄, h₅]

end Consecutive.Fibre
