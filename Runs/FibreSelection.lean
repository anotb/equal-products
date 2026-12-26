module

public import Runs.FibrePrimeLog

/-!
# Selection of simulation primes

For any fixed bound `C H` on the cost of exclusions, a fixed dyadic
interval provides the entire prime mass in the simulation inequality.
The bound uses the lower endpoint of the interval in every logarithm.
-/

@[expose] public section

namespace Consecutive.Fibre

open Real Filter Finset

lemma half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h₁ := Nat.lt_floor_add_one x
  have h₂ : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx
  linarith

theorem simPrimes_spec {x : ℝ} (hx : 0 ≤ x) {D ℓ : ℕ} (h : ℓ ∈ simPrimes ⌊x⌋₊ D) :
    ℓ.Prime ∧ x < ℓ ∧ (ℓ : ℝ) ≤ 2 * x ∧ ¬ ℓ ∣ D := by
  obtain ⟨hp, hl, hu, hD⟩ := mem_simPrimes.mp h
  refine ⟨hp, ?_, ?_, hD⟩
  · apply (Nat.lt_floor_add_one x).trans_le
    exact_mod_cast hl
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num : (0 : ℝ) ≤ 2))
    exact_mod_cast hu

theorem eventually_prime_mass {A B C : ℝ} (hA : 0 < A)
    (hsize : B + C ≤ log 4 / 24 * A) :
    ∀ᶠ H : ℝ in atTop, ∀ D : ℕ, 0 < D → log D ≤ C * H →
      B * H ≤ (simPrimes ⌊A * H⌋₊ D).card * log (A * H) := by
  have ht : Tendsto (fun H : ℝ => A * H) atTop atTop := tendsto_id.const_mul_atTop hA
  have ht' : Tendsto (fun H : ℝ => ⌊A * H⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ht
  filter_upwards [eventually_ge_atTop 0, ht.eventually_ge_atTop 1,
    ht'.eventually eventually_log_simPrimes] with H hH hAH h
  intro D hD hC
  have h₁ := h D hD
  have h₂ := mul_le_mul_of_nonneg_right hsize hH
  have h₃ := mul_le_mul_of_nonneg_left (half_le_floor hAH)
    (div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) (by norm_num : (0 : ℝ) ≤ 12))
  have hf : (0 : ℝ) < ⌊A * H⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hAH
  have h₄ := mul_le_mul_of_nonneg_left
    (Real.log_le_log hf (Nat.floor_le (by positivity)))
    (Nat.cast_nonneg (simPrimes ⌊A * H⌋₊ D).card)
  linarith only [h₁, h₂, h₃, h₄, hC]

theorem exists_prime_scale (B C : ℝ) : ∃ A : ℝ, 1 ≤ A ∧ B + C ≤ log 4 / 24 * A := by
  have h₄ := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  exact ⟨max 1 ((B + C) / (log 4 / 24)), le_max_left _ _,
    (div_le_iff₀' (by positivity)).mp (le_max_right _ _)⟩

/-- Number of simulated orders. -/
noncomputable def simOrders (χ T : ℝ) : ℕ := ⌊exp (-400 * χ) * T⌋₊

/-- The numerical factor in the prime-mass estimate absorbs the floor in
the number of simulated orders. -/
theorem simulation_order_bound {χ H T W : ℝ} (hH : 0 ≤ H)
    (hT : 1 ≤ exp (-400 * χ) * T) (hW : 2 * exp (900 * χ) * H ≤ W) :
    exp (500 * χ) * T * H ≤ simOrders χ T * W := by
  calc
    _ = (exp (-400 * χ) * T / 2) * (2 * exp (900 * χ) * H) := by
      rw [show (500 : ℝ) * χ = -400 * χ + 900 * χ by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul (half_le_floor hT) hW (by positivity) (Nat.cast_nonneg _)

/-- Exact exponential constants in the simulation-prime inequality. A
single scale works for every admissible exclusion integer and every
`T ≥ H`. The estimate applies to every retained prime simultaneously. -/
theorem simulation_prime_selection (χ C : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ H : ℝ in atTop, ∀ D : ℕ, 0 < D → log D ≤ C * H →
      let S := simPrimes ⌊A * H⌋₊ D
      S.Nonempty ∧
      (∀ ℓ ∈ S, ℓ.Prime ∧ A * H < ℓ ∧ (ℓ : ℝ) ≤ 2 * A * H ∧ ¬ ℓ ∣ D) ∧
      ∀ T : ℝ, H ≤ T →
        exp (500 * χ) * T * H ≤ simOrders χ T * (S.card : ℝ) * log (A * H) := by
  obtain ⟨A, hA, hsize⟩ := exists_prime_scale (2 * exp (900 * χ)) C
  have hA' := zero_lt_one.trans_le hA
  have ht : Tendsto (fun H : ℝ => exp (-400 * χ) * H) atTop atTop :=
    tendsto_id.const_mul_atTop (Real.exp_pos _)
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_gt_atTop 0, ht.eventually_ge_atTop 1,
    eventually_prime_mass hA' hsize] with H hH hT h
  intro D hD hC
  have hu := h D hD hC
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    rw [hn, Finset.card_empty, Nat.cast_zero, zero_mul] at hu
    exact (show 0 < 2 * exp (900 * χ) * H by positivity).not_ge hu
  · intro ℓ hℓ
    rw [mul_assoc 2 A H]
    exact simPrimes_spec (by positivity) hℓ
  · intro T hHT
    rw [mul_assoc (simOrders χ T : ℝ)]
    exact simulation_order_bound hH.le
      (hT.trans (mul_le_mul_of_nonneg_left hHT (Real.exp_pos _).le)) hu

end Consecutive.Fibre
