module

public import Runs.FibreBudget
public import Runs.FibreCongruence
public import Runs.FibreJets

/-!
# Uniform integral representatives at each simulation prime

One integer polynomial encodes the residue class, its value at every
conjugate, and the coefficient estimate. The jet estimate is stable
under arbitrary addition and multiplication via `jetSubring`.
-/

@[expose] public section

namespace Consecutive.Fibre

open Polynomial Real Filter

/-- A bounded-degree integral representative of one normalized binomial. -/
structure Representative (ℓ n d N m : ℕ) (x a v : ℤ) (B : ℝ) (r : ℤ[X]) : Prop where
  degree_lt : r.natDegree < d
  remainder : r.map (algebraMap ℤ ℚ) =
    normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a
  size : log⁺ (coeffNorm r) ≤ B
  residue : r.eval x ≡ normalized d N (x + v : ℤ) m [ZMOD (ℓ : ℤ) ^ n]
  conjugates : ∀ β : ℂ,
    (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ) →
      log⁺ (coeffNorm (normalized d N (C (β + v) + X) m)) ≤ B ∧
      log⁺ ‖aeval β r‖ ≤ B

namespace Representative

variable {ℓ n d N m : ℕ} {x a v : ℤ} {B : ℝ} {r : ℤ[X]}

/-- Exact evaluation at an arbitrary algebraic root. -/
theorem value (h : Representative ℓ n d N m x a v B r) {R : Type*}
    [CommRing R] [Algebra ℚ R] [BinomialRing R] {α : R}
    (hα : (ascPochhammer R d).eval (α + 1) = (d.factorial : R) * (a : R)) :
    aeval α r = normalized d N (α + v) m :=
  aeval_remainder h.remainder hα

/-- Equality at any lift of the integer argument in the residue ring. -/
theorem residue_at (h : Representative ℓ n d N m x a v B r) {R : Type*}
    [CommRing R] (f : ℤ →+* R) (hf : f ((ℓ : ℤ) ^ n) = 0)
    {z : R} (hz : z = f x) :
    r.eval₂ f z = f (normalized d N (x + v : ℤ) m) := by
  rw [hz, eval₂_at_apply]
  apply Eq.symm
  rw [← sub_eq_zero, ← map_sub]
  obtain ⟨c, hc⟩ := h.residue.dvd
  rw [hc, map_mul, hf, zero_mul]

end Representative

/-- The logarithmic bound for every prescribed positive parameter in
the selected dyadic interval. -/
theorem parameter_log_bound {ℓ d s : ℕ} {a : ℤ} {A H : ℝ}
    (hA : 1 ≤ A) (hH : 2 * A ≤ H) (hℓ : (ℓ : ℝ) ≤ 2 * A * H)
    (hd : d < ℓ) (ha : 1 ≤ a) (ha' : a ≤ d * (ℓ : ℤ) ^ (2 * s)) :
    log⁺ ‖a‖ ≤ (4 * s + 2) * log H := by
  have hH₁ : 1 ≤ H := by linarith
  have hH₀ := zero_lt_one.trans_le hH₁
  have h₁ : (a : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) ^ (2 * s) := by exact_mod_cast ha'
  have h₂ : (d : ℝ) ≤ ℓ := by exact_mod_cast hd.le
  have h₃ : (ℓ : ℝ) ≤ H ^ 2 := by
    rw [sq]
    exact hℓ.trans (mul_le_mul_of_nonneg_right hH hH₀.le)
  have h₄ : ‖a‖ ≤ (H ^ 2) ^ (2 * s + 1) := by
    have ha₀ : (0 : ℝ) ≤ a := by exact_mod_cast (show (0 : ℤ) ≤ a by omega)
    rw [Int.norm_eq_abs, abs_of_nonneg ha₀, pow_succ']
    exact h₁.trans (mul_le_mul (h₂.trans h₃) (pow_le_pow_left₀ (by positivity) h₃ _)
      (by positivity) (by positivity))
  rw [Real.posLog_eq_log_max_one (norm_nonneg _)]
  apply (Real.log_le_log (by positivity) (max_le (one_le_pow₀ (one_le_pow₀ hH₁)) h₄)).trans
  rw [Real.log_pow, Real.log_pow]
  push_cast
  exact le_of_eq (by ring)

/-- A simultaneous representative for every allowed shift and every index.
The threshold for `k` is independent of the simulation prime and the
right hand side. -/
theorem eventually_representatives {ε δ A C₁ : ℝ} {U : ℕ} (s : ℕ)
    (hU : 0 < U) (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ) (hA : 1 ≤ A) :
    ∀ᶠ k : ℕ in atTop, ∀ (H : ℝ) (x a : ℤ) (ℓ : ℕ), 2 * A ≤ H → k * log k ≤ H →
      ℓ.Prime → U * k < ℓ → (ℓ : ℝ) ≤ 2 * A * H →
      let d := fibreDegree ε k
      1 ≤ a → a ≤ d * (ℓ : ℤ) ^ (2 * s) →
      (ℓ : ℤ) ^ (2 * s) ∣ (fibrePolynomial ℤ d a).eval x →
      ∀ (m : ℕ) (v : ℤ), m ≤ U * k → ‖v‖ ≤ C₁ * k →
        ∃ r : ℤ[X], Representative ℓ (2 * s) d (U * k) m x a v ((U * ε + δ) * H) r := by
  filter_upwards [eventually_ge_atTop 1, eventually_simultaneous_log_bounds
    (C₁ := C₁) hU hε hε' hδ (show (0 : ℝ) ≤ 4 * s + 2 by positivity)] with k hk h
  intro H x a ℓ hH hkH hℓ hN hℓH d ha ha' hx m v hm hv
  obtain ⟨hd, hdk, _⟩ := fibreDegree_bounds hε.le (by linarith) hk
  have hdℓ := (hdk.trans (Nat.le_mul_of_pos_left k hU)).trans_lt hN
  have hlog := parameter_log_bound hA hH hℓH hdℓ ha ha'
  obtain ⟨⟨r, hr, he, hsize⟩, hβ⟩ := h H a v m (by linarith) hkH hv hlog hm
  refine ⟨r, hr, he, hsize, eval_remainder_modEq hd he hℓ (hm.trans_lt hN) hx, ?_⟩
  intro β hroot
  rw [aeval_remainder he hroot]
  exact hβ β hroot

end Consecutive.Fibre
