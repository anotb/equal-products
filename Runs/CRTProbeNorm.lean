module

public import Runs.DecodeSelector
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import OAI.NumberTheory.ABC.Residual.HassePower

/-!
# Weighted heights and congruences of ordinary Taylor coefficients

For the two long variables, assigning them a common height would lose
one of the two length factors. The seminorm with a separate radius in
each variable keeps their costs apart.
-/

@[expose] public section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ : Type} {w : σ → ℝ} {z z' : σ → ℤ} {m : σ →₀ ℕ}
variable {L H d e : ℝ} {j T J : ℕ}

/-- The logarithm of the radius weight is exactly the weighted degree
multiplied by the common scale. -/
def radii (w : σ → ℝ) (H : ℝ) (i : σ) : ℝ≥0 := ⟨exp (w i * H), (exp_pos _).le⟩

theorem radius_weight (w : σ → ℝ) (H : ℝ) (m : σ →₀ ℕ) :
    radiusWeight (radii w H) m = exp (weight w m * H) := by
  rw [radiusWeight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, exp_sum]
  unfold Finsupp.prod
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul, mul_assoc, exp_nat_mul]
  rfl

theorem weighted_translate {f : MvPolynomial σ ℤ} (hf : Deg w L f)
    (hH : 0 ≤ H) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp (w i*H)) :
    ‖translate z f‖ ≤ ‖f‖ * exp (L*H) := by
  let v := SeminormedRing.toRingSeminorm ℤ
  let u := SeminormedRing.toRingSeminorm (MvPolynomial σ ℤ)
  have hx (i : σ) : ‖C (z i) + X i‖ ≤ (radii w H i : ℝ) := by
    refine (norm_add_le ..).trans ?_
    rw [norm_X, norm_C, Int.norm_eq_abs]
    exact hz i
  refine (eval₂Hom_le_l1 (v := v) (w := u) (φ := C) (x := fun i => C (z i) + X i)
    (r := radii w H) (fun _ => (norm_C _).le) hx f).trans ?_
  exact l1_le_of_radiusWeight_le v fun i hi =>
    (radius_weight _ _ _).trans_le (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hf i hi) hH))

theorem translate_power {f : MvPolynomial σ ℤ}
    (hf : ‖translate z f‖ ≤ exp d) (T : ℕ) :
    ‖translate z (f ^ T)‖ ≤ exp (T*d) := by
  rw [map_pow, exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) hf _)

theorem translate_multiply {f g : MvPolynomial σ ℤ}
    (hf : ‖translate z f‖ ≤ exp d) (hg : ‖translate z g‖ ≤ exp e) :
    ‖translate z (f * g)‖ ≤ exp (d+e) := by
  rw [map_mul, exp_add]
  exact (norm_mul_le ..).trans (mul_le_mul hf hg (norm_nonneg _) (exp_pos _).le)

theorem translate_monomial_bound (hm : weight w m ≤ L)
    (hH : 0 ≤ H) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp (w i*H)) :
    ‖translate z (monomial m 1)‖ ≤ exp (L*H) := by
  simpa only [norm_monomial, norm_one, one_mul] using
    weighted_translate (f := monomial m 1) (Deg.monomial hm) hH hz

theorem translate_bound {f : MvPolynomial σ ℤ} (hf : Deg w L f)
    (hH : 0 ≤ H) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp (w i*H))
    (h : ‖f‖ ≤ exp d) : ‖translate z f‖ ≤ exp (d + L * H) := by
  rw [exp_add]
  exact (weighted_translate hf hH hz).trans (mul_le_mul_of_nonneg_right h (exp_pos _).le)

theorem translate_coeff_bound {f : MvPolynomial σ ℤ} (h : ‖translate z f‖ ≤ exp d)
    (m : σ →₀ ℕ) :
    |(↑(coeff m (translate z f)) : ℝ)| ≤ exp d := by
  rw [← Int.norm_eq_abs]
  exact (norm_coeff_le ..).trans h

/-- Divisibility of every column, allowing a row-specific multiplier.
The exponent accounts for J powers in the amplifier and j in the jet. -/
theorem multiplier_dvd {B : ℤ} {f : MvPolynomial σ ℤ} (h : B ∣ eval z f)
    (g : MvPolynomial σ ℤ) (m : Mon σ j) (T J : ℕ) :
    B ^ (T - (2*J+j)) ∣ coeff m.val (translate z (f ^ (T-2*J) * g)) := by
  rw [map_mul, map_pow, ← Nat.sub_sub]
  refine (pow_dvd_pow_of_dvd h _).trans ?_
  simpa only [Finset.prod_singleton, constantCoeff_translate] using
    OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul ({()} : Finset Unit)
      (fun _ => translate z f) (fun _ => T-2*J) (translate z g) m.val m.le

/-- A coefficient stays congruent at the entire input precision. -/
theorem translate_coeff_congr {N : ℕ} (hz : ∀ i, z i ≡ z' i [ZMOD N])
    (f : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    coeff m (translate z f) ≡ coeff m (translate z' f) [ZMOD N] := by
  let φ : ℤ →+* ZMod N := Int.castRingHom _
  have he : φ ∘ z = φ ∘ z' := funext fun i =>
    (ZMod.intCast_eq_intCast_iff _ _ N).mpr (hz i)
  have hh : MvPolynomial.map φ (translate z f) = MvPolynomial.map φ (translate z' f) := by
    rw [map_translate, map_translate, he]
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa only [coeff_map_apply, φ, Int.coe_castRingHom] using congrArg (coeff m) hh

end Consecutive.IntegerProbe
