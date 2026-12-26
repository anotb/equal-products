module

public import OAI.NumberTheory.ABC.Split.Pairing
public import OAI.NumberTheory.ABC.Split.DisplacementEncoding
public import OAI.NumberTheory.ABC.Witt.JetInverse

/-!
# Coefficient pairing on a family of weighted rows

The mixed-polynomial pairing of the OpenAI ABC proof accepts any finite
set containing the ordinary support. We give this version and use it for
a simultaneous decoder, indexed by a target and a Taylor order.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ R K : Type*} [CommRing R] [Field K]

abbrev Row (I : τ → Finset (σ →₀ ℕ)) := Σ t, ↥(I t)

/-- Ordinary Taylor probes, with zero padding on the rows of the other blocks. -/
def probe [DecidableEq τ] (J : ℕ) (I : τ → Finset (σ →₀ ℕ))
    (h : τ → MvPolynomial σ R) (x : σ → R) (b : τ) :
    Matrix (Row I) (Mon σ J) R :=
  Matrix.of fun r m => if r.1 = b then
    coeff m.val (translate x (h b * monomial r.2.val 1)) else 0

theorem ordinaryPair {B : MvPolynomial σ R}
    {I : Finset (σ →₀ ℕ)} (hB : B.support ⊆ I) (x : σ → R)
    (f : MvPolynomial σ R) (k : σ →₀ ℕ) :
    ∑ m : ↥I, B.coeff m.val * coeff k (translate x (f * monomial m.val 1)) =
      coeff k (translate x (f * B)) := by
  classical
  rw [Finset.sum_coe_sort I (fun m => B.coeff m * coeff k (translate x (f * monomial m 1)))]
  conv_rhs =>
    rw [B.as_sum, Finset.sum_subset (f := fun m => monomial m (B.coeff m)) hB (fun m _ hm => by
      exact (congrArg (monomial m) (notMem_support_iff.mp hm)).trans (map_zero _)), Finset.mul_sum, map_sum, coeff_sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← coeff_C_mul_apply, ← translate_C x, ← map_mul, mul_left_comm,
      C_mul_monomial, mul_one]

variable {s J : ℕ}
  [Fintype τ] [DecidableEq τ] {I : τ → Finset (σ →₀ ℕ)}

/-- Pairing a certificate row with an ordinary probe is Taylor coefficient extraction. -/
theorem mixedPair {B : τ → Mixed σ s K}
    (hB : ∀ t, (B t).support ⊆ I t) (x : σ → K)
    (h : τ → MvPolynomial σ K) (b : τ) (k : Mon σ J) :
    ∑ r : Row I, coeff r.2.val (B r.1) * C (probe J I h x b r k) =
      coeff k.val (ordShift x (ordinary (h b) * B b)) := by
  classical
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single b]
  · refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (ordinaryPair (hB b)
      (C ∘ x) (ordinary (h b)) k.val)
    change _ = coeff m.val (B b) * _
    rw [probe, Matrix.of_apply, ite_eq_left rfl, ← coeff_ordinary, ordinary_translate,
      map_mul ordinary, ordinary_monomial, map_one]
    rfl
  · intro i _ hi
    simp [probe, hi]
  · simp

/-- Ordinary pairing for padded block probes. -/
theorem blockPair {B : τ → MvPolynomial σ R}
    (hB : ∀ t, (B t).support ⊆ I t) (x : σ → R)
    (h : τ → MvPolynomial σ R) (b : τ) (k : Mon σ J) :
    ∑ r : Row I, coeff r.2.val (B r.1) * probe J I h x b r k =
      coeff k.val (translate x (h b * B b)) := by
  classical
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single b]
  · simpa [probe] using ordinaryPair (hB b) x (h b) k.val
  · intro i _ hi
    simp [probe, hi]
  · simp

/-- One decoder reads an entire family of targets. The same matrix
kills every probe difference, including those at auxiliary points. -/
def SimCert {σ ι Λ Alt Rw Col K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
    [Fintype Rw] [DecidableEq Λ] [DecidableEq Col]
    (z : ι → σ → W p s K)
    (S : ι → Alt → Matrix Rw Col K)
    (first : Alt) (target : Λ → ι) (degree radius : ℝ) : Prop :=
  ∃ G : Matrix (Λ × Col) Rw (WP σ s K),
    (∀ c r, Deg (wt p) degree (G c r)) ∧
    (∀ i a c c', Jet (z i) radius
      ((G * (S i first).map (C (σ := σ × Fin s))) c c')
      ((G * (S i a).map (C (σ := σ × Fin s))) c c')) ∧
    (∀ l c c', Jet (z (target l)) radius
      ((G * (S (target l) first).map (C (σ := σ × Fin s))) c c')
      (if c = (l,c') then 1 else 0))

end Consecutive.Decode
