module

public import Runs.CRTProbeCoordinates
public import Runs.DecodeBudget

/-!
# The rank argument requires no determinant exclusion

At an auxiliary prime the difference columns already have a left
inverse on the first row block, where the polynomial multiplier is
one. Lifting a matrix inverse modulo the prime proves full rank in
characteristic zero. This uses only the grid distinctness and the
input congruence.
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
variable {Λ V : Type} {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}
variable {x y : Λ → σ → ℤ} {tag : V → MvPolynomial σ ℤ} {B : ℤ}
variable {b : ℝ} {ℓ : ℕ}

/-- Over any field of characteristic zero, an integer matrix retains any
left inverse it admits modulo a prime, possibly with new coefficients. -/
theorem lift_inverse {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]
    {A : Matrix R C ℤ} [Fact ℓ.Prime]
    (h : ∃ W : Matrix C R (ZMod ℓ), W * A.map (Int.castRingHom (ZMod ℓ)) = 1)
    (K : Type) [Field K] [CharZero K] :
    ∃ W : Matrix C R K, W * A.map (Int.castRingHom K) = 1 := by
  obtain ⟨W,hW⟩ := h
  let B := W.map (fun n => (n.val : ℤ))
  let q := Int.castRingHom (ZMod ℓ)
  have hB : B.map q = W := by
    ext i j
    simp [B,q]
  have hm : q.mapMatrix (B * A) = 1 := by
    change (B*A).map q = 1
    rw [Matrix.map_mul, hB]
    exact hW
  have hdet : (B*A).det ≠ 0 := by
    intro he
    have h1 : q (B*A).det = 1 := by rw [RingHom.map_det, hm, Matrix.det_one]
    rw [he, map_zero] at h1
    exact zero_ne_one h1
  let k := Int.castRingHom K
  let D := k.mapMatrix (B*A)
  have hu : IsUnit D.det := by
    rw [isUnit_iff_ne_zero]
    change (k.mapMatrix (B*A)).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet
  refine ⟨D⁻¹ * B.map k, ?_⟩
  rw [Matrix.mul_assoc]
  change D⁻¹ * (B.map k * A.map k) = 1
  rw [← Matrix.map_mul]
  exact Matrix.nonsing_inv_mul D hu

theorem map_probe {R : Type} [CommRing R] (q : ℤ →+* R)
    (j : ℕ) (I : Bool → Finset (σ →₀ ℕ)) (h : Bool → MvPolynomial σ ℤ)
    (z : σ → ℤ) (a : Bool) :
    (probe j I h z a).map q =
      probe j I (fun i => MvPolynomial.map q (h i)) (q ∘ z) a := by
  ext r k
  simp only [Matrix.map_apply, probe, Matrix.of_apply]
  split
  · rw [← coeff_map_apply, map_translate, map_mul, map_monomial, map_one]
  · rw [map_zero]

def difference (j : ℕ) (I : Bool → Finset (σ →₀ ℕ)) (h : Bool → MvPolynomial σ ℤ)
    (x : Λ → σ → ℤ) : Matrix (Row I) (Λ × Mon σ j) ℤ :=
  Matrix.of fun r c => (probe j I h (x c.1) false - probe j I h (x c.1) true) r c.2

def full (j : ℕ) (I : Bool → Finset (σ →₀ ℕ)) (h : Bool → MvPolynomial σ ℤ)
    (x : Λ → σ → ℤ) : Matrix (Row I) (Bool × Λ × Mon σ j) ℤ :=
  Matrix.of fun r c => probe j I h (x c.2.1) c.1 r c.2.2

theorem map_diff {R : Type} [Field R] (q : ℤ →+* R)
    (j : ℕ) (I : Bool → Finset (σ →₀ ℕ)) (h : Bool → MvPolynomial σ ℤ)
    (x : Λ → σ → ℤ) :
    (difference j I h x).map q =
      diffProbe j I (fun i => MvPolynomial.map q (h i)) (fun l => q ∘ x l) false true := by
  ext r ⟨l,k⟩
  simp only [Matrix.map_apply, difference, diffProbe, Matrix.of_apply, Matrix.sub_apply,
    map_sub, ← map_probe]

theorem map_full {R : Type} [Field R] (q : ℤ →+* R)
    (j : ℕ) (I : Bool → Finset (σ →₀ ℕ)) (h : Bool → MvPolynomial σ ℤ)
    (x : Λ → σ → ℤ) :
    (full j I h x).map q =
      fullProbe j I (fun i => MvPolynomial.map q (h i)) (fun l => q ∘ x l) := by
  ext r ⟨a,l,k⟩
  simp only [Matrix.map_apply, full, fullProbe, Matrix.of_apply, ← map_probe]

section Independence
variable [DecidableEq σ] [DecidableEq Λ]

/-- Even the second multiplier may vanish in the residue field. -/
theorem mod_difference_inverse [Fact ℓ.Prime]
    (hxy : ∀ l i, x l i ≡ y l i [ZMOD ℓ])
    (hx : Separated (fun l => Int.castRingHom (ZMod ℓ) ∘ x l) w b)
    (hv : ∀ i, w i ≤ 1) (hcov : Covers (I false) w (selectorCost b j))
    (f : MvPolynomial σ ℤ) (T J : ℕ) :
    ∃ W : Matrix (Λ × Mon σ j) (Row I) (ZMod ℓ),
      W * (difference j I (factor f T J) y).map (Int.castRingHom (ZMod ℓ)) = 1 := by
  have he : (fun l => Int.castRingHom (ZMod ℓ) ∘ x l) =
      fun l => Int.castRingHom (ZMod ℓ) ∘ y l := by
    funext l i
    exact (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr (hxy l i)
  rw [map_diff, ← he]
  exact hx.diff_left hv Bool.false_ne_true hcov (fun _ => by simp [factor])

theorem helper_difference_inverse [Fact ℓ.Prime] [Fintype Λ] [Fintype σ]
    (hxy : ∀ l i, x l i ≡ y l i [ZMOD ℓ])
    (hx : Separated (fun l => Int.castRingHom (ZMod ℓ) ∘ x l) w b)
    (hv : ∀ i, w i ≤ 1) (hcov : Covers (I false) w (selectorCost b j))
    (f : MvPolynomial σ ℤ) (T J : ℕ) (K : Type) [Field K] [CharZero K] :
    ∃ W : Matrix (Λ × Mon σ j) (Row I) K,
      W * (difference j I (factor f T J) y).map (Int.castRingHom K) = 1 :=
  lift_inverse (mod_difference_inverse hxy hx hv hcov f T J) K

theorem target_inverse (K : Type) [Field K] [CharZero K]
    (hx : Separated (fun l => Int.castRingHom K ∘ x l) w b)
    (hv : ∀ i, w i ≤ 1) (hcov : ∀ a, Covers (I a) w (selectorCost b j))
    (hf : ∀ l, eval (x l) f ≠ 0) (T J : ℕ) :
    ∃ W : Matrix (Bool × Λ × Mon σ j) (Row I) K,
      W * (full j I (factor f T J) x).map (Int.castRingHom K) = 1 := by
  rw [map_full]
  refine hx.full_left hv hcov ?_
  rintro (_|_) l
  · simp [factor]
  · simp only [factor, ite_true, map_pow]
    exact pow_ne_zero _ (by
      rw [← map_eval]
      exact Int.cast_ne_zero.mpr (hf _))

end Independence

end Consecutive.IntegerProbe
