module

public import Runs.RatioCircle

/-! # A finite two-dimensional Fourier test

The joint second moment has a diagonal of size N². Outside a prescribed
pair of arcs, one geometric sum is bounded, reducing the joint moment to
a constant times the two marginal moments, whose diagonals have size N. -/

@[expose] public section

namespace Consecutive.Ratio.Circle

open Finset ComplexConjugate

noncomputable section

variable {ι : Type*} {s : Finset ℕ} {w : ℕ → ℝ} {τ δ : ℝ}

def moment (s : Finset ℕ) (w : ℕ → ℝ) (T : Finset ι) (χ : ι → ℕ → ℂ) : ℝ :=
  ∑ p ∈ s, w p * ‖∑ i ∈ T, χ i p‖^2

def corr (s : Finset ℕ) (w : ℕ → ℝ) (χ : ι → ℕ → ℂ) (i j : ι) : ℂ :=
  ∑ p ∈ s, (w p : ℂ) * (χ i p * conj (χ j p))

theorem moment_sum (s : Finset ℕ) (w : ℕ → ℝ) (T : Finset ι) (χ : ι → ℕ → ℂ) :
    (moment s w T χ : ℂ) = ∑ i ∈ T, ∑ j ∈ T, corr s w χ i j := by
  simp only [moment, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.mul_conj', map_sum, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  rfl

theorem moment_bound (T : Finset ι) (χ : ι → ℕ → ℂ)
    (hu : ∀ i ∈ T, ∀ p ∈ s, ‖χ i p‖ = 1)
    (ht : 0 ≤ τ) (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ‖corr s w χ i j‖ ≤ τ) :
    |moment s w T χ - #T * (∑ p ∈ s, w p)| ≤ (#T : ℝ)^2 * τ := by
  classical
  let W := ∑ p ∈ s, w p
  let D (i j : ι) : ℂ := if i = j then W else 0
  have hD : (#T : ℂ) * (W : ℂ) = ∑ i ∈ T, ∑ j ∈ T, D i j := by
    calc
      _ = ∑ _i ∈ T, (W : ℂ) := by rw [sum_const, nsmul_eq_mul]
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        simp [D, hi]
  have he (i : ι) (hi : i ∈ T) (j : ι) (hj : j ∈ T) :
      ‖corr s w χ i j - D i j‖ ≤ τ := by
    by_cases hij : i = j
    · subst j
      have hd : corr s w χ i i = (W : ℂ) := by
        unfold corr W
        rw [Complex.ofReal_sum]
        apply sum_congr rfl
        intro p hp
        rw [Complex.mul_conj', hu i hi p hp]
        simp
      simpa [D,hd] using ht
    · simpa [D,hij] using h i hi j hj hij
  change |moment s w T χ - #T * W| ≤ _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_natCast, moment_sum, hD, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ T, ‖(∑ j ∈ T, corr s w χ i j) - ∑ j ∈ T, D i j‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T, ∑ _j ∈ T, τ := by
      apply sum_le_sum
      intro i hi
      rw [← sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum (fun j hj => he i hi j hj))
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

def geom (z : ℂ) (N : ℕ) : ℂ := ∑ i ∈ range N, z ^ i

theorem geom_bound {z : ℂ} (hz : ‖z‖ = 1) (hδ : 0 < δ) (h : δ ≤ ‖z-1‖) (N : ℕ) :
    δ^2 * ‖geom z N‖^2 ≤ 4 := by
  have h₁ : δ * ‖geom z N‖ ≤ 2 := by
    calc
      _ ≤ ‖z-1‖ * ‖geom z N‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = ‖z^N - 1‖ := by rw [← norm_mul,geom,mul_geom_sum]
      _ ≤ ‖z^N‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = _ := by rw [norm_pow,hz,one_pow,norm_one]; norm_num
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) h₁ 2).trans (by norm_num)

def rect (N M : ℕ) := range N ×ˢ range M

def characters (u v : ℕ → ℂ) (i : ℕ × ℕ) (p : ℕ) : ℂ := u p ^ i.1 * v p ^ i.2

theorem sum_rect (u v : ℕ → ℂ) (N M p : ℕ) :
    (∑ i ∈ rect N M, characters u v i p) = geom (u p) N * geom (v p) M := by
  rw [rect,sum_product,geom,geom,sum_mul_sum]
  rfl

theorem outside_bound {u v : ℕ → ℂ} (hu : ∀ p ∈ s, ‖u p‖ = 1) (hv : ∀ p ∈ s, ‖v p‖ = 1)
    (hw : ∀ p ∈ s, 0 ≤ w p) (hδ : 0 < δ)
    (h : ∀ p ∈ s, δ ≤ ‖u p - 1‖ ∨ δ ≤ ‖v p - 1‖) (N : ℕ) :
    δ^2 * moment s w (rect N N) (characters u v) ≤
      4 * (moment s w (rect N 1) (characters u v) + moment s w (rect 1 N) (characters u v)) := by
  rw [moment,moment,moment,← sum_add_distrib,mul_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  have he (z : ℂ) : geom z 1 = 1 := by simp [geom]
  rw [sum_rect,sum_rect,sum_rect,he,he,mul_one,one_mul,norm_mul,mul_pow]
  have h₁ := mul_nonneg (hw p hp) (sq_nonneg ‖geom (u p) N‖)
  have h₂ := mul_nonneg (hw p hp) (sq_nonneg ‖geom (v p) N‖)
  rcases h p hp with h | h
  · linarith only [h₁,mul_le_mul_of_nonneg_right (geom_bound (hu p hp) hδ h N) h₂]
  · linarith only [h₂,mul_le_mul_of_nonneg_right (geom_bound (hv p hp) hδ h N) h₁]

private theorem rect_moment_bound {u v : ℕ → ℂ}
    (hu : ∀ p ∈ s, ‖u p‖ = 1) (hv : ∀ p ∈ s, ‖v p‖ = 1)
    {N : ℕ} (ht : 0 ≤ τ)
    (h : ∀ i ∈ rect N N, ∀ j ∈ rect N N, i ≠ j → ‖corr s w (characters u v) i j‖ ≤ τ)
    {A B : ℕ} (ha : A ≤ N) (hb : B ≤ N) :
    |moment s w (rect A B) (characters u v) - (A : ℝ)*B*(∑ p ∈ s, w p)| ≤
      ((A : ℝ)*B)^2 * τ := by
  have hi : rect A B ⊆ rect N N :=
    product_subset_product (range_mono ha) (range_mono hb)
  have hnorm : ∀ i ∈ rect A B, ∀ p ∈ s, ‖characters u v i p‖ = 1 := by
    intro i _ p hp
    rw [characters,norm_mul,norm_pow,norm_pow, hu p hp,hv p hp,one_pow,one_pow,mul_one]
  have hh := moment_bound (w := w) (rect A B) (characters u v) hnorm ht
    (fun i hi' j hj' => h i (hi hi') j (hi hj'))
  simpa only [rect,card_product,card_range,Nat.cast_mul] using hh

/-- Uniform smallness of finitely many nonconstant Fourier coefficients
forces simultaneous membership in the two arcs. -/
theorem simultaneous_hit {u v : ℕ → ℂ} (hu : ∀ p ∈ s, ‖u p‖ = 1)
    (hv : ∀ p ∈ s, ‖v p‖ = 1) (hw : ∀ p ∈ s, 0 ≤ w p) (hm : 0 < ∑ p ∈ s, w p)
    (hδ : 0 < δ) {N : ℕ} (hN : 24 < δ^2 * N) (ht : 0 ≤ τ)
    (hτ : 2 * (N : ℝ)^2 * τ ≤ ∑ p ∈ s, w p)
    (h : ∀ i ∈ rect N N, ∀ j ∈ rect N N, i ≠ j → ‖corr s w (characters u v) i j‖ ≤ τ) :
    ∃ p ∈ s, ‖u p - 1‖ < δ ∧ ‖v p - 1‖ < δ := by
  by_contra! hno
  have h₀ := outside_bound hu hv hw hδ
    (fun p hp => or_iff_not_imp_left.mpr (fun h' => hno p hp (lt_of_not_ge h'))) N
  have hn : 1 ≤ N := by
    by_contra! h'
    have : N = 0 := by omega
    rw [this,Nat.cast_zero,mul_zero] at hN
    norm_num at hN
  have hn' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hn
  have h₁ := (abs_le.mp (rect_moment_bound hu hv ht h (le_refl N) (le_refl N))).1
  have h₂ := (abs_le.mp (rect_moment_bound hu hv ht h (le_refl N) hn)).2
  have h₃ := (abs_le.mp (rect_moment_bound hu hv ht h hn (le_refl N))).2
  rw [Nat.cast_one,mul_one] at h₂
  rw [Nat.cast_one,one_mul] at h₃
  let W := ∑ p ∈ s, w p
  have h₄ : (N : ℝ)^2 * W ≤ 2 * moment s w (rect N N) (characters u v) := by
    unfold W
    linarith only [h₁,mul_le_mul_of_nonneg_left hτ (sq_nonneg (N : ℝ))]
  have h₅ : 2 * (moment s w (rect N 1) (characters u v) +
      moment s w (rect 1 N) (characters u v)) ≤ 6 * N * W := by
    unfold W
    linarith only [h₂,h₃,hτ,le_mul_of_one_le_left hm.le hn']
  have h₆ : (0:ℝ) < N*W := mul_pos (by linarith) hm
  linarith only [h₀,h₅,mul_le_mul_of_nonneg_left h₄ (sq_nonneg δ),
    mul_lt_mul_of_pos_right hN h₆]

end

end Consecutive.Ratio.Circle
