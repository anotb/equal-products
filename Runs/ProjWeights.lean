module

public import OAI.NumberTheory.ABC.Witt.TranslateBounds
public import OAI.NumberTheory.ABC.Witt.Determinant
public import OAI.NumberTheory.ABC.Zero.Tangent
import Mathlib.RingTheory.MvPolynomial.Expand

/-!
# Growth under invariant differentiation

Degree in each vector and energy behave separately. Positive-slot tangents
use up energy, even if the degree of the base part is arbitrarily large.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
  {d : ℝ} {f : WP σ s R}

theorem Deg.coadd_energy (hf : Deg (energy p) d f) :
    Deg (Sum.elim (energy p) (energy p)) d (coadd p f) := by
  apply hf.waeval_energy
  intro i
  apply WEnergy.add <;> intro j <;> rw [W.slot_map, slot_wx, rename_X] <;>
    exact Deg.X le_rfl

theorem Deg.energy_invDeriv (hf : Deg (energy p) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (energy p) (d - Finsupp.weight (energy p) m) (invDeriv p m f) :=
  hf.coadd_energy.coeffL m

end OAI.NumberTheory.ABC.Witt

namespace Consecutive.WittGrid.Projection
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Zero
open Finsupp (weight)

variable {σ R : Type*} [CommRing R] {p s : ℕ}
  {d e : ℝ} {f g : WP σ s R} {L : σ → ℕ}

variable [DecidableEq σ]

/-- Simultaneous bounds with side lengths L and energy d. -/
structure Bounds (p : ℕ) (L : σ → ℕ) (d : ℝ) (f : WP σ s R) : Prop where
  en : Deg (energy p) d f
  row : ∀ i, Deg (scaledWt p (fun j => if j = i then 1 else 0)) (L i * d) f

namespace Bounds

theorem zero : Bounds p L d (0 : WP σ s R) :=
  ⟨Deg.zero, fun _ => Deg.zero⟩

theorem one : Bounds p L 0 (1 : WP σ s R) :=
  ⟨Deg.one le_rfl, fun _ => Deg.one (by simp)⟩

theorem mono (hf : Bounds p L d f) (hd : d ≤ e) : Bounds p L e f :=
  ⟨hf.en.mono hd, fun i => (hf.row i).mono (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))⟩

theorem add (hf : Bounds p L d f) (hg : Bounds p L d g) : Bounds p L d (f + g) :=
  ⟨hf.en.add hg.en, fun i => (hf.row i).add (hg.row i)⟩

theorem C_mul (hf : Bounds p L d f) (u : R) : Bounds p L d (C u * f) :=
  ⟨hf.en.C_mul _, fun i => (hf.row i).C_mul _⟩

theorem mul (hf : Bounds p L d f) (hg : Bounds p L e g) : Bounds p L (d + e) (f * g) :=
  ⟨hf.en.mul hg.en, fun i => by rw [mul_add]; exact (hf.row i).mul (hg.row i)⟩

theorem pow (hf : Bounds p L d f) (n : ℕ) : Bounds p L (n * d) (f ^ n) :=
  ⟨hf.en.pow n, fun i => by rw [mul_left_comm]; exact (hf.row i).pow n⟩

theorem det {ι : Type*} [DecidableEq ι] [Fintype ι] {M : Matrix ι ι (WP σ s R)}
    (h : ∀ i j, Bounds p L d (M i j)) : Bounds p L (Fintype.card ι * d) M.det := by
  refine ⟨?_, fun i => ?_⟩
  · simpa using Deg.det (c := fun _ => d) (fun i j => (h i j).en)
  · simpa [mul_left_comm] using
      Deg.det (c := fun _ => L i * d) (fun u v => (h u v).row i)

variable [Fact p.Prime]

theorem deriv (hf : Bounds p L d f) (m : σ × Fin s →₀ ℕ) :
    Bounds p L d (invDeriv p m f) := by
  refine ⟨(hf.en.energy_invDeriv m).mono
    (sub_le_self _ (weight_nonneg (energy_nonneg p) _)), fun i => ?_⟩
  exact ((hf.row i).invDeriv_scaled m).mono (sub_le_self _
    (weight_nonneg (scaledWt_nonneg p (fun j => by split <;> simp)) _))

theorem iterate (hf : Bounds p L d f) (i : σ) (k : Fin s) (n : ℕ) :
    Bounds p L d ((D p i k)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply', D_apply]
    exact ih.deriv _

theorem root [CharP R p] [IsDomain R] (hf : Bounds p L (p * d) (f ^ p)) :
    Bounds p L d f :=
  ⟨hf.en.of_frobenius, fun i => by
    have h := hf.row i
    rw [mul_left_comm] at h
    exact h.of_frobenius⟩

end Bounds

variable [Fact p.Prime]

/-- Once the energy drops below p, every positive slot disappears. -/
theorem Bounds.base [NeZero s] {a : ℕ} (hf : Bounds p L a f) (ha : a < p) :
    ∃ B : MvPolynomial σ R, rename (fun i => (i, (0 : Fin s))) B = f ∧
      ∀ i, B.degreeOf i ≤ L i * a := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  obtain ⟨B, rfl⟩ := exists_rename_eq_of_vars_subset_range f (fun i => (i, 0))
    (fun _ _ h => congr_arg Prod.fst h) (by
      rintro ⟨i, j⟩ hij
      by_cases hj : j = 0
      · exact ⟨i, by rw [hj]⟩
      · have h : 1 ≤ j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        have h' : (p : ℝ) ≤ energy p (i,j) := by
          change (p : ℝ) ≤ j.val * (p : ℝ) ^ j.val
          nth_rw 1 [← one_mul (p : ℝ)]
          exact mul_le_mul (Nat.one_le_cast.mpr h)
            ((pow_one _).symm.le.trans (pow_le_pow_right₀ hp h)) (by positivity) (by positivity)
        exact ((h'.trans (hf.en.le_of_mem_vars (energy_nonneg p) hij)).not_gt
          (Nat.cast_lt.mpr ha)).elim)
  refine ⟨B, rfl, fun i => degreeOf_le_iff.mpr fun m hm => ?_⟩
  let v : σ → ℝ := fun j => if j = i then 1 else 0
  have h := (hf.row i).rename (v := v) (j := Prod.fst) (fun u => by
    change v u.1 ≤ v u.1 * wt p u
    exact le_mul_of_one_le_right (by unfold v; split <;> simp) (one_le_wt _ _))
  rw [rename_rename, show Prod.fst ∘ (fun i => (i, (0 : Fin s))) = id from rfl, rename_id] at h
  have hi := (nsmul_le_weight (w := v) (fun j => by unfold v; split <;> simp) m i).trans (h m hm)
  simp only [v, ite_true, nsmul_eq_mul, mul_one] at hi
  exact_mod_cast hi

omit [DecidableEq σ] in
/-- Frobenius multiplies invariant derivative indices by p. -/
theorem invDeriv_pow [CharP R p] (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p (p • m) (f ^ p) = (invDeriv p m f) ^ p := by
  rw [invDeriv_apply, invDeriv_apply, map_pow, map_pow, ← map_frobenius_expand, coeff_map_apply, coeff,
    coeff_expand_smul _ (Fact.out (p := p.Prime)).ne_zero, frobenius_def]

omit [DecidableEq σ] in
/-- Composition coefficients are read at the identity. -/
theorem invDeriv_compose (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m (invDeriv p n f) = ∑ k ∈ invSupport p f,
      C (coeff m (invDeriv p n (monomial k (1 : R)))) * invDeriv p k f := by
  classical
  ext t
  change coeff t _ = coeff t _
  rw [coeff_invDeriv_comm, invDeriv_comm]
  have hs : (invDeriv p t f).support ⊆ invSupport p f := by
    intro k hk
    rw [mem_invSupport_iff]
    have he : coeff k (invDeriv p t f) ≠ 0 := mem_support_iff.mp hk
    rw [coeff_invDeriv_comm] at he
    exact fun h => he (by rw [h, coeff_zero_apply])
  have hs' : invDeriv p t f =
      ∑ k ∈ invSupport p f, coeff k (invDeriv p t f) • monomial k (1 : R) := by
    refine (as_sum _).trans ?_
    simp only [smul_monomial, smul_eq_mul, mul_one]
    exact Finset.sum_subset hs fun k _ hk => by
      rw [notMem_support_iff.mp hk, map_zero]
  rw [hs', map_sum, coeff_sum_apply, coeff_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, coeff_smul_apply, coeff_C_mul_apply, smul_eq_mul, coeff_invDeriv_comm p k t, mul_comm]

omit [DecidableEq σ] in
/-- Only terms of the summed weight contribute. -/
theorem compose_weight (m n k : σ × Fin s →₀ ℕ)
    (hc : coeff m (invDeriv p n (monomial k (1 : R))) ≠ 0) :
    weight (wt p) k = weight (wt p) m + weight (wt p) n := by
  have hh : Homog (wt p) (weight (wt p) k) (monomial k (1 : R)) := Homog.monomial rfl
  exact (eq_sub_iff_add_eq.mp (hh.invDeriv n m (mem_support_iff.mpr hc))).symm

end Consecutive.WittGrid.Projection
