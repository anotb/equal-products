module

public import OAI.NumberTheory.ABC.Split.DisplacementEncoding
public import OAI.NumberTheory.ABC.Witt.WeightsSubst
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Weighted costs of products and Taylor coefficients

All weights are real. Factoring off a nonzero polynomial reduces the
budget by exactly the weight of its leading part, also on Hasse derivatives.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

variable {σ K : Type*} [Field K] {w : σ → ℝ} {d e : ℝ}
    {f g : MvPolynomial σ K}

/-- The leading form has nonzero product with any other leading form. -/
theorem leading_part (w : σ → ℝ) (hf : f ≠ 0) :
    ∃ (d : ℝ) (L : MvPolynomial σ K), L ≠ 0 ∧ Homog w d L ∧
      Deg w d f ∧ OnSupp (fun m => weight w m < d) (f - L) := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.support (weight w)
    (support_nonempty.mpr hf)
  let Q (i : σ →₀ ℕ) := weight w i = weight w m
  refine ⟨_, keep Q f, support_nonempty.mp ⟨m, mem_support_keep.mpr ⟨hm, rfl⟩⟩,
    onSupp_keep _ _, hmax, ?_⟩
  intro i hi
  exact lt_of_le_of_ne ((Deg.sub (show Deg w _ f from hmax)
    ((show Deg w _ f from hmax).keep Q)) _ hi) (onSupp_sub_keep Q f _ hi)

theorem product_bound (h : Deg w d (f * g)) {m n : σ →₀ ℕ}
    (hm : m ∈ f.support) (hn : n ∈ g.support) :
    weight w m + weight w n ≤ d := by
  obtain ⟨a, L, hL, hLa, hf, hfl⟩ := leading_part w
    (support_nonempty.mp ⟨m, hm⟩)
  obtain ⟨b, M, hM, hMb, hg, hgm⟩ := leading_part w
    (support_nonempty.mp ⟨n, hn⟩)
  refine (add_le_add (hf _ hm) (hg _ hn)).trans ?_
  have hs : OnSupp (fun i => weight w i < a + b) (f*g - L*M) := by
    rw [show f*g - L*M = (f-L)*g + L*(g-M) by ring]
    exact (hfl.mul hg (U := fun i => weight w i < a + b) fun i j hi hj =>
      by rw [map_add]; exact add_lt_add_of_lt_of_le hi hj).add
      (OnSupp.mul hLa.deg hgm fun i j hi hj =>
        by rw [map_add]; exact add_lt_add_of_le_of_lt hi hj)
  obtain ⟨i, hi⟩ := support_nonempty.mpr (mul_ne_zero hL hM)
  have ho := (hLa.mul hMb) _ hi
  have h₀ : i ∉ (f*g-L*M).support := fun hi' => (hs _ hi').ne ho
  rw [← ho]
  apply h
  apply mem_support_iff.mpr
  have he := notMem_support_iff.mp h₀
  rw [coeff_sub, sub_eq_zero] at he
  exact he.symm ▸ mem_support_iff.mp hi

/-- Cancellation in a weighted polynomial bound, with no rounding losses. -/
theorem cancel_bound (h : Deg w d (f*g)) (hf : f ≠ 0)
    (hf' : ∀ c, Deg w c f → e ≤ c) : Deg w (d-e) g := by
  intro n hn
  rw [le_sub_iff_add_le']
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.support (weight w)
    (support_nonempty.mpr hf)
  exact (add_le_add (hf' _ hmax) le_rfl).trans (product_bound h hm hn)

theorem hasse_cost (hf : Deg w d f) (k : σ →₀ ℕ) :
    Deg w (d - weight w k) (hasse k f) := by
  intro m hm
  rw [le_sub_iff_add_le, ← map_add]
  apply hf
  apply mem_support_iff.mpr
  have ho : coeff m (hasse k f) ≠ 0 := mem_support_iff.mp hm
  rw [coeff_hasse] at ho
  exact right_ne_zero_of_mul ho

theorem hasse_quotient_cost (hr : Deg w d g) {q : MvPolynomial σ K}
    {k : σ →₀ ℕ} (hk : k ∈ (hasseSeries (f*g)).support) (h : hasse k (f*g) = f*q) :
    Deg w (d - weight w k) q := by
  have hn := (mem_support_hasseSeries ..).mp hk
  rw [h] at hn
  have hf := left_ne_zero_of_mul hn
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.support (weight w)
    (support_nonempty.mpr hf)
  have hc := hasse_cost ((show Deg w _ f from hmax).mul hr) k
  rw [h, add_sub_assoc] at hc
  intro n hq
  exact le_of_add_le_add_left (product_bound hc hm hq)

/-- The ordinary cost of the displacement is bounded by the weight of its index. -/
theorem displacement_cost {s : ℕ} (U : σ → WP σ s K) (hw : ∀ i, 0 ≤ w i)
    (k : σ →₀ ℕ) : Deg w (weight w k) (disp U k) := by
  unfold disp
  rw [Finsupp.weight_apply]
  refine Deg.prod (fun i _ => ?_)
  simp only [nsmul_eq_mul]
  exact ((Deg.C (hw i)).sub (Deg.X le_rfl)).pow _

end Consecutive.Decode
