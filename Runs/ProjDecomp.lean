module

public import Runs.ProjResidual

/-!
# Splitting at two projected coordinates

The residual cost has no rounding term because division is performed
in the raw base slot. This includes the case where the second coordinate
is the radix rather than a vector from the original pair.
-/

@[expose] public section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open scoped Polynomial

variable {σ K : Type*} [DecidableEq σ] [Field K] {p m L J B B' : ℕ}
  {w : σ → ℝ} {x y : σ} {d e : ℝ}
  {A : Fin (L+1) → K[X]} {A' : Fin (J+1) → K[X]} {g : WP σ (m+1) K}

/-- The bivariate block table. -/
def tables (p m : ℕ) (x y : σ) (A : Fin (L+1) → K[X])
    (A' : Fin (J+1) → K[X]) (i : Fin (L+1) × Fin (J+1)) : WP σ (m+1) K :=
  table p m x A i.1 * table p m y A' i.2

theorem decomp_of_support (hp : 0 < p) (hxy : x ≠ y) (hw : ∀ i, 0 ≤ w i)
    (hA : ∀ i, (A i).degree = ↑(i.val*B))
    (hA' : ∀ i, (A' i).degree = ↑(i.val*B'))
    (hx : ∀ t ∈ g.support, t (x,0) < (L+1)*B*p^m)
    (hy : ∀ t ∈ g.support, t (y,0) < (J+1)*B'*p^m)
    (hd : Deg (scaledWt p (outside x y w)) (d * (p:ℝ)^m) g)
    (he : Deg (energy p) (e * (p:ℝ)^m) g) :
    Decomp p w ((B*w x + B'*w y + d + e*max (w x) (w y)) * (p:ℝ)^m)
      (e * (p:ℝ)^m) (tables p m x y A A') g := by
  rw [as_sum g]
  refine Decomp.sum fun t ht => ?_
  rw [monomial_residual hxy]
  have hr := residual_cost hw (he t ht) (hd t ht)
  have hr' := (weight_monotone (energy_nonneg p) (residual_le x y t)).trans (he t ht)
  have hx' := decomp_power hp x (hw _) hA (hx t ht)
  have hy' := decomp_power hp y (hw _) hA' (hy t ht)
  refine ((hx'.mul hy').mul_residual (Deg.monomial hr) (Deg.monomial hr')).mono ?_ ?_
  · exact le_of_eq (by ring)
  · simp

/-- The weight counting one row of slots, with the unscaled zeroth slot. -/
def onlyRow (x : σ) (i : σ) : ℝ := if i = x then 1 else 0

theorem slot_bound {a b : ℕ}
    (hx : Deg (scaledWt p (onlyRow x)) (a * (p:ℝ)^m) g)
    (h : a < b) (hp : 0 < p) (t) (ht : t ∈ g.support) :
    t (x,0) < b * p^m := by
  have he := (nsmul_le_weight (scaledWt_nonneg (v := onlyRow x) p
    (fun i => by simp [onlyRow]; split <;> simp)) t (x,0)).trans (hx t ht)
  have h' : t (x,0) ≤ a * p^m := by
    simpa only [nsmul_eq_mul, scaledWt, onlyRow, ite_true, wt, Fin.val_zero, pow_zero, mul_one,
      ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le] using he
  exact h'.trans_lt (Nat.mul_lt_mul_of_pos_right h (pow_pos hp m))

theorem decomp_bases {nx ny : ℕ} (hp : 0 < p) (hxy : x ≠ y) (hw : ∀ i, 0 ≤ w i)
    (hA : ∀ i, (A i).degree = ↑(i.val*B))
    (hA' : ∀ i, (A' i).degree = ↑(i.val*B'))
    (hL : nx < (L+1)*B) (hJ : ny < (J+1)*B')
    (hx : Deg (scaledWt p (onlyRow x)) (nx * (p:ℝ)^m) g)
    (hy : Deg (scaledWt p (onlyRow y)) (ny * (p:ℝ)^m) g)
    (hd : Deg (scaledWt p (outside x y w)) (d * (p:ℝ)^m) g)
    (he : Deg (energy p) (e * (p:ℝ)^m) g) :
    Decomp p w ((B*w x + B'*w y + d + e*max (w x) (w y)) * (p:ℝ)^m)
      (e * (p:ℝ)^m) (tables p m x y A A') g :=
  decomp_of_support hp hxy hw hA hA' (slot_bound hx hL hp) (slot_bound hy hJ hp) hd he

end Consecutive.Detect
