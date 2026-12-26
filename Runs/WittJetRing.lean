module

public import Runs.WittSix
public import OAI.NumberTheory.ABC.Witt.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Inverting a unit on a jet

The local inverse is a polynomial in the Witt variable. Its degree
will not be used. Only the global numerator needs a degree bound.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid.Clearing

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five Six

variable {p s m : ℕ} [Fact p.Prime] {σ K : Type} [Field K]

def vanish (z : σ → W p s K) (d : ℝ) : Ideal (WP σ s K) where
  carrier := {f | Jet z d f 0}
  zero_mem' := Jet.refl _
  add_mem' := fun {_ _} hf hg => by simpa using Jet.add hf hg
  smul_mem' := fun c _ hf => by simpa using Jet.mul_left hf c

def reduce (z : σ → W p s K) (d : ℝ) :
    WP σ s K →+* (WP σ s K ⧸ vanish z d) := Ideal.Quotient.mk _

theorem reduce_eq {z : σ → W p s K} {d : ℝ} {f g : WP σ s K} :
    reduce z d f = reduce z d g ↔ Jet z d f g :=
  (Ideal.Quotient.eq (I:=vanish z d)).trans Jet.sub_zero_iff

theorem reduce_witt_zero {z : σ → W p s K} {d E : ℝ}
    {A : W p s (WP σ s K)} (h : WLow (wt p) E (W.map (shift z) A))
    (hd : d < E) (he : 0 ≤ E) :
    W.map (reduce z d) A = 0 := by
  refine W.ext fun j => ?_
  rw [W.slot_map, W.slot_zero, ← map_zero (reduce z d), reduce_eq, Jet, sub_zero]
  have hj := h j
  rw [W.slot_map] at hj
  exact hj.high (hd.trans_le (le_mul_of_one_le_right he
    (one_le_pow₀ (Nat.one_le_cast.mpr (Fact.out : p.Prime).one_lt.le))))

/-- The polynomial inverse induced by an inverse of the value at the center. -/
def geometric (a : W p s K) (N : ℕ) : MvPolynomial Six (W p s K) :=
  C a * ∑ i ∈ Finset.range N, (1 - X unit * C a)^i

theorem eval_geometric {z : Six → W p s K} {a : W p s K}
    (ha : z unit * a = 1) {N : ℕ} (hN : 0 < N) :
    z unit * eval z (geometric a N) = 1 := by
  rw [geometric, map_mul, eval_C, ← mul_assoc, ha, one_mul, map_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN)]
  · simp
  · intro i _ hi
    simp [ha, zero_pow hi]

theorem reduce_geometric {z : Six → W p s K} {a : W p s K}
    (ha : z unit * a = 1) {N : ℕ} {d : ℝ} (hd : d < N) :
    W.map (reduce z d) (wx unit) * W.map (reduce z d) (expandW (geometric a N)) = 1 := by
  let R : MvPolynomial Six (W p s K) := 1 - X unit * C a
  have hz : eval z R = 0 := by simp [R,ha]
  have hp := (WLow.expandW_shift hz).pow N
  rw [mul_one, ← map_pow, ← map_pow] at hp
  have hzero := reduce_witt_zero hp hd (Nat.cast_nonneg _)
  have hgeom : X unit * geometric a N = 1 - R^N := by
    rw [geometric, ← mul_assoc]
    conv_lhs =>
      lhs
      rw [show X unit * C a = 1-R by unfold R; rw [sub_sub_cancel]]
    exact mul_neg_geom_sum R N
  rw [← map_mul, ← expandW_X, ← map_mul, hgeom, map_sub, map_one, map_sub,
    map_one, hzero, sub_zero]

end Consecutive.WittGrid.Clearing
