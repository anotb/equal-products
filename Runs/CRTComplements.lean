module

public import Runs.CRTSubst

/-!
# A polynomial representative of the inverse of a complementary product

The vector [A₀] − A is nilpotent. Factoring the difference of its
s-th power and [A₀]^s provides the required polynomial multiplier.
We apply this once to the product of both complementary factors.
-/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
variable {σ : Type} {w : σ → ℝ} {d : ℝ}
open Five

/-- The homogeneous quotient of [A₀]^s by A in the Witt ring. -/
def inverseNumerator {R : Type} [CommRing R] (A : W p s R) : W p s R :=
  let t := W.teich (p := p) (s := s) (W.base A)
  ∑ i ∈ range s, t ^ i * (t - A) ^ (s - 1 - i)

theorem inverse_mul {R : Type} [CommRing R] [CharP R p] (A : W p s R) :
    inverseNumerator A * A = W.teich (W.base A ^ s) := by
  let t := W.teich (p := p) (s := s) (W.base A)
  have hz : (t - A)^s = 0 := W.pow_s_eq_zero (by simp [t])
  have h := geom_sum₂_mul t (t - A) s
  rw [sub_sub_cancel, hz, sub_zero] at h
  rw [map_pow]
  exact h

theorem inverse_degree {A : W p s (MvPolynomial σ K)} (h : WDeg w d A) (hd : 0 ≤ d) :
    WDeg w (s * d) (inverseNumerator A) := by
  have ht : WDeg w d (W.teich (p := p) (s := s) (W.base A)) :=
    WDeg.teich h.slot_zero
  refine WDeg.sum fun i hi => ((ht.pow i).mul ((ht.sub h).pow _)).mono ?_
  rw [← add_mul, ← Nat.cast_add]
  apply mul_le_mul_of_nonneg_right _ hd
  have := mem_range.mp hi
  exact Nat.cast_le.mpr (by omega)

omit [Fact p.Prime] in
theorem energy_base {A : W p s (MvPolynomial σ K)} (h : WEnergy w A) :
    Deg w 0 (A.slot 0) := by simpa using h 0

theorem inverse_energy [CharP K p] {A : W p s (MvPolynomial σ K)} (h : WEnergy w A) :
    WEnergy w (inverseNumerator A) := by
  have ht : WEnergy w (W.teich (p := p) (s := s) (W.base A)) :=
    WEnergy.of_deg_zero (WDeg.teich (energy_base h))
  exact WEnergy.sum fun i _ => (ht.pow i).mul ((ht.sub h).pow _)

omit [NeZero s] in
theorem shifted_degree {x : W p s (MvPolynomial σ K)}
    (hx : WDeg w d x) (hd : 0 ≤ d) (i : ℤ) : WDeg w d (x + (i : W p s (MvPolynomial σ K))) := by
  have h : WDeg w 0 ((i : W p s (MvPolynomial σ K))) := by
    simpa only [map_intCast] using (WDeg.map_C (x := (i : W p s K)) (w := w))
  exact hx.add (h.mono hd)

omit [NeZero s] in
theorem shifted_energy {x : W p s (MvPolynomial σ K)}
    (hx : WEnergy w x) (i : ℤ) : WEnergy w (x + (i : W p s (MvPolynomial σ K))) := by
  have h : WEnergy w ((i : W p s (MvPolynomial σ K))) := by
    simpa only [map_intCast] using (WEnergy.map_C (x := (i : W p s K)) (w := w))
  exact hx.add h

omit [NeZero s] in
theorem block_degree {x : W p s (MvPolynomial σ K)}
    (hx : WDeg w d x) (hd : 0 ≤ d) (I : Finset ℤ) :
    WDeg w (I.card * d) (block I x) := by
  simpa only [block, sum_const, nsmul_eq_mul] using
    (WDeg.prod (t := I) (c := fun _ => d) (z := fun i => x + (i : W p s (MvPolynomial σ K)))
      (fun i _ => shifted_degree hx hd i))

omit [NeZero s] in
theorem block_energy [CharP K p] {x : W p s (MvPolynomial σ K)}
    (hx : WEnergy w x) (I : Finset ℤ) :
    WEnergy w (block I x) := WEnergy.prod fun i _ => shifted_energy hx i

/-- Evaluating one of the cofactor polynomials at a base slot. -/
theorem cofactor_base {x : W p s (MvPolynomial σ K)} (I : Finset ℤ) (i : ℤ) :
    W.base (block (I.erase i) x) =
      Polynomial.aeval (W.base x) (cofactor I (Int.cast : ℤ → K) i) := by
  simp only [block, cofactor, map_prod, map_add, map_intCast, Polynomial.aeval_X]

omit [NeZero s] in
theorem block_center (I : Finset ℤ) (i : Bool) (z : Five → W p s K)
    (h : block I (z (coord i)) = z common * z (aux i)) :
    WLow (wt p) 1 (W.map (shift z)
      (block I (wx (R := K) (p := p) (s := s) (coord i)) - wx common * wx (aux i))) := by
  let P : MvPolynomial Five (W p s K) :=
    block I (X (coord i)) - X common * X (aux i)
  have hP : eval z P = 0 := by
    simp only [P, block, map_sub, map_prod, map_add, eval_X, map_intCast, map_mul]
    exact sub_eq_zero.mpr h
  simpa only [P, block, map_sub, map_prod, map_add, expandW_X, map_intCast, map_mul]
    using WLow.expandW_shift hP

end Consecutive.WittGrid.CRT
