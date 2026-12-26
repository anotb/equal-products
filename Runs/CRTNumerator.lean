module

public import Runs.CRTQuotient

/-!
# Bounded homogeneous replacement for a decoder entry

The scale variable occupies the extra coordinate. A term of weight n
requires exactly s*n powers of its base slot, and padding to the common
weight D gives degree at most s*D.
-/

@[expose] public section
noncomputable section
namespace Consecutive.Decode
open Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ K : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {z : σ → W p s K} {μ : W p s K} {d radius : ℝ}
namespace Projective

variable {D : ℕ}

/-- Scalar denominator of the numerator substitution. -/
def scale (σ : Type) (s : ℕ) [NeZero s] (K : Type) [Field K] : WP (Option σ) s K :=
  X (none, 0) ^ s

def numerator (p s : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K] (i : σ) :
    W p s (WP (Option σ) s K) :=
  inverseNumerator (wx none) * wx (some i)

/-- No term of greater degree than f is needed. -/
def homogeneous (p : ℕ) [Fact p.Prime] (D : ℕ) (f : WP σ s K) : WP (Option σ) s K :=
  ∑ m ∈ f.support, scale σ s K ^ (D - order p m) *
    waeval (numerator p s K) (monomial m (f.coeff m))

omit [Fact p.Prime] in
theorem scale_degree : Deg (wt p) s (scale σ s K) := by
  have h : Deg (wt p) 1 (X (none,0) : WP (Option σ) s K) := Deg.X (by simp [wt])
  simpa [scale] using h.pow s

theorem numerator_degree (i : σ) :
    WDeg (wt p) s (numerator p s K i) := by
  let A : W p s (WP (Option σ) s K) := wx none
  have hA : WDeg (wt p) 1 A := WDeg.wx
  have ht : WDeg (wt p) 1 (W.teich (p := p) (s := s) (W.base A)) :=
    WDeg.teich hA.slot_zero
  have hn : WDeg (wt p) ((s:ℝ) - 1) (inverseNumerator A) := by
    refine WDeg.sum fun j hj => ((ht.pow j).mul ((ht.sub hA).pow _)).mono ?_
    rw [mul_one, mul_one, ← Nat.cast_add, le_sub_iff_add_le]
    have := mem_range.mp hj
    exact_mod_cast (show j + (s-1-j) + 1 ≤ s by omega)
  exact (hn.mul WDeg.wx).mono (by linarith)

omit [Fact p.Prime] [NeZero s] in
theorem order_le {f : WP σ s K} (hf : Deg (wt p) D f)
    {m : σ × Fin s →₀ ℕ} (hm : m ∈ f.support) : order p m ≤ D :=
  Nat.cast_le (α := ℝ) |>.mp ((order_cast m).trans_le (hf m hm))

theorem homogeneous_degree {f : WP σ s K} (hf : Deg (wt p) D f) :
    Deg (wt p) (s * (D:ℝ)) (homogeneous p D f) := by
  refine Deg.sum fun m hm => ?_
  have hh : Deg (scaledWt p (fun _ => (s:ℝ))) ((s:ℝ) * order p m)
      (monomial m (f.coeff m)) := by
    refine Deg.monomial ?_
    rw [order_cast, ← weight_smul]
    exact le_rfl
  refine ((scale_degree.pow (D - order p m)).mul
    (hh.waeval_scaled (numerator_degree (p := p)))).mono ?_
  rw [Nat.cast_sub (order_le hf hm)]
  exact le_of_eq (by ring)

variable [CharP K p]

theorem numerator_test {ν : W p s K} (hν : μ * ν = 1)
    {n : ℕ} (hn : radius < n) {A : Type} [CommRing A] [CharP A p] [Algebra K A]
    {x : Option σ → W p s A}
    (hx : ∀ f g : WP (Option σ) s K, Jet (lift μ z) radius f g → waeval x f = waeval x g)
    (i : σ) :
    W.map (waeval x) (numerator p s K i) =
      W.teich (waeval x (scale σ s K)) * W.map (waeval x) (expandW (quotientAt ν n i)) := by
  have hh : W.teich (waeval x (scale σ s K)) =
      W.map (waeval x) (inverseNumerator (wx (p := p) (s := s) (R := K) (σ := Option σ) none) * wx none) := by
    rw [inverse_mul, W.map_teich, base_wx]
    rfl
  rw [hh, numerator, quotientAt, map_mul, map_mul, map_mul, map_mul, map_waeval_wx,
    map_waeval_wx, expandW_X, map_waeval_wx]
  rw [mul_assoc, ← mul_assoc (x none), inverseAt_test hν hn hx, one_mul]

theorem homogeneous_jet {ν : W p s K} (hν : μ * ν = 1)
    {n : ℕ} (hn : radius < n) (z : σ → W p s K)
    {f : WP σ s K} (hf : Deg (wt p) D f) :
    Jet (lift μ z) radius (homogeneous p D f)
      (scale σ s K ^ D * waeval (fun i => expandW (quotientAt ν n i)) f) := by
  apply jet_test
  intro A _ _ _ x hx
  conv_rhs => rw [f.as_sum, map_sum, map_mul, map_sum, map_pow, Finset.mul_sum]
  rw [homogeneous, map_sum]
  refine sum_congr rfl fun m hm => ?_
  have hh : Homog (wt p) (order p m) (monomial m (f.coeff m)) :=
    Homog.monomial (order_cast m).symm
  rw [map_mul, map_pow, algHom_waeval, algHom_waeval (waeval x)
    (fun i => expandW (quotientAt ν n i))]
  simp_rw [numerator_test hν hn hx]
  rw [aeval_teich hh, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (order_le hf hm)]

end Projective
end Consecutive.Decode
