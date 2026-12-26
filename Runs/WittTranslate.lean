module

public import Runs.WittContact

/-!
# A single pair of product equations for all translates

If the translated outer marks cover the prescribed inner marks, the
remaining terms can be multiplied into the quotient variables. The
weights of these extra terms are charged only to the corresponding
coordinate. This pullback is polynomial even where an extra term vanishes.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

open Five
variable {p m s b C₀ : ℕ} [Fact p.Prime] {K : Type} [Field K]

/-- The translated block is the inner block times a complementary product. -/
theorem block_translate {R : Type} [CommRing R] (x : R) {I H : Finset ℤ} {i : ℤ}
    (hc : H ⊆ I.image (i + ·)) :
    block I (x + i) = block H x * block ((I.image (i + ·)) \ H) x := by
  unfold block
  rw [mul_comm, Finset.prod_sdiff hc, Finset.prod_image]
  · simp [add_assoc]
  · exact fun _ _ _ _ h => add_left_cancel h

theorem eval_block {R σ : Type} [CommRing R] (z : σ → R)
    (I : Finset ℤ) (x : MvPolynomial σ R) :
    eval z (block I x) = block I (eval z x) := by
  simp [block]

theorem deg_block {R σ : Type} [CommRing R] (I : Finset ℤ)
    (v : σ → ℝ) (i : σ) (hi : 0 ≤ v i) :
    Deg v (I.card * v i) (block I (X i : MvPolynomial σ R)) := by
  have h (a : ℤ) : Deg v (v i) (X i + (a : MvPolynomial σ R)) := by
    have ha : (a : MvPolynomial σ R) = C (a : R) := (map_intCast _ _).symm
    rw [ha]
    exact (Deg.X le_rfl).add (Deg.C hi)
  simpa only [block, Finset.sum_const, nsmul_eq_mul] using
    (Deg.prod (s:=I) (d:=fun _ => v i) (fun a _ => h a))

/-- Quotient adjustment associated to a pair of shifts. -/
def adjust {R : Type} [CommRing R] (r : Bool → ℤ) (E : Bool → Finset ℤ) :
    Five → MvPolynomial Five R
  | coord i => C (r i : R) + X (coord i)
  | common => X common
  | aux i => X (aux i) * block (E i) (X (coord i))

def adjustedWeight (v : Five → ℝ) (E : Bool → Finset ℤ) : Five → ℝ
  | coord i => v (coord i)
  | common => v common
  | aux i => v (aux i) + (E i).card * v (coord i)

theorem adjusted_nonneg {v : Five → ℝ} (hv : ∀ i, 0 ≤ v i) (E : Bool → Finset ℤ) :
    ∀ i, 0 ≤ adjustedWeight v E i := by
  rintro (_|_|i)
  · exact hv _
  · exact hv _
  · exact add_nonneg (hv _) (mul_nonneg (Nat.cast_nonneg _) (hv _))

theorem adjust_deg {R : Type} [CommRing R] {v : Five → ℝ} (hv : ∀ i, 0 ≤ v i)
    (r : Bool → ℤ) (E : Bool → Finset ℤ) (i : Five) :
    Deg v (adjustedWeight v E i) (adjust (R:=R) r E i) := by
  cases i with
  | coord j => exact (Deg.C (hv _)).add (Deg.X le_rfl)
  | common => exact Deg.X le_rfl
  | aux j => exact (Deg.X le_rfl).mul (deg_block _ _ _ (hv _))

def pullAdjust (p : ℕ) [Fact p.Prime] (r : Bool → ℤ) (E : Bool → Finset ℤ) :
    WP Five s K →ₐ[K] WP Five s K :=
  waeval (fun j => expandW (adjust (R:=W p s K) r E j))

theorem pullAdjust_coord (r : Bool → ℤ) (E : Bool → Finset ℤ)
    (g : WP Bool s K) :
    pullAdjust (K:=K) p r E (waeval (p:=p) (fun j => wx (coord j)) g) =
      waeval (p:=p) (fun j => wx (coord j))
        (shift (fun j => (r j : W p s K)) g) := by
  rw [pullAdjust, algHom_waeval, waeval_shift]
  exact waeval_congr (fun j => by simp [adjust]) g

theorem pullAdjust_common (r : Bool → ℤ) (E : Bool → Finset ℤ) :
    pullAdjust p r E (X (common,0) : WP Five (m+1) K) = X (common,0) := by
  simp [pullAdjust, adjust]

/-- The modified quotients satisfy the outer equations. -/
theorem adjust_center {R : Type} [CommRing R] (z : Five → R)
    (r : Bool → ℤ) (E : Bool → Finset ℤ) (j : Bool) {I H : Finset ℤ}
    (hc : H ⊆ I.image (r j + ·)) (he : E j = I.image (r j + ·) \ H)
    (hz : block H (z (coord j)) = z common * z (aux j)) :
    block I (eval z (adjust r E (coord j))) =
      eval z (adjust r E common) * eval z (adjust r E (aux j)) := by
  simp only [adjust, map_add, eval_C, eval_X, map_mul, eval_block]
  rw [add_comm, block_translate _ hc, hz, he, mul_assoc]

end Consecutive.WittGrid
