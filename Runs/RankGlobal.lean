module

public import Runs.RankCouple
public import Runs.RankLocal
public import Runs.RankSaving

/-!
# Rank of two evaluation vectors on the entire grid

The coefficient matrices factor through index sums. Arbitrary linear
changes of the univariate or bivariate basis are allowed. In particular
the rank bound applies to the binomial basis of the fixed-length argument.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction Finset
open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Cost
open Consecutive.Label
open scoped Classical Kronecker

variable {σ K N V V' : Type} [Field K] {w : V → MvPolynomial σ K}
variable {x : N → σ → K} {J : ℕ}

theorem product_extend [Fintype V] (e : V' → V → K)
    (i j : V') : Label.extend e w i * Label.extend e w j =
    ∑ b : V × V, C (e i b.1 * e j b.2) * (w b.1 * w b.2) := by
  simp only [Label.extend, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul]
  ring

theorem tags_extend [Fintype V] (e : V' → V → K) (i : N) :
    tags J (Label.extend e w) x i =
      tags J w x i * (Matrix.of (fun b i => e i b) ⊗ₖ Matrix.of (fun b j => e j b)) := by
  ext ⟨m,r⟩ ⟨a,b⟩
  by_cases h : r.val ≤ m.val
  · simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, tags, Matrix.of_apply,
      ite_eq_left h, product_extend, map_sum, coeff_sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, translate_C, coeff_C_mul_apply, mul_comm]
  · simp [tags,h,Matrix.mul_apply]

variable [Fintype V] [Fintype V']

theorem bound_extend (e : V' → V → K) {r : ℝ} (h : LowRank r (vcat (tags J w x))) :
    LowRank r (vcat (tags J (Label.extend e w) x)) := by
  have he : vcat (tags J (Label.extend e w) x) =
      vcat (tags J w x) * (Matrix.of (fun b i => e i b) ⊗ₖ Matrix.of (fun b j => e j b)) := by
    ext ⟨i,y⟩ z
    simp only [vcat, Matrix.of_apply, tags_extend]
    rfl
  rw [he]
  exact h.mul_right _

omit [Fintype V'] in
theorem vars_extend {S : Finset σ} (e : V' → V → K) (h : ∀ v, (w v).vars ⊆ S)
    (i : V') : ((Label.extend e w) i).vars ⊆ S := by
  intro j hj
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp (vars_sum_subset univ
    (fun v => C (e i v) * w v) hj)
  exact h v (by simpa using vars_mul _ _ hv)

omit [Fintype V'] in
theorem shared_bound {D : Type} [Fintype D] (p : D → MvPolynomial σ K)
    (index : V × V → D)
    (h : ∀ a b, w a * w b = p (index (a,b))) :
    LowRank (Fintype.card D) (vcat (tags J w x)) := by
  let M : Matrix (N × Mon σ J × Mon σ J) D K := .of fun r d =>
    if r.2.2.val ≤ r.2.1.val then
      coeff (r.2.1.val - r.2.2.val) (translate (x r.1) (p d))
    else 0
  have he : vcat (tags J w x) = M.submatrix id index := by
    ext ⟨i,m,r⟩ ⟨a,b⟩
    simp only [vcat, tags, M, Matrix.submatrix_apply, id_eq, Matrix.of_apply,h]
  rw [he]
  exact (LowRank.width M).submatrix _ _

variable {a b : ℕ}

omit [Fintype V] [Fintype V'] in
theorem grid_bound (X Y : MvPolynomial σ K) :
    LowRank (↑(2*a-1) * (↑(2*b-1) : ℝ))
      (vcat (tags J (grid (a := a) (b := b) X Y) x)) := by
  let index : Box a b × Box a b → Box (2*a-1) (2*b-1) :=
    fun ⟨i,j⟩ => (⟨i.1.val+j.1.val,by omega⟩,⟨i.2.val+j.2.val,by omega⟩)
  rw [show (↑(2*a-1) * (↑(2*b-1) : ℝ)) =
    Fintype.card (Box (2*a-1) (2*b-1)) by simp [Box]]
  refine shared_bound (grid X Y) index ?_
  intro i j
  simp only [grid,index,pow_add]
  ring

omit [Fintype V] [Fintype V'] in
theorem vars_grid {X Y : MvPolynomial σ K} {S : Finset σ}
    (hX : X.vars ⊆ S) (hY : Y.vars ⊆ S) (i : Box a b) :
    (grid X Y i).vars ⊆ S :=
  (vars_mul ..).trans (union_subset ((vars_pow ..).trans hX) ((vars_pow ..).trans hY))

end Consecutive.Rank
