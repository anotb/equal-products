module

public import OAI.NumberTheory.ABC.Cost.TailCuts
public import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor

/-!
# Products with simultaneous and individual rank bounds

This extends OpenAI's `ABC.Cost.TailStackRank` argument, in particular
its rank proof for vertical concatenation (Apache 2.0). We allow an
auxiliary family of matrices whose maximum rank at a single label
can be much smaller than the rank of their stack.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open Finset OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Cost
open Fintype (card)
open Real (exp)
open scoped Kronecker

variable {I X Y F R Z : Type} [Field F] {n : ℕ}

def tagged (W : I → Matrix R Z F) (A : I → Matrix Y X F) :
    Matrix (I × Y × R) (X × Z) F :=
  vcat fun i => A i ⊗ₖ W i

theorem tagged_sum {K : Type} (W : I → Matrix R Z F) (s : Finset K)
    (A : I → K → Matrix Y X F) :
    tagged W (fun i => ∑ t ∈ s, A i t) = ∑ t ∈ s, tagged W (fun i => A i t) := by
  ext ⟨i,y,r⟩ ⟨x,z⟩
  simp [tagged, vcat, Matrix.sum_apply, Finset.sum_mul]

variable [Fintype X] [Fintype Y]

/-- A bound on each label yields a bound on the stack, paying the number of labels. -/
private theorem rank_vcat [Fintype I] {A : I → Matrix Y X F} {r : ℝ}
    (h : ∀ i, LowRank r (A i)) :
    LowRank (Fintype.card I * r) (vcat A) := by
  classical
  let D : Matrix (X × I) X F := .of fun p x => if p.1 = x then 1 else 0
  have hv : vcat A = (Matrix.blockDiagonal A * D).submatrix Prod.swap id := by
    ext ⟨i, y⟩ x
    simp [vcat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, D]
  rw [hv]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    ((LowRank.blockDiagonal (r := fun _ => r) h).mul_right D).submatrix Prod.swap id


variable [Fintype I] [Fintype R] [Fintype Z]
variable {W : I → Matrix R Z F} {r t : ℝ} {A : I → Matrix Y X F}

theorem tag_shared (h : LowRank r (vcat A)) (hW : LowRank t (vcat W)) :
    LowRank (r*t) (tagged W A) := by
  have he : tagged W A = (vcat A ⊗ₖ vcat W).submatrix
      (fun p => ((p.1,p.2.1),p.1,p.2.2)) id := by
    ext ⟨i,y,z⟩ ⟨x,t⟩
    rfl
  rw [he]
  exact (h.kronecker hW).submatrix _ _

theorem tag_each (h : ∀ i, LowRank r (A i)) (hW : ∀ i, LowRank t (W i)) :
    LowRank (card I * (r*t)) (tagged W A) :=
  rank_vcat (fun i => (h i).kronecker (hW i))

variable {d e u v : ℝ} {J K : Finset (Fin n)}

omit [Fintype I] [Fintype R] [Fintype Z] in
theorem rank_channels {A : Fin n → Matrix Y X F} {t : Fin n → ℝ}
    (h : ∀ j, LowRank (exp (t j) * card X) (A j)) :
    LowRank (exp (∑ j, t j) * (card X : ℝ) ^ n) (piKronecker A) := by
  simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Real.exp_sum] using LowRank.piKronecker h

omit [Fintype R] [Fintype Z] in
theorem rank_channels_stack {A : I → Fin n → Matrix Y X F}
    (h : ∀ j ∈ J, LowRank (exp d * card X) (vcat fun i => A i j)) :
    LowRank (exp (J.card * d) * (card X : ℝ) ^ n)
      (vcat fun i => piKronecker (A i)) := by
  have hc (j) : LowRank (exp (if j ∈ J then d else 0) * card X)
      (vcat fun i => A i j) := by
    split
    · exact h _ ‹_›
    · rw [Real.exp_zero, one_mul]; exact .width _
  have hprod := rank_channels (t := fun j => if j ∈ J then d else 0) hc
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at hprod
  have he : (vcat fun i => piKronecker (A i)) =
      (piKronecker fun j => vcat fun i => A i j).submatrix
        (fun p j => (p.1,p.2 j)) id := by
    ext ⟨i,r⟩ z
    rfl
  rw [he]
  exact hprod.submatrix _ _

omit [Fintype I] [Fintype R] [Fintype Z] in
theorem rank_channels_pair {A : Fin n → Matrix Y X F} (hd : Disjoint J K)
    (h : ∀ j ∈ J, LowRank (exp d * card X) (A j))
    (g : ∀ j ∈ K, LowRank (exp e * card X) (A j)) :
    LowRank (exp (J.card * d + K.card * e) * (card X : ℝ) ^ n)
      (piKronecker A) := by
  let w j := (if j ∈ J then d else 0) + (if j ∈ K then e else 0)
  have hp (j) : LowRank (exp (w j) * card X) (A j) := by
    by_cases hj : j ∈ J
    · simpa [w, hj, disjoint_left.mp hd hj] using h j hj
    by_cases hk : j ∈ K
    · simpa [w, hj, hk] using g j hk
    simpa [w,hj,hk] using LowRank.width (A j)
  simpa [w,sum_add_distrib,sum_ite_mem] using rank_channels hp

/-- The exact minimum of the common and single-label bounds in (7).
We keep both exponent savings in the second bound. -/
theorem rank_pattern {A : I → Fin n → Matrix Y X F}
    (hd : Disjoint J K)
    (h : ∀ j ∈ J, LowRank (exp d * card X) (vcat fun i => A i j))
    (g : ∀ i, ∀ j ∈ K, LowRank (exp e * card X) (A i j))
    (hw : LowRank u (vcat W)) (hw' : ∀ i, LowRank v (W i)) :
    LowRank (exp (J.card * d) * (card X : ℝ)^n *
       min u ((card I : ℝ)*exp (K.card * e)*v))
      (tagged W fun i => piKronecker (A i)) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · exact tag_shared (rank_channels_stack h) hw
  · have hk (i) : LowRank (exp (J.card*d + K.card*e) * (card X : ℝ)^n)
        (piKronecker (A i)) :=
      rank_channels_pair hd (fun j hj => (h j hj).submatrix (fun y => (i,y)) id) (g i)
    apply (tag_each hk hw').mono
    rw [Real.exp_add]
    exact le_of_eq (by ring)

end Consecutive.Rank
