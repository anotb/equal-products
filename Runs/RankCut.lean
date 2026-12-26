module

public import Runs.RankTail

/-!
# The collapsed matrix of the error

The transport, packet columns and the two evaluation vectors are on
one side. The label, probe orders, transport rows and packet outputs
are on the other. The rearrangement follows
`OAI.NumberTheory.ABC.Cost.rank_hcut_tail`.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open Fintype (card)
open Real (exp)
open scoped Kronecker

variable {I D b V A C F T Z : Type} [Field F] {n : ℕ}

abbrev Right (n : ℕ) (I D V T : Type) := I × (Fin n → D) × (Fin n → V) × T
abbrev Left (n : ℕ) (D b Z : Type) := (Fin n → D) × (Fin n → b) × Z

def cut (β : ℝ) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F)
    (W : I → Matrix T Z F) :
    Matrix (Right n I D V T) (Left n D b Z) F :=
  Matrix.of fun ⟨i,y,v,t⟩ ⟨x,a,z⟩ =>
    tailTensor β m l R f g (a,x,(i,y),v) * W i t z

variable [Fintype I] [Fintype D] [Fintype b] [Fintype V] [Fintype T] [Fintype Z]

theorem rank_cut {β lam κ B r u v : ℝ}
    {m : D → A} {l : D → C} {R : I → Fin n → Matrix D D F}
    {f : A → Matrix V b F} {g : I → Fin n → C → Matrix V b F}
    {W : I → Matrix T Z F}
    (hs : HasSplit lam κ B
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j)))
    (hd : -lam * B ≤ 0) (he : -κ * B ≤ 0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcost : card I * exp (r * (-κ * B)) * v ≤ exp (r * (-lam * B)) * u)
    (hr : 2*r ≤ β*n)
    (hw : LowRank u (vcat W)) (hw' : ∀ i, LowRank v (W i)) :
    LowRank (3^n * (exp (r*(-lam * B)) * (card (D × b) : ℝ)^n * u))
      (cut β m l R f g W) := by
  let P (i : I) (j : Fin n) : Matrix (D × V) (D × b) F :=
    .of fun (y, v) (x, a) => R i j y x * f (m x) v a
  let Q (i : I) (j : Fin n) : Matrix (D × V) (D × b) F :=
    .of fun (y, v) (x, a) => R i j y x * g i j (l y) v a
  have hpq (i : I) (j : Fin n) :
      Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j) = P i j - Q i j := by
    ext
    exact mul_sub ..
  simp only [hpq] at hs
  have stack := rank_tail P Q hs hd he hu hv hcost hr hw hw'
  have heq : cut β m l R f g W =
      (tagged W (fun i => tail β (P i) (Q i))).submatrix
        (fun ⟨i,y,v,t⟩ => (i,(fun j => (y j,v j)),t))
        (fun ⟨x,a,z⟩ => ((fun j => (x j,a j)),z)) := by
    ext ⟨i,y,v,t⟩ ⟨x,a,z⟩
    simp only [cut, tagged, tailTensor, Matrix.of_apply, Matrix.submatrix_apply,
      vcat, Matrix.kroneckerMap_apply, tail, Matrix.sum_apply, Finset.mul_sum,
      piKronecker_apply, ← Finset.prod_mul_distrib]
    refine congrArg (· * W i t z)
      (Finset.sum_congr rfl fun J _ => Finset.prod_congr rfl fun j _ => ?_)
    by_cases hj : j ∈ J <;> simp [hj, P, Q, mul_sub]
  rw [heq]
  exact stack.submatrix _ _

end Consecutive.Rank
