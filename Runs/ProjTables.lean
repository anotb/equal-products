module

public import Runs.ProjDecomp
public import Runs.ProjLift
public import Runs.DetectProject

/-! Evaluation of the division tables and the two-base specialization. -/

@[expose] public section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open scoped Polynomial

variable {σ : Type*} {K : Type} [Field K] {p m L J B B' : ℕ}
  {x y : σ}
  {A : Fin (L+1) → K[X]} {A' : Fin (J+1) → K[X]}

/-- The ordinary polynomial inserted in the block table. -/
def blockTable (x y : σ) (A : Fin (L+1) → K[X]) (A' : Fin (J+1) → K[X])
    (i : Fin (L+1) × Fin (J+1)) : MvPolynomial σ K :=
  Polynomial.aeval (X x) (A i.1) * Polynomial.aeval (X y) (A' i.2)

theorem project_aeval (x : σ) (P : K[X]) :
    project (K:=K) p m (Polynomial.aeval (X x) P) =
      Polynomial.aeval (X (x,(0 : Fin (m+1))) ^ (p ^ m)) P := by
  induction P using Polynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add f g hf hg => simp [hf, hg]
  | monomial n a => simp [algebraMap_eq]

theorem project_blockTable (i : Fin (L+1) × Fin (J+1)) :
    project p m (blockTable x y A A' i) = tables p m x y A A' i := by
  rw [blockTable, map_mul, project_aeval, project_aeval]
  rfl

def powerBlocks (K : Type*) [Field K] (B : ℕ) (i : Fin (L+1)) : K[X] :=
  Polynomial.X ^ (i.val * B)

theorem powerBlocks_degree (i : Fin (L+1)) :
    (powerBlocks K B i).degree = ↑(i.val * B) := Polynomial.degree_X_pow _

theorem powerBlocks_table (i : Fin (L+1) × Fin (J+1)) :
    blockTable (K:=K) x y (powerBlocks K B) (powerBlocks K B') i =
      X x ^ (i.1.val * B) * X y ^ (i.2.val * B') := by
  simp [powerBlocks, blockTable]

variable {k l : ℕ} {e : ℝ} {w : Bool → ℝ} {f : WP Bool (m+1) K}

/-- Two long intervals in the axis coordinates. -/
theorem decomp_rect (hp : 0 < p) (hw : ∀ i, 0 ≤ w i)
    (hL : k < (L+1)*B) (hJ : l < (J+1)*B')
    (hf : Consecutive.WittGrid.TwoBounds p k l e f) :
    Decomp p w ((B*w false + B'*w true + e*max (w false) (w true)) * (p:ℝ)^m)
      (e * (p:ℝ)^m) (fun i : Fin (L+1) × Fin (J+1) =>
        project p m (X false ^ (i.1.val * B) * X true ^ (i.2.val * B'))) f := by
  have h0 : outside false true w = 0 := by
    funext i
    cases i <;> simp [outside]
  have hd : Deg (scaledWt p (outside false true w)) (0 * (p:ℝ)^m) f := by
    rw [h0, zero_mul, show scaledWt (s:=m+1) p (0 : Bool → ℝ) = 0 from
      funext fun _ => by simp [scaledWt]]
    exact fun t _ => (weight_zero t).le
  have h := decomp_bases hp (by decide : false ≠ true) hw
    (powerBlocks_degree (K:=K)) (powerBlocks_degree (K:=K)) hL hJ hf.rows.1 hf.rows.2 hd hf.en
  simp only [add_zero] at h
  simp_rw [← powerBlocks_table, project_blockTable]
  exact h

end Consecutive.Detect
