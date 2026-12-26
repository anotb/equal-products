module

public import Runs.ProjBlocks
public import Runs.DetectDecomp
public import Runs.DetectDirection
public import OAI.NumberTheory.ABC.Witt.Bounds

/-! A decomposition on one base coordinate and the product rule. -/

@[expose] public section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open scoped Polynomial

variable {σ K β γ : Type*} [Field K] {p s m B L n : ℕ}
  {w : σ → ℝ}

namespace Decomp

variable [Fintype β] [Fintype γ] {U : β → WP σ s K} {V : γ → WP σ s K}
    {g h : WP σ s K} {d e u v : ℝ}

theorem mul (hg : Decomp p w d e U g) (hh : Decomp p w u v V h) :
    Decomp p w (d+u) (e+v) (fun i : β × γ => U i.1 * V i.2) (g*h) := by
  obtain ⟨a,rfl,ha,ha'⟩ := hg
  obtain ⟨b,rfl,hb,hb'⟩ := hh
  refine ⟨fun i => a i.1 * b i.2, ?_, fun i => (ha _).mul (hb _), fun i => (ha' _).mul (hb' _)⟩
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm .. 

theorem mul_residual (hg : Decomp p w d e U g)
    (hh : Deg (scaledWt p w) u h) (he : Deg (energy p) v h) :
    Decomp p w (d+u) (e+v) U (g*h) := by
  obtain ⟨a,rfl,ha,ha'⟩ := hg
  refine ⟨fun i => a i * h, ?_, fun i => (ha i).mul hh, fun i => (ha' i).mul he⟩
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_right_comm .. 

end Decomp

/-- Evaluated block table A_i(U_x) at one projected base. -/
def table (p m : ℕ) (x : σ) (A : Fin (L+1) → K[X]) (i : Fin (L+1)) :
    WP σ (m+1) K :=
  Polynomial.aeval (X (x,(0 : Fin (m+1))) ^ (p ^ m)) (A i)

/-- Divide the whole zeroth-slot power at once. -/
theorem decomp_power (hp : 0 < p) (x : σ) (hw : 0 ≤ w x)
    {A : Fin (L+1) → K[X]} (hA : ∀ i, (A i).degree = ↑(i.val*B))
    (hn : n < (L+1)*B*p^m) :
    Decomp p w ((B : ℝ) * w x * (p : ℝ)^m) 0 (table p m x A)
      (X (x,(0 : Fin (m+1))) ^ n) := by
  obtain ⟨q,he,hq⟩ := Blocks.power hA (pow_pos hp m) hn
  let Z : WP σ (m+1) K := X (x,0)
  have hd (i) : (q i).natDegree ≤ B * p^m := by
    by_cases hz : q i = 0
    · simp [hz]
    exact ((Polynomial.natDegree_lt_iff_degree_lt hz).mpr (hq i)).le
  refine ⟨fun i => Polynomial.aeval Z (q i), ?_, ?_, ?_⟩
  · have h := congrArg (Polynomial.aeval Z) he
    simpa only [map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_comp,
      table, Z] using h
  · intro i
    have hZ : Deg (scaledWt p w) (w x) Z := Deg.X (by simp [scaledWt, wt])
    simpa only [Nat.cast_mul, Nat.cast_pow, mul_right_comm (B : ℝ)] using
      deg_aeval hw hZ (hd i)
  · intro i
    have hZ : Deg (energy p) 0 Z := Deg.X (by simp [energy])
    simpa only [mul_zero] using deg_aeval le_rfl hZ (hd i)

end Consecutive.Detect
