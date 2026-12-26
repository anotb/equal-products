module

public import Runs.ProjPull
public import Runs.WittBinomial

/-! Normalized rising-factorial blocks and the radix table. -/

@[expose] public section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open scoped Polynomial

variable {σ : Type*} {K : Type} [Field K]
  {p m L J B B' B₀ k l n : ℕ}
  {w : σ → ℝ} {x θ : σ} {e : ℝ}
  {f : WP Bool (m+1) K} {Q : Bool → MvPolynomial σ ℤ}

/-- Ordinary table with degree-iB normalized rising factorials and radix powers. -/
def binomTable (K : Type) [Field K] (B₀ B B' : ℕ) (x θ : σ)
    (i : Fin (L+1) × Fin (J+1)) : MvPolynomial σ K :=
  Polynomial.aeval (X x) (scaledN K B₀ (i.1.val * B)) * X θ ^ (i.2.val * B')

theorem project_binomTable (p m : ℕ) (i : Fin (L+1) × Fin (J+1)) :
    project p m (binomTable K B₀ B B' x θ i) =
      tables p m x θ (fun a => scaledN K B₀ (a.val*B)) (powerBlocks K B') i := by
  rw [← project_blockTable]
  simp [binomTable, blockTable, powerBlocks]

/-- Integer entry of the table at a target with positive first coordinate. -/
def binomEntry (B₀ B B' X₀ θ₀ : ℕ) (i : Fin (L+1) × Fin (J+1)) : ℕ :=
  (if i.1.val * B = 0 then 1 else B₀ * binom (X₀ - 1) (i.1.val * B)) * θ₀ ^ (i.2.val * B')

variable [Fact p.Prime] [CharP K p]

theorem eval_binomTable (B₀ B' : ℕ) (v : σ → K)
    {X₀ θ₀ : ℕ} (hx : 0 < X₀) (he : v x = X₀) (ht : v θ = θ₀)
    (hP : L * B < p) (i : Fin (L+1) × Fin (J+1)) :
    eval v (binomTable K B₀ B B' x θ i) = (binomEntry B₀ B B' X₀ θ₀ i : K) := by
  have hi := (Nat.mul_le_mul_right B (Nat.le_of_lt_succ i.1.isLt)).trans_lt hP
  have h (P : K[X]) : eval v (Polynomial.aeval (X x) P) = P.eval (v x) := by
    induction P using Polynomial.induction_on with
    | C a => simp [algebraMap_eq]
    | add f g hf hg => simp [hf,hg]
    | monomial n a => simp [algebraMap_eq]
  rw [binomTable, map_mul, h, he, map_pow, eval_X, ht, binomEntry]
  by_cases hz : i.1.val * B = 0
  · simp [hz]
  simp [hz, scaledN_eval K B₀ hx hi (Nat.pos_of_ne_zero hz)]

variable [DecidableEq σ]

theorem decomp_binom {z : Fin n → σ} {ω : ℝ}
    (hf : TwoBounds p k l e f)
    (hQx : Q false = X x) (hQy : Q true = digits θ z)
    (hθ : x ≠ θ) (hz : ∀ i, z i ≠ x ∧ z i ≠ θ)
    (hw : ∀ i, 0 ≤ w i) (hω : 0 ≤ ω) (hd : ∀ i, w (z i) ≤ ω)
    (hB : (B₀ : K) ≠ 0) (hP : L*B < p)
    (hL : k < (L+1)*B) (hJ : l*(n-1) < (J+1)*B') :
    Decomp p w ((B*w x + B'*w θ + l*ω + e*max (w x) (w θ)) * (p:ℝ)^m)
      (e * (p:ℝ)^m) (fun i : Fin (L+1) × Fin (J+1) =>
        project p m (binomTable K B₀ B B' x θ i))
      (pull p Q f) := by
  simp_rw [project_binomTable]
  exact decomp_digits hf hQx hQy hθ hz hw hω hd
    (fun i => scaledN_degree hB
      ((Nat.mul_le_mul_right B (Nat.le_of_lt_succ i.isLt)).trans_lt hP)) hL hJ

end Consecutive.Detect
