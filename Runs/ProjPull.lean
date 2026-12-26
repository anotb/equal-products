module

public import Runs.ProjTables
public import Runs.DetectPull

/-! Bounds after an integer substitution in the pair of vector coordinates. -/

@[expose] public section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open scoped Polynomial

variable {σ : Type*} {K : Type} [Field K] {p m L J B B' k l n : ℕ}
  {w : σ → ℝ} {x y : σ} {e d dx dy : ℝ}
  {f : WP Bool (m+1) K} {Q : Bool → MvPolynomial σ ℤ}

theorem digits_weight {θ : σ} {z : Fin n → σ} {a b : ℝ}
    (hx : ∀ i, w (z i) ≤ a) (hθ : w θ ≤ b) (hb : 0 ≤ b) :
    Deg w (a + ↑(n-1 : ℕ) * b) (digits θ z) := by
  refine Deg.sum fun i _ => (Deg.mul (Deg.X (hx i)) ((Deg.X hθ).pow _)).mono ?_
  gcongr
  exact Nat.le_sub_one_of_lt i.isLt

variable [Fact p.Prime] [CharP K p]

omit [CharP K p] in
theorem pull_two (hf : TwoBounds p dx dy e f) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : Deg w a (Q false)) (hy : Deg w b (Q true)) :
    Deg (scaledWt p w) ((dx * a + dy * b) * (p:ℝ)^m) (pull p Q f) := by
  let v : Bool → ℝ := fun i => if i then b else a
  apply pull_degree (hf.deg v (fun i => by cases i; exact ha; exact hb))
  intro i
  cases i
  · exact hx
  · exact hy

variable [DecidableEq σ]

/-- Only the first coordinate, the radix, and the Y digits occur here.
The weighted budget for all Y digits combined is dy · ω. -/
theorem decomp_digits {A : Fin (L+1) → K[X]} {θ : σ} {z : Fin n → σ} {ω : ℝ}
    (hf : TwoBounds p k l e f)
    (hQx : Q false = X x) (hQy : Q true = digits θ z)
    (hθ : x ≠ θ) (hz : ∀ i, z i ≠ x ∧ z i ≠ θ)
    (hw : ∀ i, 0 ≤ w i) (hω : 0 ≤ ω) (hd : ∀ i, w (z i) ≤ ω)
    (hA : ∀ i, (A i).degree = ↑(i.val*B))
    (hL : k < (L+1)*B) (hJ : l*(n-1) < (J+1)*B') :
    Decomp p w ((B*w x + B'*w θ + l*ω + e*max (w x) (w θ)) * (p:ℝ)^m)
      (e * (p:ℝ)^m) (tables p m x θ A (powerBlocks K B' : Fin (J+1) → K[X]))
      (pull p Q f) := by
  have hp := (Fact.out : p.Prime).pos
  refine decomp_bases hp hθ hw hA powerBlocks_degree hL hJ ?_ ?_ ?_
    (pull_energy Q hf.en)
  · have h1 : Deg (onlyRow x) 1 (Q false) := by rw [hQx]; exact Deg.X (by simp [onlyRow])
    have h2 : Deg (onlyRow x) 0 (Q true) := by
      rw [hQy]
      simpa using digits_weight (w:=onlyRow x) (θ:=θ) (z:=z)
        (a:=0) (b:=0) (fun i => by simp [onlyRow, (hz i).1])
        (by simp [onlyRow, Ne.symm hθ]) le_rfl
    simpa using pull_two hf zero_le_one le_rfl h1 h2
  · have h1 : Deg (onlyRow θ) 0 (Q false) := by
      rw [hQx]
      exact Deg.X (by simp [onlyRow, hθ])
    have h2 : Deg (onlyRow θ) ↑(n-1 : ℕ) (Q true) := by
      rw [hQy]
      simpa using digits_weight (w:=onlyRow θ) (θ:=θ) (z:=z)
        (a:=0) (b:=1) (fun i => by simp [onlyRow, (hz i).2]) (by simp [onlyRow]) zero_le_one
    simpa only [mul_zero, zero_add, Nat.cast_mul] using
      pull_two hf le_rfl (Nat.cast_nonneg _) h1 h2
  · have h1 : Deg (outside x θ w) 0 (Q false) := by
      rw [hQx]
      exact Deg.X (by simp [outside])
    have h2 : Deg (outside x θ w) ω (Q true) := by
      rw [hQy]
      simpa using digits_weight (w:=outside x θ w) (θ:=θ) (z:=z)
        (a:=ω) (b:=0) (fun i => by simpa [outside, (hz i).1, (hz i).2] using hd i)
        (by simp [outside]) le_rfl
    simpa using pull_two hf le_rfl hω h1 h2

end Consecutive.Detect
