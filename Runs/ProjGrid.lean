module

public import Runs.Proj
public import Runs.WittGrid

/-! The derivative identity for the two sides of a Witt grid. -/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid
open MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {ι K : Type} [Field K] {p m b C : ℕ} [Fact p.Prime]
  [CharP K p] [PerfectRing K p]
  {z : ι → Bool → W p (m+1) K} {f : WP Bool (m+1) K} {dx dy : ℝ}

namespace Projection

/-- One choice controls the base bidegree, both multiplier degrees,
their energy, and the threshold on p. -/
def cap (m a : ℕ) : ℕ := constant 2 (m+1) a

private theorem le_cap (m a : ℕ) :
    (OAI.NumberTheory.ABC.Zero.jump^[2])^[m] a ≤ cap m a := by
  unfold cap constant
  rw [Nat.add_sub_cancel, add_mul, one_mul]
  exact Nat.le_add_left ..

end Projection

theorem Witness.project {a k l : ℕ} (hf : Witness b C dx dy z f)
    (hC : C ≤ a) (hx : dx ≤ k * (a : ℝ)) (hy : dy ≤ l * (a : ℝ))
    (hp : Projection.cap m a < p) :
    ∃ (B : MvPolynomial Bool K) (S : Finset (Bool × Fin (m+1) →₀ ℕ))
      (u : (Bool × Fin (m+1) →₀ ℕ) → WP Bool (m+1) K),
      B ≠ 0 ∧ B.degreeOf false ≤ k * Projection.cap m a ∧
      B.degreeOf true ≤ l * Projection.cap m a ∧
      (∀ t ∈ S, weight (wt p) t ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p : ℝ)^m) ∧
      (∀ t, Deg (row p false) ((k : ℝ) * Projection.cap m a * (p : ℝ)^m) (u t)) ∧
      (∀ t, Deg (row p true) ((l : ℝ) * Projection.cap m a * (p : ℝ)^m) (u t)) ∧
      (∀ t, Deg (energy p) (Projection.cap m a * (p : ℝ)^m) (u t)) ∧
      (rename (fun i => (i, (0 : Fin (m+1)))) B) ^ (p ^ m) =
        ∑ t ∈ S, u t * invDeriv p t f := by
  let L : Bool → ℕ := fun i => if i then l else k
  have hd : Projection.Bounds p L (a * (p : ℝ)^m) f := by
    refine ⟨hf.en.mono (by gcongr), fun i => ?_⟩
    rw [← mul_assoc]
    cases i
    · exact hf.degX.mono (mul_le_mul_of_nonneg_right hx (by positivity))
    · exact hf.degY.mono (mul_le_mul_of_nonneg_right hy (by positivity))
  have hl := Projection.le_cap m a
  obtain ⟨B, S, u, hB, hb, ht, hu, he⟩ := Projection.projection (a := a)
    (by rw [Fintype.card_bool, Nat.add_sub_cancel]; exact hl.trans_lt hp) hf.ne hd
  rw [Fintype.card_bool] at hb ht hu
  rw [Nat.add_sub_cancel] at hb ht he
  refine ⟨B, S, u, hB, (hb false).trans (Nat.mul_le_mul_left k hl),
    (hb true).trans (Nat.mul_le_mul_left l hl), fun t h => (ht t h).trans ?_,
    fun t => ?_, fun t => ?_, fun t => (hu t).en, he⟩
  · rw [← mul_assoc, Nat.cast_add_one]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [mul_assoc]; exact (hu t).row false
  · rw [mul_assoc]; exact (hu t).row true

end Consecutive.WittGrid
