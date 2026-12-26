module

public import Runs.ProjWronskian

/-!
# Rectangular projection for Witt polynomials

The constants depend only on the slot length, the number of vectors
and the initial energy and degree constants. In particular they are
independent of the two interval lengths in the grid construction.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid.Projection
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Zero
open Finsupp (weight)

variable {σ K : Type*} [Field K] [DecidableEq σ] [Fintype σ]
  {p s : ℕ} [NeZero s] [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {L : σ → ℕ} {f : WP σ s K}

local notation "b" => Fintype.card σ
local notation "P[" k "]" => (p : ℝ) ^ (k : ℕ)

theorem le_limit (n m a : ℕ) : a ≤ (jump^[m])^[n] a := by
  have h (u : ℕ) : u ≤ jump^[m] u := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((Nat.le_add_left ..).trans (double_le_jump _))
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (h _)

/-- At level k the output is a p^k-th power of a polynomial on the bases. -/
theorem project (k a : ℕ) (hk : k < s) (ha : (jump^[b])^[k] a < p)
    (hf : f ≠ 0) (hd : Bounds p L (a * P[k]) f) :
    ∃ B : MvPolynomial σ K, B ≠ 0 ∧
      (∀ i, B.degreeOf i ≤ L i * (jump^[b])^[k] a) ∧
      Exposure p L (k * ((jump^[b])^[k] a * P[k])) (k * ((b + 1 : ℝ) * P[k])) f
        ((rename (fun i => (i, (0 : Fin s))) B) ^ (p ^ k)) := by
  induction k generalizing a f with
  | zero =>
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hd
    obtain ⟨B, rfl, hB⟩ := hd.base ha
    refine ⟨B, fun h => hf (by rw [h, map_zero]), hB, ?_⟩
    simpa using Exposure.self (p := p) (L := L) (rename (fun i => (i,(0 : Fin s))) B)
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨g, hg, hg', hx⟩ := descend (k := ⟨_, hk⟩) (l := ⟨k, by omega⟩) rfl
      ((le_limit ..).trans ha.le) hf hd
    obtain ⟨B, hB, hb, he⟩ := ih _ (by omega) ha hg hg'
    refine ⟨B, hB, hb, ?_⟩
    rw [pow_succ p, pow_mul]
    refine (hx.trans he.frobenius).mono ?_ ?_
    · change _ + ↑(jump^[b] a) * P[k+1] ≤ _
      rw [Nat.cast_add_one, add_mul (k : ℝ), one_mul, pow_succ', mul_left_comm (p : ℝ),
        mul_left_comm (p : ℝ)]
      gcongr
      exact le_limit ..
    · change (b + 1 : ℝ) * P[k+1] + _ ≤ _
      rw [Nat.cast_add_one, add_mul (k : ℝ), one_mul, pow_succ', add_comm,
        mul_left_comm (p : ℝ), mul_left_comm (p : ℝ)]

/-- Explicit common bound for the multipliers and the base polynomial.
The prime threshold can use just the iterated jump, without the factor s. -/
def constant (n s a : ℕ) : ℕ := s * (jump^[n])^[s - 1] a

theorem projection {a : ℕ} (ha : (jump^[b])^[s - 1] a < p)
    (hf : f ≠ 0) (hd : Bounds p L (a * P[s - 1]) f) :
    ∃ (B : MvPolynomial σ K) (S : Finset (σ × Fin s →₀ ℕ))
      (u : (σ × Fin s →₀ ℕ) → WP σ s K),
      B ≠ 0 ∧ (∀ i, B.degreeOf i ≤ L i * (jump^[b])^[s - 1] a) ∧
      (∀ m ∈ S, weight (wt p) m ≤ ((s - 1 : ℕ) : ℝ) * ((b + 1 : ℝ) * P[s - 1])) ∧
      (∀ m, Bounds p L (constant b s a * P[s - 1]) (u m)) ∧
      (rename (fun i => (i, (0 : Fin s))) B) ^ (p ^ (s-1)) =
        ∑ m ∈ S, u m * invDeriv p m f := by
  obtain ⟨B, hB, hb, he⟩ := project (s-1) a (Nat.sub_lt (NeZero.pos s) (by decide)) ha hf hd
  obtain ⟨u, hu, he⟩ := he.coefficients
  refine ⟨B, _, u, hB, hb, ?_, fun m => (hu m).mono ?_, he⟩
  · exact fun m hm => (Finset.mem_filter.mp hm).2
  · rw [constant, Nat.cast_mul, mul_assoc]
    gcongr
    exact Nat.sub_le ..

end Consecutive.WittGrid.Projection
