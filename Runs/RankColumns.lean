module

public import Runs.RankReduce
public import Runs.DecodeBasis

/-!
# Compensation on the ordinary columns

If each column of the new probes times its assigned scalar gives the
original probe, multiply the corresponding scalar decoder row by that
scalar. The diagonal target identities survive exactly.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.ABC.Witt MvPolynomial
open Consecutive.Decode

variable {σ ι Λ A Rw Col K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
    [Fintype Rw] [DecidableEq Λ] [DecidableEq Col]
    {z : ι → σ → W p s K} {S S' : ι → A → Matrix Rw Col K}
    {first : A} {target : Λ → ι} {D r : ℝ}

theorem compensate_cert (h : SimCert z S first target D r) (d : Col → K)
    (hd : ∀ k, d k ≠ 0)
    (hrow : ∀ i a t k, d k * S' i a t k = S i a t k) :
    SimCert z S' first target D r := by
  obtain ⟨G,hG,hA,hB⟩ := h
  let G' : Matrix (Λ × Col) Rw (WP σ s K) := Matrix.of fun t m => C (d t.2) * G t m
  have he (i : ι) (a : A) (t : Λ × Col) (k : Col) :
      (G' * (S' i a).map (C (σ := σ × Fin s))) t k =
        C (σ := σ × Fin s) (d t.2 * (d k)⁻¹) * (G * (S i a).map (C (σ := σ × Fin s))) t k := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hc : (d t.2 * (d k)⁻¹) * S i a m k = d t.2 * S' i a m k := by
      rw [← hrow i a m k, mul_assoc, inv_mul_cancel_left₀ (hd _)]
    simp only [G',Matrix.of_apply, Matrix.map_apply]
    rw [mul_right_comm _ (G t m), mul_left_comm (C _) (G t m),
      ← map_mul, ← map_mul, hc, mul_comm]
  refine ⟨G', fun c m => (hG c m).C_mul _, ?_, ?_⟩
  · intro i a c k
    rw [he,he]
    exact (hA i a c k).mul_left _
  · intro l c k
    rw [he]
    apply ((hB l c k).mul_left _).trans
    by_cases e : c = (l,k)
    · subst c
      simp [hd k]
    · simp [e]

end Consecutive.Rank
