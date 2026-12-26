module

public import Runs.GammaSweep
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteBounds

@[expose] public section

/-! Hermite interpolation on Γ and its simultaneous use for both sweeps. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Transport (Match)

variable {s t N m ν : ℕ} [NeZero t] {R K : Type} [CommRing R] [Field K] [Algebra (𝓞 K) R]

/-- The cost and leakage estimates for all integral parameter labels of bounded degree,
with identical slot indexing. -/
def Lines (K : Type) [Field K] [Algebra (𝓞 K) R] (P : Family s t) (f : ℤ →+* R)
    (η : R) (N m ν : ℕ) (cost loss : ℝ) : Prop :=
  ∀ U : ℤ[X], U.natDegree ≤ N → Ride K P
    (fun j : Fin m × Fin ν => mask s (U.map f) (j.1.val : R))
    (fun j => mask s (U.map f) (η + j.1.val)) cost loss

/-- Direct application of OAI's Hermite interpolation on the horizontal family. -/
theorem eventually_lines (S : Shape s t) {a σ : ℝ} (hs : 2 ≤ s)
    (ha : 0 < a) (ha' : a ≤ 1/4) (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) :
    ∀ᶠ q : ℕ in atTop, 0 < Hermite.copies σ q ∧
      ∀ P : Families s t, P.Strong S a q →
      ∀ (K : Type) [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
        (f : ℤ →+* R) (N : ℕ) (η : R) (H : ℝ), 0 ≤ H →
        (∃ x y : 𝓞 K, y ≠ 0 ∧ algebraMap (𝓞 K) R y * η = algebraMap (𝓞 K) R x ∧
          ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) →
        let m := Hermite.nodes σ (N+s)
        let ν := Hermite.copies σ q
        Lines K P f η N m ν (10 * m * ν * (Real.log (2 + m) + H))
          (10 * (s : ℝ)^3 * σ / a) := by
  let : NeZero s := ⟨by omega⟩
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
  filter_upwards [Hermite.interpolationBound S hs ha ha' hσ hσ',
    ht.eventually (eventually_ge_atTop 1)] with q hq hq'
  refine ⟨Nat.floor_pos.mpr hq', ?_⟩
  intro P hP K _ _ R _ _ f N η H hH hη m ν U hU
  have hd : (U.map f).natDegree ≤ N := natDegree_map_le.trans hU
  simpa only [eval_curve] using
    hq P hP K (horizontal_of_degree S (U.map f) hd) η H hH hη

variable [NeZero s] [NeZero m] [NeZero ν] {P : Family s t}
    {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {f : ℤ →+* R} {h : ι → G s ℤ} {p : κ → ℤ[X]} {Q : ℤ[X]} {η b : R}
    {cost loss δ₀ δ₁ δ₂ : ℝ}

/-- A finite transport using a fixed number of slots across the whole coefficient box. -/
theorem shuttle_of_matches (lines : Lines K P f η N m ν cost loss)
    (h0 : X ^ s ∣ Q) (hx : (X - C η) ^ s ∣ Q.map f - C b)
    (hQ : Q.natDegree ≤ N) (hp : ∀ k, (p k).natDegree ≤ N)
    (hinit : ∀ k, Match (fun i => h i * mask s (p k) 0) h δ₀)
    (hblock : ∀ j : Fin m, Match (fun i => h i * block s (j.val : ℤ)) h δ₁)
    (hoffset : ∀ U : ℤ[X], U = Q ∨ U = 0 → ∀ j : Fin m,
      Match (fun k => offset U (j.val : ℤ) (p k)) p δ₂) :
    Shuttle K P (fun i => Unitriangular.map f (h i))
      (fun i => central s ((-(s.factorial : R)) ^ (s-1) * b) * Unitriangular.map f (h i))
      (2 * cost) (2 * δ₀ + 2 * (2 * (δ₁ + δ₂) + loss))
      (Fintype.card ((ι × κ) × Fin m × Fin ν)) := by
  have via (U : ℤ[X]) (hU : U = Q ∨ U = 0) :
      Ride K P (repeated m ν (points f h p U 0)) (repeated m ν (points f h p U η))
        cost (2 * (δ₁ + δ₂) + loss) := by
    have hd : U.natDegree ≤ N := by rcases hU with rfl|rfl; exact hQ; simp
    exact sweep f η (fun j : Fin m => node_match (j := j.val) (hblock j) (hoffset U hU j))
      (fun k => lines _ (natDegree_add_le_of_degree_le (hp k) hd))
  exact shuttle_of_sweeps f h0 hx hinit (via Q (Or.inl rfl)) (via 0 (Or.inr rfl))

end Consecutive.Gamma
