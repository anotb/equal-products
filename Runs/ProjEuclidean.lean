module

public import Runs.ProjFixed
public import Runs.ElimEuclidean

/-! Using one elimination identity by Euclidean division in each variable. -/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.Elim
open Finsupp (weight)
open scoped Polynomial

variable {K : Type} [Field K] {p m D z e k l n : ℕ} [Fact p.Prime] [CharP K p]
  {f : WP Bool (m+1) K} {B : MvPolynomial Bool K}

/-- Lifting the leading product and the two losses through U_X and U_Y. -/
theorem Projected.fixed_div (hB : Projected p D z e f B)
    (hp : D < p)
    (hn : (z+1)*D + k ≤ n) (t : K[X]) (ht : t.natDegree ≤ n) :
    ∃ VX VY : K[X], ∃ S : Finset (Bool × Fin (m+1) →₀ ℕ),
      ∃ R : (Fin (z+1) × ↥S) → WP Bool (m+1) K,
      VX.natDegree ≤ n-k ∧ VY.natDegree ≤ z-1 ∧ (z = 0 → VY = 0) ∧
      (∀ v : Bool → ℝ, (∀ i, 0 ≤ v i) →
        Deg v (max (↑(n-k : ℕ) * v false + z * v true)
          (n * v false + ↑(z-1 : ℕ) * v true)) (fixedError t VX VY z)) ∧
      (∀ a ∈ S, weight (wt p) a ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p : ℝ)^m) ∧
      (∀ i, TwoBounds p (↑(n+z*D+D : ℕ)) (↑(z+z : ℕ)) e (R i)) ∧
      toBases p m (atX t * X true ^ z + fixedError t VX VY z) =
        ∑ i, R i * atShift p (fixedShift i.1.val) (invDeriv p i.2.val f) := by
  obtain ⟨VX,VY,d,u,hx,hy,h0,hd,hu,he⟩ := fixed_euclidean B hB.ne hB.degX hB.degY
    (cast_fin_injective hp) hn t ht
  let Q := fun j => atX (u j) * X true ^ d
  have hQ (j) : (Q j).degreeOf false ≤ n+z*D ∧ (Q j).degreeOf true ≤ z := by
    obtain ⟨h1,h2⟩ := atXY_degrees (d:=d) (hu j)
    exact ⟨h1, h2.trans hd⟩
  have hT : atX t * X true ^ z + fixedError t VX VY z =
      ∑ j : Fin (z+1), Q j *
        Elim.move (fixedShift j.val false : K) (fixedShift j.val true : K) B := by
    simpa [Q, fixedError] using he
  obtain ⟨S,R,ht',hR,he'⟩ := hB.lift (fun j : Fin (z+1) => fixedShift j.val) hT
    (fun j => (hQ j).1) (fun j => (hQ j).2)
  exact ⟨VX,VY,S,R,hx,hy,h0,fun _ => fixedError_deg ht hx hy,ht',hR,he'⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [CharP K p] in
theorem Projected.directions_div (hB : Projected p D z e f B) {r n : ι → ℕ}
    (L : ι → MvPolynomial Bool K) (P t : ι → K[X])
    (Q : κ → MvPolynomial Bool K)
    (o : κ → Bool → ℤ)
    (hp : (∏ i, Polynomial.aeval (L i) (P i)) =
      ∑ j, Q j * Elim.move (o j false : K) (o j true : K) B)
    (hx : ∀ j, (Q j).degreeOf false ≤ k)
    (hy : ∀ j, (Q j).degreeOf true ≤ l)
    (hmonic : ∀ i, (P i).Monic) (ht : ∀ i, (t i).natDegree ≤ n i)
    (hn : ∀ i, (P i).natDegree + r i ≤ n i) :
    ∃ E : MvPolynomial Bool K, ∃ S : Finset (Bool × Fin (m+1) →₀ ℕ),
      ∃ R : (κ × ↥S) → WP Bool (m+1) K,
      (∀ (w : Bool → ℝ) (a : ι → ℝ) (δ : ℝ), (∀ i, 0 ≤ a i) → (∀ i, Deg w (a i) (L i)) →
        0 ≤ δ → (∀ i, δ ≤ r i * a i) →
        Deg w (∑ i, n i * a i) (∏ i, Polynomial.aeval (L i) (t i)) ∧
          Deg w ((∑ i, n i * a i) - δ) E) ∧
      (∀ a ∈ S, weight (wt p) a ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p : ℝ)^m) ∧
      (∀ i, TwoBounds p (↑((∑ j, n j * degreeOf false (L j))+k+D : ℕ))
        (↑((∑ j, n j * degreeOf true (L j))+l+z : ℕ)) e (R i)) ∧
      toBases p m ((∏ i, Polynomial.aeval (L i) (t i)) + E) =
        ∑ i, R i * atShift p (o i.1) (invDeriv p i.2.val f) := by
  obtain ⟨E,R,he,hR,hE⟩ := Consecutive.Detect.single_directions L P t Q
    (fun j => Elim.move (o j false : K) (o j true : K) B) hp hmonic ht hn
  obtain ⟨S,U,hα,hU,hid⟩ := hB.lift o he (fun j => hR j false k (hx j))
    (fun j => hR j true l (hy j))
  exact ⟨E,S,U,hE,hα,hU,hid⟩

end Consecutive.WittGrid
