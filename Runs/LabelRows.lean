module

public import Runs.LabelExpansion

/-! Row decompositions by division of the two special exponents.
This includes arbitrary block multipliers and changes of basis. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {K σ V N J V' U R τ Z : Type} [Field K]

abbrev Fibres (τ Z : Type) (a b l : ℕ) := τ × Fin a × Fin b × (Z → Fin l)

/-- Row indices retain their block, low-degree coordinates and the
quotients of the two special exponents. -/
def rowIndex {a b l m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (u : τ) (i j : ℕ) (hi : i < a*m) (hj : j < b*n) (z : Z → Fin l) :
    Fibres τ Z a b l × Box m n :=
  ((u,⟨i/m,(Nat.div_lt_iff_lt_mul hm).mpr hi⟩,
    ⟨j/n,(Nat.div_lt_iff_lt_mul hn).mpr hj⟩,z),
    ⟨i%m,Nat.mod_lt _ hm⟩, ⟨j%n,Nat.mod_lt _ hn⟩)

def unitRows (idx : R → U × V) (u : U) (r : R) (v : V) : K :=
  if idx r = (u,v) then 1 else 0

lemma unit_repr [Fintype U] [Fintype V] (w : V → MvPolynomial σ K)
    (idx : R → U × V) (r : N → R → MvPolynomial σ K)
    (hr : ∀ n, ∃ A : U → MvPolynomial σ K, ∀ t, r n t = A (idx t).1 * w (idx t).2) :
    Represent w (unitRows idx) r := by
  intro n
  obtain ⟨A,hA⟩ := hr n
  refine ⟨A, fun t => ?_⟩
  rw [hA]
  unfold extend unitRows
  generalize idx t = p
  rcases p with ⟨a,b⟩
  rw [Finset.sum_eq_single a]
  · simp [apply_ite]
  · intro u _ hu; simp [Ne.symm hu]
  · simp

variable {a b l m n : ℕ}

theorem row_repr [Fintype τ] [Fintype Z] (hm : 0 < m) (hn : 0 < n)
    (X Y : MvPolynomial σ K) (z : Z → MvPolynomial σ K)
    (t : R → τ) (i j : R → ℕ) (hi : ∀ r, i r < a*m) (hj : ∀ r, j r < b*n)
    (z' : R → Z → Fin l)
    (h : N → τ → MvPolynomial σ K) :
    Represent (grid X Y)
      (unitRows (fun r => rowIndex hm hn (t r) (i r) (j r) (hi r) (hj r) (z' r)))
      (fun f r => h f (t r) * (X ^ i r * Y ^ j r * ∏ s, z s ^ (z' r s).val)) := by
  apply unit_repr
  intro f
  refine ⟨fun (q,i',j',u) => h f q *
    (X ^ (m*i'.val) * Y ^ (n*j'.val) * ∏ s, z s ^ (u s).val), ?_⟩
  intro r
  simp only [grid, rowIndex]
  have hx : X ^ (m * (i r / m)) * X ^ (i r % m) = X ^ i r := by
    rw [← pow_add, Nat.div_add_mod]
  have hy : Y ^ (n * (j r / n)) * Y ^ (j r % n) = Y ^ j r := by
    rw [← pow_add, Nat.div_add_mod]
  conv_lhs => rw [← hx, ← hy]
  ring

/-- Invertibility is unnecessary for the upper bound. -/
lemma Represent.rows [Fintype R] [Fintype U] [Fintype V]
    {w : V → MvPolynomial σ K} {b : U → R → V → K}
    {r : N → R → MvPolynomial σ K} (hr : Represent w b r)
    (G : V' → R → K) :
    Represent w (fun u t v => ∑ i, G t i * b u i v)
      (fun n t => ∑ i, C (G t i) * r n i) := by
  intro q
  obtain ⟨A,hA⟩ := hr q
  refine ⟨A, fun t => ?_⟩
  simp only [hA, extend, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  ring

lemma Represent.basis [Fintype U] [Fintype V] [Fintype V']
    {w : V → MvPolynomial σ K} {b : U → R → V → K}
    {r : N → R → MvPolynomial σ K} (hr : Represent w b r)
    (w' : V' → MvPolynomial σ K) (G : V → V' → K) (hG : w = extend G w') :
    Represent w' (fun u t v' => ∑ v, b u t v * G v v') r := by
  subst w
  intro q
  obtain ⟨A,hA⟩ := hr q
  refine ⟨A, fun t => ?_⟩
  rw [hA]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  simp only [extend, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [map_mul, mul_assoc]

theorem fibres_card [Fintype τ] [Fintype Z] :
    Fintype.card (Fibres τ Z a b l) = Fintype.card τ * (a * (b * l ^ Fintype.card Z)) := by
  simp [Fibres]

end Consecutive.Label
