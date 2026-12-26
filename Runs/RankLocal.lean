module

public import Runs.RankTags
public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Dimension at one label

A derivative of a product involving only d distinguished variables is
either zero or one of at most (J+1)^d vectors. Other ordinary coordinates
in the probe do not contribute to the bound.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction Finset
open OAI.NumberTheory.Transcendence.MatrixApprox

variable {σ K N V : Type} [Field K]

theorem vars_translate_subset (a : σ → K) (p : MvPolynomial σ K) :
    (translate a p).vars ⊆ p.vars := by
  classical
  intro i hi
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp (vars_bind₁ (fun j => C (a j) + X j) p hi)
  have : i = j := by
    simpa using vars_add_subset (C (a j)) (X j) h
  exact this.symm ▸ hj

theorem coeff_translated_zero {S : Finset σ} {m : σ →₀ ℕ}
    {p q : MvPolynomial σ K} (a : σ → K) (hp : p.vars ⊆ S) (hq : q.vars ⊆ S)
    (hx : ¬ m.support ⊆ S) : coeff m (translate a (p*q)) = 0 := by
  classical
  by_contra h
  apply hx
  intro j hj
  apply Finset.union_subset hp hq
  exact vars_mul p q (vars_translate_subset _ _
    ((mem_vars_iff_mem_support j).mpr ⟨m,mem_support_iff.mpr h,hj⟩))

open scoped Classical

def extendBox {J : ℕ} (S : Finset σ) (u : ↥S → Fin (J+1)) : σ →₀ ℕ :=
  Finsupp.onFinset S (fun i => if h : i ∈ S then (u ⟨i,h⟩).val else 0)
    (fun i hi => by by_contra hx; exact hi (by simp [hx]))

def difference {J : ℕ} (S : Finset σ) (p : Mon σ J × Mon σ J) :
    ↥S → Fin (J+1) :=
  fun i => ⟨(p.1.val - p.2.val) i.val, by
    rw [Finsupp.tsub_apply]
    exact Nat.lt_succ_of_le ((Nat.sub_le ..).trans (p.1.apply_le _))⟩

theorem extend_difference {J : ℕ} {S : Finset σ} {p : Mon σ J × Mon σ J}
    (h : (p.1.val - p.2.val).support ⊆ S) :
    extendBox S (difference S p) = p.1.val - p.2.val := by
  ext i
  rw [extendBox,Finsupp.onFinset_apply]
  by_cases hi : i ∈ S
  · simp [hi,difference]
  · have : (p.1.val - p.2.val) i = 0 := not_ne_iff.mp
      (fun hn => hi (h (Finsupp.mem_support_iff.mpr hn)))
    rw [dite_eq_right hi,this]

/-- Row scaling plus a pullback suffices, so repeated zero or equal rows cost nothing. -/
theorem rank_rows {A B T : Type} [Fintype A] [Fintype B] [Fintype T]
    {M : Matrix A B K} (Y : Matrix T B K) (d : A → K) (r : A → T)
    (h : ∀ a b, M a b = d a * Y (r a) b) : LowRank (Fintype.card T) M := by
  have he : M = Matrix.diagonal d * Y.submatrix r id := by
    ext a b
    simpa using h a b
  rw [he]
  exact ((LowRank.height Y).submatrix r id).mul_left _

theorem local_bound [Finite σ] [Fintype V] (J : ℕ) {w : V → MvPolynomial σ K}
    (x : N → σ → K) {S : Finset σ} (hw : ∀ v, (w v).vars ⊆ S) (i : N) :
    LowRank ((J+1 : ℝ) ^ S.card) (tags J w x i) := by
  let d (p : Mon σ J × Mon σ J) : K :=
    if p.2.val ≤ p.1.val ∧ (p.1.val-p.2.val).support ⊆ S then 1 else 0
  let Y : Matrix (↥S → Fin (J+1)) (V × V) K := Matrix.of fun u v =>
    coeff (extendBox S u) (translate (x i) (w v.1 * w v.2))
  have he : (J+1 : ℝ)^S.card = Fintype.card (↥S → Fin (J+1)) := by
    simp
  rw [he]
  refine rank_rows Y d (difference S) ?_
  intro p v
  simp only [d,Y,tags,Matrix.of_apply]
  by_cases h : p.2.val ≤ p.1.val
  · by_cases hx : (p.1.val - p.2.val).support ⊆ S
    · simp [h,hx,extend_difference (p := p) hx]
    · simpa [h,hx] using coeff_translated_zero (x i) (hw v.1) (hw v.2) hx
  · simp [h]

end Consecutive.Rank
