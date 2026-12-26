module

public import Runs.LabelHermite

/-! Selectors for tags and for the ordinary row. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {K σ V N U R : Type} [Field K] {k a b : ℕ}

lemma axis_jet {d : Finset K} {s : K} (hs : s ∈ d)
    (i : σ) (u : ℕ) (ha : d.card * (k+1) ≤ a) :
    ∃ c : Fin a → K, ∀ x : σ → K, x i ∈ d →
      Agree k (translate x (lin c (fun z => X i ^ z.val)))
        (atom K (Finsupp.single i u) s (x i)) := by
  obtain ⟨c,hc⟩ := axis_select (X i) hs k u ha
  refine ⟨c, fun x hx => ?_⟩
  simpa [atom, X_pow_eq_monomial] using hc x (by simpa using hx)

lemma select_axis {d : Finset K} {x : N → σ → K} (i : σ)
    (hd : ∀ n, x n i ∈ d) (hinj : Function.Injective (fun n => x n i))
    (ha : d.card * (k+1) ≤ a) (u : U → ℕ) :
    Select k x (fun _ (z : Fin a) => X i ^ z.val)
      (fun j => Finsupp.single i (u j)) := by
  intro n j
  obtain ⟨c,hc⟩ := axis_jet (hd n) i (u j) ha
  refine ⟨c, fun m => ?_⟩
  have he : x n i = x m i ↔ n = m := hinj.eq_iff
  simpa only [atom,he] using hc (x m) (hd m)

lemma lin_grid (X Y : MvPolynomial σ K) (f : Fin a → K) (g : Fin b → K) :
    lin (fun i => f i.1 * g i.2) (grid X Y) =
      lin f (fun i => X ^ i.val) * lin g (fun j => Y ^ j.val) := by
  simp only [lin,grid,Fintype.sum_prod_type,map_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The labels can be any subset of a rectangular grid. -/
theorem select_grid {d e : Finset K} {x : N → σ → K} (i j : σ)
    (hd : ∀ n, x n i ∈ d) (he : ∀ n, x n j ∈ e)
    (hi : Function.Injective (fun n => (x n i,x n j)))
    (ha : d.card * (k+1) ≤ a) (hb : e.card * (k+1) ≤ b) (u v : U → ℕ) :
    Select k x (fun _ => grid (a := a) (b := b) (X i) (X j))
      (fun z => Finsupp.single i (u z) + Finsupp.single j (v z)) := by
  intro n z
  obtain ⟨f,hf⟩ := axis_jet (hd n) i (u z) ha
  obtain ⟨g,hg⟩ := axis_jet (he n) j (v z) hb
  refine ⟨fun t => f t.1 * g t.2, fun n' => ?_⟩
  rw [lin_grid, map_mul]
  have h := (hf (x n') (hd n')).mul (hg (x n') (he n'))
  have eq : (x n j = x n' j ∧ x n i = x n' i) ↔ n = n' :=
    ⟨fun h => hi (Prod.ext h.2 h.1), by rintro rfl; exact ⟨rfl,rfl⟩⟩
  simpa only [atom,ite_mul,mul_ite,zero_mul,mul_zero,← ite_and,eq,
    monomial_mul_monomial,one_mul] using h

/-- Transfer selectors to a different family of coordinate polynomials. -/
theorem Select.basis [Fintype V] [Fintype R] {x : N → σ → K}
    {w : N → V → MvPolynomial σ K} {w' : N → R → MvPolynomial σ K} {z : U → σ →₀ ℕ}
    (hs : Select k x w z) (e : V → R → K)
    (he : ∀ n, w n = extend e (w' n)) :
    Select k x w' z := by
  intro n u
  obtain ⟨f,hf⟩ := hs n u
  refine ⟨fun r => ∑ i, f i * e i r, fun n' => ?_⟩
  rw [lin_lin]
  have h := hf n'
  rw [he] at h
  exact h

def ordinary (k : ℕ) (x : N → σ → K) (r : N → R → MvPolynomial σ K) :
    Matrix R (N × Mon σ k) K :=
  Matrix.of fun v p => coeff p.2.val (translate (x p.1) (r p.1 v))

/-- The common left inverse supplies all needed ordinary monomials. -/
theorem select_rows [Fintype R] {x : N → σ → K} {r : N → R → MvPolynomial σ K}
    (h : StackBound.HasLeftInv (ordinary k x r))
    (z : U → σ →₀ ℕ) (hz : ∀ u, (z u).degree ≤ k) :
    Select k x r z := by
  obtain ⟨Q,hQ⟩ := h
  intro n i
  refine ⟨fun v => Q (n,⟨z i,hz i⟩) v, fun n' o => ?_⟩
  rw [translate_lin]
  simp only [lin, coeff_sum_apply, coeff_C_mul_apply]
  have e := Matrix.ext_iff.mpr hQ (n,⟨z i,hz i⟩) (n',o)
  simp only [Matrix.mul_apply, Matrix.one_apply] at e
  simp only [ordinary, Matrix.of_apply] at e
  rw [e]
  by_cases hn : n = n'
  · simp only [atom,hn,ite_true,Prod.mk.injEq,true_and,coeff_monomial_apply]
    exact if_congr (Mon.val_injective.eq_iff (a := (⟨z i,hz i⟩ : Mon σ k)) (b := o)).symm rfl rfl
  · simp [atom,hn]

end Consecutive.Label
