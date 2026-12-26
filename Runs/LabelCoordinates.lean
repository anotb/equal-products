module

public import Runs.LabelOrdinary

/-! Splitting a weighted monomial into its grid part and the remaining coordinates. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.Decode

variable {σ Z N K : Type} [Field K]

structure Pair (σ Z : Type) where
  i : σ
  j : σ
  e : Z ↪ σ
  ne : i ≠ j
  hi : i ∉ Set.range e
  hj : j ∉ Set.range e
  cover : ∀ a : σ, a = i ∨ a = j ∨ a ∈ Set.range e

structure Axis (σ Z : Type) where
  i : σ
  e : Z ↪ σ
  hi : i ∉ Set.range e
  cover : ∀ a : σ, a = i ∨ a ∈ Set.range e

variable [Fintype σ] [Fintype Z]

theorem axis_factor (p : Axis σ Z) (m : σ →₀ ℕ) :
    monomial m (1 : K) = X p.i ^ (m p.i) * ∏ z, X (p.e z) ^ (m (p.e z)) := by
  have hs : Finset.univ.image p.e = (Finset.univ : Finset σ).erase p.i := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨z,rfl⟩ h
      exact p.hi ⟨z,h⟩
    · intro h
      exact (p.cover a).resolve_left h
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ p.i), ← hs,
    Finset.prod_image p.e.injective.injOn]

theorem pair_factor (p : Pair σ Z) (m : σ →₀ ℕ) :
    monomial m (1 : K) = X p.i ^ (m p.i) * X p.j ^ (m p.j) *
        ∏ z, X (p.e z) ^ (m (p.e z)) := by
  have hs : Finset.univ.image p.e = ((Finset.univ : Finset σ).erase p.i).erase p.j := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨fun h => p.hj ⟨z,h⟩,fun h => p.hi ⟨z,h⟩⟩
    · intro h
      exact ((p.cover a).resolve_left h.2).resolve_left h.1
  have hj : p.j ∈ (Finset.univ : Finset σ).erase p.i :=
    Finset.mem_erase.mpr ⟨p.ne.symm,Finset.mem_univ _⟩
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ p.i),
    ← Finset.mul_prod_erase _ _ hj, ← hs,
    Finset.prod_image p.e.injective.injOn,mul_assoc]

variable {a b l m n : ℕ} {τ : Type} [Fintype τ] {I : τ → Finset (σ →₀ ℕ)}

def Pair.rows (p : Pair σ Z) (hm : 0 < m) (hn : 0 < n)
    (hx : ∀ r : Row I, r.2.val p.i < a*m)
    (hy : ∀ r : Row I, r.2.val p.j < b*n)
    (hz : ∀ r : Row I, ∀ z, r.2.val (p.e z) < l) :
    Fibres τ Z a b l → Row I → Box m n → K :=
  unitRows (fun r => rowIndex hm hn r.1 (r.2.val p.i) (r.2.val p.j) (hx r) (hy r)
    (fun z => ⟨_,hz r z⟩))

theorem Pair.rep (p : Pair σ Z) (hm : 0 < m) (hn : 0 < n)
    (hx : ∀ r : Row I, r.2.val p.i < a*m)
    (hy : ∀ r : Row I, r.2.val p.j < b*n)
    (hz : ∀ r : Row I, ∀ z, r.2.val (p.e z) < l)
    (h : N → τ → MvPolynomial σ K) (c : N → τ → K) :
    Represent (grid (X p.i) (X p.j)) (p.rows hm hn hx hy hz)
      (fun t => weighted I (h t) (c t)) := by
  have eq : (fun t => weighted I (h t) (c t)) =
    (fun t (r : Row I) => C (c t r.1) * h t r.1 *
      (X p.i ^ r.2.val p.i * X p.j ^ r.2.val p.j *
      ∏ z, X (p.e z) ^ r.2.val (p.e z))) := by
    funext t r
    rw [weighted, pair_factor p]
  rw [eq]
  exact row_repr hm hn (X p.i) (X p.j) (fun z => X (p.e z)) Sigma.fst
    (fun r : Row I => r.2.val p.i) (fun r => r.2.val p.j) hx hy
    (fun r z => ⟨_,hz r z⟩) (fun t s => C (c t s) * h t s)

def Axis.rows (p : Axis σ Z) (hm : 0 < m)
    (hx : ∀ r : Row I, r.2.val p.i < a*m)
    (hz : ∀ r : Row I, ∀ z, r.2.val (p.e z) < l) :
    Fibres τ Z a 1 l → Row I → Fin m → K :=
  unitRows (fun r => ((r.1,⟨_,(Nat.div_lt_iff_lt_mul hm).mpr (hx r)⟩,0,
    fun z => ⟨_,hz r z⟩),⟨_,Nat.mod_lt (r.2.val p.i) hm⟩))

theorem Axis.rep (p : Axis σ Z) (hm : 0 < m)
    (hx : ∀ r : Row I, r.2.val p.i < a*m)
    (hz : ∀ r : Row I, ∀ z, r.2.val (p.e z) < l)
    (h : N → τ → MvPolynomial σ K) (c : N → τ → K) :
    Represent (fun v => X p.i ^ v.val) (p.rows hm hx hz)
      (fun t => weighted I (h t) (c t)) := by
  apply unit_repr
  intro t
  refine ⟨fun (s,i',_,u) => C (c t s) * h t s *
    (X p.i ^ (m*i'.val) * ∏ z, X (p.e z) ^ (u z).val), ?_⟩
  intro r
  rw [weighted,axis_factor p]
  dsimp
  have he : (X p.i : MvPolynomial σ K) ^ (m*(r.2.val p.i/m)) *
      X p.i ^ (r.2.val p.i%m) = X p.i ^ r.2.val p.i := by
    rw [← pow_add,Nat.div_add_mod]
  conv_lhs => rw [← he]
  ring

end Consecutive.Label
