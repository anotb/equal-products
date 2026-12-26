module

public import Runs.DecodeSelector

/-!
# Rank of the weighted Taylor probe family

All targets are read by one linear map. The construction also gives a left
inverse for the difference columns by restriction to the first row block.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ K Λ τ : Type*} [Field K]
  [DecidableEq Λ] [Fintype τ] [DecidableEq τ] {J : ℕ} {v : σ → ℝ}
  {x : Λ → σ → K} {b : ℝ} {I : τ → Finset (σ →₀ ℕ)}
  {h : τ → MvPolynomial σ K}

/-- Covers all monomials within the indicated cost. -/
def Covers (I : Finset (σ →₀ ℕ)) (v : σ → ℝ) (L : ℝ) : Prop :=
  ∀ m, weight v m ≤ L → m ∈ I

theorem covers_rowset [Finite σ] (hv : ∀ i, 0 < v i) {L d : ℝ} (hd : d ≤ L) :
    Covers (rowset hv L) v d := fun _ hm => (mem_rowset hv).mpr (hm.trans hd)

theorem Covers.support {R : Type*} [CommSemiring R] {U : Finset (σ →₀ ℕ)} {L : ℝ}
    (h : Covers U v L) {f : MvPolynomial σ R} (hf : Deg v L f) :
    f.support ⊆ U := fun _ hm => h _ (hf _ hm)

theorem Covers.mono {U : Finset (σ →₀ ℕ)} {L d : ℝ}
    (h : Covers U v L) (hd : d ≤ L) : Covers U v d := fun _ hm => h _ (hm.trans hd)

variable [DecidableEq σ]

theorem Separated.probe_recover (hx : Separated x v b)
    (hv : ∀ i, v i ≤ 1) (a : τ)
    (hcov : Covers (I a) v (selectorCost b J)) (hn : ∀ l, eval (x l) (h a) ≠ 0) :
    ∃ V : Matrix (Λ × Mon σ J) (Row I) K, ∀ l a' c k,
      (V * probe J I h (x l) a') c k =
        if a = a' ∧ c = (l,k) then 1 else 0 := by
  classical
  choose B hB hcoeff using fun (l : Λ) (m : Mon σ J) => hx.select hv l m (hn l)
  refine ⟨Matrix.of fun c r => if a = r.1 then coeff r.2.val (B c.1 c.2) else 0, ?_⟩
  rintro l a' ⟨t,m⟩ k
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single a]
  · by_cases he : a = a'
    · subst a'
      simpa [probe] using (ordinaryPair (hcov.support (hB t m)) (x l) (h a) k.val).trans
        (hcoeff t m l k)
    · simp [probe, he]
  · intro a' _ ha'
    simp [Ne.symm ha']
  · simp

def fullProbe (J : ℕ) (I : τ → Finset (σ →₀ ℕ)) (h : τ → MvPolynomial σ K)
    (x : Λ → σ → K) : Matrix (Row I) (τ × Λ × Mon σ J) K :=
  Matrix.of fun r c => probe J I h (x c.2.1) c.1 r c.2.2

def diffProbe (J : ℕ) (I : τ → Finset (σ →₀ ℕ)) (h : τ → MvPolynomial σ K)
    (x : Λ → σ → K) (a b : τ) : Matrix (Row I) (Λ × Mon σ J) K :=
  Matrix.of fun r c => (probe J I h (x c.1) a - probe J I h (x c.1) b) r c.2

theorem Separated.full_left (hx : Separated x v b) (hv : ∀ i, v i ≤ 1)
    (hcov : ∀ a, Covers (I a) v (selectorCost b J))
    (hn : ∀ a l, eval (x l) (h a) ≠ 0) :
    ∃ V : Matrix (τ × Λ × Mon σ J) (Row I) K, V * fullProbe J I h x = 1 := by
  choose V hV using fun a => hx.probe_recover hv a (hcov a) (hn a)
  refine ⟨Matrix.of fun c r => V c.1 c.2 r, ?_⟩
  ext ⟨a,c⟩ ⟨a',l,k⟩
  simpa only [fullProbe, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    using hV a l a' c k

theorem Separated.diff_left (hx : Separated x v b) (hv : ∀ i, v i ≤ 1)
    {a a' : τ} (hne : a ≠ a') (hcov : Covers (I a) v (selectorCost b J))
    (hn : ∀ l, eval (x l) (h a) ≠ 0) :
    ∃ V : Matrix (Λ × Mon σ J) (Row I) K, V * diffProbe J I h x a a' = 1 := by
  obtain ⟨V,hV⟩ := hx.probe_recover hv a hcov hn
  refine ⟨V, ?_⟩
  ext c ⟨l,k⟩
  change (V * (probe J I h (x l) a - probe J I h (x l) a')) c k = _
  rw [Matrix.mul_sub, Matrix.sub_apply, hV, hV]
  simp [hne, Matrix.one_apply]

end Consecutive.Decode
