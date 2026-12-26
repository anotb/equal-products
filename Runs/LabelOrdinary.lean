module

public import Runs.LabelPadding
public import Runs.LabelRows
public import Runs.DecodeInverse
public import Runs.RankPad

/-! Weighted ordinary rows, the difference probe, and their row changes. -/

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

variable {σ τ N K V R : Type} [Field K] [Fintype τ] [DecidableEq τ]
  {I : τ → Finset (σ →₀ ℕ)} {k : ℕ}

/-- A choice of blocks. The first target uses its first block only;
the auxiliary differences use both with opposite signs. -/
def weighted (I : τ → Finset (σ →₀ ℕ)) (h : τ → MvPolynomial σ K)
    (c : τ → K) (r : Row I) : MvPolynomial σ K :=
  (C (c r.1) * h r.1) * monomial r.2.val 1

def pick (a : τ) : τ → K := fun b => if b = a then 1 else 0

def matrixAt (k : ℕ) (x : σ → K) (r : R → MvPolynomial σ K) :
    Matrix R (Mon σ k) K := Matrix.of fun i j => coeff j.val (translate x (r i))

omit [Fintype τ] in
lemma pick_matrix (k : ℕ) (x : σ → K) (I : τ → Finset (σ →₀ ℕ))
    (h : τ → MvPolynomial σ K) (a : τ) :
    matrixAt k x (weighted I h (pick a)) = probe k I h x a := by
  ext r j
  by_cases he : r.1 = a <;> simp [weighted,matrixAt,pick,he,probe]

omit [Fintype τ] in
lemma diff_matrix (k : ℕ) (x : σ → K) (I : τ → Finset (σ →₀ ℕ))
    (h : τ → MvPolynomial σ K) (a b : τ) :
    matrixAt k x (weighted I h (pick a - pick b)) =
      probe k I h x a - probe k I h x b := by
  rw [←pick_matrix,←pick_matrix]
  ext r j
  simp [matrixAt, weighted, sub_mul]

lemma weighted_matrix (k : ℕ) (x : σ → K) (I : τ → Finset (σ →₀ ℕ))
    (h : τ → MvPolynomial σ K) (c : τ → K) :
    matrixAt k x (weighted I h c) = ∑ b, c b • probe k I h x b := by
  ext r j
  rw [Matrix.sum_apply, Finset.sum_eq_single r.1]
  · simp [matrixAt, weighted,probe,mul_assoc]
  · intro b _ hb; simp [probe,hb.symm]
  · simp

lemma weighted_full [DecidableEq σ] [DecidableEq N]
    {v : σ → ℝ} {x : N → σ → K} {b : ℝ}
    {h : τ → MvPolynomial σ K} {a : τ} {c : τ → K}
    (hx : Separated x v b) (hv : ∀ i, v i ≤ 1)
    (hcov : Covers (I a) v (selectorCost b k))
    (hn : ∀ l, eval (x l) (h a) ≠ 0) (hc : c a = 1) :
    StackBound.HasLeftInv (ordinary k x (fun _ => weighted I h c)) := by
  obtain ⟨Q,hQ⟩ := hx.probe_recover hv a hcov hn
  refine ⟨Q,?_⟩
  ext l ⟨n,o⟩
  change (Q * matrixAt k (x n) (weighted I h c)) l o = _
  rw [weighted_matrix,Matrix.mul_sum,Matrix.sum_apply,Finset.sum_eq_single a]
  · rw [hc,one_smul,hQ]
    simp [Matrix.one_apply]
  · intro b _ hb
    rw [Matrix.mul_smul,Matrix.smul_apply,hQ]
    simp [hb.symm]
  · simp

variable {R' : Type}

def change [Fintype R] (G : Matrix R' R K) (r : R → MvPolynomial σ K) :
    R' → MvPolynomial σ K := fun i => lin (G i) r

lemma change_matrix [Fintype R] (G : Matrix R' R K)
    (k : ℕ) (x : σ → K) (r : R → MvPolynomial σ K) :
    matrixAt k x (change G r) = G * matrixAt k x r := by
  ext i j
  simp only [change,matrixAt,lin,map_sum,map_mul,translate_C,Matrix.of_apply,
    Matrix.mul_apply,coeff_sum_apply,coeff_C_mul_apply]

lemma change_full [Fintype R] [Fintype R'] [DecidableEq R]
    {G : Matrix R' R K} {G' : Matrix R R' K} {r : N → R → MvPolynomial σ K}
    (hG : G' * G = 1) {x : N → σ → K} (hr : StackBound.HasLeftInv (ordinary k x r)) :
    StackBound.HasLeftInv (ordinary k x (fun n => change G (r n))) := by
  have he : ordinary k x (fun n => change G (r n)) = G * ordinary k x r := by
    ext i ⟨n,j⟩
    exact congrArg (fun A => A i j) (change_matrix G k (x n) (r n))
  obtain ⟨Q,hQ⟩ := hr
  refine ⟨Q*G',?_⟩
  rw [he, Matrix.mul_assoc, ← Matrix.mul_assoc G', hG, Matrix.one_mul,hQ]

lemma couple_matrix [Finite σ] (k : ℕ) (w : V → MvPolynomial σ K)
    (x : N → σ → K) (r : N → R → MvPolynomial σ K) :
    couple (Rank.tags k w x) (fun n => matrixAt k (x n) (r n)) = jetProbe k x w r :=
  Rank.couple_tags k w x r

lemma pad_matrix [Finite σ] (k j : ℕ) (w : V → MvPolynomial σ K)
    (x : N → σ → K) (r : N → R → MvPolynomial σ K) :
    couple (Rank.keepOrders (fun o => o.val.degree ≤ k) (Rank.tags j w x))
      (fun n => matrixAt j (x n) (r n)) = pad k (jetProbe j x w r) :=
  Rank.padded_tags k j w x r

end Consecutive.Label
