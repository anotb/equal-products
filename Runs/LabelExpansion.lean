module

public import Runs.LabelVandermonde

/-! Joint interpolation of two tags and all probe rows. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {K σ V N J V' U R : Type} [Field K] [Fintype J]
  {w : V → MvPolynomial σ K} {d : J → V → K}
  {h : J → MvPolynomial σ K}

def extend [Fintype V] (e : V' → V → K) (w : V → MvPolynomial σ K) : V' → MvPolynomial σ K :=
  fun i => ∑ k, C (e i k) * w k

def evalExt [Fintype V] (e : V' → V → K) (d : J → V → K) : J → V' → K :=
  fun j i => ∑ k, e i k * d j k

/-- An arbitrary change from monomial coordinates, including the
normalized binomial bases, does not increase the number of nodes. -/
theorem Triple.extend_basis [Fintype V] (hT : Triple w d h) (e : V' → V → K) :
    Triple (extend e w) (evalExt e d) h := by
  constructor
  intro v q r
  unfold extend evalExt
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  have hx (a b c : K) (u v z : MvPolynomial σ K) :
      C a * u * (C b * v) * (C c * z) = C (a*b*c) * (u * v * z) := by
    rw [map_mul,map_mul]; ring
  simp only [hx, hT.expansion, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul]
  ring

/-- A probe is the coefficient of the whole product, after multiplication. -/
def jetProbe {K : Type} [CommSemiring K] (k : ℕ) (x : N → σ → K) (w : V → MvPolynomial σ K)
    (r : N → R → MvPolynomial σ K) : Probe N (Mon σ k) V R K :=
  fun n o v v' i => coeff o.val (translate (x n) (w v * w v' * r n i))

/-- The polynomial coefficients outside the box are indexed by U.
Only these coefficients may depend on the group. -/
def Represent [Fintype U] [Fintype V] (w : V → MvPolynomial σ K)
    (b : U → R → V → K) (r : N → R → MvPolynomial σ K) :=
  ∀ n, ∃ A : U → MvPolynomial σ K, ∀ i, r n i = ∑ u, A u * extend (b u) w i

def supply [Fintype V] (d : J → V → K) (b : U → R → V → K) : Supply J U V R K where
  left := d
  right := d
  rows := fun j u => evalExt (b u) d j

theorem Triple.expand_row [Fintype V] (hT : Triple w d h) (b : R → V → K)
    (v q : V) (i : R) :
    w v * w q * extend b w i =
    ∑ j, h j * C (d j v * d j q * evalExt b d j i) := by
  unfold extend evalExt
  simp only [Finset.mul_sum, map_sum]
  conv_lhs =>
    arg 2; ext k
    rw [mul_left_comm, hT.expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_mul]
  ring

theorem Triple.span [Fintype V] [Fintype U] (hT : Triple w d h)
    {b : U → R → V → K} {r : N → R → MvPolynomial σ K}
    (hr : Represent w b r) (k : ℕ) (x : N → σ → K) :
    (supply d b).spans (jetProbe k x w r) := by
  intro n o
  obtain ⟨A, hA⟩ := hr n
  refine ⟨fun j u => coeff o.val (translate (x n) (A u * h j)), ?_⟩
  intro v v' i
  unfold jetProbe
  rw [hA, Finset.mul_sum]
  have hx (u : U) : w v * w v' * (A u * extend (b u) w i) =
      ∑ j, A u * (h j * C (d j v * d j v' * evalExt (b u) d j i)) := by
    rw [mul_left_comm, hT.expand_row, Finset.mul_sum]
  simp only [hx]
  simp only [map_sum, coeff_sum_apply, Supply.eval, supply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro u _
  rw [← mul_assoc, map_mul, translate_C, mul_comm _ (C _), coeff_C_mul_apply]
  ring

end Consecutive.Label
