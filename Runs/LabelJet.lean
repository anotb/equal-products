module

public import Runs.LabelRead
public import Runs.LabelExpansion

/-! Ordinary Taylor coefficients and trilinear contractions at the readers. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {K σ V N O R U : Type} [Field K] {k : ℕ}

def Agree (k : ℕ) (P Q : MvPolynomial σ K) :=
  ∀ o : Mon σ k, coeff o.val P = coeff o.val Q

lemma Agree.refl (P : MvPolynomial σ K) : Agree k P P := fun _ => rfl

lemma Agree.trans {P Q R : MvPolynomial σ K} (h : Agree k P Q) (g : Agree k Q R) :
    Agree k P R := fun i => (h i).trans (g i)

lemma Agree.mul {A B C D : MvPolynomial σ K} (h : Agree k A B) (g : Agree k C D) :
    Agree k (A * C) (B * D) := by
  intro i
  rw [coeff_mul_apply, coeff_mul_apply]
  apply Finset.sum_congr rfl
  rintro ⟨m,n⟩ hmn
  have he : m+n = i.val := Finset.mem_antidiagonal.mp hmn
  have hd := i.le
  rw [← he, map_add] at hd
  exact congrArg₂ (· * ·) (h ⟨m,(Nat.le_add_right ..).trans hd⟩)
    (g ⟨n,(Nat.le_add_left ..).trans hd⟩)

lemma Agree.sum [Fintype V] {P Q : V → MvPolynomial σ K}
    (h : ∀ i, Agree k (P i) (Q i)) : Agree k (∑ i, P i) (∑ i, Q i) := by
  intro o
  rw [coeff_sum_apply,coeff_sum_apply]
  exact Finset.sum_congr rfl fun i _ => h i o

def lin [Fintype V] (c : V → K) (P : V → MvPolynomial σ K) :=
  ∑ v, C (c v) * P v

lemma Agree.lin [Fintype V] {P Q : V → MvPolynomial σ K}
    (h : ∀ i, Agree k (P i) (Q i)) (c : V → K) :
    Agree k (lin c P) (lin c Q) :=
  Agree.sum (fun i => (Agree.refl _).mul (h i))

lemma translate_lin [Fintype V] (x : σ → K) (c : V → K) (P : V → MvPolynomial σ K) :
    translate x (lin c P) = lin c (fun i => translate x (P i)) := by
  simp [lin]

lemma lin_lin [Fintype V] [Fintype O] (c : V → K) (d : V → O → K)
    (P : O → MvPolynomial σ K) :
    lin (fun i => ∑ v, c v * d v i) P = lin c (fun v => lin (d v) P) := by
  simp only [lin, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [map_mul,mul_assoc]

section
variable [Finite σ]

def score (m : Mon σ k → K) (P : MvPolynomial σ K) :=
  ∑ o, coeff o.val P * m o

lemma Agree.score {P Q : MvPolynomial σ K} (h : Agree k P Q) (m : Mon σ k → K) :
    score m P = score m Q := by
  unfold Consecutive.Label.score
  exact Finset.sum_congr rfl (fun o _ => congrArg (· * m o) (h o))

lemma score_monomial (m : Mon σ k → K) (a : σ →₀ ℕ) (h : a.degree ≤ k) :
    score m (monomial a 1) = m ⟨a,h⟩ := by
  unfold score
  rw [Finset.sum_eq_single ⟨a,h⟩]
  · simp
  · intro i _ hi
    rw [coeff_monomial_apply, ite_eq_right, zero_mul]
    exact fun he => hi (Mon.ext he.symm)
  · simp

/-- Pull the three independent linear forms through the ordinary
coefficient evaluation. The factors need no hypothesis on their degrees. -/
lemma score_lin [Fintype V] [Fintype R] (m : Mon σ k → K) (w : V → MvPolynomial σ K)
    (r : R → MvPolynomial σ K) (f g : V → K) (h : R → K) :
    ∑ o, ∑ v, ∑ w', ∑ i, coeff (o : Mon σ k).val (w v * w w' * r i) *
      (m o * f v * g w' * h i) =
    score m (lin f w * lin g w * lin h r) := by
  have hx (a b c : K) (u v z : MvPolynomial σ K) :
      C a * u * (C b * v) * (C c * z) = C (a*b*c) * (u * v * z) := by
    rw [map_mul,map_mul]; ring
  conv_rhs =>
    unfold score lin
    simp only [Finset.mul_sum, Finset.sum_mul, hx, coeff_sum_apply, coeff_C_mul_apply]
  apply Finset.sum_congr rfl
  intro o _
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext v; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro w' _
  apply Finset.sum_congr rfl
  intro v _
  ring

lemma score_triple [Fintype V] (m : Mon σ k → K)
    (P Q R : V → MvPolynomial σ K) (f g h : V → K) :
    score m (lin f P * lin g Q * lin h R) =
      ∑ i, ∑ j, ∑ l, score m (P i * Q j * R l) * (f i * g j * h l) := by
  have hx (a b c : K) (u v z : MvPolynomial σ K) :
      C a * u * (C b * v) * (C c * z) = C (a*b*c) * (u * v * z) := by
    rw [map_mul,map_mul]; ring
  conv_lhs =>
    unfold score lin
    simp only [Finset.sum_mul, hx, coeff_sum_apply, coeff_C_mul_apply, Finset.mul_sum]
  conv_rhs => simp only [score, Finset.sum_mul]
  conv_rhs =>
    arg 2; ext i; arg 2; ext j
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

end

end Consecutive.Label
