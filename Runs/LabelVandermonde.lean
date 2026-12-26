module

public import Runs.LabelSupply
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import OAI.NumberTheory.Transcendence.PolyAction.Defs
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse

/-! Vandermonde interpolation for the simultaneous evaluation factors. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {K σ : Type} [Field K] {q : ℕ}

/-- The inverse Vandermonde matrix gives both the interpolating forms
and the local maps extracting the shared evaluation index. -/
def dual (c : Fin q → K) : Matrix (Fin q) (Fin q) K :=
  (Matrix.vandermonde c)⁻¹

lemma dual_left {c : Fin q → K} (hc : Function.Injective c) (i j : Fin q) :
    ∑ k, dual c i k * (c k) ^ j.val = if i = j then 1 else 0 := by
  have hu : IsUnit (Matrix.vandermonde c).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hc)
  rw [← Matrix.one_apply, ← Matrix.nonsing_inv_mul _ hu]
  rfl

lemma dual_right {c : Fin q → K} (hc : Function.Injective c) (i j : Fin q) :
    ∑ k, c i ^ k.val * dual c k j = if i = j then 1 else 0 := by
  have hu : IsUnit (Matrix.vandermonde c).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hc)
  rw [← Matrix.one_apply, ← Matrix.mul_nonsing_inv _ hu]
  rfl

def interpolant (c : Fin q → K) (z : Fin q → MvPolynomial σ K) (k : Fin q) :=
  ∑ i, z i * C (dual c i k)

lemma interpolate {c : Fin q → K} (hc : Function.Injective c)
    (z : Fin q → MvPolynomial σ K) (j : Fin q) :
    ∑ k, interpolant c z k * C (c k ^ j.val) = z j := by
  simp only [interpolant, Finset.sum_mul, mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← map_sum, dual_left hc, apply_ite, map_one, map_zero,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- One index suffices for a rectangular monomial table. -/
abbrev Box (a b : ℕ) := Fin a × Fin b

variable {a b : ℕ}

def encode (w : ℕ) (i : Box a b) : ℕ := i.1.val + w * i.2.val

def grid {K : Type} [CommSemiring K] (X Y : MvPolynomial σ K) (i : Box a b) :=
  X ^ i.1.val * Y ^ i.2.val

structure Triple {J V : Type} (w : V → MvPolynomial σ K) (d : J → V → K)
    (h : J → MvPolynomial σ K) [Fintype J] : Prop where
  expansion : ∀ v v' v'', w v * w v' * w v'' =
    ∑ j, h j * C (d j v * d j v' * d j v'')

lemma box_triple (X Y : MvPolynomial σ K)
    {c : Fin (3*a*(3*b)) → K} (hc : Function.Injective c) :
    Triple (grid (a := a) (b := b) X Y)
      (fun j i => c j ^ encode (3*a) i)
      (interpolant c (fun i => X ^ (i.val % (3*a)) * Y ^ (i.val / (3*a)))) := by
  constructor
  intro i k m
  let u := i.1.val + k.1.val + m.1.val
  let v := i.2.val + k.2.val + m.2.val
  have hu : u < 3*a := by unfold u; omega
  have hv : v < 3*b := by unfold v; omega
  have ha : 0 < 3*a := by omega
  have hw : u + 3*a*v < 3*a*(3*b) := calc
    _ < 3*a*(v+1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hv
  let l : Fin (3*a*(3*b)) := ⟨_,hw⟩
  have henc : encode (3*a) i + encode (3*a) k + encode (3*a) m = l.val := by
    change _ = u + 3*a*v
    unfold encode u v
    ring
  simp only [← pow_add, henc]
  rw [interpolate hc]
  change _ = _ ^ ((u + 3*a*v) % (3*a)) * _ ^ ((u + 3*a*v) / (3*a))
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.add_mul_div_left _ _ ha,
    Nat.div_eq_of_lt hu, zero_add]
  unfold grid u v
  simp only [pow_add]
  ring

end Consecutive.Label
