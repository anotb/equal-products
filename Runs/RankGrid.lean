module

public import Runs.RankTagImage

/-!
# Tag spaces for the two families of intervals

A tag polynomial can be any linear combination of the grid monomials.
The coefficients need not form a nonsingular change of basis for this
direction of the proof. This permits a separate reduction for each
certificate prime.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.Label
open Fintype (card)
open Real (exp)

variable {σ K N V V' : Type} [Field K] {n J a b d : ℕ} {B Ns : ℝ}

/-- The polynomial data entering the rank calculation. -/
structure Family (w : V → MvPolynomial σ K) (a b d : ℕ) where
  X : MvPolynomial σ K
  Y : MvPolynomial σ K
  active : Finset σ
  hx : X.vars ⊆ active
  hy : Y.vars ⊆ active
  dim : active.card ≤ d
  e : V → Box a b → K
  eq : w = Label.extend e (grid X Y)

variable {w : V → MvPolynomial σ K}

def Family.extended {X Y : MvPolynomial σ K} {S : Finset σ}
    (hx : X.vars ⊆ S) (hy : Y.vars ⊆ S) (h : S.card ≤ d)
    (e : V → Box a b → K) :
    Family (Label.extend e (grid X Y)) a b d :=
  ⟨X,Y,S,hx,hy,h,e,rfl⟩

def Family.powers {X Y : MvPolynomial σ K} {S : Finset σ}
    (hx : X.vars ⊆ S) (hy : Y.vars ⊆ S) (h : S.card ≤ d) :
    Family (grid (a := a) (b := b) X Y) a b d := by
  refine ⟨X,Y,S,hx,hy,h,(fun i k => if k = i then 1 else 0),?_⟩
  funext v
  simp [Label.extend,apply_ite]

/-- A one-coordinate vector is a rectangle of height one. -/
def Family.one {X : MvPolynomial σ K} {S : Finset σ} (hx : X.vars ⊆ S)
    (h : S.card ≤ 1) (e : V → Fin a → K)
    (eqn : ∀ i, w i = ∑ t, C (e i t) * X ^ t.val) : Family w a 1 1 := by
  refine ⟨X,C 0,S,hx,by simp,h,(fun i t => e i t.1),?_⟩
  funext i
  rw [eqn]
  simp [Label.extend,grid,Fintype.sum_prod_type]

def Family.change [Fintype V] (W : Family w a b d) (f : V' → V → K) :
    Family (Label.extend f w) a b d := by
  refine ⟨W.X,W.Y,W.active,W.hx,W.hy,W.dim,
    (fun i t => ∑ j, f i j * W.e j t),?_⟩
  funext i
  have eqn (j : V) : w j = ∑ k, C (W.e j k) * grid W.X W.Y k := congrFun W.eq j
  unfold Label.extend
  simp only [eqn,Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,mul_assoc]

def Family.map {L : Type} [Field L] (W : Family w a b d) (φ : K →+* L) :
    Family (fun v => MvPolynomial.map φ (w v)) a b d := by
  refine ⟨MvPolynomial.map φ W.X,MvPolynomial.map φ W.Y, W.active,
    (vars_map ..).trans W.hx,(vars_map ..).trans W.hy,W.dim,fun v t => φ (W.e v t),?_⟩
  funext i
  rw [congrFun W.eq i]
  simp [Label.extend,grid]

theorem Family.bound [Fintype N] [Fintype V] [Finite σ] (W : Family w a b d)
    (hd : Dimensions N n J a b d B Ns) (x : N → σ → K) :
    TagBound (tags J w x) n B Ns := by
  rw [W.eq]
  exact hd.basis x W.hx W.hy W.dim W.e

/-- Dimensions remain sufficient for every small stack of groups. -/
def Uniform (N : Type) [Fintype N] (n J a b d : ℕ) (B Ns : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I], (card I : ℝ) ≤ exp (102*(n*B))*card N →
    Dimensions I n J a b d B Ns

variable [Fintype N]

theorem Uniform.pair {k l j : ℕ} [Nonempty N] (h : k*l = card N)
    (hJ : J+1 ≤ 2*(j+1)) :
    Uniform N n J (k*(j+1)) (l*(j+1)) 2 B ((card N:ℝ)*(j/12+1:ℕ)^2) :=
  fun _ _ hc => pair_dims (by exact_mod_cast Fintype.card_pos) hc
    (by exact_mod_cast h) hJ

theorem Uniform.fixed {j : ℕ} [Nonempty N] (hJ : J+1 ≤ 2*(j+1)) :
    Uniform N n J (card N*(j+1)) 1 1 B ((card N:ℝ)*(j/6+1:ℕ)) :=
  fun _ _ hc => fixed_dims Fintype.card_pos hc hJ

end Consecutive.Rank
