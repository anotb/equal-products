module

public import Runs.RankPad

/-! Tag dimensions at all reductions of the target and helper labels. -/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Cost
open Consecutive.Label
open Fintype (card)
open Real (exp)
open scoped Classical

variable {σ K F N V V' I G : Type} [CommRing K] [Field F]
variable {n J d a b : ℕ} {B Ns : ℝ}

theorem map_tags {F : Type} [CommRing F] (φ : K →+* F) (w : V → MvPolynomial σ K)
    (x : I → σ → K) (J : ℕ) :
    (fun i => (tags J w x i).map φ) =
      tags J (fun v => MvPolynomial.map φ (w v)) (fun i => φ ∘ x i) := by
  funext i
  ext p q
  simp only [tags,Matrix.map_apply,Matrix.of_apply]
  split
  · rw [← coeff_map_apply,map_translate,map_mul]
  · exact map_zero φ

theorem map_grid (φ : K →+* F) (X Y : MvPolynomial σ K) :
    (fun v : Box a b => MvPolynomial.map φ (grid X Y v)) =
      grid (MvPolynomial.map φ X) (MvPolynomial.map φ Y) := by
  funext v
  simp [grid]

theorem map_keep {F : Type} [CommRing F] {O : Type} (φ : K →+* F) (h : O → Prop)
    (W : I → Matrix (O × O) (V × V) K) :
    (fun i => (keepOrders h W i).map φ) = keepOrders h (fun i => (W i).map φ) := by
  funext i
  ext p q
  by_cases hd : h p.1 <;> simp [keepOrders,hd]

section

variable [Fintype N] [Finite σ] [Fintype V]

theorem Dimensions.map {X Y : MvPolynomial σ K} {U : Finset σ}
    (hd : Dimensions N n J a b d B Ns) (φ : K →+* F) (x : N → σ → K)
    (hX : X.vars ⊆ U) (hY : Y.vars ⊆ U) (hU : U.card ≤ d) :
    TagBound (fun i => (Rank.tags J (grid (a := a) (b := b) X Y) x i).map φ) n B Ns := by
  rw [map_tags,map_grid]
  exact hd.tags _ ((vars_map ..).trans hX) ((vars_map ..).trans hY) hU

theorem Dimensions.basis {X Y : MvPolynomial σ F} {U : Finset σ}
    (hd : Dimensions N n J a b d B Ns) (x : N → σ → F)
    (hX : X.vars ⊆ U) (hY : Y.vars ⊆ U) (hU : U.card ≤ d)
    (e : V → Box a b → F) :
    TagBound (Rank.tags J (Label.extend e (grid X Y)) x) n B Ns :=
  (hd.tags x hX hY hU).extend e

omit [Fintype V] [Finite σ] in
theorem count_target (hB : 0 ≤ B) (n : ℕ) :
    (card N : ℝ) ≤ exp (102*(n*B)) * card N :=
  le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))

omit [Fintype V] [Finite σ] in
theorem count_chosen {S : Finset G} (hB : 0 ≤ B)
    (hS : (S.card : ℝ) ≤ exp (101*(n*B))) :
    (card (↥S × N) : ℝ) ≤ exp (102*(n*B)) * card N := by
  rw [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (hS.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))))
    (by positivity)

theorem chosen_basis {X Y : MvPolynomial σ F} {U : Finset σ}
    {S : Finset G} (hd : Dimensions (↥S × N) n J a b d B Ns) (x : G → N → σ → F)
    (hX : X.vars ⊆ U) (hY : Y.vars ⊆ U) (hU : U.card ≤ d)
    (e : V → Box a b → F) :
    TagBound (chosen S (fun i => tags J (Label.extend e (grid X Y)) (x i))) n B Ns :=
  hd.basis (chosen S x) hX hY hU e

theorem target_basis {X Y : MvPolynomial σ F} {U : Finset σ}
    (hd : Dimensions N n J a b d B Ns) (x : N → σ → F)
    (hX : X.vars ⊆ U) (hY : Y.vars ⊆ U) (hU : U.card ≤ d)
    (e : V → Box a b → F) (j : ℕ) :
    TagBound (keepOrders (fun o => o.val.degree ≤ j)
      (tags J (Label.extend e (grid X Y)) x)) n B Ns :=
  (hd.basis x hX hY hU e).keep _

end

end Consecutive.Rank
