module

public import Runs.PriceIntegral

/-! Local congruences for the two masked tensor stacks. The column
map is arbitrary on Taylor orders, diagonal on the target and
transport indices, and acts nowhere except at the site M. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open Consecutive.Label Consecutive.Rank
open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Classical

namespace Integral

variable {K N X O α U δ H : Type} {n : ℕ} [Field K] [NumberField K]

def blockColumns [DecidableEq N] [DecidableEq X]
    (A : N → O → O → K) : Col N X O → Col N X O → K
  | (i,x,o),(j,y,v) => if i = j ∧ x = y then A i o v else 0

def applyCols [Fintype O] (A : N → O → O → K) (Z : Probe N O U H K) :
    Probe N O U H K := fun i o u v h => ∑ j, Z i j u v h * A i o j

omit [NumberField K] in
theorem block_columns [Fintype N] [Fintype X] [Fintype O] [DecidableEq N] [DecidableEq X]
    (m : X → α) (l : X → δ) (R : N → Fin n → Matrix X X K)
    (Z : Probe N O U H K) (A : N → O → O → K) :
    columns (blockColumns A) (block m l R Z) = block m l R (applyCols A Z) := by
  funext ⟨⟨i,y,o⟩,⟨a,x,u,v,e⟩,r⟩
  rw [columns, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem y (Finset.mem_univ y)]
    · simp only [block, group, applyCols, blockColumns, ↓reduceIte, and_self]
      split
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
      · simp
    · intro z _ hz
      simp [blockColumns, hz.symm]
  · intro j _ hj
    simp [blockColumns, hj.symm]

theorem product_congr (w : FinPlace K) (r : ℤ)
    (R T : Fin n → Matrix X X (𝓞 K))
    (h : ∀ j x y, w.abv ((R j x y : K) - T j x y) ≤ w.abv r)
    (x y : Channels n X) :
    w.abv (((piKronecker R x y : 𝓞 K) : K) - ((piKronecker T x y : 𝓞 K) : K)) ≤ w.abv r := by
  let f (j : Fin n) : K := R j (x j) (y j)
  let g (j : Fin n) : K := T j (x j) (y j)
  have hr : w.abv r ≤ 1 := by
    simpa using w.abv_le_one (r : 𝓞 K)
  have hy := tpow_congr w (T := f) (V := g) (w.abv.nonneg _) hr
    (fun j => w.abv_le_one _) (fun j => h j _ _) n id
  simpa only [piKronecker_apply, map_prod, tpow_apply, f, g, id_eq] using hy

theorem transfer_columns [Fintype N] [Fintype X] [Fintype O] [DecidableEq N] [DecidableEq X]
    (w : FinPlace K) (r : ℤ) (m : X → α) (l : X → δ)
    (R T : N → Fin n → Matrix X X (𝓞 K)) (Z Y : Probe N O U H (𝓞 K))
    (A : N → O → O → K)
    (hR : ∀ i j x y, w.abv ((R i j x y : K) - T i j x y) ≤ w.abv r)
    (hZ : ∀ i o u v h, w.abv ((Z i o u v h : K) -
      applyCols A (probeMap (algebraMap _ K) Y) i o u v h) ≤ w.abv r) :
    ∀ t, w.abv (((block m l R Z t : 𝓞 K) : K) -
      columns (blockColumns A) (algebraMap _ K ∘ block m l T Y) t) ≤ w.abv r := by
  rw [block_map, block_columns]
  rintro ⟨⟨i,y,o⟩,⟨a,x,u,v,e⟩,h⟩
  simp only [block, group]
  split
  · let J : K := applyCols A (probeMap (algebraMap _ K) Y) i o u v h
    have hT : piKronecker (fun j => (T i j).map (algebraMap _ K)) y x =
        ((piKronecker (T i) y x : 𝓞 K) : K) := by simp [piKronecker_apply, map_prod]
    rw [hT]
    let p : K := (piKronecker (R i) y x : 𝓞 K)
    let q : K := (piKronecker (T i) y x : 𝓞 K)
    let z : K := Z i o u v h
    change w.abv (p*z - q*J) ≤ _
    rw [show p*z - q*J = (p-q)*z + q*(z-J) by ring]
    have hu : IsNonarchimedean w.abv := Place.isNonarchimedean (.fin w) (by simp)
    refine (hu _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_right (w.abv.nonneg _) (w.abv_le_one _)).trans
        (product_congr w r (R i) (T i) (hR i) y x)
    · rw [map_mul]
      exact (mul_le_of_le_one_left (w.abv.nonneg _) (w.abv_le_one _)).trans (hZ i o u v h)
  · simp [w.abv.nonneg]

end Integral

end Consecutive.Price
