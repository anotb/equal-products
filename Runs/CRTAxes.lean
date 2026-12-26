module

public import Runs.CRTRank

/-!
# Separation by the same two axes in every usable characteristic

A prime larger than both coordinate diameters preserves the separating
polynomials. Applied to the first block, this proves the independence
of the integer helper differences without excluding the prime divisors
of a large determinant.
-/

@[expose] public section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ : Type} {w : σ → ℝ} {z z' : σ → ℤ} {m : σ →₀ ℕ}
variable {L H d e : ℝ} {j T J : ℕ}
variable {Λ V : Type} {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}
variable {x y : Λ → σ → ℤ} {tag : V → MvPolynomial σ ℤ} {B : ℤ}
variable {b : ℝ} {ℓ : ℕ}
variable {axis : Bool → σ} {S : Bool → Finset ℤ} {Γ g c ρ : ℝ}

structure Axes (x : Λ → σ → ℤ) (axis : Bool → σ) (S : Bool → Finset ℤ) : Prop where
  range : ∀ l i, x l (axis i) ∈ S i
  unique : Function.Injective (fun l i => x l (axis i))

def spanCost (w : σ → ℝ) (axis : Bool → σ) (S : Bool → Finset ℤ) :=
  (S false).card * w (axis false) + (S true).card * w (axis true)

def Small (S : Bool → Finset ℤ) (ℓ : ℕ) : Prop :=
  ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, (a-b).natAbs < ℓ

theorem Axes.separated (hx : Axes x axis S) (hw : ∀ i, 0 ≤ w i)
    (K : Type) [Field K] (hi : ∀ i, Set.InjOn (Int.cast : ℤ → K) ↑(S i)) :
    Separated (fun l => Int.castRingHom K ∘ x l) w (spanCost w axis S) := by
  classical
  let q := Int.castRingHom K
  let A := fun i => (S i).image q
  let h := fun i => w (axis i)
  have hu : Function.Injective (fun l i => eval (q ∘ x l) (X (axis i))) := by
    intro l l' he
    apply hx.unique
    funext i
    apply hi i (hx.range l i) (hx.range l' i)
    simpa [q] using congrFun he i
  have he := separated_grid (x := fun l => q ∘ x l) (fun i => X (axis i)) A h
    (fun i => hw _) (fun i => Deg.X le_rfl) (by
      intro i l
      rw [eval_X]
      exact Finset.mem_image_of_mem _ (hx.range l i)) hu
  refine he.mono ?_
  rw [Fintype.sum_bool, add_comm]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (hw _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (hw _))

theorem Small.inj (h : Small S ℓ) (i : Bool) : Set.InjOn (Int.cast : ℤ → ZMod ℓ) ↑(S i) := by
  intro a ha b hb hab
  have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff a b ℓ).mp hab)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by simpa using h i b hb a ha))).symm

theorem Axes.characteristic_zero (hx : Axes x axis S) (hw : ∀ i, 0 ≤ w i)
    (K : Type) [Field K] [CharZero K] :
    Separated (fun l => Int.castRingHom K ∘ x l) w (spanCost w axis S) :=
  hx.separated hw K (fun _ => Int.cast_injective.injOn)

theorem Axes.residue [Fact ℓ.Prime] (hx : Axes x axis S) (hw : ∀ i, 0 ≤ w i)
    (hs : Small S ℓ) :
    Separated (fun l => Int.castRingHom (ZMod ℓ) ∘ x l) w (spanCost w axis S) :=
  hx.separated hw _ hs.inj

theorem covers_order {J j : ℕ} (hb : 0 ≤ b) (hj : j ≤ J)
    {I : Finset (σ →₀ ℕ)} (hc : Covers I w (selectorCost b J)) :
    Covers I w (selectorCost b j) := by
  apply hc.mono
  unfold selectorCost
  gcongr

variable [DecidableEq σ] [DecidableEq Λ] [Finite σ] (hw : ∀ i, 0 < w i)

theorem Axes.full_rank (hx : Axes x axis S) (hu : ∀ i, w i ≤ 1)
    (hs : spanCost w axis S ≤ b) (hp : Plan Γ g c b ρ)
    (hT : 1 ≤ ρ*T) (hJ : J = ⌊ρ*T⌋₊) (hj : j ≤ J)
    (hf : ∀ l, eval (x l) f ≠ 0) (K : Type) [Field K] [CharZero K] :
    ∃ W : Matrix (Bool × Λ × Mon σ j) (Row (sets hw Γ g c T)) K,
      W * (full j (sets hw Γ g c T) (factor f T J) x).map (Int.castRingHom K) = 1 :=
  target_inverse K ((hx.characteristic_zero (fun i => (hw i).le) K).mono hs) hu
    (fun i => covers_order hp.sep_nn hj (hp.select hw hT hJ i)) hf T J

theorem Axes.difference_rank [Fintype Λ] [Fintype σ] [Fact ℓ.Prime]
    (hx : Axes x axis S) (hu : ∀ i, w i ≤ 1) (hs : spanCost w axis S ≤ b)
    (hp : Plan Γ g c b ρ) (hT : 1 ≤ ρ*T) (hJ : J = ⌊ρ*T⌋₊) (hj : j ≤ J)
    (hsℓ : Small S ℓ) (hxy : ∀ l i, x l i ≡ y l i [ZMOD ℓ])
    (f : MvPolynomial σ ℤ) (K : Type) [Field K] [CharZero K] :
    ∃ W : Matrix (Λ × Mon σ j) (Row (sets hw Γ g c T)) K,
      W * (difference j (sets hw Γ g c T) (factor f T J) y).map (Int.castRingHom K) = 1 :=
  helper_difference_inverse hxy ((hx.residue (fun i => (hw i).le) hsℓ).mono hs) hu
    (covers_order hp.sep_nn hj (hp.select hw hT hJ false)) f T J K

end Consecutive.IntegerProbe
