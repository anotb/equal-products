module

public import Runs.HighLabelsFamily

/-!
# Separation and full rank on every admissible target or helper group
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

open OAI.NumberTheory.Transcendence.PolyAction
open IntegerProbe Decode OAI.NumberTheory.ABC.Split

variable {Λ : Type} {a : Data ι} {len : Entry ι → ℕ}
  {d : ℕ} {X : Bool → ℕ} {u : Λ → Bool → ℤ} {x : Λ → Col len → ℤ}
  {h : Bool → ℕ} {θ : ℕ}
  {w : Col len → ℝ} {j T J p ℓ s m : ℕ} {b Γ g C ρ : ℝ}

namespace Family

variable (F : Family a len d X u θ x)
  (hu : Function.Injective u) (hb : ∀ l i, |u l i| ≤ (h i : ℤ))
  (hw : ∀ i, 0 < w i) (hw' : ∀ i, w i ≤ 1) (hs : spanCost w axis (boxes X h) ≤ b)
  (pl : Plan Γ g C b ρ) (hT : 1 ≤ ρ*T) (hJ : J = ⌊ρ*T⌋₊) (hj : j ≤ J)
include F hu hb hw hs

theorem separated [Fact p.Prime] (hp : ∀ i, 2*h i < p) (m : ℕ) :
    Separated (fun l => center (witt p m (ZMod p) (x l))) w b := by
  have hh := ((F.axes hu hb).residue (fun i => (hw i).le) (boxes_small hp)).mono hs
  convert hh using 1
  ext l i
  exact congrFun (base_witt (m:=m) (p:=p) (K:=ZMod p) (x l)) i

include hw' pl hT hJ hj

theorem target_rank [DecidableEq ι] [DecidableEq Λ] [Fintype ι]
    (hd : 0 < d) (ht : ∀ l, eval (node X u l) a.t ≠ 0) (K : Type) [Field K] [CharZero K] :
    ∃ W : Matrix (Bool × Λ × Mon (Col len) j) (Row (sets hw Γ g C T)) K,
      W * (full j (sets hw Γ g C T) (factor (mZero len a.b a.t) T J) x).map
        (Int.castRingHom K) = 1 :=
  (F.axes hu hb).full_rank hw hw' hs pl hT hJ hj (F.hit hd ht) K

theorem helper_rank [DecidableEq ι] [DecidableEq Λ] [Fintype Λ] [Fintype ι] [Fact ℓ.Prime]
    (hl : ∀ i, 2*h i < ℓ) (hd : ¬ ℓ ∣ d) (hs' : 0 < s)
    (K : Type) [Field K] [CharZero K] :
    ∃ W : Matrix (Λ × Mon (Col len) j) (Row (sets hw Γ g C T)) K,
      W * (difference j (sets hw Γ g C T) (factor (mZero len a.b a.t) T J)
        (fun l => a.lift (ℓ^s) (x l))).map (Int.castRingHom K) = 1 :=
  (F.axes hu hb).difference_rank hw hw' hs pl hT hJ hj (boxes_small hl)
    (F.lift_congr_one Fact.out hd hs') _ K

end Family

end Consecutive.HighLabels
