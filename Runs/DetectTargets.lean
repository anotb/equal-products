module

public import Runs.DetectFactor
public import Runs.RealizeTarget
public import Runs.DecodeSelector

/-!
# Reducing the integer target grid

The X coordinate alone separates all translated targets in the
certificate field. This bound only charges the weighted length of
that one side of the grid.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Realize
open OAI.NumberTheory.ABC.Split (center)

variable {σ α K : Type} [Field K] {p m L J : ℕ} {len : Entry L J → ℕ}
  {P : Params} {u : ℤ} {z : Slot len → ℤ}

/-- A signed integral label in the truncated Witt ring. -/
def castLabel (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] (z : σ → ℤ)
    (i : σ) : W p (m+1) K := z i

variable [Fact p.Prime]

theorem castLabel_decode (h : Target P u z) :
    decode (castLabel p m K z) = target p m K P.x P.y P.k P.l P.b₀ P.B₀ u := by
  change decode (Int.castRingHom (W p (m+1) K) ∘ z) = _
  rw [← map_decode,h.decode_eq]
  funext j
  simp only [Function.comp_apply, Int.coe_castRingHom, Int.cast_natCast]
  rfl

theorem castLabel_encoded (h : Target P u z) (hP : Admissible P) (hu : |u| ≤ P.k) :
    Encoded P.k P.l P.b P.n P.m P.B₀ P.Bx P.Bθ (castLabel p m K z) :=
  (h.encoded hP hu).map (Int.castRingHom (W p (m+1) K))

variable [CharP K p]

theorem castLabel_unit (h : Target P u z) (hp : 4*P.k+1 < p) :
    W.base (castLabel p m K z .unit) ≠ 0 := by
  rw [castLabel,map_intCast,h.unit,Int.cast_natCast]
  exact unit_ne K hp

theorem castLabel_point (v : σ → ℤ) (i : σ) :
    point (castLabel p m K v) i = (v i:K) := by
  rw [point, castLabel, ← W.base_apply, map_intCast]
  exact map_intCast (iterateFrobenius K p m) _

omit [Fact p.Prime] [CharP K p] in
theorem separated_one [Fintype α] (x : α → σ → K) (v : σ → ℝ) (q : σ)
    (hv : 0 ≤ v q) (h : Function.Injective (fun a => x a q)) :
    Decode.Separated x v (Fintype.card α * v q) := by
  classical
  let D := Finset.univ.image (fun a => x a q)
  have hc : D.card = Fintype.card α :=
    (Finset.card_image_of_injective _ h).trans (Finset.card_univ)
  have ht := Decode.separated_grid (x:=x) (v:=v)
    (fun _ : Unit => X q) (fun _ => D) (fun _ => v q)
    (fun _ => hv) (fun _ => Deg.X le_rfl)
    (fun _ a => by rw [eval_X]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a))
    (by intro a b hab; exact h (by simpa using congrFun hab ()))
  simpa [hc] using ht

theorem separated_target [Fintype α] (m : ℕ) (wx ω : ℝ) (hwx : 0 ≤ wx) (hP : Admissible P)
    {δ : α → ℤ} {T : α → Slot len → ℤ}
    (hT : ∀ a, Target P (δ a) (T a))
    (hd : ∀ a, |δ a| ≤ (P.k : ℤ)) (hi : Function.Injective δ) (hp : P.x+P.k < p) :
    Decode.Separated (fun a => OAI.NumberTheory.ABC.Split.center (castLabel p m K (T a)))
      (slotWeight len wx ω) (Fintype.card α * wx) := by
  refine separated_one (fun a => OAI.NumberTheory.ABC.Split.center (castLabel p m K (T a)))
    (slotWeight len wx ω) .x hwx ?_
  intro a b hab
  change point (castLabel p m K (T a)) .x = point (castLabel p m K (T b)) .x at hab
  rw [castLabel_point,castLabel_point] at hab
  have hX (j : α) : T j .x ∈ Set.Ico (0 : ℤ) p := by
    rw [(hT j).x]
    have ha := (hP.offset_bounds (hd j)).1
    exact ⟨by omega,by omega⟩
  have h := CharP.intCast_injOn_Ico K p (hX a) (hX b) hab
  rw [(hT a).x_eq hP (hd a), (hT b).x_eq hP (hd b)] at h
  exact hi (add_left_cancel h)

end Consecutive.Detect
