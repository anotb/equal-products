module

public import Runs.RealizeSchema

/-!
# Compatibility of the table and the raw labels with specialization
-/

@[expose] public section
noncomputable section

namespace Consecutive.Realize

open Consecutive.WittGrid

variable {L J k l b n m B₀ Bx Bθ : ℕ}
  {len : Entry L J → ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem map_block (f : R →+* S) (I : Finset ℤ) (x : R) :
    f (block I x) = block I (f x) := by
  simp only [block, map_prod, map_add, map_intCast]

theorem map_rising (f : R →+* S) (j : ℕ) (x : R) :
    f ((ascPochhammer R j).eval x) = (ascPochhammer S j).eval (f x) := by
  rw [← Polynomial.eval_map_apply, ascPochhammer_map]

theorem Equations.map {z : Six → R} {θ tx : R} {r q A : Cell L J → R}
    (h : Equations k l b n m B₀ Bx Bθ z θ r q tx A) (f : R →+* S) :
    Equations k l b n m B₀ Bx Bθ (f ∘ z) (f θ) (f ∘ r) (f ∘ q) (f tx) (f ∘ A) := by
  constructor
  · simpa only [Function.comp_apply, map_mul, map_natCast, map_block] using congrArg f h.centerX
  · simpa only [Function.comp_apply, map_mul, map_block] using congrArg f h.centerY
  · simpa only [Function.comp_apply, map_mul, map_natCast, map_rising, map_add, map_one]
      using congrArg f h.tX
  · intro i
    simpa only [Function.comp_apply, map_mul, map_natCast, map_rising, apply_ite f, map_one]
      using congrArg f (h.blockX i)
  · intro i
    simpa only [Function.comp_apply, map_mul, map_pow, map_add] using congrArg f (h.table i)

theorem map_unpack (f : R →+* S) (z : Slot len → R) (e : Entry L J) :
    f (unpack z e) = unpack (f ∘ z) e := map_read _ _ _

theorem map_six (f : R →+* S) (x u : R) (v : Entry L J → R) :
    f ∘ six x u v = six (f x) (f u) (f ∘ v) := by
  funext i
  cases i with
  | unit => rfl
  | five i =>
    cases i with
    | coord j => cases j <;> rfl
    | common => rfl
    | aux j => cases j <;> rfl

theorem map_decode (f : R →+* S) (z : Slot len → R) :
    f ∘ decode z = decode (f ∘ z) := by
  unfold decode
  rw [map_six]
  exact congrArg (six _ _) (funext (map_unpack f z))

/-- The raw label satisfies both center equations and the full division table. -/
def Encoded (k l b n m B₀ Bx Bθ : ℕ) (z : Slot len → R) : Prop :=
  ∃ (tx : R) (A : Cell L J → R),
    Equations k l b n m B₀ Bx Bθ (decode z) (z .radix)
      (fun i => unpack z (.rem i)) (fun i => unpack z (.quo i)) tx A

theorem Encoded.map {z : Slot len → R} (h : Encoded k l b n m B₀ Bx Bθ z) (f : R →+* S) :
    Encoded k l b n m B₀ Bx Bθ (f ∘ z) := by
  obtain ⟨tx, A, he⟩ := h
  have hm := he.map f
  rw [map_decode] at hm
  refine ⟨f tx, f ∘ A, ?_⟩
  simpa only [Function.comp_def, map_unpack] using hm

/-- Reassemble the raw coordinates from digit strings. -/
def pack (x u θ : R) (w : ∀ e, Fin (len e) → R) : Slot len → R
  | .x => x
  | .unit => u
  | .radix => θ
  | .digit e i => w e i

theorem unpack_pack {x u θ : R} {w : ∀ e, Fin (len e) → R}
    {v : Entry L J → R} (h : ∀ e, read θ (w e) = v e) :
    unpack (pack x u θ w) = v := funext h

theorem encoded_pack {x u θ tx : R} {A : Cell L J → R}
    {w : ∀ e, Fin (len e) → R} {v : Entry L J → R}
    (hw : ∀ e, read θ (w e) = v e)
    (he : Equations k l b n m B₀ Bx Bθ (six x u v) θ
      (fun i => v (.rem i)) (fun i => v (.quo i)) tx A) :
    Encoded k l b n m B₀ Bx Bθ (pack x u θ w) := by
  refine ⟨tx, A, ?_⟩
  rw [decode, unpack_pack hw]
  exact he

end Consecutive.Realize
