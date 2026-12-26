module

public import Runs.LabelRates

/-! Geometry assumptions on the label coordinates, independent of all
tensor, packet and residue constructions. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.IntegerProxy OAI.NumberTheory.ABC.Witt

variable {σ Z K N : Type} {P : ProbeParameters} [Field K]
  {m n : ℕ} {v : σ → ℝ} {x : N → σ → K}

/-- A subset of a two-coordinate grid. -/
structure Pair.Panel (p : Pair σ Z) (x : N → σ → K) (m n : ℕ) : Prop where
  support : ∃ d f : Finset K, (∀ t, x t p.i ∈ d) ∧ (∀ t, x t p.j ∈ f) ∧
    d.card ≤ m ∧ f.card ≤ n
  inj : Function.Injective (fun t => (x t p.i,x t p.j))

/-- A grid with only one moving coordinate. -/
structure Axis.Panel (p : Axis σ Z) (x : N → σ → K) (m : ℕ) : Prop where
  support : ∃ d : Finset K, (∀ t, x t p.i ∈ d) ∧ d.card ≤ m
  inj : Function.Injective (fun t => x t p.i)

omit [Field K] in
lemma Axis.Panel.of_inj [Fintype N] {p : Axis σ Z}
    (h : Function.Injective (fun t => x t p.i)) :
    p.Panel x (Fintype.card N) :=
  ⟨⟨Finset.univ.image (fun t => x t p.i),
      fun t => Finset.mem_image_of_mem _ (Finset.mem_univ t),
      Finset.card_image_le.trans_eq Finset.card_univ⟩,h⟩

lemma Axis.Panel.separated {p : Axis σ Z} (h : p.Panel x m)
    (hv : ∀ i, 0 < v i) : Decode.Separated x v (m*v p.i) := by
  obtain ⟨d,hd,hm⟩ := h.support
  have hx := Decode.separated_grid (x := x) (v := v)
    (fun _ : Unit => X p.i) (fun _ => d) (fun _ => v p.i) (fun _ => (hv _).le)
    (fun _ => Deg.X le_rfl) (fun _ t => by simpa using hd t)
    (fun t u he => h.inj (by simpa using congrFun he ()))
  apply hx.mono
  simp only [Fintype.sum_unique]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (hv _).le

lemma Pair.Panel.separated {p : Pair σ Z} (h : p.Panel x m n)
    (hv : ∀ i, 0 < v i) : Decode.Separated x v (m*v p.i + n*v p.j) := by
  obtain ⟨d,f,hd,hf,hm,hn⟩ := h.support
  let z (b : Bool) := if b then p.i else p.j
  let s (b : Bool) := if b then d else f
  have hx := Decode.separated_grid (x := x) (v := v)
    (fun b => X (z b)) s (fun b => v (z b)) (fun _ => (hv _).le)
    (fun _ => Deg.X le_rfl) (fun b t => by
      cases b <;> simp [s,z,hf,hd]) (fun t u he => h.inj
        (Prod.ext (by simpa [z] using congrFun he true) (by simpa [z] using congrFun he false)))
  apply hx.mono
  simp only [Fintype.sum_bool,s,z,Bool.false_eq_true,ite_false,ite_true]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (hv _).le)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (hv _).le)

omit [Field K] in
lemma Pair.Panel.of_grid {p : Pair σ Z}
    (a : N → Fin m) (b : N → Fin n) (u : Fin m → K) (w : Fin n → K)
    (hinj : Function.Injective (fun t => (a t,b t)))
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hi : ∀ t, x t p.i = u (a t)) (hj : ∀ t, x t p.j = w (b t)) :
    p.Panel x m n := by
  refine ⟨⟨Finset.univ.image u, Finset.univ.image w, ?_, ?_,
    Finset.card_image_le.trans_eq (by simp),Finset.card_image_le.trans_eq (by simp)⟩,?_⟩
  · intro t
    rw [hi]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro t
    rw [hj]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro t s he
    simp only [hi,hj,Prod.mk.injEq,hu.eq_iff,hw.eq_iff] at he
    exact hinj (Prod.ext he.1 he.2)

lemma Pair.Panel.translated {p : Pair σ Z} [CharZero K] (X Y : K)
    (a : N → Fin m) (b : N → Fin n)
    (hinj : Function.Injective (fun t => (a t,b t)))
    (hi : ∀ t, x t p.i = X + (a t).val) (hj : ∀ t, x t p.j = Y + (b t).val) :
    p.Panel x m n := by
  apply of_grid a b (fun z => X + z.val) (fun z => Y + z.val) hinj _ _ hi hj
  all_goals exact fun _ _ he => Fin.ext (Nat.cast_injective (add_left_cancel he))

end Consecutive.Label
