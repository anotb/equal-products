module

public import Runs.WittUniform

/-!
# The paired detector on a rectangle of available shifts
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five

variable {p m s k l D E b C₀ W₀ e : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {dx dy rx ry : ℝ} {ι : Type} [Fintype ι] {o : ι → Bool → ℤ}
  {S : Indices m} {f : WP Bool (m+1) K}

abbrev MovingIndex (k l : ℕ) (S : Indices m) := (↥(wide k) × ↥(wide l)) × ↥S

def bounded (k l : ℕ) (o : ι → Bool → ℤ) : Prop :=
  ∀ i, |o i false| ≤ 4 * (k:ℤ) ∧ |o i true| ≤ 4 * (l:ℤ)

def movingEmbed (h : bounded k l o) (i : ι × ↥S) : MovingIndex k l S :=
  ((⟨o i.1 false,wide_iff.mpr (by have := abs_le.mp (h i.1).1; omega)⟩,
    ⟨o i.1 true,wide_iff.mpr (by have := abs_le.mp (h i.1).2; omega)⟩), i.2)

def onFive (p : ℕ) [Fact p.Prime] : WP Bool s K →ₐ[K] WP Five s K :=
  waeval (p:=p) (fun j => wx (coord j))

def pairShift (u v : ℤ) (i : Bool) : ℤ := if i then v else u

def movingFamily (p : ℕ) [Fact p.Prime] (k l : ℕ) (S : Indices m)
    (f : WP Bool (m+1) K) (j : MovingIndex k l S) : WP Bool (m+1) K :=
  atShift p (pairShift j.1.1.val j.1.2.val) (invDeriv p j.2.val f)

omit [Fintype ι] in
theorem movingFamily_embed (h : bounded k l o) (f : WP Bool (m+1) K) (i : ι × ↥S) :
    movingFamily p k l S f (movingEmbed h i) =
      atShift p (o i.1) (invDeriv p i.2.val f) := by
  have hr : pairShift (o i.1 false) (o i.1 true) = o i.1 := by
    funext j; cases j <;> rfl
  simp only [movingFamily,movingEmbed,hr]

theorem onFive_eval (T : Five → W p (m+1) K) (g : WP Bool (m+1) K) :
    waeval T (onFive p g) = waeval (fun i => T (coord i)) g := by
  simp [onFive,algHom_waeval]

omit [Fintype ι] in
theorem moving_reach (h : bounded k l o) (f : WP Bool (m+1) K)
    {α : Type} (T : α → Five → W p (m+1) K) (δ : α → Bool → ℤ)
    (z : Bool → W p (m+1) K)
    (hd : ∀ a, |δ a false| ≤ (k:ℤ) ∧ |δ a true| ≤ (l:ℤ))
    (hx : ∀ a j, T a (coord j) = z j + δ a j)
    (a b : α) (i : ι × ↥S)
    (hn : waeval (T a) (onFive p (movingFamily p k l S f (movingEmbed h i))) ≠ 0) :
    ∃ j, waeval (T b) (onFive p (movingFamily p k l S f j)) ≠ 0 := by
  let r : Bool → ℤ := fun j => o i.1 j + δ a j - δ b j
  have h₁ : r false ∈ wide k := by
    have ha := abs_le.mp (hd a).1
    have hb := abs_le.mp (hd b).1
    have hi := abs_le.mp (h i.1).1
    rw [wide_iff]
    unfold r
    omega
  have h₂ : r true ∈ wide l := by
    have ha := abs_le.mp (hd a).2
    have hb := abs_le.mp (hd b).2
    have hi := abs_le.mp (h i.1).2
    rw [wide_iff]
    unfold r
    omega
  refine ⟨((⟨r false,h₁⟩,⟨r true,h₂⟩),i.2), ?_⟩
  rw [onFive_eval, movingFamily_embed, atShift, waeval_shift_self] at hn
  rw [onFive_eval, movingFamily, atShift, waeval_shift_self]
  apply ne_of_eq_of_ne _ hn
  apply waeval_congr
  intro j
  cases j <;> simp [pairShift,hx,r] <;> ring

structure MovingSystem (b C₀ W₀ e : ℕ) (dx dy rx ry : ℝ) (h : bounded k l o)
    (F V : MvPolynomial Bool K) (S : Indices m)
    (g : MovingIndex k l S → WP Bool (m+1) K)
    (L : MovingIndex k l S → WP Five (m+1) K)
    (R : ι × ↥S → WP Bool (m+1) K) : Prop where
  inputs : ∀ j, TwoBounds p dx dy C₀ (g j)
  contact : ∀ j, Centered (p:=p) b W₀
    (dx+2*W₀*(outer k).card) (dy+2*W₀*(outer l).card)
    (inner k) (inner l) (g j) (L j)
  multipliers : ∀ i, TwoBounds p rx ry e (R i)
  relation : toBases p m (F + V) = ∑ i, R i * g (movingEmbed h i)
  reach : ∀ {α : Type} (T : α → Five → W p (m+1) K) (δ : α → Bool → ℤ)
    (z : Bool → W p (m+1) K),
    (∀ a, |δ a false| ≤ (k:ℤ) ∧ |δ a true| ≤ (l:ℤ)) →
    (∀ a j, T a (coord j) = z j + δ a j) →
    ∀ a b i, waeval (T a) (onFive p (g (movingEmbed h i))) ≠ 0 →
      ∃ j, waeval (T b) (onFive p (g j)) ≠ 0

theorem Packet.moving_system [CharP K p] {B F V : MvPolynomial Bool K}
    (h : Packet p b C₀ W₀ D E e dx dy (outer k) (outer l) f B)
    (ho : bounded k l o)
    {R : ι × ↥S → WP Bool (m+1) K}
    (hS : ∀ a ∈ S, admissible p a)
    (hR : ∀ i, TwoBounds p rx ry e (R i))
    (he : toBases p m (F+V) = ∑ i, R i * atShift p (o i.1) (invDeriv p i.2.val f)) :
    ∃ g L, MovingSystem (p:=p) b C₀ W₀ e dx dy rx ry ho F V S g L R := by
  let G := movingFamily p k l S f
  have hG (j : MovingIndex k l S) :
      TwoBounds p dx dy C₀ (G j) ∧
      ∃ L, Centered (p:=p) b W₀ (dx+2*W₀*(outer k).card) (dy+2*W₀*(outer l).card)
        (inner k) (inner l) (G j) L :=
    h.centered (pairShift j.1.1.val j.1.2.val)
      (inner_cover j.1.1.property) (inner_cover j.1.2.property)
      j.2.val (hS j.2.val j.2.property)
  choose L hL using fun j => (hG j).2
  refine ⟨G,L,fun j => (hG j).1,hL,hR,?_,?_⟩
  · simpa only [G,movingFamily_embed] using he
  · exact fun T δ z => moving_reach ho f T δ z

end Consecutive.WittGrid
