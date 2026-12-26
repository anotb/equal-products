module

public import Runs.WittMarks

/-!
# Available translates and the fixed-length detector
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five Six Consecutive.Elim
open scoped Polynomial

variable {p m s k z n b C₀ W₀ D e : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {dx dy : ℝ}

abbrev Indices (m : ℕ) := Finset (Bool × Fin (m+1) →₀ ℕ)
abbrev FixedIndex (k : ℕ) (S : Indices m) := ↥(wide k) × ↥S
abbrev ShortIndex (k z : ℕ) (S : Indices m) := Fin (k+z) × ↥S

def embed {S : Indices m} (hz : z ≤ k) (i : ShortIndex k z S) : FixedIndex k S :=
  (⟨i.1.val,wide_iff.mpr (by have hi := i.1.isLt; omega)⟩, i.2)

def onSix (p : ℕ) [Fact p.Prime] : WP Bool s K →ₐ[K] WP Six s K :=
  waeval (p:=p) (fun j => wx (five (coord j)))

def horizontal (j : ℤ) (i : Bool) : ℤ := if i then 0 else j

/-- A translated family in the first coordinate. -/
def fixedFamily (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Indices m)
    (f : WP Bool (m+1) K) (j : FixedIndex k S) : WP Bool (m+1) K :=
  atShift p (horizontal j.1.val) (invDeriv p j.2.val f)

theorem fixedFamily_embed {S : Indices m} (hz : z ≤ k)
    (f : WP Bool (m+1) K) (i : ShortIndex k z S) :
    fixedFamily p k S f (embed hz i) =
      atShift p (fixedShift i.1.val) (invDeriv p i.2.val f) := rfl

/-- The contact, size, identity, and reach hypotheses used for the pair
of representatives. The shifted inputs and multipliers remain in two
variables until the final substitution in the representative argument. -/
structure FixedSystem (b C₀ W₀ D e n l : ℕ) (dx dy : ℝ) (hz : z ≤ k)
    (κ : Bool → W p (m+1) K) (t : K[X]) (S : Indices m)
    (g : FixedIndex k S → WP Bool (m+1) K)
    (L : FixedIndex k S → WP Six (m+1) K)
    (R : ShortIndex k z S → WP Bool (m+1) K) (V : MvPolynomial Bool K) : Prop where
  inputs : ∀ j, TwoBounds p dx dy C₀ (g j)
  contact : ∀ j, SixContact b W₀
    (dx+2*W₀*(outer k).card) (dy+2*W₀*(positive l).card)
    (inner k) (positive l) κ (g j) (L j)
  multipliers : ∀ i, TwoBounds p (↑(n+k+z*D+D : ℕ)) (↑(z+z : ℕ)) e (R i)
  error : ∀ v : Bool → ℝ, (∀ i, 0 ≤ v i) →
    Deg v (max (↑(n-k : ℕ) * v false + z * v true)
      (n * v false + ↑(z-1 : ℕ) * v true)) V
  relation : toBases p m (atX t * X true ^ z + V) = ∑ i, R i * g (embed hz i)
  reach : ∀ {α : Type} (T : α → Six → W p (m+1) K) (δ : α → ℤ)
    (X₀ Y₀ : W p (m+1) K),
    (∀ a, -(k : ℤ) ≤ δ a ∧ δ a ≤ k) →
    (∀ a, T a (five (coord false)) = X₀ + δ a) →
    (∀ a, T a (five (coord true)) = Y₀) →
    ∀ a b i, waeval (T a) (onSix p (g (embed hz i))) ≠ 0 →
      ∃ j, waeval (T b) (onSix p (g j)) ≠ 0

end Consecutive.WittGrid
