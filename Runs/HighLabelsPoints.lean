module

public import Runs.HighLabelsFamily

/-!
# One index type for the arithmetic transport and the decoder
-/

@[expose] public section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

variable {Λ : Type} {a : Data ι} {len : Entry ι → ℕ}
  {d : ℕ} {X : Bool → ℕ} {u : Λ → Bool → ℤ} {x : Λ → Col len → ℤ}
  {h : Bool → ℕ} {θ : ℕ} {S : Finset ℕ} {s : ℕ}

def points (a : Data ι) (x : Λ → Col len → ℤ) (S : Finset ℕ) (s : ℕ) :
    Option (↥S) × Λ → Col len → ℤ
  | (none,l) => x l
  | (some ℓ,l) => a.lift (ℓ.val ^ s) (x l)

@[simp] theorem points_target (l : Λ) : points a x S s (none,l) = x l := rfl
@[simp] theorem points_helper (ℓ : ↥S) (l : Λ) :
    points a x S s (some ℓ,l) = a.lift (ℓ.val ^ s) (x l) := rfl

theorem points_mem (r : Option (↥S) × Λ) :
    points a x S s r ∈ group a x S s := by
  rcases r with ⟨_|ℓ,l⟩
  · exact Or.inl ⟨l,rfl⟩
  · exact Or.inr ⟨ℓ.val,ℓ.property,l,rfl⟩

theorem points_range :
    Set.range (points a x S s) = group a x S s := by
  ext z
  constructor
  · rintro ⟨r,rfl⟩
    exact points_mem _
  · rintro (⟨l,rfl⟩|⟨ℓ,hℓ,l,rfl⟩)
    · exact ⟨(none,l),rfl⟩
    · exact ⟨(some ⟨ℓ,hℓ⟩,l),rfl⟩

def prime (S : Finset ℕ) : Option (↥S) → ℕ
  | none => 1
  | some ℓ => ℓ.val

theorem prime_mem (i : Option (↥S)) (hi : i ≠ none) : prime S i ∈ S := by
  cases i with
  | none => exact (hi rfl).elim
  | some ℓ => exact ℓ.property

theorem Family.point_congr (F : Family a len d X u θ x)
    (hP : ∀ ℓ ∈ S, ℓ.Prime ∧ ¬ ℓ ∣ d)
    (i : Option (↥S)) (hi : i ≠ none) (l : Λ) (j : Col len) :
    (prime S i : ℤ)^s ∣ points a x S s (none,l) j - points a x S s (i,l) j := by
  cases i with
  | none => exact (hi rfl).elim
  | some ℓ =>
    obtain ⟨hp,hd⟩ := hP ℓ.val ℓ.property
    rw [← Int.natCast_pow]
    exact Int.modEq_iff_dvd.mp (F.lift_congr hp hd s l j).symm

end Consecutive.HighLabels
