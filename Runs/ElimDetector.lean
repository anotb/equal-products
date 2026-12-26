module

public import Runs.ElimCard

/-!
# Sequence-to-detector theorem for two growing lengths

The choice of slot count, degrees, direction fractions and table sizes
precedes both the precision and the sequence index.
-/

public section
namespace Consecutive.Final.PairShape
open Real Filter Elim

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ} {γ : ℝ}

/-- One set of fixed constants works for every sufficiently small digit
weight, every admissible tilt and all sufficiently late points. -/
theorem detector (h : PairShape x k y l M) (hnc : NoCancellation x y)
    (hγ : 0 < γ) (hbig : BigGCD x k y l M γ) :
    ∃ (U : ℝ) (P : Plan U γ), ∀ ω : ℝ, 0 < ω → ω ≤ P.precision →
      ∀ ε : ℝ, 0 < ε → ∀ E : ℕ → ℝ, (∀ᶠ n in atTop, ε*M n ≤ E n ∧ E n ≤ M n) →
        ∀ᶠ n in atTop,
          Plan.Frame P (x n) (k n) (y n) (l n) (M n) ω (E n) ∧
          ∃ z, P.Labels (x n) (k n) (y n) (l n) (M n) ω z := by
  obtain ⟨U,hU,hsize⟩ := h.size
  obtain ⟨P⟩ := Plan.exists_plan hU hγ
  refine ⟨U,P,?_⟩
  intro ω hω hω' ε hε E hE
  filter_upwards [h.eventual_frame hnc hbig P hsize hω hω' hε hE] with n hn
  exact ⟨hn,hn.exists_labels⟩

end Consecutive.Final.PairShape
