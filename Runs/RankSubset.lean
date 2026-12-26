module

public import Runs.RankSaving

/-! Restriction of a simultaneous discrepancy bound to any collection
of labels, including labels with repetitions. -/

@[expose] public section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.ABC.Cost

variable {I I' X Y K : Type} [Field K] [Fintype X] {n : ℕ}
  {lam κ B : ℝ} {Δ : I → Fin n → Matrix Y X K}

theorem split_pull (f : I' → I) (h : HasSplit lam κ B Δ) :
    HasSplit lam κ B (fun i j => Δ (f i) j) := by
  intro j
  obtain ⟨E,E',he,hl,hr⟩ := h j
  refine ⟨E ∘ f, E' ∘ f, fun i => he _,?_, fun i => hr _⟩
  have heq : vcat (E ∘ f) = (vcat E).submatrix (fun p => (f p.1,p.2)) id := rfl
  rw [heq]
  exact hl.submatrix _ _

end Consecutive.Rank
