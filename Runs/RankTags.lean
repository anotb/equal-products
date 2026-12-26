module

public import OAI.NumberTheory.Transcendence.PolyAction.Defs
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse

/-!
# Two evaluation vectors and ordinary Taylor coefficients

The matrix records the two evaluation factors together. Its two row
indices are the full ordinary Taylor order and the order used by the
probe alone.
-/

@[expose] public section

noncomputable section

namespace Consecutive.Rank

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {σ K N V : Type} [CommSemiring K]

def tags (J : ℕ) (w : V → MvPolynomial σ K) (x : N → σ → K) :
    N → Matrix (Mon σ J × Mon σ J) (V × V) K := by
  classical
  exact fun i => Matrix.of fun p q =>
    if p.2.val ≤ p.1.val then coeff (p.1.val - p.2.val) (translate (x i) (w q.1 * w q.2))
    else 0

end Consecutive.Rank
