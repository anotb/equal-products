module

public import Runs.FinalCost

/-! # A uniform cap for all residual costs and energies -/

@[expose] public section
noncomputable section

namespace Consecutive.Final

open Detect OAI.NumberTheory.ABC.Witt

/-- Every summand in this cap is chosen independently of the digit precision. -/
def cap (G R H e C W : ℝ) : ℝ := G + 2 + R + H + e + C + W

structure Capped (g Γ j d t v r q f L e C W Z : ℝ) : Prop extends
    Window g Γ j d t v r f where
  gamma : Γ ≤ Z
  right : rightCost j d t q L ≤ Z
  eLeft : leftCost 0 0 0 0 e C ≤ Z
  eRight : rightCost 0 0 0 e W ≤ Z
  key : 1 ≤ Z

variable {G H R g Γ j d t v r q f L e C W Z : ℝ}

theorem Window.capped (h : Window g Γ j d t v r f)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hj : j ≤ g)
    (hG : 0 ≤ G) (hΓ : Γ ≤ G) (hR : 0 ≤ R) (hq : q ≤ R)
    (hH : 0 ≤ H) (hL : L ≤ H) (he : 0 ≤ e) (hC : 0 ≤ C) (hW : 0 ≤ W) :
    Capped g Γ j d t v r q f L e C W (cap G R H e C W) := by
  have hr := h.bounded_right hR hH hj hq hL hg
  refine ⟨h,?_,?_,?_,?_,?_⟩
  · unfold cap; linarith
  · unfold cap; linarith
  · rw [leftCost_energy he hC]
    unfold cap; linarith
  · rw [rightCost_energy he hW]
    unfold cap; linarith
  · unfold cap; linarith

theorem Capped.close {σ α K : Type} [Field K] {p m : ℕ} [Fact p.Prime]
    {w : σ → ℝ} {S : Set (σ → OAI.NumberTheory.ABC.Witt.W p (m+1) K)}
    {T : α → σ → OAI.NumberTheory.ABC.Witt.W p (m+1) K}
    {m₀ : MvPolynomial σ K}
    (h : Capped g Γ j d t v r q f L e C W Z)
    (hdet : ∃ F J, Pair w S T m₀ (leftCost j d t v r f)
        (rightCost j d t q L) (leftCost 0 0 0 0 e C) (rightCost 0 0 0 e W) F J) :
    ∃ F J, Pair w S T m₀ (Γ-8*g) Z Z Z F J := by
  obtain ⟨F,J,hF⟩ := hdet
  exact ⟨F,J,hF.mono h.left h.right h.eLeft h.eRight⟩

end Consecutive.Final
