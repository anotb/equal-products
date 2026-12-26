module

public import Runs.HighLabelsMax
public import Runs.ProjFrame

/-!
# Effective height inequalities for a full dyadic band
-/

@[expose] public section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Ratio MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

open Filter Final

/-- A uniform statement about the entire dyadic band. The same
weight bound holds for the lift of every integer label. -/
structure Lifts (P : Plan U γ) (x k y l : ℕ) (M ω η : ℝ)
    (s : ℕ) (S : Finset ℕ) : Prop where
  widths : ∀ p ∈ S, ∀ i, 2*P.widths k l i < p
  norm : ‖P.f x k y l M ω‖ ≤ exp (η*M)
  height : ∀ p ∈ S, ∀ z : Col (P.Digits x k y l M ω) → ℤ, ∀ i,
      |((P.table k l).lift (p^s) z i : ℝ)|+1 ≤ exp (P.axisWeights x k y l M ω i * (η*M))

variable {α η : ℝ} {p s : ℕ} {S : Finset ℕ}

theorem Frame.axis_prime_log (h : Frame P x k y l M ω E) (i : Bool)
    (hk : 0 < k) (hα : 0 < α)
    (hp : (max k l:ℕ) * (3*log (↑(p^s:ℕ):ℝ)) ≤ (α*U⁻¹)*M) :
    3*log (↑(p^s:ℕ):ℝ) ≤ axisCost x y M i * (α*M) := by
  have ht : (max k l:ℕ) * (3*log (↑(p^s:ℕ):ℝ)) ≤
      α * ((max k l:ℕ) * log (endpoints x y i)) := hp.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lower_axis_log i) hα.le)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (hk.trans_le (le_max_left k l)) : (0:ℝ)<_)
  refine ht.trans_eq ?_
  unfold axisCost
  rw [← mul_assoc (log _ / M),mul_right_comm _ α,div_mul_cancel₀ _ h.mass.ne']
  ring

theorem Frame.short_lift (h : Frame P x k y l M ω E)
    (hα : 0 < α) (ha : 1 ≤ α*M) (hs : 0 < s) (hp : 2*max k l < p)
    (hlog : (max k l:ℕ) * (3*log (↑(p^s:ℕ):ℝ)) ≤ (α*U⁻¹)*M)
    (ht : ‖(P.table k l).t‖ ≤ exp (α*M)) :
    SmallLift (P.table k l) (axisCost x y M) (p^s) (α*M) := by
  have hv := Nat.le_self_pow hs.ne' p
  have hk := h.kpos
  have hw (i) : 3*log (↑(p^s:ℕ):ℝ) ≤ axisCost x y M i * (α*M) :=
    h.axis_prime_log i hk hα hlog
  refine ⟨by omega,?_,ha,?_,hw,ht⟩
  · intro i
    cases i
    · change 2*k ≤ p^s; omega
    · change 2*l ≤ p^s; omega
  · have hu := (hw false).trans <| mul_le_of_le_one_left (zero_le_one.trans ha) (h.axis false).2
    linarith

theorem Frame.lifts (h : Frame P x k y l M ω E)
    (hα : 0 < α) (hle : α ≤ η) (hω : (5*P.labelCap ω + 3)*α ≤ ω*η)
    (ha : 1 ≤ α*M) (hs : 0 < s) (hbig : ∀ p ∈ S, 2*max k l < p)
    (hlog : ∀ p ∈ S, (max k l:ℕ) * (3*log (↑(p^s:ℕ):ℝ)) ≤ (α*U⁻¹)*M)
    (ht : ‖(P.table k l).t‖ ≤ exp (α*M))
    (hf : ‖P.f x k y l M ω‖ ≤ exp (η*M)) :
    P.Lifts x k y l M ω η s S := by
  refine ⟨?_,hf,?_⟩
  · intro p hp i
    have hl := hbig p hp
    have hw := P.widths_le k l i
    cases i
    · change P.widths k l false ≤ k at hw; omega
    · change P.widths k l true ≤ l at hw; omega
  · intro p hp
    exact (h.short_lift hα ha hs (hbig p hp) (hlog p hp) ht).height h.label_bound
      (mul_le_mul_of_nonneg_right hle h.mass.le)
      (by rw [← mul_assoc,← mul_assoc]; exact mul_le_mul_of_nonneg_right hω h.mass.le)

theorem Lifts.tiny (h : P.Lifts x k y l M ω η s S)
    (hf : Frame P x k y l M ω E) (hη : 0 ≤ η) (hp : p ∈ S)
    (z : Col (P.Digits x k y l M ω) → ℤ) (i : Col (P.Digits x k y l M ω)) :
    |((P.table k l).lift (p^s) z i : ℝ)| ≤ exp (η*M) :=
  le_trans (le_add_of_nonneg_right zero_le_one)
    ((h.height p hp z i).trans <| exp_le_exp.mpr <|
      mul_le_of_le_one_left (mul_nonneg hη hf.mass.le) (hf.weights_le i))

end Consecutive.Elim.Plan
