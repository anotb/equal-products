module

public import Runs.WittAdj

/-!
# Uniform costs of clearing the two quotient variables

The clearing factor is a power of the base of the common unit. For
each monomial use its precise quotient weight and add the complementary
power of the base. This also bounds the cost of the numerator.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid.Clearing

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Five Six
open Finsupp (weight)

variable {p s m b C : ℕ} {K : Type} [Field K]

def indicator : Five → ℝ
  | aux _ => 1
  | _ => 0

def fee (p : ℕ) (a : Five × Fin s) : ℕ :=
  match a.1 with
  | aux _ => p^a.2.val
  | _ => 0

def cost (p : ℕ) (e : Five × Fin s →₀ ℕ) : ℕ := weight (fee p) e

theorem cost_cast (e : Five × Fin s →₀ ℕ) :
    (cost p e : ℝ) = weight (scaledWt p indicator) e := by
  rw [cost, ← weight_natCast]
  congr 2
  funext ⟨i,j⟩
  cases i <;> simp [fee,scaledWt,wt,indicator]

theorem scaledCost_weight (e : Five × Fin s →₀ ℕ) (v : Six → ℝ) :
    weight (scaledWt p (scaledCost v s)) e =
      weight (scaledWt p (v ∘ five)) e + (s * v unit) * (cost p e : ℝ) := by
  rw [cost_cast, ← weight_smul, ← weight_add]
  congr 2
  funext ⟨i,j⟩
  cases i <;> simp [scaledWt,scaledCost,indicator,add_mul,mul_assoc]

variable [Fact p.Prime] {H T : Finset ℤ} {lx ly : ℝ} {g : WP Bool (m+1) K}
  {L : WP Five (m+1) K}

theorem affordable (h : Centered (p:=p) b C lx ly H T g L)
    (e : Five × Fin (m+1) →₀ ℕ) (he : e ∈ L.support) :
    (m+1) * cost p e ≤ denExp m C * p^m := by
  have h' := h.deg indicator (by rintro (_|_|_); all_goals simp [indicator]) e he
  change weight (scaledWt p indicator) e ≤ _ at h'
  rw [← cost_cast] at h'
  simp only [indicator, mul_zero, zero_add, add_zero, one_add_one_eq_two] at h'
  have h'' : cost p e ≤ 2*C * p^m := by
    rw [mul_comm 2]
    exact_mod_cast h'
  rw [denExp, mul_assoc]
  exact Nat.mul_le_mul_left _ h''

def numerator (C : ℕ) (κ : Bool → W p (m+1) K) (L : WP Five (m+1) K) : WP Six (m+1) K :=
  ∑ e ∈ L.support, X (unit,0) ^ (denExp m C * p^m - (m+1) * cost p e) *
    waeval (replace κ (adj (wx unit))) (monomial e (L.coeff e))

theorem numerator_energy [CharP K p] (h : Centered (p:=p) b C lx ly H T g L)
    (κ : Bool → W p (m+1) K) :
    Deg (energy p) (C * (p:ℝ)^m) (numerator C κ L) := by
  refine Deg.sum fun e he => ?_
  have h0 : Deg (energy p) 0 (X (unit,0) : WP Six (m+1) K) := Deg.X (by simp [energy])
  have hm : Deg (energy p) (C * (p:ℝ)^m) (monomial e (L.coeff e)) :=
    Deg.monomial (h.en e he)
  rw [← zero_add (C * (p:ℝ)^m)]
  refine Deg.mul ?_ (hm.waeval_energy (replace_energy κ))
  simpa only [mul_zero] using h0.pow (denExp m C * p^m - (m+1) * cost p e)

theorem numerator_degree (h : Centered (p:=p) b C lx ly H T g L)
    (κ : Bool → W p (m+1) K) (v : Six → ℝ) (hv : ∀ i, 0 ≤ v i) :
    Deg (scaledWt p v)
      ((lx * v (.five (.coord false)) + ly * v (.five (.coord true)) +
        C * (v (.five .common) + v (.five (.aux false)) + v (.five (.aux true))) +
        denExp m C * v .unit) * (p:ℝ)^m) (numerator C κ L) := by
  refine Deg.sum fun e he => ?_
  have h0 : Deg (scaledWt p v) (v unit) (X (unit,0) : WP Six (m+1) K) :=
    Deg.X (by simp [scaledWt,wt])
  have hm : Deg (scaledWt p (scaledCost v (m+1)))
      (weight (scaledWt p (scaledCost v (m+1))) e) (monomial e (L.coeff e)) :=
    Deg.monomial le_rfl
  refine ((h0.pow _).mul (hm.waeval_scaled (replace_deg κ v hv))).mono ?_
  rw [scaledCost_weight, Nat.cast_sub (affordable h _ he)]
  push_cast
  have hdeg := h.deg (v ∘ five) (fun _ => hv _) e he
  simp only [Function.comp_apply] at hdeg
  linarith only [hdeg]

end Consecutive.WittGrid.Clearing
