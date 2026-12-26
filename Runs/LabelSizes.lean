module

public import Runs.LabelWeighted

/-! Raw format sizes when the arithmetic instance is fixed and the
ordinary degree parameter grows. -/

@[expose] public section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open OAI.NumberTheory.Transcendence.PolyAction Filter

variable {σ : Type} [Fintype σ] {Γ g c b ρ : ℝ} {v : σ → ℝ} {k T : ℕ}

def rowFactor (v : σ → ℝ) (c ρ : ℝ) : ℕ :=
  2 * ∏ i, radix c ρ (v i)

theorem orders_le (plan : Decode.Plan Γ g c b ρ) (hT : 2 ≤ T) :
    ⌊ρ*T⌋₊ + 1 ≤ T^2 := by
  have hs : ⌊ρ*T⌋₊ ≤ T := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [plan.rho_le])
  nlinarith

theorem order_size (σ : Type) [Fintype σ] (h : k+1 ≤ T^2) :
    Nat.card (Mon σ k) ≤ T^(2 * Fintype.card σ) := by
  rw [Nat.card_eq_fintype_card, pow_mul]
  exact (Mon.card_le σ k).trans (Nat.pow_le_pow_left h _)

theorem row_size (plan : Decode.Plan Γ g c b ρ) (hΓ : Γ ≤ c) (hv : ∀ i, 0 < v i)
    (hT : 2 ≤ T) (hf : rowFactor v c ρ ≤ T) :
    Nat.card (Decode.Row (Decode.sets hv Γ g c T)) ≤ T^(2 * Fintype.card σ + 1) := by
  have hd := plan.dimension hΓ hv (a := fun i => radix c ρ (v i))
    (fun i => (div_le_iff₀ (hv i)).mp (Nat.le_ceil _)) T
  have hsize := order_size σ (k := ⌊ρ*T⌋₊/2) (T := T)
    ((Nat.add_le_add_right (Nat.div_le_self _ 2) 1).trans (orders_le plan hT))
  rw [Nat.card_eq_fintype_card] at hsize ⊢
  rw [pow_succ']
  exact hd.trans (Nat.mul_le_mul hf hsize)

theorem pair_size (m n : ℕ) (plan : Decode.Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) :
    ∀ᶠ T : ℕ in atTop,
      Nat.card (Mon σ ⌊ρ*T⌋₊) ≤ T^(2*Fintype.card σ) ∧
      Nat.card (Box (m*(⌊ρ*T⌋₊/2+1)) (n*(⌊ρ*T⌋₊/2+1))) ≤ T^6 ∧
      Nat.card (Decode.Row (Decode.sets hv Γ g c T)) ≤ T^(2*Fintype.card σ+1) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop m, eventually_ge_atTop n,
    eventually_ge_atTop (rowFactor v c ρ)] with T hT hm hn hf
  have h := orders_le plan hT
  refine ⟨order_size σ h,?_,row_size plan hΓ hv hT hf⟩
  have hj : ⌊ρ*T⌋₊/2 + 1 ≤ T^2 := (Nat.add_le_add_right (Nat.div_le_self _ _) _).trans h
  rw [Box,Nat.card_prod,Nat.card_fin,Nat.card_fin]
  exact (Nat.mul_le_mul (Nat.mul_le_mul hm hj) (Nat.mul_le_mul hn hj)).trans_eq (by ring)

theorem axis_size (m : ℕ) (plan : Decode.Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) :
    ∀ᶠ T : ℕ in atTop,
      Nat.card (Mon σ ⌊ρ*T⌋₊) ≤ T^(2*Fintype.card σ) ∧
      Nat.card (Fin (m*(⌊ρ*T⌋₊/2+1))) ≤ T^3 ∧
      Nat.card (Decode.Row (Decode.sets hv Γ g c T)) ≤ T^(2*Fintype.card σ+1) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop m,
    eventually_ge_atTop (rowFactor v c ρ)] with T hT hm hf
  have h := orders_le plan hT
  refine ⟨order_size σ h,?_,row_size plan hΓ hv hT hf⟩
  have hj : ⌊ρ*T⌋₊/2 + 1 ≤ T^2 := (Nat.add_le_add_right (Nat.div_le_self _ _) _).trans h
  rw [Nat.card_fin]
  exact (Nat.mul_le_mul hm hj).trans_eq (by ring)

end Consecutive.Label
