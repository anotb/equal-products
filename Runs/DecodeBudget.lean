module

public import Runs.DecodeAmplify

/-!
# Finite parameter inequalities for the weighted certificate

Both grids use the same costs after fixing the separation polynomial.
We take J to be the integer part of ρT. The lower cutoff on T is explicit.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)


variable {σ : Type*} {v : σ → ℝ} {Γ g c b ρ : ℝ} {J T : ℕ}

def budget (Γ g c : ℝ) (T : ℕ) : Bool → ℝ
  | false => (Γ-4*g)*T
  | true => (c+2)*T

def sets [Finite σ] (hv : ∀ i, 0 < v i) (Γ g c : ℝ) (T : ℕ) (a : Bool) :
    Finset (σ →₀ ℕ) := rowset hv (budget Γ g c T a)

structure Plan (Γ g c b ρ : ℝ) : Prop where
  cost_nn : 0 ≤ c
  sep_nn : 0 ≤ b
  gap : 0 < g
  gap_le : g ≤ 1
  low_nn : 0 ≤ Γ - 8*g
  rho_pos : 0 < ρ
  rho_le : ρ ≤ 1/4
  amp : 3*ρ*c ≤ g
  sel : 2*ρ*(b+1) ≤ g

theorem plan_small (hc : 0 ≤ c) (hb : 0 ≤ b) (hg : 0 < g) (hg' : g ≤ 1)
    (hΓ : 0 ≤ Γ - 8*g) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → Plan Γ g c b ρ := by
  let ρ₀ := min (1/4) (min (g/(3*(c+1))) (g/(2*(b+1))))
  refine ⟨ρ₀, by unfold ρ₀; positivity, ?_⟩
  intro ρ hρ hu
  obtain ⟨h1,h2,h3⟩ := show ρ ≤ 1/4 ∧ ρ ≤ g/(3*(c+1)) ∧ ρ ≤ g/(2*(b+1)) from
    ⟨(le_min_iff.mp hu).1, le_min_iff.mp (le_min_iff.mp hu).2⟩
  refine ⟨hc,hb,hg,hg',hΓ,hρ,h1,?_,?_⟩
  · have hh := (le_div_iff₀ (by positivity : 0 < 3*(c+1))).mp h2
    linear_combination hh + 3*hρ.le
  · have hh := (le_div_iff₀ (by positivity : 0 < 2*(b+1))).mp h3
    linear_combination hh

theorem Plan.sizes (h : Plan Γ g c b ρ) (hT : 1 ≤ ρ*T) (hJ : J = ⌊ρ*T⌋₊) :
    1 ≤ J ∧ 3*J ≤ T ∧ ρ/2*T ≤ J ∧ (J : ℝ) ≤ ρ*T := by
  have hl : 1 ≤ J := hJ ▸ Nat.le_floor (by simpa)
  have hu : (J : ℝ) ≤ ρ*T := hJ ▸ Nat.floor_le (by linarith)
  have ht := Nat.lt_floor_add_one (ρ * T)
  rw [← hJ] at ht
  have h1 : 1 ≤ (J : ℝ) := Nat.one_le_cast.mpr hl
  have h3 : 3*(J : ℝ) ≤ T := by
    linear_combination 3*hu + 3*(T:ℝ)*h.rho_le
      + (1/4)*(Nat.cast_nonneg (α := ℝ) T)
  exact ⟨hl,by exact_mod_cast h3, by linarith,hu⟩

theorem Plan.cover [Finite σ] (h : Plan Γ g c b ρ) (hv : ∀ i, 0 < v i)
    (hT : 1 ≤ ρ*T) (hJ : J = ⌊ρ*T⌋₊) (a : Bool) :
    Covers (sets hv Γ g c T a) v (cost T J c (Γ-8*g) a + selectorCost b J) := by
  obtain ⟨hl,_,_,hu⟩ := h.sizes hT hJ
  have h1 : 1 ≤ (J : ℝ) := Nat.one_le_cast.mpr hl
  have hc := h.cost_nn
  have hb := h.sep_nn
  have hr := h.rho_pos
  have hg := h.gap
  have hs : selectorCost b J ≤ g*T := by
    unfold selectorCost
    linear_combination (T:ℝ)*h.sel + (2*b+2)*hu + b*h1 + (Nat.cast_nonneg (α := ℝ) J)
  have ha : ↑(2*J : ℕ)*c ≤ g*T := by
    push_cast
    linear_combination (T:ℝ)*h.amp + 2*c*hu + c*(T:ℝ)*hr.le
  refine covers_rowset hv ?_
  cases a
  · rw [budget,cost]
    linear_combination ha + hs + 2*g*(Nat.cast_nonneg (α := ℝ) T)
  · rw [budget,cost]
    linear_combination ha + hs + 2*(T:ℝ)*h.gap_le

theorem Plan.select [Finite σ] (h : Plan Γ g c b ρ) (hv : ∀ i, 0 < v i)
    (hT : 1 ≤ ρ*T) (hJ : J = ⌊ρ*T⌋₊) (a : Bool) :
    Covers (sets hv Γ g c T a) v (selectorCost b J) := by
  have := h.low_nn
  have := h.cost_nn
  refine (h.cover hv hT hJ a).mono (le_add_of_nonneg_left ?_)
  cases a <;> rw [cost] <;> positivity

theorem Plan.budget_le (h : Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (T : ℕ) (a : Bool) : budget Γ g c T a ≤ (c+2)*T := by
  cases a
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith [h.gap]
  · exact le_rfl

end Consecutive.Decode
