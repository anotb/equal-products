module

public import Runs.PriceMatch
public import Runs.TransportProduct

/-! Heights of complete stacks, including all masked channels. The
common divisor survives multiplication by the integral transport. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Transport (Box)
open OAI.NumberTheory.Transcendence.MatrixApprox
open Consecutive.Rank Consecutive.Decode
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open Filter

attribute [local instance] s_ne_zero

namespace Readout

variable {P : ProbeParameters} {K : Type} [Field K] [NumberField K] {T : ℕ}
  {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
  {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}
variable (r : PrimeTransport.Readers P T v E)
variable {O U H : Type} [Fintype O]

def weight (P : ProbeParameters) (T : ℕ) := (T : ℝ) * P.H

def helperCost (P : ProbeParameters) (T : ℕ) :=
  P.σ.zeta * (exp (-210 * P.X) * weight P T) / 4 + exp (-140 * P.X) * weight P T

def targetCost (P : ProbeParameters) (T : ℕ) (a : ℝ) :=
  P.σ.zeta * weight P T / 4 + a

/-- Bounds on the coupled columns before transport. -/
structure Entries (T : ℕ) (J : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K))
    (a : ℝ) (d : ℤ) : Prop where
  first (w : InfinitePlace K) (j o u u' h) :
    w ((probe J S P.star false j o u u' h : 𝓞 K) : K) ≤ exp a
  second (j o u u' h) : (d : 𝓞 K) ∣ probe J S P.star true j o u u' h
  target (w : InfinitePlace K) (j o u u' h) :
    w ((delta J S P.star j o u u' h : 𝓞 K) : K) ≤ exp (4 * weight P T)
  helper (i : Helpers P) (w : InfinitePlace K) (j o u u' h) :
    w ((delta J S i.val j o u u' h : 𝓞 K) : K) ≤ exp (exp (-140 * P.X) * weight P T)
  cost : a ≤ 3 * weight P T
  gain : a + P.σ.zeta * weight P T ≤ log |(d : ℝ)|

omit [Fintype O] in
theorem block_bound (i : P.I) {Z : Label.Probe P.Target O U H (𝓞 K)} {a : ℝ}
    (hz : ∀ (w : InfinitePlace K) j o u u' h, w ((Z j o u u' h : 𝓞 K) : K) ≤ exp a) :
    Bound (coefficient ∘ Integral.block r.b.minus r.b.plus (carrier r i) Z)
      (P.σ.zeta * height P T i / 4 + a) := by
  intro w t
  cases w with
  | fin w =>
    rw [Gauge.arch_eq_zero (by simp), Real.exp_zero]
    exact w.abv_le_one _
  | inf w =>
    rw [Gauge.arch_eq (by simp), Real.exp_add]
    rcases t with ⟨⟨j,y,o⟩,⟨b,x,u,u',e⟩,h⟩
    simp only [Function.comp_apply, Integral.block, Label.group]
    split
    · rw [map_mul, map_mul]
      exact mul_le_mul (r.product_entry w i j y x) (hz w j o u u' h)
        ((Place.inf w).abv.nonneg _) (Real.exp_pos _).le
    · rw [map_zero, map_zero]
      positivity

variable {J : Tags P O U (𝓞 K)} {S : Rows P H O (𝓞 K)} {a : ℝ} {d : ℤ}

theorem first_bound (h : Entries T J S a d) :
    Bound (targetField r J S false) (targetCost P T a) := by
  have h₀ := block_bound r P.star (Z := probe J S P.star false) h.first
  rw [height, ite_eq_left rfl] at h₀
  exact h₀

theorem second_bound (h : Entries T J S a d) :
    ∀ (w : FinPlace K) t, w.abv (targetField r J S true t) ≤ w.abv d := by
  rintro w ⟨⟨j,y,o⟩,⟨b,x,u,u',e⟩,h'⟩
  simp only [targetField, Function.comp_apply, payload, Integral.block, Label.group]
  split
  · obtain ⟨q, hq⟩ := h.second j o u u' h'
    rw [hq, mul_left_comm, map_mul, map_intCast, map_mul]
    exact mul_le_of_le_one_right (w.abv.nonneg _) (w.abv_le_one _)
  · rw [map_zero, map_zero]
    exact w.abv.nonneg _

theorem helper_bound (h : Entries T J S a d) (i : Helpers P) :
    Bound (helpersField r J S i) (helperCost P T) := by
  have h₀ := block_bound r i.val (Z := delta J S i.val) (h.helper i)
  rw [height, ite_eq_right i.property] at h₀
  exact h₀

theorem target_bound (h : Entries T J S a d) :
    Bound (targetField r J S false - targetField r J S true) (targetCost P T (4 * weight P T)) := by
  have h₀ := block_bound r P.star (Z := delta J S P.star) h.target
  rw [height, ite_eq_left rfl] at h₀
  rw [target_diff]
  exact h₀

end Readout

end Consecutive.Price
