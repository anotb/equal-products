module

public import Runs.WittCount
public import OAI.NumberTheory.ABC.Witt.Translate
public import OAI.NumberTheory.ABC.Vanishing.Extract
import OAI.NumberTheory.ABC.Witt.WeightsCoeffL

/-!
# Local contact after invariant differentiation

Charging perturbations s + 2 times their slot weight allows both
multipliers to vary freely. A formal extraction of an invariant
derivative of slot weight t consumes at most (s + 2) t of this bound.
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

open OAI.NumberTheory.ABC.Vanishing

variable {p s B : ℕ} [Fact p.Prime] [NeZero s]
  {K σ : Type} [Field K] [CharP K p] {w : σ → ℝ}
  {f : WP Bool s K} {d : ℝ}

omit [NeZero s] [CharP K p] in
theorem inv_as_extract (α : Bool × Fin s →₀ ℕ) (f : WP Bool s K) :
    invDeriv p α f = extract 1 (wx (p:=p)) α f := by
  simp [extract, invDeriv, coadd]

/-- Arbitrary polynomial multipliers and perturbations are allowed.
The weight function w measures the order of G₀ and the perturbations. -/
theorem derivative_order (hf : Low (baseWt false) d (share p false (fun _ => 1) f))
    (hw : ∀ a, 0 ≤ w a)
    {G : W p s (MvPolynomial σ K)} {Y Δ : Bool → W p s (MvPolynomial σ K)}
    (hG : Low w 1 (W.base G)) (hΔ : ∀ j, WLow w (s + 2) (Δ j))
    (α : Bool × Fin s →₀ ℕ) :
    Low w (d - (s + 2) * weight (wt p) α)
      (waeval (fun j => G * Y j + Δ j) (invDeriv p α f)) := by
  let v : Bool × Fin s → ℝ := ((s:ℝ) + 2) • wt p
  have nn : ∀ a, 0 ≤ Sum.elim v w a := by
    rintro (i|i)
    · exact mul_nonneg (by positivity : 0 ≤ (s:ℝ) + 2) (wt_nonneg p i)
    · exact hw i
  let L := W.map (p:=p) (s:=s) (rename (R:=K) (Sum.inl (α:=Bool × Fin s) (β:=σ)))
  let N := W.map (p:=p) (s:=s) (rename (R:=K) (Sum.inr (α:=Bool × Fin s) (β:=σ)))
  have hNG : Low (Sum.elim v w) 1 (W.base (N G)) := hG.rename fun _ => le_rfl
  have hpert (j : Bool) :
      WLow (Sum.elim v w) (↑(s + 2 : ℕ)) (N (Δ j) + L (wx j)) := by
    push_cast
    exact WLow.add (fun l => (hΔ j l).rename fun _ => le_rfl)
      (fun l => by rw [W.slot_map, slot_wx, rename_X]; exact Low.X le_rfl)
  have hstep := stability (k:=s+2) (r:=fun _ : Bool => 1) (i:=false)
    (show ¬ p ∣ (1 : ℕ) from (Fact.out : p.Prime).not_dvd_one)
    hf (fun _ => by omega) nn (Y:=fun i => N (Y i)) hNG hpert
  rw [inv_as_extract, waeval_extract_poly]
  simp only [map_one, one_mul, map_add, map_mul, add_assoc]
  simp only [pow_one] at hstep
  have hh := hstep.coeffL α
  unfold v at hh
  rw [weight_smul] at hh
  exact hh

/-- Common local condition, before clearing complementary products. -/
def Local (p : ℕ) [Fact p.Prime] (b : ℕ) (z : Bool → W p s K) (f : WP Bool s K) : Prop :=
  ∀ α : Bool × Fin s →₀ ℕ, weight (wt p) α ≤ 4 * s * (p:ℝ)^(s-1) →
    ∀ {σ : Type} {w : σ → ℝ}, (∀ a, 0 ≤ w a) →
    ∀ {G : W p s (MvPolynomial σ K)} {Y Δ : Bool → W p s (MvPolynomial σ K)},
    Low w 1 (W.base G) → (∀ j, WLow w (s + 2) (Δ j)) →
    Low w ((b + (s + 2) + 1) * (p:ℝ)^(s-1))
      (waeval (fun j => G * Y j + Δ j) (shift z (invDeriv p α f)))

theorem local_of_order {b : ℕ} {z : Bool → W p s K}
    (hf : Low (baseWt false) d (share p false (fun _ => 1) (shift z f)))
    (hd : (b + (s + 2) * (4 * s + 1) + 1) * (p:ℝ)^(s-1) ≤ d) :
    Local p b z f := by
  intro α hα σ w hw G Y Δ hG hΔ
  rw [shift_invDeriv]
  refine (derivative_order hf hw (Y:=Y) hG hΔ α).mono ?_
  linarith only [hd, mul_le_mul_of_nonneg_left hα (by positivity : 0 ≤ (s:ℝ) + 2)]

end Consecutive.WittGrid
