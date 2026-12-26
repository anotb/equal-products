module

public import Runs.WittTranslate
public import OAI.NumberTheory.ABC.Witt.TranslateBounds

/-!
# Translation to common centers, including the multiplier costs
-/

@[expose] public section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

open Five
variable {p m s b C : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {dx dy : ℝ} {I J H T : Finset ℤ} {f : WP Bool (m+1) K}
  {a : Bool × Fin (m+1) →₀ ℕ} {L : WP Five (m+1) K}

def atShift (p : ℕ) [Fact p.Prime] (r : Bool → ℤ) (g : WP Bool s K) : WP Bool s K :=
  shift (fun j => (r j : W p s K)) g

/-- The two central equations involve H, T. The outer mark sets enter
only through the degree allowances lx and ly. -/
structure Centered (b C : ℕ) (lx ly : ℝ) (H T : Finset ℤ)
    (g : WP Bool (m+1) K) (L : WP Five (m+1) K) : Prop where
  deg : ∀ v : Five → ℝ, (∀ i, 0 ≤ v i) →
    Deg (scaledWt p v)
      ((lx * v (coord false) + ly * v (coord true) +
        C * (v common + v (aux false) + v (aux true))) * (p:ℝ)^m) L
  en : Deg (energy p) (C * (p:ℝ)^m) L
  jet : ∀ z : Five → W p (m+1) K,
    block H (z (coord false)) = z common * z (aux false) →
    block T (z (coord true)) = z common * z (aux true) →
    Jet z ((p:ℝ)^m)
      (waeval (p:=p) (fun j => wx (coord j)) g)
      (X (common,0)^(b*p^m) * L)

theorem Contact.pull_degree (hc : Contact (p:=p) b C dx dy I J f a L)
    (r : Bool → ℤ) (E : Bool → Finset ℤ)
    (hE : (E false).card ≤ I.card) (hF : (E true).card ≤ J.card)
    (v : Five → ℝ) (hv : ∀ i, 0 ≤ v i) :
    Deg (scaledWt p v)
      (((dx + 2*C*I.card) * v (coord false) + (dy + 2*C*J.card) * v (coord true) +
        C * (v common + v (aux false) + v (aux true))) * (p:ℝ)^m) (pullAdjust p r E L) := by
  have hd := hc.deg (adjustedWeight v E) (adjusted_nonneg hv E)
  unfold pullAdjust
  apply (hd.waeval_scaled fun i => (adjust_deg hv r E i).expandW_scaled).mono
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  have hx : (C : ℝ) * (E false).card * v (coord false) ≤ C * I.card * v (coord false) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hE) (Nat.cast_nonneg _)) (hv _)
  have hy : (C : ℝ) * (E true).card * v (coord true) ≤ C * J.card * v (coord true) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hF) (Nat.cast_nonneg _)) (hv _)
  simp only [adjustedWeight]
  linarith only [hx,hy]

theorem Contact.pull_jet (hc : Contact (p:=p) b C dx dy I J f a L)
    (r : Bool → ℤ) (E : Bool → Finset ℤ)
    (hH : H ⊆ I.image (r false + ·)) (hT : T ⊆ J.image (r true + ·))
    (hE : E false = I.image (r false + ·) \ H) (hF : E true = J.image (r true + ·) \ T)
    (z : Five → W p (m+1) K)
    (hz : block H (z (coord false)) = z common * z (aux false))
    (hw : block T (z (coord true)) = z common * z (aux true)) :
    Jet z ((p:ℝ)^m)
      (waeval (p:=p) (fun j => wx (coord j)) (atShift p r (invDeriv p a f)))
      (X (common,0)^(b*p^m) * pullAdjust p r E L) := by
  have h := hc.jet (fun i => eval z (adjust r E i))
    (adjust_center z r E false hH hE hz) (adjust_center z r E true hT hF hw)
  have h' := Jet.expandW (F:=adjust r E) (z:=z) h
  change Jet z _ (pullAdjust (K:=K) p r E _) (pullAdjust (K:=K) p r E _) at h'
  rw [pullAdjust_coord, map_mul, map_pow, pullAdjust_common] at h'
  exact h'

theorem Contact.center [CharP K p] (hc : Contact (p:=p) b C dx dy I J f a L)
    (r : Bool → ℤ) (hH : H ⊆ I.image (r false + ·)) (hT : T ⊆ J.image (r true + ·)) :
    ∃ L', Centered (p:=p) b C (dx+2*C*I.card) (dy+2*C*J.card)
      H T (atShift p r (invDeriv p a f)) L' := by
  let E : Bool → Finset ℤ :=
    fun j => if j then J.image (r true + ·) \ T else I.image (r false + ·) \ H
  have hx : (E false).card ≤ I.card :=
    (Finset.card_le_card (Finset.sdiff_subset)).trans Finset.card_image_le
  have hy : (E true).card ≤ J.card :=
    (Finset.card_le_card (Finset.sdiff_subset)).trans Finset.card_image_le
  refine ⟨pullAdjust p r E L, hc.pull_degree r E hx hy, ?_, hc.pull_jet r E hH hT rfl rfl⟩
  unfold pullAdjust
  exact hc.en.waeval_energy (fun _ => WEnergy.expandW _)

end Consecutive.WittGrid
