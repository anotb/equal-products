module

public import Runs.PriceExtract

/-! Placewise choice with a common divisor. The archimedean
approximation is zero. All finite places use the marked difference.
This suffices because the second probe has a uniform integer divisor. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost

variable {K X : Type} [Field K]

/-- Scale the helpers and the single insertion separately. -/
theorem scale_marked (m : ℕ) (d c : K) (U C : X → K) :
    markedTensor m (d • U) (c • C) =
      (c * d^(m-1)) • markedTensor m U C := by
  funext ⟨k,x⟩
  simp only [markedTensor_eq_mul_prod_erase, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  ring

variable [NumberField K]

theorem bound_marked {U C : X → K} {e a : ℝ} (he : 0 ≤ e)
    (hu : Bound U e) (hc : Bound C a) (m : ℕ) :
    Bound (markedTensor m U C) (a + m * e) := by
  intro v z
  have he' : 0 ≤ Gauge.arch v e := by unfold Gauge.arch; split <;> simp [he]
  exact (markedTensor_abv m he' (hu v) (hc v) z).trans_eq (by
    unfold Gauge.arch; split <;> simp)

theorem finite_marked {U C : X → K} {e : ℝ} (hu : Bound U e)
    {d : ℤ} (hc : ∀ (w : FinPlace K) x, w.abv (C x) ≤ w.abv d) (m : ℕ) :
    ∀ (w : FinPlace K) x, w.abv (markedTensor m U C x) ≤ w.abv d := by
  rintro w ⟨k, x⟩
  rw [markedTensor_eq_mul_prod_erase, map_mul, map_prod]
  exact (mul_le_of_le_one_right (w.abv.nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => w.abv.nonneg _) (fun _ _ => hu.fin w _))).trans (hc w _)

variable {s : Finset Plane} {M : Plane} {L : Layout Plane X} {H : ColdPrice K} [Finite X]

/-- Apply the height-price menu to the marked words after clearing
the two sets of denominators. The toll is independent of m. -/
theorem insert_from_difference (hm : HeightPrice.Menu H) (hM : M ∈ s) (hL : L.supp ⊆ s)
    {U C D : X → K} {h p e a ζ : ℝ} (m : ℕ) (d c : K) (hd : d ≠ 0) (hc : c ≠ 0)
    (hz : 0 < ζ) (hz' : ζ ≤ 1) (hh : 16 ≤ ζ * h) (he : 0 ≤ e)
    (hcard : 8 * log (Nat.card (Fin m × (Fin m → X))) ≤ ζ * h)
    (hu : Bound (d • U) e) (ht : Bound (c • C) a)
    (ha : a + m * e ≤ 10 * h)
    (g : ℤ) (hmass : a + m * e + ζ * h / 2 ≤ log |(g : ℝ)|)
    (hdiv : ∀ (w : FinPlace K) x, w.abv (c * D x) ≤ w.abv g)
    (hdiff : H.val (wave L M m) (markedTensor m U (C - D)) ≤ ↑p) :
    H.val (wave L M m) (markedTensor m U C) ≤ ↑(p + (Flat.width s + 1) * 300 / ζ) := by
  have hd' : c * d^(m-1) ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hd)
  rw [← val_smul hd', ← scale_marked]
  refine local_savings hm ⟨_,hM⟩ (wave_supp m hL hM) g hz hz' hh hcard
    (bound_marked he hu ht m) ha hmass ?_
  intro w _
  refine ⟨markedTensor m (d • U) (c • (C - D)), ?_, fun x => ?_⟩
  · rwa [scale_marked, val_smul hd']
  · rw [smul_sub, markedTensor_sub, Pi.sub_apply, sub_sub_cancel]
    exact finite_marked (C := c • D) hu hdiv m w x

end Consecutive.Price
