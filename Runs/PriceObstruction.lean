module

public import Runs.PriceScaled

/-! Finite comparison from geometric bounds and local simulations.
The arithmetic extraction uses all eligible prime places. Only a
short stack must pass the rank tests. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost Flat Placement

variable {K I C A D V B R : Type} [Field K] [NumberField K]
  [Finite I] [DecidableEq I] [Fintype C] [DecidableEq C] [Finite A]
  [Finite D] [Finite V] [Finite B] [Fintype R]
variable {H : ColdPrice K}

omit [NumberField K] [DecidableEq C] in
theorem singleton_lower (p : Placement)
    (U : I → C × Body A D V B R → K) {u : ℝ}
    (hlo : ∀ i, (u : WithBot ℝ) ≤ H.val (p.raw I C A D V B R) (stack U {i} 0))
    (S : Finset I) (hS : S.Nonempty) :
    H.val (p.raw I C A D V B R) (stack U S 0) =
      ↑(H.real (p.raw I C A D V B R) (stack U S 0)) ∧
    u ≤ H.real (p.raw I C A D V B R) (stack U S 0) := by
  obtain ⟨i, hi⟩ := hS
  have h := (hlo i).trans
    (price_projection_mono H p.M (p.body A D V B R) U (Finset.singleton_subset_iff.mpr hi) 0)
  have hn : stack U S 0 ≠ 0 := by
    intro hz
    rw [hz, H.val_zero] at h
    exact WithBot.coe_ne_bot (bot_unique h)
  exact ⟨H.val_eq_real _ hn, WithBot.coe_le_coe.mp (h.trans (H.val_le_real ..))⟩

namespace Stage

variable (g : Stage)

theorem finite_comparison
    (hm : HeightPrice.Menu H) (hr : Recovery H)
    (U : I → C × Body A D V B R → K)
    (Z E : C × Body A D V B R → K) (i₀ : I)
    {x y z b χ fee σ ε ζ : ℝ} (ha : g.a ≤ 1/20) (hx : 0 < χ)
    (hgeo : 0 ≤ fee)
    (hlo : ∀ i,
      (↑(g.base.ref x y z b 0 - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.raw I C A D V B R) (stack U {i} 0))
    (hhi : ∀ S, S.Nonempty → H.val (g.base.raw I C A D V B R) (stack U S 0) ≤
      ↑(g.base.ref x y z b 0 + fee))
    (hz : (↑(g.base.ref x y z b 0 - 7 * g.gap * χ) : WithBot ℝ) ≤
      H.val (g.base.raw I C A D V B R) (spike I Z))
    (hleft : ∀ S, S.Nonempty → H.val (g.second.raw I C A D V B R) (stack U S 0) ≤
      ↑(g.second.ref x y z b 0 + fee))
    (hright : H.val (g.second.raw I C A D V B R) (spike I Z) ≤
      ↑(g.second.ref x y z b 0 + fee))
    {h e a : ℝ} (m : ℤ) (n : ℕ) (hh : 16 ≤ ζ * h)
    (hzeta : 0 < ζ) (hzeta' : ζ ≤ 1) (he : 0 ≤ e)
    (hcard : 8 * log (Nat.card (Raw I C A D V B R)) ≤ h)
    (hcount : ∀ r : ℕ, r ≤ positions χ →
      8 * log (Nat.card (Fin r × (Fin r → Raw I C A D V B R))) ≤ ζ * h)
    (d : 𝓞 K) (hd : d ≠ 0)
    (hU : ∀ i, Bound ((d : K) • U i) h)
    (hD : Bound ((d : K) • (Z - E)) h)
    (hn : 1200 * positions χ * (width g.sites + 1) ≤ n)
    (hmass : 2 * (n * h) ≤ log |(m : ℝ)|)
    (hmatch : ∀ w : FinPlace K, w.abv m < 1 →
      ∃ i A, ∀ z, w.abv ((Z - E) z - columns A (U i) z) ≤ w.abv m)
    (q c : K) (hq : q ≠ 0) (hc : c ≠ 0)
    (hu : ∀ i, Bound (q • U i) e) (ht : Bound (c • Z) a)
    (hat : a + positions χ * e ≤ 10 * h)
    (l : ℤ) (hgain : a + positions χ * e + ζ * h / 2 ≤ log |(l : ℝ)|)
    (hdiv : ∀ (w : FinPlace K) t, w.abv (c * E t) ≤ w.abv l)
    (herr : 100 * g.gap * χ ≤ ε)
    (hwire : (2 + g.a + 2*g.G) * σ ≤ 20*ε)
    (hcost : fee + width g.second.sites * log 2 + g.a * log 2 ≤ 3*ε)
    (hsz : 1 + 8 * (fee + 7 * g.gap * χ) ≤ exp χ)
    (hav : ∀ S, S.Nonempty → (S.card : ℝ) ≤ exp (101 * χ) →
      g.Admits (stack U S 0) (spike I Z) x y z b σ ε) :
    83 * g.gap * χ ≤ g.overhead (toll g.sites ζ) fee σ := by
  have hmin := singleton_lower g.base U hlo
  have hmax (S : Finset I) (hS : S.Nonempty) :
      H.real (g.base.raw I C A D V B R) (stack U S 0) ≤ g.base.ref x y z b 0 + fee := by
    have h := hhi S hS
    rwa [(hmin S hS).1, WithBot.coe_le_coe] at h
  have hk : 0 < positions χ := lt_of_lt_of_le (by decide) (positions_ge hx)
  obtain ⟨S, hS, hsize, hprice, _, hmark⟩ := price_stack hm g.M_mem
    (g.base.supp_body A D V B R) U Z E i₀ (hmin {i₀} (Finset.singleton_nonempty _)).2
    hmax m n (positions χ) hk hh hzeta hzeta' he hcard hcount d hd hU hD hn hmass
    hmatch q c hq hc hu ht hat l hgain hdiv
  have hs : (S.card : ℝ) ≤ exp (101 * χ) := by
    apply positions_card hx.le (add_nonneg hgeo
      (mul_nonneg (mul_nonneg (by norm_num) g.gap_nonneg) hx.le)) hsz
    linarith only [hsize]
  have hfee : 0 ≤ toll g.sites ζ := by
    have hw := H.width_nonneg _ g.sites_ne
    exact add_nonneg (by norm_num)
      (div_nonneg (mul_nonneg (add_nonneg hw zero_le_one) (by norm_num)) hzeta.le)
  exact g.price_mismatch ha hx hfee (hmin S hS).1 hprice.2 hz (fun r _ => hmark r)
    hr (hleft S hS) hright herr hwire hcost (hav S hS hs)

end Stage

end Consecutive.Price
