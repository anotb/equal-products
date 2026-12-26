module

public import OAI.NumberTheory.ABC.HeightPrice.Spec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
public import OAI.NumberTheory.Transcendence.Arith.Place.Value

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

variable {K X : Type} [Field K] [NumberField K]
variable {H : ColdPrice K} {s : Finset Plane} {L : Layout Plane X}

/-- The same archimedean budget at every embedding, with integral
entries at every finite place. A common multiplier suffices. -/
def Bound (T : X → K) (h : ℝ) : Prop :=
  ∀ (v : Place K) x, v.abv (T x) ≤ exp (Gauge.arch v h)

theorem Bound.fin {T : X → K} {h : ℝ} (ht : Bound T h) (w : FinPlace K) (x : X) :
    w.abv (T x) ≤ 1 := by
  simpa only [Place.abv_fin, Gauge.arch_eq_zero (show ¬ Gauge.IsArch (Place.fin w) by simp),
    Real.exp_zero] using ht (Place.fin w) x

theorem Bound.inf {T : X → K} {h : ℝ} (ht : Bound T h) (w : InfinitePlace K) (x : X) :
    w (T x) ≤ exp h := by
  have hi := ht (Place.inf w) x
  rw [Gauge.arch_eq (by simp)] at hi
  exact hi

theorem Bound.mono {T : X → K} {h b : ℝ} (ht : Bound T h) (he : h ≤ b) :
    Bound T b := by
  intro v x
  refine (ht v x).trans (Real.exp_le_exp.mpr ?_)
  unfold Gauge.arch
  split <;> first | exact he | exact le_rfl

theorem Bound.power {T : X → K} {h : ℝ} (ht : Bound T h) (n : ℕ) :
    Bound (tpow T n) ((n : ℝ) * h) := by
  intro v x
  rw [tpow_apply, map_prod]
  calc
    _ ≤ ∏ _i : Fin n, exp (Gauge.arch v h) :=
      Finset.prod_le_prod₀ (fun _ _ => v.abv.nonneg _) (fun _ _ => ht v _)
    _ = exp (Gauge.arch v (n * h)) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      unfold Gauge.arch
      split <;> simp

theorem tpow_congr (w : FinPlace K) {T V : X → K} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (ht : ∀ x, w.abv (T x) ≤ 1)
    (hd : ∀ x, w.abv (T x - V x) ≤ ρ) (n : ℕ) (x : Fin n → X) :
    w.abv (tpow T n x - tpow V n x) ≤ ρ := by
  have hu : IsNonarchimedean w.abv :=
    Place.isNonarchimedean (.fin w) (by simp)
  have hv (i : X) : w.abv (V i) ≤ 1 := by
    calc
      w.abv (V i) = w.abv (T i + -(T i - V i)) := by rw [← sub_eq_add_neg, sub_sub_cancel]
      _ ≤ _ := hu _ _
      _ ≤ 1 := max_le (ht i) (by rw [w.abv.map_neg]; exact (hd i).trans hρ')
  have haux (a : Finset (Fin n)) :
      w.abv ((∏ i ∈ a, T (x i)) - (∏ i ∈ a, V (x i))) ≤ ρ := by
    induction a using Finset.induction_on with
    | empty => simpa
    | @insert j a hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj,
        show T (x j) * (∏ i ∈ a, T (x i)) - V (x j) * (∏ i ∈ a, V (x i)) =
          (T (x j) - V (x j)) * (∏ i ∈ a, T (x i)) +
            V (x j) * ((∏ i ∈ a, T (x i)) - (∏ i ∈ a, V (x i))) by ring]
      refine (hu _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_prod]
        exact (mul_le_of_le_one_right (w.abv.nonneg _)
          (Finset.prod_le_one₀ (fun _ _ => w.abv.nonneg _) (fun _ _ => ht _))).trans (hd _)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (w.abv.nonneg _) (hv _)).trans ih
  exact haux Finset.univ

variable [Finite X]

omit [NumberField K] in
theorem val_smul {d : K} (hd : d ≠ 0) (H : ColdPrice K) (L : Layout Plane X) (T : X → K) :
    H.val L (d • T) = H.val L T := by
  rw [H.val_smul, trivAV_eq_one hd]
  simp [logBot]

/-- A congruence can be different at every finite place, including
two distinct places over the same rational prime. -/
theorem local_savings (hm : HeightPrice.Menu H) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {h p a ζ : ℝ} (m : ℤ) (hz : 0 < ζ) (hz' : ζ ≤ 1) (hh : 16 ≤ ζ * h)
    (hcard : 8 * log (Nat.card X) ≤ ζ * h)
    (hT : Bound T a) (ha : a ≤ 10 * h) (hmass : a + ζ * h / 2 ≤ log |(m : ℝ)|)
    (hc : ∀ w : FinPlace K, w.abv m < 1 →
      ∃ V, H.val L V ≤ ↑p ∧ ∀ x, w.abv (T x - V x) ≤ w.abv m) :
    H.val L T ≤ ↑(p + (Flat.width s + 1) * 300 / ζ) := by
  have half : log |(m : ℝ)| + -(ζ*h/2) ≥ a := by linarith
  refine hm (h := h) hs hL hz hz' hh ?_
    ((Gauge.light_log (m : K)).add (Gauge.light_arch (-(ζ * h / 2)))) ?_
    (hT.mono ha) ?_
  · linarith
  · rw [Gauge.mean_add (Gauge.light_log _) (Gauge.light_arch _),
      Gauge.product_formula, Gauge.mean_arch]
    exact le_of_eq (by ring)
  · intro v
    cases v with
    | inf w =>
      refine ⟨0, by simp, fun x => ?_⟩
      rw [sub_zero, Gauge.arch_eq (by simp)]
      change w (T x) ≤ exp (log (w m) + _)
      rw [w.map_intCast, Int.norm_eq_abs]
      exact (hT.inf w x).trans (Real.exp_le_exp.mpr half)
    | fin w =>
      by_cases hw : w.abv m < 1
      · obtain ⟨V, hp, hsmall⟩ := hc w hw
        refine ⟨V, hp, fun x => ?_⟩
        rw [Gauge.arch_eq_zero (by simp), add_zero, Pi.sub_apply]
        exact (hsmall x).trans (Real.le_exp_log _)
      · refine ⟨0, by simp, fun x => ?_⟩
        rw [sub_zero, Gauge.arch_eq_zero (by simp), add_zero]
        exact (hT.fin w x).trans ((not_lt.mp hw).trans (Real.le_exp_log _))

theorem local_transfer (hm : HeightPrice.Menu H) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {h p : ℝ} (m : ℤ) (hh : 16 ≤ h)
    (hcard : 8 * log (Nat.card X) ≤ h)
    (hT : Bound T h) (hmass : 2 * h ≤ log |(m : ℝ)|)
    (hc : ∀ w : FinPlace K, w.abv m < 1 →
      ∃ V, H.val L V ≤ ↑p ∧ ∀ x, w.abv (T x - V x) ≤ w.abv m) :
    H.val L T ≤ ↑(p + (Flat.width s + 1) * 300) := by
  have h := local_savings hm hs hL m zero_lt_one le_rfl (by simpa using hh :
    16 ≤ (1:ℝ) * h) (by simpa) hT (by linarith) (by linarith) hc
  simpa only [div_one] using h

/-- Small local approximation increment. The entry and size budgets are
for T itself. The gain need only pay for the chosen tensor exponent n.
No extension-degree constants occur in this statement. -/
theorem local_amplification (hm : HeightPrice.Menu H) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {h p : ℝ} (m : ℤ) (n : ℕ) (hn : 0 < n) (hh : 16 ≤ h)
    (hcard : 8 * log (Nat.card X) ≤ h)
    (d : 𝓞 K) (hd : d ≠ 0) (hT : Bound ((d : K) • T) h)
    (hmass : 2 * (n * h) ≤ log |(m : ℝ)|)
    (hc : ∀ w : FinPlace K, w.abv m < 1 →
      ∃ V, H.val L V ≤ ↑p ∧ ∀ x, w.abv (T x - V x) ≤ w.abv m) :
    H.val L T ≤ ↑(p + (Flat.width s + 1) * 300 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (d : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd
  have hh' : 16 ≤ n * h :=
    hh.trans (le_mul_of_one_le_left (by linarith : 0 ≤ h)
      (by exact_mod_cast (show 1 ≤ n from hn)))
  have hc' : 8 * log (Nat.card (Fin n → X)) ≤ n * h := by
    rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hcard hn'.le
  have hpow := local_transfer (p := n * p) hm hs ((L.supp_pow n).trans hL)
    m hh' hc' (hT.power n) hmass (by
      intro w hw
      obtain ⟨V, hp, hv⟩ := hc w hw
      refine ⟨tpow ((d : K) • V) n, ?_, ?_⟩
      · rw [H.val_tpow, val_smul hd', ← nsmul_eq_mul, WithBot.coe_nsmul]
        exact nsmul_le_nsmul_right hp n
      · apply tpow_congr w (w.abv.nonneg _) hw.le (hT.fin w)
        intro x
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, map_mul]
        exact (mul_le_of_le_one_left (w.abv.nonneg _) (w.abv_le_one d)).trans (hv x))
  by_cases ht : T = 0
  · simp [ht]
  rw [H.val_tpow, val_smul hd', H.val_eq_real L ht, ← WithBot.coe_nsmul,
    nsmul_eq_mul, WithBot.coe_le_coe] at hpow
  rw [H.val_eq_real L ht, WithBot.coe_le_coe]
  apply (mul_le_mul_iff_right₀ hn').mp
  rwa [mul_add, mul_div_cancel₀ _ hn'.ne']

/-- The arithmetic estimate after spending one increment on helper
selection and another on local transfer. -/
theorem small_increase (hm : HeightPrice.Menu H) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {h p : ℝ} (m : ℤ) (n : ℕ) (k : ℕ) (hk : 0 < k) (hh : 16 ≤ h)
    (hcard : 8 * log (Nat.card X) ≤ h)
    (d : 𝓞 K) (hd : d ≠ 0) (hT : Bound ((d : K) • T) h)
    (hn : 1200 * k * (Flat.width s + 1) ≤ n)
    (hmass : 2 * (n * h) ≤ log |(m : ℝ)|)
    (hc : ∀ w : FinPlace K, w.abv m < 1 →
      ∃ V, H.val L V ≤ ↑(p + 1 / (4 * k)) ∧ ∀ x, w.abv (T x - V x) ≤ w.abv m) :
    H.val L T ≤ ↑(p + 1 / (2 * k)) := by
  have hw : 0 ≤ Flat.width s := H.width_nonneg s hs
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  refine (local_amplification hm hs hL m n (by exact_mod_cast hn') hh hcard d hd hT
    hmass hc).trans (WithBot.coe_le_coe.mpr ?_)
  have hfrac : (Flat.width s + 1) * 300 / n ≤ 1 / (4 * k) := by
    rw [div_le_div_iff₀ hn' (by positivity)]
    linarith
  linarith [show (1 : ℝ) / (2 * k) = 2 * (1 / (4 * k)) by field_simp; ring]

end Consecutive.Price
