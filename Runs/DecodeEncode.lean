module

public import Runs.DecodeWeights
public import OAI.NumberTheory.ABC.Residual.HassePower

/-!
# Weighted displacement encoding

This adapts OpenAI's ABC.Split.Factor and ABC.Split.DisplacementEncoding
(Apache 2.0). The Witt degree of the encoded polynomial is bounded via
energy. The remaining ordinary variables can each have their own cost.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

/-- Factor base powers off a slot monomial. Bulk degree goes into base
powers; energy bounds the degree of the residual monomial up to the
rounding loss in each base slot. -/
theorem weighted_factor_base {σ τ R : Type*} [Fintype σ] [Fintype τ] [Zero τ]
    [CommSemiring R] {P : ℕ} (hP : 0 < P)
    (w e : σ × τ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hbase : ∀ i, w (i, 0) = 1)
    (he : ∀ i, e (i, 0) = 0) (hed : ∀ i j, j ≠ 0 → w (i, j) ≤ e (i, j))
    (v : σ → ℝ) (hv : ∀ i, 0 ≤ v i)
    (m : σ × τ →₀ ℕ) (a : R) :
    ∃ (d : σ →₀ ℕ) (r : σ × τ →₀ ℕ),
      Finsupp.weight w r ≤ Finsupp.weight e m + Fintype.card σ * (P : ℝ) ∧
      (P : ℝ) * weight v d ≤ weight (fun i => v i.1 * w i) m ∧
      monomial m a = monomial r a *
        aeval (fun i => X (i, 0) ^ P) (monomial d (1 : R)) := by
  classical
  let d := Finsupp.equivFunOnFinite.symm fun i => m (i, 0) / P
  let r := Finsupp.equivFunOnFinite.symm fun x => if x.2 = 0 then m x % P else m x
  have tail (i : σ) (j : τ) (hj : j ∈ Finset.univ.erase 0) : r (i, j) = m (i, j) :=
    ite_eq_right (Finset.mem_erase.mp hj).1
  refine ⟨d, r, ?_, ?_, ?_⟩
  · rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : τ)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : τ)), he, smul_zero, add_zero, hbase]
    refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
    · rw [tail _ _ hj]
      exact nsmul_le_nsmul_right (hed _ _ (Finset.mem_erase.mp hj).1) _
    · simpa [r] using (Nat.mod_lt (m (i, 0)) hP).le
  · rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_trans ?_
      (Finset.single_le_sum (fun j _ => smul_nonneg (Nat.zero_le _)
        (mul_nonneg (hv i) (hw (i, j)))) (Finset.mem_univ 0))
    simp only [hbase, nsmul_eq_mul, mul_one]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hv i)
    exact_mod_cast Nat.mul_div_le (m (i, 0)) P
  · rw [aeval_monomial, map_one, one_mul, monomial_eq, monomial_eq, mul_assoc]
    congr 1
    rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, Fintype.prod_prod_type,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : τ)),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : τ)), mul_assoc]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by rw [tail i j hj]
    · rw [← pow_mul, ← pow_add]
      simp [r, d, Nat.mod_add_div]

variable {σ K : Type*} [Field K] {s : ℕ} [NeZero s]

/-- A low-degree representative for `Φ` modulo high displacement powers,
with prescribed divisor. The bounds are for the complementary
factor `B`. -/
def CostEncoded (v : σ → ℝ) (p L : ℕ) (h : MvPolynomial σ K) (wd : ℝ) (td : ℝ) (Φ : Mixed σ s K) : Prop :=
  ∃ B : Mixed σ s K, WittDeg p wd B ∧ Deg v td B ∧
    DisplacementAgreement p L (ordinary h * B) Φ

variable {p : ℕ} {h : MvPolynomial σ K} {wd : ℝ} {L : ℕ} {v : σ → ℝ} {td : ℝ}
  {Φ Φ' : Mixed σ s K}

theorem CostEncoded.of_matches_zero (hΦ : DisplacementAgreement p L Φ 0) :
    CostEncoded v p L h wd td Φ :=
  ⟨0, .zero, Deg.zero, fun c hc => by rw [mul_zero]; exact c.symm (hΦ c hc)⟩

theorem CostEncoded.zero : CostEncoded v p L h wd td (0 : Mixed σ s K) :=
  CostEncoded.of_matches_zero fun c _ => c.refl _

theorem CostEncoded.add (hΦ : CostEncoded v p L h wd td Φ)
    (hΦ' : CostEncoded v p L h wd td Φ') :
    CostEncoded v p L h wd td (Φ + Φ') := by
  obtain ⟨B, hw, ht, hz⟩ := hΦ
  obtain ⟨B', hw', ht', hz'⟩ := hΦ'
  refine ⟨B + B', hw.add hw', ht.add ht', fun c hc => ?_⟩
  rw [mul_add]
  exact c.add (hz c hc) (hz' c hc)

theorem CostEncoded.sum {ι : Type*} {t : Finset ι} {a : ι → Mixed σ s K}
    (ha : ∀ i ∈ t, CostEncoded v p L h wd td (a i)) :
    CostEncoded v p L h wd td (∑ i ∈ t, a i) :=
  Finset.sum_induction _ _ (fun _ _ => CostEncoded.add) CostEncoded.zero ha

/-- One term after separating base powers. Expand jointly with
the prescribed powers, discarding high displacement powers and
removing the divisor from low-order coefficients. -/
theorem costEncoded_term {m : WP σ s K} {w : ℝ} {r : MvPolynomial σ K}
    (hm : Deg (wt p) w m)
    (hw : w + P p s * L ≤ wd)
    (hv : ∀ i, 0 ≤ v i) (hr : Deg v td r)
    (hdiv : ∀ k : σ →₀ ℕ, k.degree ≤ L → h ∣ hasse k (h * r)) :
    CostEncoded v p L h wd td (C (m * aeval (basePow p s) (h * r))) := by
  rw [map_mul, taylor, Finset.mul_sum]
  refine CostEncoded.sum fun k hk => ?_
  rw [← mul_assoc]
  rcases le_or_gt k.degree L with hk' | hk'
  · obtain ⟨q, hq⟩ := hdiv k hk'
    rw [hq, map_mul, mul_left_comm, mul_assoc]
    refine ⟨_, ?_, ?_, fun c _ => c.refl _⟩
    · refine (((WittDeg.C hm).mul (.ordinary q)).mul (degree_displacement k)).mono ?_
      rw [add_zero]
      refine le_trans ?_ hw
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') P_nonneg)
    · have hq' := hasse_quotient_cost hr hk hq
      have hr' : Deg v (td - weight v k) (C m * ordinary q : Mixed σ s K) :=
        (hq'.map C).C_mul m
      exact (hr'.mul (displacement_cost (basePow p s) hv k)).mono (sub_add_cancel ..).le
  · refine CostEncoded.of_matches_zero fun c hc => ?_
    refine c.trans (c.mul (c.refl _) (hc k hk')) ?_
    rw [mul_zero]; exact c.refl _

/-- A prescribed polynomial factor `h*a` on base powers,
times a residual with bounds for both degree and energy.
We encode this with factor `h`. -/
theorem costEncoded_residual [Fact p.Prime] [Fintype σ]
    {M E : ℝ} {a : MvPolynomial σ K} {R : WP σ s K}
    (hv : ∀ i, 0 ≤ v i) (hM : Deg (scaledWt p v) (M * P p s) R)
    (hE : Deg (energy p) E R)
    (ht : Deg v (td - M) a)
    (hw : E + Fintype.card σ * P p s + P p s * L ≤ wd)
    (hdiv : ∀ (q : MvPolynomial σ K) (k : σ →₀ ℕ), k.degree ≤ L →
      h ∣ hasse k (h * a * q)) :
    CostEncoded v p L h wd td (C (aeval (basePow p s) (h * a) * R)) := by
  rw [R.as_sum, Finset.mul_sum, map_sum]
  refine CostEncoded.sum fun m hm => ?_
  have wn (i : σ × Fin s) : 0 ≤ wt p i := pow_nonneg (Nat.cast_nonneg _) _
  have we (i : σ) (j : Fin s) (hj : j ≠ 0) :
      wt p (i, j) ≤ energy p (i, j) := by
    have hj' : 1 ≤ j.val := Nat.pos_of_ne_zero fun h' => hj (Fin.ext h')
    exact le_mul_of_one_le_left (wn _) (by exact_mod_cast hj')
  obtain ⟨k, r, hr, hk, heq⟩ := weighted_factor_base (P := p ^ (s-1))
    (pow_pos (Fact.out : p.Prime).pos _) (wt p) (energy p) wn
    (by simp [wt]) (by simp [energy]) we v hv m (coeff m R)
  rw [heq]
  change CostEncoded v _ _ _ _ _ (C (_ * (_ * aeval (basePow p s) _)))
  rw [mul_left_comm, ← map_mul, mul_assoc h]
  rw [Nat.cast_pow] at hr hk
  refine costEncoded_term (Deg.monomial ?_) hw hv ?_ ?_
  · exact hr.trans (add_le_add (hE m hm) le_rfl)
  · have hk' : weight v k ≤ M := by
      refine (mul_le_mul_iff_left₀ (P_pos (p := p) (s := s))).mp ?_
      rw [mul_comm]
      exact hk.trans (hM m hm)
    exact (ht.mul (Deg.monomial hk')).mono (sub_add_cancel ..).le
  · simpa only [← mul_assoc] using hdiv (monomial k 1)

/-- Residual coefficients can use the same degree and energy bounds as
the initial representative after division by a nonzero polynomial. -/
theorem degree_of_factor {δ : ℝ} {v : σ → ℝ}
    {f g : MvPolynomial σ K} (hv : ∀ i, 0 ≤ v i)
    (hf : f ≠ 0) (hfg : Deg v δ (f*g)) : Deg v δ g := by
  obtain ⟨m, hm⟩ := support_nonempty.mpr hf
  exact fun _ hn => (le_add_of_nonneg_left (weight_nonneg hv m)).trans
    (product_bound hfg hm hn)

/-- One prescribed factor, with all but the first L copies retained. -/
theorem encode_powers [Fact p.Prime] [Fintype σ] {T : ℕ}
    {M E c : ℝ} {q : MvPolynomial σ K} {R : WP σ s K}
    (hv : ∀ i, 0 ≤ v i) (hT : L ≤ T)
    (hM : Deg (scaledWt p v) (M * P p s) R)
    (hE : Deg (energy p) E R)
    (hw : E + Fintype.card σ * P p s + P p s * L ≤ wd)
    (hq : Deg v c q) :
    CostEncoded v p L (q ^ (T - L)) wd (M + L * c)
      (C (aeval (basePow p s) q ^ T * R)) := by
  have hs : q ^ (T - L) * q ^ L = q ^ T := by rw [← pow_add, Nat.sub_add_cancel hT]
  rw [← map_pow, ← hs]
  refine costEncoded_residual hv hM hE ((hq.pow L).mono ?_) hw ?_
  · linarith
  · intro r k hk
    rw [hs]
    simpa only [Finset.prod_singleton] using
      OAI.NumberTheory.ABC.Residual.dvd_hasse_prod_pow_mul ({()} : Finset Unit)
        (fun _ => q) (fun _ => T) r k hk

end Consecutive.Decode
