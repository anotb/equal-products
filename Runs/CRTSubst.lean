module

public import Runs.CRTPieces
public import Runs.WittContact

/-!
# Clearing the denominators on the bounded homogeneous pieces

After the two complementary Witt products are cleared, the two
coordinates are scaled by a common Teichmüller factor. Each piece
carries a power of its own weight, padded to the same exponent.
-/

@[expose] public section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
open CSym Five
variable {n B Q t : ℕ} {P dx dy E : ℝ}

/-- Polynomial data for a single pair of marks. The intended common
Teichmüller factor is the depleted base product raised to s. -/
structure Setup (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] where
  u : Bool → W p s (WP Five s K)
  scale : WP Five s K
  r : CSym → W p s (WP Five s K)
  center : (Five → W p s K) → Prop
  budget : (Five → ℝ) → ℝ
  budget_nonneg : ∀ v, (∀ i, 0 ≤ v i) → 0 ≤ budget v
  scale_degree : ∀ v, (∀ i, 0 ≤ v i) → Deg (scaledWt p v) (budget v) scale
  scale_energy : Deg (energy p) 0 scale
  u_degree : ∀ v, (∀ i, 0 ≤ v i) → ∀ i, WDeg (scaledWt p v) (v (coord i)) (u i)
  u_energy : ∀ i, WEnergy (energy p) (u i)
  r_degree : ∀ v, (∀ i, 0 ≤ v i) → ∀ i, WDeg (scaledWt p v) (budget v) (r i)
  r_energy : ∀ i, WEnergy (energy p) (r i)
  r_divisor : r divisor = wx common
  identity : ∀ i, r divisor * r (quotient i) + r (remainder i) = W.teich scale * u i
  vanishing : ∀ z, center z → ∀ i,
    WLow (wt p) 1 (W.map (shift z) (r (remainder i)))

variable (a : Setup p s K)

omit [NeZero s] in
theorem eval_raw {f : WP Bool s K} (h : Homog (wt p) n f) :
    waeval a.r (raw p f) = a.scale^n * waeval a.u f := by
  rw [raw, algHom_waeval, ← aeval_teich h]
  exact waeval_congr (fun i => by
    rw [map_add, map_mul, map_waeval_wx, map_waeval_wx, map_waeval_wx]
    exact a.identity i) f

omit [NeZero s] in
theorem high_jet {F : WP CSym s K} (h : High (remWeight p) P F)
    {z : Five → W p s K} (hz : a.center z) :
    High (wt p) P (shift z (waeval a.r F)) := by
  rw [algHom_waeval]
  refine h.waeval fun i j => ?_
  cases i with
  | remainder i => exact a.vanishing z hz i j
  | _ => simp only [remWeight, scaledWt, zero_mul]; exact Low.any (wt_nonneg p)

omit [NeZero s] in
theorem transfer_degree {F : WP CSym s K} {d : ℝ} (hF : Deg (wt p) d F)
    {v : Five → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Deg (scaledWt p v) (a.budget v * d) (waeval a.r F) :=
  (hF.scaled (a.budget_nonneg v hv)).waeval fun i j => a.r_degree v hv i j

theorem homogeneous_transfer {f : WP Bool s K}
    (h : Homog (wt p) n f) (hn : n ≤ Q)
    (hl : Low (charge p) (B + ((s:ℝ) + 2) * P) (raw p f)) :
    ∃ L : WP Five s K,
      (∀ v, (∀ i, 0 ≤ v i) → Deg (scaledWt p v) (3 * Q * a.budget v) L) ∧
      Deg (energy p) (2 * s * Q) L ∧
      ∀ z, a.center z → Jet z P (a.scale^Q * waeval a.u f) (X (common, 0)^B * L) := by
  have hF : Deg (wt p) (2 * Q) (raw p f) :=
    raw_degree (h.deg.mono (Nat.cast_le.mpr hn))
  obtain ⟨L, hL, hj⟩ := split_divisor hl hF
  refine ⟨a.scale^(Q-n) * waeval a.r L, ?_, ?_, ?_⟩
  · intro v hv
    refine (((a.scale_degree v hv).pow (Q-n)).mul (transfer_degree a hL hv)).mono ?_
    have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
      (Nat.sub_le Q n)) (a.budget_nonneg v hv)
    linarith only [h1]
  · refine ((a.scale_energy.pow (Q-n)).mul (hL.to_energy.waeval_energy a.r_energy)).mono ?_
    linarith only [Nat.cast_nonneg (α := ℝ) Q]
  · intro z hz
    have hp := high_jet a hj hz
    rw [map_sub, map_mul, map_pow, waeval_X, a.r_divisor, slot_wx, eval_raw a h] at hp
    have hj' : Jet z P (a.scale^n * waeval a.u f) (X (common,0)^B * waeval a.r L) := hp
    apply (Jet.of_eq (g := a.scale^(Q-n) * (a.scale^n * waeval a.u f)) ?_).trans
    · exact ((hj'.mul_left _).trans (Jet.of_eq (mul_left_comm _ _ _)))
    · rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]

omit [NeZero s] in
theorem degree_eval_u {g : WP Bool s K} (hg : Bounds p dx dy E g)
    {v : Five → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Deg (scaledWt p v) (dx * v (coord false) + dy * v (coord true)) (waeval a.u g) := by
  rw [mul_comm dx, mul_comm dy]
  refine ((hg.x.scaled (hv (coord false))).add_weight (hg.y.scaled
    (hv (coord true)))).waeval fun i j => ?_
  have hh := a.u_degree v hv i j
  cases i <;> simpa [row, scaledWt, wt] using hh

/-- The intended global estimates for a cleared polynomial. -/
def Good (Q B : ℕ) (P dx dy E : ℝ) (f : WP Bool s K) : Prop :=
  ∃ L : WP Five s K,
    (∀ v, (∀ i, 0 ≤ v i) → Deg (scaledWt p v)
      (dx * v (coord false) + dy * v (coord true) + 3 * Q * a.budget v) L) ∧
    Deg (energy p) (E + 2 * s * Q) L ∧
    ∀ z, a.center z → Jet z P (a.scale^Q * waeval a.u f) (X (common, 0)^B * L)

theorem transfer {f : WP Bool s K} (hf : Bounds p dx dy E f)
    (hT : (t:ℝ) = B + ((s:ℝ) + 2) * P)
    (ht : t + E ≤ (Q:ℝ)) (hx : 0 ≤ dx) (hy : 0 ≤ dy) (he : 0 ≤ E)
    (hl : Low (charge p) t (raw p f)) : Good a Q B P dx dy E f := by
  refine pieces_induction hf ht hx hy he hl (Good a Q B P dx dy E) ?_ ?_ ?_
  · refine ⟨0, fun _ _ => Deg.zero, Deg.zero, fun z _ => ?_⟩
    simp
  · rintro f g ⟨L,hL,heL,hjL⟩ ⟨M,hM,heM,hjM⟩
    refine ⟨L+M, fun v hv => (hL v hv).add (hM v hv), heL.add heM, fun z hz => ?_⟩
    rw [map_add, mul_add, mul_add]
    exact (hjL z hz).add (hjM z hz)
  · intro u v n hn hu hv hv'
    rw [hT] at hv'
    obtain ⟨L,hL,heL,hjL⟩ := homogeneous_transfer a hv hn hv'
    refine ⟨waeval a.u u * L, fun w hw => (degree_eval_u a hu hw).mul (hL w hw),
      (hu.en.waeval_energy a.u_energy).mul heL, fun z hz => ?_⟩
    rw [map_mul, mul_left_comm, mul_left_comm (X (common,0)^B)]
    exact (hjL z hz).mul_left _

end Consecutive.WittGrid.CRT
