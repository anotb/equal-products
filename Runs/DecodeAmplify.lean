module

public import Runs.DecodeSimultaneous
public import OAI.NumberTheory.EffectiveVojta.Obstruction.AmplifiedAgreement
public import OAI.NumberTheory.ABC.Witt.Bounds

/-!
# From two shallow representatives to the simultaneous decoder

All costs are measured in units of P. There is no upper bound on the
number of targets and no dependence on the minimum weight in the
resulting Witt degree. The radius is J times P.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
open OAI.NumberTheory.Transcendence.PolyAction

variable {σ K Λ ι : Type*} [Field K] {p s J T : ℕ} 
  {v : σ → ℝ} {b c d : ℝ} {F G : WP σ s K} {q : MvPolynomial σ K}
  {z : ι → σ → W p s K} {target : Λ → ι}

theorem residual_exists [NeZero s] (hv : ∀ i, 0 ≤ v i)
    (h : aeval (basePow p s) q ∣ G)
    (hG : Deg (scaledWt p v) (c * P p s) G) (hE : Deg (energy p) (c * P p s) G) :
    ∃ U : WP σ s K, G = aeval (basePow p s) q * U ∧
      Deg (scaledWt p v) (c * P p s) U ∧ Deg (energy p) (c * P p s) U := by
  by_cases h0 : G = 0
  · exact ⟨0, by rw [h0, mul_zero], .zero, .zero⟩
  obtain ⟨U, hu⟩ := h
  rw [hu] at h0 hG hE
  exact ⟨U, hu, degree_of_factor (scaledWt_nonneg p hv) (left_ne_zero_of_mul h0) hG,
    degree_of_factor (energy_nonneg p) (left_ne_zero_of_mul h0) hE⟩

theorem patch_cost (T J : ℕ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hF : Deg (scaledWt p v) (d * P p s) F) (hG : Deg (scaledWt p v) (c * P p s) G)
    (hE : Deg (energy p) (c * P p s) F) (hE' : Deg (energy p) (c * P p s) G) :
    Deg (scaledWt p v) ((T * d + ↑(2*J : ℕ) * c) * P p s)
      (patchPower T ↑(2*J : ℕ) F G) ∧
    Deg (energy p) (c * (T * P p s)) (patchPower T ↑(2*J : ℕ) F G) := by
  have hp := P_nonneg (p := p) (s := s)
  constructor
  · have h0 := mul_nonneg hc hp
    exact (deg_patchPower T _ h0 hF
      (hG.mono (le_add_of_nonneg_left (mul_nonneg hd hp)))).mono (by ring_nf; exact le_rfl)
  · refine (deg_patchPower T _ (show (0:ℝ) ≤ 0 from le_rfl) hE ?_).mono ?_
    · simpa
    · exact le_of_eq (by ring)

variable [Fintype σ] [Fact p.Prime] [NeZero s]

theorem power_encoding {R : WP σ s K} {M : ℝ} (hv : ∀ i, 0 ≤ v i)
    (hT : 2*J ≤ T) (hf : Fintype.card σ ≤ T)
    (hM : Deg (scaledWt p v) (M * P p s) R)
    (hE : Deg (energy p) (c * (T * P p s)) R) (hq : Deg v b q) :
    CostEncoded v p (2*J) (q ^ (T - 2*J)) ((c+2) * (T * P p s)) (M + ↑(2*J : ℕ)*b)
      (C (aeval (basePow p s) q ^ T * R)) := by
  refine encode_powers hv hT hM hE ?_ hq
  have hP := P_nonneg (p := p) (s := s)
  linear_combination
    (P p s) * (Nat.cast_le (α := ℝ)).mpr hf +
    (P p s) * (Nat.cast_le (α := ℝ)).mpr hT

/-- The low block has multiplier one. The high block retains all but
twice the ordinary Taylor depth in powers of q. -/
def multiplier (q : MvPolynomial σ K) (T J : ℕ) : Bool → MvPolynomial σ K
  | false => 1
  | true => q ^ (T - 2*J)

def cost (T J : ℕ) (c d : ℝ) : Bool → ℝ
  | false => T*d + ↑(2*J : ℕ)*c
  | true => T*c + ↑(2*J : ℕ)*c

/-- Amplification with a separate ordinary and Witt degree account. -/
theorem amplify (hv : ∀ i, 0 ≤ v i) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hT : 2*J ≤ T) (hf : Fintype.card σ ≤ T)
    (hF : Deg (scaledWt p v) (d * P p s) F) (hG : Deg (scaledWt p v) (c * P p s) G)
    (hE : Deg (energy p) (c * P p s) F) (hE' : Deg (energy p) (c * P p s) G)
    (hq : Deg v c q) (hdiv : aeval (basePow p s) q ∣ G)
    (hjet : ∀ i, Jet (z i) (P p s / 2) F G) (a : Bool) :
    ∃ Φ : WP σ s K,
      CostEncoded v p (2*J) (multiplier q T J a) ((c+2)*(T * P p s)) (cost T J c d a)
        (C Φ) ∧ ∀ i, Jet (z i) (J * P p s) Φ (G^T) := by
  cases a with
  | false =>
    obtain ⟨hM,hEn⟩ := patch_cost T J hc hd hF hG hE hE'
    refine ⟨patchPower T ↑(2*J : ℕ) F G, ?_, fun i => ?_⟩
    · have he := power_encoding hv hT hf hM hEn (Deg.one (R := K) (w := v) le_rfl)
      simpa only [multiplier, cost, one_pow, map_one, one_mul, mul_zero, add_zero] using he
    · have hp := P_nonneg (p := p) (s := s)
      exact (jet_patchPower T (cut := ↑(2*J : ℕ)) (by positivity) (by positivity)
        (hjet i)).mono (le_of_eq (by push_cast; ring))
  | true =>
    obtain ⟨U,hu,hM,hEn⟩ := residual_exists hv hdiv hG hE'
    refine ⟨G^T, ?_, fun i => Jet.refl _⟩
    · rw [hu, mul_pow]
      exact power_encoding (M := T*c) hv hT hf ((hM.pow _).mono (le_of_eq (by ring)))
        ((hEn.pow _).mono (le_of_eq (by ring))) hq

variable [DecidableEq σ] [DecidableEq Λ]

theorem SimCert.mono {σ ι Λ Alt Rw Col K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
    [Fintype Rw] [DecidableEq Λ] [DecidableEq Col]
    {z : ι → σ → W p s K} {S : ι → Alt → Matrix Rw Col K}
    {first : Alt} {target : Λ → ι} {D D' r r' : ℝ}
    (h : SimCert z S first target D r) (hD : D ≤ D') (hr : r' ≤ r) :
    SimCert z S first target D' r' := by
  obtain ⟨G,hG,hA,hB⟩ := h
  exact ⟨G, fun c i => (hG c i).mono hD, fun i a c k => (hA i a c k).mono hr,
    fun l c k => (hB l c k).mono hr⟩

/-- Weighted simultaneous decoding on an arbitrary finite grid. -/
theorem decode [CharP K p]
    {I : Bool → Finset (σ →₀ ℕ)}
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hT : 2*J ≤ T) (hf : Fintype.card σ ≤ T)
    (hF : Deg (scaledWt p v) (d * P p s) F) (hG : Deg (scaledWt p v) (c * P p s) G)
    (hE : Deg (energy p) (c * P p s) F) (hE' : Deg (energy p) (c * P p s) G)
    (hq : Deg v c q) (hdiv : aeval (basePow p s) q ∣ G)
    (hjet : ∀ i, Jet (z i) (P p s / 2) F G)
    (hn : ∀ l, waeval (z (target l)) G ≠ 0)
    (hx : Separated (fun l => center (z (target l))) v b)
    (hcov : ∀ a, Covers (I a) v (cost T J c d a + selectorCost b J)) :
    SimCert z (fun i => probe J I (multiplier q T J) (center (z i))) false target
      ((c+3)*(T * P p s)) (J * P p s) := by
  have hN (l : Λ) : waeval (z (target l)) (G ^ T) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (hn l)
  refine SimCert.mono (simultaneous (D := (c+2)*(T*P p s)) false hx hv' hN hcov ?_) ?_ le_rfl
  · intro a
    obtain ⟨Φ,⟨B,hW,hL,hRect⟩,hJet⟩ :=
      amplify hv hc hd hT hf hF hG hE hE' hq hdiv hjet a
    refine ⟨B,hW,hL,fun i => ?_⟩
    have hh : (J : ℝ) * P p s < P p s * (J+1) := by
      rw [mul_comm]
      exact mul_lt_mul_of_pos_left (lt_add_one _) P_pos
    refine (hRect.rect hh (z i)).trans ?_
    rw [ordShift_C]
    exact Rect.C (hJet i)
  · have hP := P_nonneg (p := p) (s := s)
    linear_combination (P p s) * (Nat.cast_le (α := ℝ)).mpr
      (show J ≤ T by omega)

end Consecutive.Decode
