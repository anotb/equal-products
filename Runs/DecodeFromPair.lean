module

public import Runs.DecodeBasis
public import Runs.DecodeBudget
public import Runs.DetectOutput
public import Runs.CRTDecoder

/-!
# From the detector pair to the decoder used in both regimes
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ K ι Λ : Type} [Field K] [Fintype σ] [DecidableEq σ] [DecidableEq Λ]
    {p m T J : ℕ} [Fact p.Prime] [CharP K p]
    {v : σ → ℝ} {Γ g c b ρ : ℝ}
    {Z : Set (σ → W p (m+1) K)} {z : ι → σ → W p (m+1) K} {target : Λ → ι}
    {F G : WP σ (m+1) K} {q : MvPolynomial σ K}

theorem from_pair
    (plan : Plan Γ g c b ρ) (hv : ∀ i, 0 < v i) (hv' : ∀ i, v i ≤ 1)
    (hT : 1 ≤ ρ*T) (hf : Fintype.card σ ≤ T) (hJ : J = ⌊ρ*T⌋₊)
    (hq : Deg v c q) (hz : ∀ i, z i ∈ Z)
    (pair : Detect.Pair v Z (z ∘ target) q (Γ-8*g) c c c F G)
    (hx : Separated (fun l => center (z (target l))) v b) :
    SimCert z (fun i => probe J (sets hv Γ g c T) (multiplier q T J) (center (z i)))
      false target ((c+3)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  obtain ⟨_,hjt,hl,_⟩ := plan.sizes hT hJ
  refine SimCert.mono (decode (F := F) (G := G) (J := J) (T := T) (fun i => (hv i).le)
    hv' plan.cost_nn plan.low_nn (by omega) hf pair.left.deg pair.right.deg
    pair.left.en pair.right.en hq pair.dvd (fun i => pair.jet _ (hz i))
    (fun l => (pair.hit l).2) hx (plan.cover hv hT hJ)) ?_ ?_
  · rw [mul_assoc]
    exact le_rfl
  · exact mul_le_mul_of_nonneg_right hl (P_nonneg (p := p) (s := m+1))

theorem fixed_from_pair
    {i₀ : σ} {B N : ℕ} {μ : ι → W p (m+1) K}
    (plan : Plan Γ g c b ρ) (hv : ∀ i, 0 < v i) (hv' : ∀ i, v i ≤ 1)
    (hT : 1 ≤ ρ*T) (hf : Fintype.card σ ≤ T) (hJ : J = ⌊ρ*T⌋₊)
    (hq : Deg v c q) (hz : ∀ i, z i ∈ Z)
    (pair : Detect.Pair v Z (z ∘ target) q (Γ-8*g) c c c F G)
    (hx : Separated (fun l => center (z (target l))) v b)
    (hμ : ∀ i, W.base (μ i) ≠ 0) (hone : ∀ l, μ (target l) = 1)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hm : ∀ t, ∀ e ∈ sets hv Γ g c T t, e i₀ < N*T) :
    SimCert (fun i => lift (μ i) (z i))
      (fun i => Fibre.binomialProbe i₀ B N T J J
        (sets hv Γ g c T) (multiplier q T J) (center (z i)))
      false target ((((m:ℝ)+3)*(c+3)+1)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  have hcert := from_pair plan hv hv' hT hf hJ hq hz pair hx
  have hT' : 0 < T := Nat.lt_of_not_ge fun h => by
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hT
    exact one_pos.not_ge hT
  have hb := binomial_cert (J₀ := J) hv (budget Γ g c T) _ hB hN hT' hm hcert
  have hc := plan.cost_nn
  refine SimCert.mono (hb.projective (by positivity) hμ hone) ?_ le_rfl
  push_cast
  have hf' : ρ/2 ≤ 1 := by linarith [plan.rho_le]
  linear_combination (T:ℝ)*(p:ℝ)^m*hf'

end Consecutive.Decode
