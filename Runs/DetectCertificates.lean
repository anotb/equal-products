module

public import Runs.DetectMatrices
public import Runs.RealizeIntegral

/-!
# A certificate from the realized algebraic labels

Integral lifts are obtained for the actual matrices rather than supplied
as assumptions. The ordinary matrices are fixed over the integers of the
common field before selecting a residue prime.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open Filter NumberField OAI.NumberTheory.ABC.Witt
open Consecutive.Realize
open OAI.NumberTheory.Transcendence.PolyAction

variable {Λ ι K : Type} [Field K] [NumberField K] {L J : ℕ} {len : Entry L J → ℕ}
  {P : Params} {m A C₀ W₀ N U T J₀ : ℕ} {wx wy ω Δ g rs qs R sep ρ : ℝ}
  {δ : Λ → ℤ} {t : Λ → Slot len → ℤ}
  {target : Λ → ι} {x : ι → Slot len → 𝓞 K} {μ : ι → 𝓞 K}

/-- Every realized label satisfies the two arithmetic assumptions for
the integral detector. -/
theorem integral_of_realized {S : Type} [CommRing S]
    {x : ι → Slot len → S} {μ : ι → S}
    (hc : ∀ i, Realized P (x i) (μ i)) : IntegralLabels P x :=
  ⟨fun i => (hc i).unit, fun i => (hc i).eqs⟩

namespace FixedSetup

variable (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
include h

theorem ordinary_matrices (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hT : 0 < T) (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U)
    (hB : ∀ i, BinomialPoint P.B₀ U (x i .x)) (J₀ : ℕ) :
    ∃ r : ι → Bool → Matrix (Decode.Row (h.rows T)) (Mon (Slot len) J₀) (𝓞 K),
      ∀ i a, (r i a).map (algebraMap (𝓞 K) K) =
        Fibre.binomialProbe .x P.B₀ U T J₀ J₀ (h.rows T)
          (Decode.multiplier (ordinaryMultiplier K P len) T J₀) (algebraMap (𝓞 K) K ∘ x i) a := by
  choose r hr using fun i a => (hB i).matrix (algebraMap (𝓞 K) K) hnU (h.adm.n.trans_le hnU)
    (I := h.rows T) hT (fun a _ hi => h.row_lt plan hU hT a hi) J₀
    P.b P.m (digitPoly len .D) (digitPoly len .Y) a
  exact ⟨r,hr⟩

variable [Fintype Λ] [DecidableEq Λ] [Finite ι]

/-- The raw data produce matrices over the ring of integers and one
projective decoder for every sufficiently large Witt reduction. -/
theorem certificates
    (ht : ∀ i, Target P (δ i) (t i)) (hδ : ∀ i, |δ i| ≤ P.k)
    (hinj : Function.Injective δ)
    (hx : ∀ i, x (target i) = Int.castRingHom (𝓞 K) ∘ t i)
    (hc : ∀ i, Realized P (x i) (μ i))
    (hB : ∀ i, BinomialPoint P.B₀ U (x i .x))
    (hone : ∀ i, μ (target i) = 1)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hsep : Fintype.card Λ * wx ≤ sep)
    (hT : 1 ≤ ρ*T) (hdim : Fintype.card (Slot len) ≤ T) (hj : J₀ = ⌊ρ*T⌋₊)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U) :
    ∃ r : ι → Bool → Matrix (Decode.Row (h.rows T)) (Mon (Slot len) J₀) (𝓞 K),
      (∀ i a, (r i a).map (algebraMap (𝓞 K) K) =
        Fibre.binomialProbe .x P.B₀ U T J₀ J₀ (h.rows T)
          (Decode.multiplier (ordinaryMultiplier K P len) T J₀) (algebraMap (𝓞 K) K ∘ x i) a) ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p (m+1) (ZMod p)),
        Decode.SimCert (fun i => φ ∘ homogeneous (μ i) (x i))
          (fun i a => (r i a).map (W.base.comp φ)) false target
          ((((m:ℝ)+3)*(fixedC P A C₀ W₀ N R+3)+1)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  have hT' : 0 < T := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.cast_zero,mul_zero] at hT
    exact one_pos.not_ge hT
  obtain ⟨r,hr⟩ := h.ordinary_matrices plan hT' hU hnU hB J₀
  exact ⟨r,hr,h.eventually_reduced (f:=algebraMap (𝓞 K) K) (fun _ _ he => Subtype.ext he)
    ht hδ hinj hx (integral_of_realized hc) plan hsep hT hdim hj hU hnU
    (fun i => (hc i).scale) hone hr⟩

end FixedSetup

end Consecutive.Detect
