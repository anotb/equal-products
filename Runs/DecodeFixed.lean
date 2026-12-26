module

public import Runs.DecodeCertified
public import Runs.DetectIntegral

/-!
# The fixed-length detector supplies the certified readout

This is the algebraic branch. The labels are projectively scaled before
passing to the chosen Witt vectors, while the probes are left in their
original coordinates.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect.FixedSetup

open NumberField Consecutive.Realize
open Consecutive.IntegerProxy Consecutive.Price.Readout
open OAI.NumberTheory.Transcendence.PolyAction

variable {P : Params} {m A C₀ W₀ N L J : ℕ} {len : Entry L J → ℕ}
  {wx wy ω Δ g rs qs R : ℝ} {T J₀ U : ℕ} {sep ρ : ℝ}
  {Q : ProbeParameters} [Finite Q.I] [Fintype Q.Target] [DecidableEq Q.Target]
  {K : Type} [Field K] [NumberField K]
  {δ : Q.Target → ℤ} {t : Q.Target → Slot len → ℤ}
  {x : Q.I × Q.Target → Slot len → 𝓞 K} {μ : Q.I × Q.Target → 𝓞 K}

/-- For every sufficiently large certificate prime and every Witt reduction,
the ordinary rows give the common decoder needed in the price comparison. -/
theorem certified
    (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    (hs : Q.s = m+1)
    (hd : ((m:ℝ)+3)*(fixedC P A C₀ W₀ N R+3)+1 ≤ Q.σ.Cstar)
    (hρ : Q.σ.rho ≤ ρ/2)
    (ht : ∀ i, Target P (δ i) (t i)) (hδ : ∀ i, |δ i| ≤ P.k)
    (hinj : Function.Injective δ)
    (hx : ∀ i, x (Q.star,i) = Int.castRingHom (𝓞 K) ∘ t i)
    (hc : IntegralLabels P x)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hsep : Fintype.card Q.Target * wx ≤ sep)
    (hT : 1 ≤ ρ*T) (hdim : Fintype.card (Slot len) ≤ T) (hj : J₀ = ⌊ρ*T⌋₊)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U)
    (hμ : ∀ i, μ i ≠ 0) (hone : ∀ i, μ (Q.star,i) = 1)
    {r : Rows Q (Decode.Row (h.rows T)) (Mon (Slot len) J₀) (𝓞 K)}
    (hr : ∀ i a, (r i a).map (algebraMap (𝓞 K) K) =
      Fibre.binomialProbe .x P.B₀ U T J₀ J₀ (h.rows T)
        (Decode.multiplier (ordinaryMultiplier K P len) T J₀) (algebraMap (𝓞 K) K ∘ x i) a) :
    Certified T r (fun i => homogeneous (μ i) (x i)) :=
  Decode.certified_of_eventual hs hd hρ
    (h.eventually_reduced (target := Prod.mk Q.star)
      (f := algebraMap (𝓞 K) K) (fun _ _ he => Subtype.ext he)
      ht hδ hinj hx hc plan hsep hT hdim hj hU hnU hμ hone hr)

end Consecutive.Detect.FixedSetup
