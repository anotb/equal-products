module

public import Runs.DecodeFixed
public import Runs.DetectCertificates
public import Runs.RankFibreCert

/-!
# Ordinary and coupled integral matrices at the same algebraic labels

The target and helper matrices use the same label coordinates, grid
and row set as the projective decoder. The compensation for the
order-dependent denominator is performed after reduction.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect.FixedSetup

open Consecutive.Rank.FibrePair
open NumberField Consecutive.Realize
open Consecutive.IntegerProxy Consecutive.Price.Readout
open OAI.NumberTheory.Transcendence.PolyAction

variable {P : Params} {m A C₀ W₀ N L J : ℕ} {len : Entry L J → ℕ}
  {wx wy ω Δ g rs qs R : ℝ} {T J₀ U : ℕ} {sep ρ : ℝ}
  {Q : ProbeParameters} [Finite Q.I] [Fintype Q.Target] [DecidableEq Q.Target]
  {K : Type} [Field K] [NumberField K]
  {δ : Q.Target → ℤ} {t : Q.Target → Slot len → ℤ}
  {x : Q.I × Q.Target → Slot len → 𝓞 K} {μ : Q.I × Q.Target → 𝓞 K}


/-- The coordinate register has one place per target and retained order. -/
def tagSize (Q : ProbeParameters) [Fintype Q.Target] (J₀ : ℕ) : ℕ :=
  Fintype.card Q.Target * (J₀/2 + 1)

abbrev Matrices (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    (Q : ProbeParameters) [Fintype Q.Target] (U T J₀ : ℕ)
    (x : Q.I × Q.Target → Slot len → 𝓞 K) :=
  Model (P := Q) Slot.x P.B₀ U T (J₀/2) J₀ (tagSize Q J₀)
    (h.rows T) (ordinaryMultiplier K P len) x

def model (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hT : 0 < T) (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U)
    (hL : tagSize Q J₀ ≤ U*T)
    (hB : ∀ i, BinomialPoint P.B₀ U (x i .x)) :
    h.Matrices Q U T J₀ x :=
  build_fixed Slot.x P.B₀ U T (J₀/2) J₀ (tagSize Q J₀) (h.rows T)
    P.b P.m (digitPoly len .D) (digitPoly len .Y) x
    (fun i => (hB i).jetLabel coefficient) hnU hT hL (fun a _ hi => h.row_lt plan hU hT a hi)

theorem model_certified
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
    (M : h.Matrices Q U T J₀ x) :
    Certified T M.S (fun i => homogeneous (μ i) (x i)) :=
  M.certified (h.certified hs hd hρ ht hδ hinj hx hc plan hsep hT hdim hj hU hnU
    hμ hone M.full_eq)

omit [Finite Q.I] [DecidableEq Q.Target] in
theorem model_small [Nonempty Q.Target]
    (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    (M : h.Matrices Q U T J₀ x) (hT : 0 < T) (hL : tagSize Q J₀ ≤ U*T)
    {S : Finset (Helpers Q)} (hS : (S.card : ℝ) ≤ Real.exp (101*Q.X)) :
    SmallTags M.W ((Fintype.card Q.Target:ℝ)*((J₀/2)/6+1:ℕ)) S :=
  M.small h.adm.clearing hT hL rfl (by omega) hS

end Consecutive.Detect.FixedSetup
