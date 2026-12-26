module

public import Runs.DetectReduction

/-!
# The fixed certificate over an integral ring

Fix the probe matrices, the projective scale on each center, and the
raw coordinates over a common domain integral over the integers. The
simultaneous decoder exists after every sufficiently large Witt
reduction and therefore at arbitrarily large residue primes of a
number field.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open Filter NumberField OAI.NumberTheory.ABC.Witt
open Consecutive.Realize
open OAI.NumberTheory.Transcendence.PolyAction

/-- The homogeneous label, before reduction. -/
def homogeneous {σ R : Type} [CommRing R] (μ : R) (x : σ → R) : Option σ → R
  | none => μ
  | some i => μ * x i

variable {Λ ι K S : Type} [CommRing S] [Field K]
  {p m : ℕ} [Fact p.Prime]

theorem homogeneous_map {σ : Type} (φ : S →+* W p (m+1) (ZMod p)) (μ : S) (x : σ → S) :
    φ ∘ homogeneous μ x = Decode.lift (φ μ) (φ ∘ x) := by
  funext i
  cases i
  · rfl
  · exact map_mul φ _ _

namespace FixedSetup

variable {P : Params} {A C₀ W₀ N L J : ℕ} {len : Entry L J → ℕ}
  {wx wy ω Δ g rs qs R : ℝ} {T J₀ U : ℕ} {sep ρ : ℝ}
  {δ : Λ → ℤ} {t : Λ → Slot len → ℤ}
  {target : Λ → ι} {x : ι → Slot len → S} {μ : ι → S}

/-- A row set chosen in characteristic zero. -/
def rows (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R) (T : ℕ) :=
  Decode.sets h.slot_pos (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) T

variable [Fintype Λ] [DecidableEq Λ] [CharZero K]

theorem reduced (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    {f : S →+* K} (hf : Function.Injective f)
    (ht : ∀ i, Target P (δ i) (t i)) (hδ : ∀ i, |δ i| ≤ P.k)
    (hinj : Function.Injective δ)
    (hx : ∀ i, x (target i) = Int.castRingHom S ∘ t i)
    (hc : IntegralLabels P x)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hsep : Fintype.card Λ * wx ≤ sep)
    (hT : 1 ≤ ρ*T) (hdim : Fintype.card (Slot len) ≤ T) (hj : J₀ = ⌊ρ*T⌋₊)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U)
    (hone : ∀ i, μ (target i) = 1)
    {r : ι → Bool → Matrix (Decode.Row (h.rows T)) (Mon (Slot len) J₀) S}
    (hr : ∀ i a, (r i a).map f = Fibre.binomialProbe .x P.B₀ U T J₀ J₀ (h.rows T)
      (Decode.multiplier (ordinaryMultiplier K P len) T J₀) (f ∘ x i) a)
    (φ : S →+* W p (m+1) (ZMod p))
    (hp : primeFloor P L (Fintype.card Λ) < p) (hUp : U < p)
    (hunit : ∀ i, W.base (φ (x i .unit)) ≠ 0)
    (hμ : ∀ i, W.base (φ (μ i)) ≠ 0) :
    Decode.SimCert (fun i => φ ∘ homogeneous (μ i) (x i))
      (fun i a => (r i a).map (W.base.comp φ)) false target
      ((((m:ℝ)+3)*(fixedC P A C₀ W₀ N R+3)+1)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  have hz (i : Λ) : φ ∘ x (target i) = castLabel p m (ZMod p) (t i) := by
    rw [hx i]
    funext j
    exact map_intCast φ _
  have he : Labels P (fun i => φ ∘ x i) :=
    ⟨hunit, fun i => (hc.eqs i).map φ⟩
  have hT' : 0 < T := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.cast_zero,mul_zero] at hT
    exact one_pos.not_ge hT
  have hs := h.decoder ht hδ hinj hp (target:=target) (z:=fun i => φ ∘ x i) hz he
    plan hsep hT hdim hj hU hUp (μ:=φ ∘ μ) hμ
    (fun i => by rw [Function.comp_apply,hone,map_one])
  simp_rw [homogeneous_map]
  exact Decode.SimCert.binomial_reduction (r:=r) (x:=x) (q:=Slot.x)
    (D:=digitPoly len .D) (Y:=digitPoly len .Y) (B:=P.B₀) (n:=P.n) (b:=P.b) (m:=P.m)
    φ hf (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero U)) hUp hnU hT'
    (h.adm.n.trans_le hnU) (fun a i hi => h.row_lt plan hU hT' a hi) hr hs

/-- One threshold works simultaneously for all reductions and all labels. -/
theorem eventually_reduced [IsDomain S] [Algebra.IsIntegral ℤ S] [Finite ι]
    (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    {f : S →+* K} (hf : Function.Injective f)
    (ht : ∀ i, Target P (δ i) (t i)) (hδ : ∀ i, |δ i| ≤ P.k)
    (hinj : Function.Injective δ)
    (hx : ∀ i, x (target i) = Int.castRingHom S ∘ t i)
    (hc : IntegralLabels P x)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hsep : Fintype.card Λ * wx ≤ sep)
    (hT : 1 ≤ ρ*T) (hdim : Fintype.card (Slot len) ≤ T) (hj : J₀ = ⌊ρ*T⌋₊)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U)
    (hμ : ∀ i, μ i ≠ 0) (hone : ∀ i, μ (target i) = 1)
    {r : ι → Bool → Matrix (Decode.Row (h.rows T)) (Mon (Slot len) J₀) S}
    (hr : ∀ i a, (r i a).map f = Fibre.binomialProbe .x P.B₀ U T J₀ J₀ (h.rows T)
      (Decode.multiplier (ordinaryMultiplier K P len) T J₀) (f ∘ x i) a) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : S →+* W p (m+1) (ZMod p)),
      Decode.SimCert (fun i => φ ∘ homogeneous (μ i) (x i))
        (fun i a => (r i a).map (W.base.comp φ)) false target
        ((((m:ℝ)+3)*(fixedC P A C₀ W₀ N R+3)+1)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  filter_upwards [eventually_gt_atTop (primeFloor P L (Fintype.card Λ)), eventually_gt_atTop U,
    eventually_base_nonzero m (u:=fun i => x i .unit) hc.unit,
    eventually_base_nonzero m hμ] with p hp hUp hu hm _ φ
  exact h.reduced hf ht hδ hinj hx hc plan hsep hT hdim hj hU hnU hone hr φ hp hUp (hu φ) (hm φ)

/-- Integral probes in a number field have a simultaneous certificate
at arbitrarily large primes. The ring map is shared by every target,
helper, scale and matrix entry. -/
theorem frequently_reduced [NumberField K] [Finite ι]
    (h : FixedSetup P m A C₀ W₀ N len wx wy ω Δ g rs qs R)
    {x : ι → Slot len → 𝓞 K} {μ : ι → 𝓞 K}
    (ht : ∀ i, Target P (δ i) (t i)) (hδ : ∀ i, |δ i| ≤ P.k)
    (hinj : Function.Injective δ)
    (hx : ∀ i, x (target i) = Int.castRingHom (𝓞 K) ∘ t i)
    (hc : IntegralLabels P x)
    (plan : Decode.Plan (fixedΓ P wx wy Δ) g (fixedC P A C₀ W₀ N R) sep ρ)
    (hsep : Fintype.card Λ * wx ≤ sep)
    (hT : 1 ≤ ρ*T) (hdim : Fintype.card (Slot len) ≤ T) (hj : J₀ = ⌊ρ*T⌋₊)
    (hU : fixedC P A C₀ W₀ N R + 2 < U*wx) (hnU : P.n ≤ U)
    (hμ : ∀ i, μ i ≠ 0) (hone : ∀ i, μ (target i) = 1)
    {r : ι → Bool → Matrix (Decode.Row (h.rows T)) (Mon (Slot len) J₀) (𝓞 K)}
    (hr : ∀ i a, (r i a).map (algebraMap (𝓞 K) K) =
      Fibre.binomialProbe .x P.B₀ U T J₀ J₀ (h.rows T)
        (Decode.multiplier (ordinaryMultiplier K P len) T J₀) (algebraMap (𝓞 K) K ∘ x i) a) :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (φ : 𝓞 K →+* W p (m+1) (ZMod p)),
      Decode.SimCert (fun i => φ ∘ homogeneous (μ i) (x i))
        (fun i a => (r i a).map (W.base.comp φ)) false target
        ((((m:ℝ)+3)*(fixedC P A C₀ W₀ N R+3)+1)*T*(p:ℝ)^m) (ρ/2*T*(p:ℝ)^m) := by
  apply Gamma.certificate_primes
  exact h.eventually_reduced (f:=algebraMap (𝓞 K) K) (fun _ _ he => Subtype.ext he)
    ht hδ hinj hx hc plan hsep hT hdim hj hU hnU hμ hone hr

end FixedSetup

end Consecutive.Detect
