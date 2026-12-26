module

public import Runs.DecodeTransfer
public import Runs.PriceTrials
public import Runs.RankColumns

/-!
# The readout interface at the chosen transport scale

One may pull back a family of labels, repeat arbitrary helpers and
reduce algebraic-integer probes with a homomorphism chosen after p.
These steps preserve the simultaneous certificate.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.Transcendence.PolyAction
open NumberField Filter
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open Consecutive.Price.Readout

attribute [local instance] s_ne_zero

variable {Γ A H O σ ι Λ : Type}
variable [Fintype H] [DecidableEq O] [DecidableEq Λ]
    {p s m T : ℕ} {d r : ℝ}

theorem SimCert.pull [Fact p.Prime] {F : Type} [Field F]
    {z : ι → σ → W p s F} {S : ι → A → Matrix H O F}
    {first : A} {target : Λ → ι}
    (h : SimCert z S first target d r) (f : Γ → ι) (g : Λ → Γ)
    (hg : ∀ l, f (g l) = target l) :
    SimCert (z ∘ f) (S ∘ f) first g d r := by
  obtain ⟨G,hG,hA,hB⟩ := h
  refine ⟨G,hG,fun i a c k => hA (f i) a c k, ?_⟩
  intro l c k
  rw [Function.comp_apply, Function.comp_apply, hg]
  exact hB l c k

variable {P : ProbeParameters} {K : Type} [Field K] [DecidableEq P.Target]
  {z : P.I × P.Target → σ → 𝓞 K} {S : Rows P H O (𝓞 K)}

theorem certified_of_eventual
    (hs : P.s = m+1)
    (hd : d ≤ P.σ.Cstar) (hr : P.σ.rho ≤ r)
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p (m+1) (ZMod p)),
      SimCert (fun i => φ ∘ z i) (rowsMap S (W.base.comp φ)) false (Prod.mk P.star)
        (d*T*(p:ℝ)^m) (r*T*(p:ℝ)^m)) :
    Certified T S z := by
  unfold Certified
  have ht (s : ℕ) [NeZero s] (e : s = m+1) :
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)),
        SimCert (fun i => φ ∘ z i) (rowsMap S (W.base.comp φ)) false (Prod.mk P.star)
          (P.σ.Cstar*T*(p:ℝ)^(s-1)) (P.σ.rho*T*(p:ℝ)^(s-1)) := by
    subst s
    filter_upwards [h] with p hp
    intro _ φ
    exact (hp φ).mono (by simp only [Nat.add_sub_cancel]; gcongr)
      (by simp only [Nat.add_sub_cancel]; gcongr)
  exact ht _ hs

def castRows (R : Type) [CommRing R] (S : Rows P H O ℤ) : Rows P H O R :=
  fun i a => (S i a).map (Int.castRingHom R)

def intRows (K : Type) [Field K] (S : Rows P H O ℤ) : Rows P H O (𝓞 K) :=
  castRows (𝓞 K) S

def intPoints (K : Type) [Field K] (z : P.I × P.Target → σ → ℤ) :
    P.I × P.Target → σ → 𝓞 K :=
  fun i => Int.castRingHom (𝓞 K) ∘ z i

theorem certified_of_integer {z : P.I × P.Target → σ → ℤ} {S : Rows P H O ℤ}
    (K : Type) [Field K] (hs : P.s = m+1)
    (hd : d ≤ P.σ.Cstar) (hr : P.σ.rho ≤ r)
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      SimCert (fun i j => (z i j : W p (m+1) (ZMod p)))
        (castRows (ZMod p) S) false (Prod.mk P.star)
        (d*T*(p:ℝ)^m) (r*T*(p:ℝ)^m)) :
    Certified T (intRows K S) (intPoints K z) := by
  apply certified_of_eventual hs hd hr
  filter_upwards [h] with p hp
  intro inst φ
  have hz : (fun i => φ ∘ intPoints K z i) =
      (fun i j => (z i j : W p (m+1) (ZMod p))) := by
    funext i j
    exact map_intCast _ _
  have hS : rowsMap (intRows K S) (W.base.comp φ) =
      castRows (ZMod p) S := by
    funext i a
    ext j k
    exact map_intCast (W.base.comp φ) (S i a j k)
  rw [hz,hS]
  exact hp

end Consecutive.Decode

namespace Consecutive.Price.Readout

open OAI.NumberTheory.ABC.Witt NumberField Filter
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
attribute [local instance] s_ne_zero

/-- Pass to any integral source with a known scale for each column.
The scale may depend on the Taylor order. -/
theorem Certified.compensate {P : ProbeParameters} {K : Type} [Field K] [DecidableEq P.Target]
    {σ H O : Type} [Fintype H] [DecidableEq O] [Finite O] {T : ℕ}
    {S : Rows P H O (𝓞 K)} {z : P.I × P.Target → σ → 𝓞 K} (cert : Certified T S z)
    {S' : Rows P H O (𝓞 K)} (u : O → ℕ) (hu : ∀ k, 0 < u k)
    (he : ∀ i a t k, (u k : 𝓞 K) * S' i a t k = S i a t k) :
    Certified T S' z := by
  have hlarge : ∀ᶠ p : ℕ in atTop, ∀ k, u k < p :=
    eventually_all.mpr fun k => eventually_gt_atTop _
  unfold Certified at *
  filter_upwards [hlarge,cert] with p hp hs
  intro inst φ
  apply Rank.compensate_cert (hs φ) (fun k => (u k : ZMod p))
  · intro k
    rw [ne_eq, CharP.cast_eq_zero_iff _ p]
    exact Nat.not_dvd_of_pos_of_lt (hu k) (hp k)
  intro i a t k
  have hr := congrArg (W.base.comp φ) (he i a t k)
  rw [map_mul,map_natCast] at hr
  exact hr

end Consecutive.Price.Readout
