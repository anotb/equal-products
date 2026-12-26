module

public import Runs.DecodeReduction

/-!
# Passing to a Witt certificate prime

The characteristic-zero probes may be supplied by any integral lifts
of the ordinary coefficients. At all sufficiently large residue primes,
the formula in the residue field is forced by the integral entries.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ K R ι Λ Υ : Type} [CommRing R] [Field K] [DecidableEq σ]
    [DecidableEq Λ] {p s T B N n b m J : ℕ} [Fact p.Prime] [NeZero s]
    {x : ι → σ → R} {target : Λ → ι} {z : ι → Υ → W p s (ZMod p)}
    {I : Bool → Finset (σ →₀ ℕ)}
    {r : ι → Bool → Matrix (Row I) (Mon σ J) R} {d ρ : ℝ}

omit [DecidableEq σ] in
theorem center_map (φ : R →+* W p s (ZMod p)) (y : σ → R) :
    center (φ ∘ y) = W.base.comp φ ∘ y := by
  funext i
  simp only [center, Function.comp_apply, RingHom.comp_apply, ZMod.pow_card_pow]

theorem SimCert.binomial_reduction {f : R →+* K} (φ : R →+* W p s (ZMod p))
    (hf : Function.Injective f)
    (hN : (N.factorial : K) ≠ 0) (hp : N < p) (hn : n ≤ N)
    (hT : 0 < T) (hpos : 0 < N) {q : σ}
    (hi : ∀ t, ∀ i ∈ I t, i q < N*T)
    {D Y : MvPolynomial σ ℤ}
    (hr : ∀ i t, (r i t).map f = Fibre.binomialProbe q B N T J J I
      (multiplier (Fibre.multiplier K q B n b m D Y) T J) (f ∘ x i) t)
    (h : SimCert z
      (fun i => Fibre.binomialProbe q B N T J J I
        (multiplier (Fibre.multiplier (ZMod p) q B n b m D Y) T J) (center (φ ∘ x i)))
      false target d ρ) :
    SimCert z (fun i t => (r i t).map (W.base.comp φ)) false target d ρ := by
  have hN' : (N.factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff _ p, (Fact.out : p.Prime).dvd_factorial]
    exact hp.not_ge
  have he (i : ι) (t : Bool) :
      (r i t).map (W.base.comp φ) = Fibre.binomialProbe q B N T J J I
        (multiplier (Fibre.multiplier (ZMod p) q B n b m D Y) T J)
        (center (φ ∘ x i)) t := by
    rw [center_map]
    exact reduce_binomial _ hf hN hN' hn hT hpos hi (x := x i) (hr i t)
  simp only [he]
  exact h

theorem SimCert.probe_reduction (φ : R →+* W p s (ZMod p))
    {h : Bool → MvPolynomial σ R}
    (cert : SimCert z
      (fun i => probe J I (fun a => map (W.base.comp φ) (h a)) (center (φ ∘ x i)))
      false target d ρ) :
    SimCert z (fun i t => (probe J I h (x i) t).map (W.base.comp φ)) false target d ρ := by
  simp only [map_probe]
  simp only [center_map] at cert
  exact cert

end Consecutive.Decode
