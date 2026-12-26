module

public import Runs.DetectIntegral
public import Runs.FibreDivisor

/-!
# Integral probe matrices in a common ring of coefficients

Only the distinguished coordinate must be checked against the normalized
binomial basis. Any other entries of the label may be arbitrary elements
of the integral coefficient ring. This permits unrelated algebraic fibers
at different helper primes.
-/

@[expose] public section
noncomputable section

namespace Consecutive.Detect

open MvPolynomial Consecutive.Realize
open OAI.NumberTheory.Transcendence.PolyAction

variable {S K σ : Type} [CommRing S] [Field K] [CharZero K]
  {B U d n T J j a c : ℕ}

/-- Integer or a translate of a root on the specified binomial fiber. -/
def BinomialPoint (B U : ℕ) (x : S) : Prop :=
  (∃ t : ℤ, x = t) ∨ ∃ (d : ℕ) (α : S) (u r : ℤ), 0 < d ∧ B = Fibre.clearing d U ∧
    x = α + u ∧ (ascPochhammer S d).eval (α+1) = d.factorial * (r : S)

theorem BinomialPoint.jetLabel (f : S →+* K) {x : σ → S} {q : σ}
    (h : BinomialPoint B U (x q)) :
    Fibre.JetLabel f q B U (f ∘ x) := by
  refine ⟨fun i => ⟨x i,rfl⟩, ?_⟩
  intro m hm v
  rw [Function.comp_apply]
  rcases h with ⟨t,ht⟩ | ⟨d,α,u,r,hd,rfl,hx,hr⟩
  · rw [ht,map_intCast]
    have hh := (Fibre.integer_jetLabel K () B U (fun _ : Unit => t)).binomials m hm v
    obtain ⟨a,ha⟩ := hh
    exact ⟨a, by rw [map_intCast]; exact ha⟩
  · rw [hx,map_add,map_intCast,add_assoc,← Int.cast_add]
    apply Fibre.clearing_mul_multichoose_mem (S:=f.range) (α:=f α) hd ⟨α,rfl⟩ _ hm
    have hα := congrArg f hr
    rw [map_rising,map_mul,map_add,map_one,map_natCast,map_intCast] at hα
    rw [Fibre.multichoose_of_root hα]
    exact intCast_mem _ _

/-- Every entry of the two coupled matrices lifts over the same coefficient
ring, with the two evaluation powers entirely independent. -/
theorem BinomialPoint.coupled_entry (f : S →+* K) {x : σ → S} {q : σ}
    (h : BinomialPoint B U (x q)) (hn : n ≤ U)
    {I : Bool → Finset (σ →₀ ℕ)}
    (hT : 0 < T) (hi : ∀ t, ∀ i ∈ I t, i q < U*T)
    (ha : a < U*T) (hc : c < U*T) (hj : j ≤ J)
    (b m : ℕ) (D Y : MvPolynomial σ ℤ) (alt : Bool)
    (row : Decode.Row I) (u : Mon σ j) :
    Fibre.coupledProbe q B U T J j I (Fibre.multiplier K q B n b m D Y)
      (f ∘ x) alt a c row u ∈ f.range := by
  have hZ := h.jetLabel f
  have hQ := hZ.multiplier_mem hn b m D Y
  rw [Fibre.coupledProbe, Matrix.of_apply]
  split
  · have hp := Subring.pow_mem _ hQ (Fibre.blockExponent T J alt)
    rw [← map_pow] at hp
    exact hZ.probeEntry_mem hT (hi _ _ row.2.property) ha hc (u.le.trans hj) hp
  · exact zero_mem _

/-- In particular one integral matrix specializes to exactly the ordinary
binomial probe in the given field. -/
theorem BinomialPoint.matrix (f : S →+* K) {x : σ → S} {q : σ}
    (h : BinomialPoint B U (x q)) (hn : n ≤ U) (hu : 0 < U)
    {I : Bool → Finset (σ →₀ ℕ)}
    (hT : 0 < T) (hi : ∀ t, ∀ i ∈ I t, i q < U*T)
    (J b m : ℕ) (D Y : MvPolynomial σ ℤ) (alt : Bool) :
    ∃ r : Matrix (Decode.Row I) (Mon σ J) S,
      r.map f = Fibre.binomialProbe q B U T J J I
        (Decode.multiplier (Fibre.multiplier K q B n b m D Y) T J) (f ∘ x) alt := by
  have h0 := Nat.mul_pos hu hT
  let M := Fibre.coupledProbe q B U T J J I (Fibre.multiplier K q B n b m D Y)
    (f ∘ x) alt 0 0
  have he (i j) : ∃ r : S, f r = M i j :=
    h.coupled_entry f hn hT hi h0 h0 le_rfl b m D Y alt i j
  choose r hr using he
  refine ⟨Matrix.of r, ?_⟩
  rw [← Decode.coupled_zero]
  exact Matrix.ext fun i j => hr i j

end Consecutive.Detect
