module

public import Runs.TransportSigns
public import OAI.NumberTheory.Transcendence.Arith.Scl

@[expose] public section

/-! From raw coordinates to signed labels. Each helper has a single
fibre and embedding for every coordinate of an ordinary label. -/

noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport
open Consecutive.Flat Consecutive.Fibre

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {L : ℝ} {T d W q : ℕ} {Q : Families P.s P.s}
    {K : Type} [Field K]


open Polynomial

variable {Axis : Type} [Fintype Axis]

/-- The helper lift. The height on each representative is the sum of
absolute values of all its coefficients, bounded independently of T. -/
def RawCoords (d : ℕ) (i : P.I) [Fact (P.prime i).Prime]
    (t : Axis → ℤ) (v : Axis → 𝓞 K) (E : ℕ → 𝓞 K → 𝓞 K → Prop) : Prop :=
  ∃ (x c u k : ℤ) (z : ℤ_[P.prime i]) (r : Place (P.prime i) d P.s x c u k z)
    (f : GroupField z →+* K) (U : Axis → Polynomial ℤ),
    let g := RingOfIntegers.mapRingHom f
    let F := fibrePolynomial ℤ d c
    (∀ a, (U a).natDegree ≤ d) ∧
    (∀ a, (mass (U a) : ℝ) ≤ exp (span P 391)) ∧
    (∀ a, (P.prime i : ℤ)^P.s ∣ t a - (U a).eval x) ∧
    (∀ a, v a = g (coordinate F (U a) u k (P.prime i) P.s r.beta)) ∧
    ∀ b w w', groupReduction z b w = groupReduction z b w' → E b (g w) (g w')

theorem RawCoords.signed (A : Signing P Axis) (room : Room P Axis)
    {i : P.I} [Fact (P.prime i).Prime]
    {t : Axis → ℤ} {v : Axis → 𝓞 K} {E : ℕ → 𝓞 K → 𝓞 K → Prop}
    (h : RawCoords (P := P) d i t v E) (j : Fin P.σ.n) :
    Raw (P := P) d i (A.total j t) (∑ a, (A.M j a : 𝓞 K) * v a) E := by
  obtain ⟨x, c, u, k, z, r, f, U, hd, hm, ht, hv, he⟩ := h
  refine ⟨x, c, u, k, z, r, f, A.poly j U, A.degree hd j,
    (A.poly_mass j hm).trans room.helper_fee, ?_, ?_, he⟩
  · rw [A.poly_eval]
    exact A.total_congr j ht
  · rw [← coordinate, A.poly_coord, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hv a, map_mul, map_intCast]

/-- Projective labels, including the homogeneous coordinate, are
just ordinary coordinates here. -/
structure Coordinates (P : ProbeParameters) (d W : ℕ)
    (t : P.Target → Axis → ℤ) (v : P.I × P.Target → Axis → 𝓞 K)
    (E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop) : Prop where
  room : Room P Axis
  window : Gamma.Network.Window P d W
  lo (i) (hi : i ≠ P.star) : exp (4 * P.X) * d ≤ P.prime i
  hi (i) (h : i ≠ P.star) : P.prime i ≤ W
  small (l a) : |(t l a : ℝ)| ≤ exp (2 * P.H / P.K)
  target (l a) : v (P.star,l) a = (t l a : 𝓞 K)
  helper (i) (hi : i ≠ P.star) [Fact (P.prime i).Prime] (l) :
    RawCoords (P := P) d i (t l) (v (i,l)) (E i)

variable {t : P.Target → Axis → ℤ} {v : P.I × P.Target → Axis → 𝓞 K}
    {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}

theorem Coordinates.present (A : Signing P Axis)
    (h : Coordinates P d W t v E) :
    Presented P d W (fun j => A.total j.2 (t j.1)) (A.encode v) E := by
  refine ⟨h.window, h.lo, h.hi, fun j => (A.total_bound j.2 (h.small j.1)).trans
    h.room.target_fee, ?_, ?_⟩
  · intro j
    simp only [Signing.encode, h.target, A.total_cast]
  · intro i hi _ j
    exact (h.helper i hi j.1).signed A h.room j.2

theorem Coordinates.readers [CharZero K] (A : Signing P Axis)
    (h : Coordinates P d W t v E) :
    ∃ e : ℕ, ∀ᶠ T : ℕ in atTop,
      ∃ r : Readers P T (A.encode v) E, Fintype.card r.b.D ≤ T ^ e :=
  presented_readers (h.present A)

end Consecutive.IntegerProxy.PrimeTransport
