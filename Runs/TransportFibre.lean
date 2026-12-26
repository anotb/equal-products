module

public import Runs.TransportColumn
public import Runs.TransportEmbed
public import Runs.GammaMiddle

@[expose] public section

/-!
# From the arithmetic fibre to a simultaneous transport

A label is presented by a polynomial at the chosen integral root of the
fibre. A local homomorphism carries the individual field into a common
number field. We request compatibility exactly for the places assigned
to this embedding. The output matrix itself is chosen only once.
-/

noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport
open Consecutive.Flat Consecutive.Fibre

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {L : ℝ} {T d W q : ℕ} {Q : Families P.s P.s}
    {K : Type} [Field K]


/-- A scalar label of the algebraic fibre. The last condition specifies
any family of tests passed by equality in this particular local ring. -/
def Raw (d : ℕ) (i : P.I) [Fact (P.prime i).Prime] (t : ℤ) (v : 𝓞 K)
    (E : ℕ → 𝓞 K → 𝓞 K → Prop) : Prop :=
  ∃ (x c u k : ℤ) (z : ℤ_[P.prime i]) (r : Place (P.prime i) d P.s x c u k z)
    (f : GroupField z →+* K) (U : Polynomial ℤ),
    let g := RingOfIntegers.mapRingHom f
    let F := fibrePolynomial ℤ d c
    U.natDegree ≤ d ∧ (mass U : ℝ) ≤ exp (span P 390) ∧
    (P.prime i : ℤ)^P.s ∣ t - U.eval x ∧
    v = g (scaleAt F u k (P.prime i) P.s r.beta * atRoot U r.beta) ∧
    ∀ b w w', groupReduction z b w = groupReduction z b w' → E b (g w) (g w')

/-- The proxy and its correction apply to any common list realizing
the buffer with the prescribed repetition count. -/
def Delivers (P : ProbeParameters) (d W : ℕ) (L : ℝ) (q T : ℕ) (Q : Families P.s P.s)
    (i : P.I) (t : ℤ) (v : 𝓞 K) (E : ℕ → 𝓞 K → 𝓞 K → Prop) (w : ℤ) : Prop :=
  |(w : ℝ)| ≤ exp (span P 388) ∧ (P.prime i : ℤ)^P.s ∣ t - w ∧
  ∀ (y : P.I → Column P → ℤ) (b : Buffered P L T Q.onInt y),
    Gamma.Network.extra P d W L q ∣ Fintype.card b.D →
    ∀ j, y i j = w → b.Sent i j v (E (P.prec T))

theorem Raw.proxy (C : Setup P) (w : Gamma.Network.Window P d W) (hL : span P 300 ≤ L)
    (str : Q.Strong (Gamma.fullFlag P.s) P.σ.a C.q)
    {i : P.I} [hl : Fact (P.prime i).Prime] (hi : i ≠ P.star)
    (hlo : exp (4 * P.X) * d ≤ P.prime i) (hhi : P.prime i ≤ W)
    {t : ℤ} {v : 𝓞 K} {E : ℕ → 𝓞 K → 𝓞 K → Prop}
    (a : Raw (P := P) d i t v E) :
    ∃ u, Delivers P d W L C.q C.T Q i t v E u := by
  obtain ⟨x, c, u, k, z, r, f, U, hd, hm, ht, hv, he⟩ := a
  obtain ⟨j₀, hb, hj, trip⟩ := Gamma.Network.middle C w hL str hi hlo hhi r hd hm
  refine ⟨j₀, hb, ?_, ?_⟩
  · have dv := dvd_trans (pow_dvd_pow (P.prime i : ℤ) (show P.s ≤ 2 * P.s by omega)) hj
    simpa only [sub_sub_sub_cancel_right] using dvd_sub ht dv
  intro y b hvd j hval
  obtain ⟨V, hg, hh⟩ := trip b.buffer b.buffer_even hvd
  rw [hv]
  apply Buffered.sent_map f (RingOfIntegers.mapRingHom f) (fun _ => rfl)
  refine Buffered.sent_middle hi (groupReduction z (P.prec C.T)) (he _) (V := V) ?_ hh
  unfold Buffered.Middle
  rw [hval]
  exact hg

end Consecutive.IntegerProxy.PrimeTransport
