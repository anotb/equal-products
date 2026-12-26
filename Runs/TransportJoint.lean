module

public import Runs.TransportFibre

@[expose] public section

/-!
# An integral matrix family serving all the algebraic labels

The exponent in the list size is chosen before the interpolation
parameter grows. It does not depend on the number of labels.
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


/-- Inputs at all targets and all helpers. Each helper can encode
an entire family of tests, for example one per place above a prime. -/
structure Presented (P : ProbeParameters) (d W : ℕ)
    (t : Column P → ℤ) (v : P.I → Column P → 𝓞 K)
    (E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop) : Prop where
  window : Gamma.Network.Window P d W
  lo (i) (hi : i ≠ P.star) : exp (4 * P.X) * d ≤ P.prime i
  hi (i) (h : i ≠ P.star) : P.prime i ≤ W
  small (j) : |(t j : ℝ)| ≤ exp (3 * P.H / P.K)
  target (j) : v P.star j = (t j : 𝓞 K)
  helper (i) (hi : i ≠ P.star) [Fact (P.prime i).Prime] (j) :
    Raw (P := P) d i (t j) (v i j) (E i)

variable {t : Column P → ℤ} {v : P.I → Column P → 𝓞 K}
    {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}

theorem Presented.proxies (labels : Presented P d W t v E)
    (C : Setup P) (hL : span P 300 ≤ L)
    (str : Q.Strong (Gamma.fullFlag P.s) P.σ.a C.q) :
    ∃ y : P.I → Column P → ℤ, Small P y ∧ (∀ j, y P.star j = t j) ∧
      (∀ i, i ≠ P.star → ∀ j, Delivers P d W L C.q C.T Q i (t j) (v i j) (E i) (y i j)) := by
  have aux (i : P.I) (j : Column P) :
      ∃ z : ℤ, (i = P.star → z = t j) ∧
        (i ≠ P.star → Delivers P d W L C.q C.T Q i (t j) (v i j) (E i) z) := by
    by_cases hi : i = P.star
    · exact ⟨t j, fun _ => rfl, fun hn => (hn hi).elim⟩
    let _ : Fact (P.prime i).Prime := ⟨P.prime_prime i hi⟩
    obtain ⟨z, hz⟩ := Raw.proxy C labels.window hL str hi (labels.lo i hi)
      (labels.hi i hi) (labels.helper i hi j)
    exact ⟨z, fun h => (hi h).elim, fun _ => hz⟩
  choose y hs hu using aux
  refine ⟨y, ⟨?_, ?_, ?_⟩, fun j => hs _ j rfl, fun i hi j => hu i j hi⟩
  · intro j
    rw [hs _ j rfl]
    exact labels.small j
  · intro i hi j
    exact (hu i j hi).1
  · intro i hi j
    rw [hs _ j rfl]
    exact (hu i j hi).2.1

variable [CharZero K]

/-- All helper matrices live over the same ambient field K.
The displayed bound on list size is uniform over the target and helper labels. -/
theorem simultaneous (P : ProbeParameters) (d W : ℕ) :
    ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ (T : ℕ) (Q : Families P.s P.s),
      P.σ.gamma * P.σ.n * q ≤ T → (T : ℝ) ≤ 2 * P.σ.gamma * P.σ.n * q →
      Q.Strong (Gamma.fullFlag P.s) P.σ.a q →
      ∀ (t : Column P → ℤ) (v : P.I → Column P → 𝓞 K) (E),
      Presented P d W t v E →
      ∃ (L : ℝ) (y : P.I → Column P → ℤ) (b : Buffered P L T Q.onInt y) (A : b.Family v),
        Fintype.card b.D ≤ q ^ e ∧
        ∀ i, i ≠ P.star → ∀ j r s, E i (P.prec T) (A.total i j r s) (A.total P.star j r s) := by
  obtain ⟨L, e, hl, _, hb⟩ := buffered_networks P
  have huge : ∀ᶠ q : ℕ in atTop, exp (P.H^2) ≤ q :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  refine ⟨2+e, ?_⟩
  filter_upwards [huge, hb, Gamma.Network.extra_poly P d W L] with q hq hq' hp
  intro T Q hlo hhi str t v E labels
  let C : Setup P := ⟨q, hq, T, hlo, hhi, Q.onInt, str.onInt⟩
  obtain ⟨y, hsm, hst, hs⟩ := labels.proxies C hl str
  obtain ⟨b, dv, hc⟩ := hq' T Q.onInt y _ (Gamma.Network.extra_pos C d W L) hlo hhi str.onInt hsm
  have ha : ∀ i, i ≠ P.star → ∀ j, b.Sent i j (v i j) (E i (P.prec T)) :=
    fun i hi j => (hs i hi j).2.2 y b dv j rfl
  obtain ⟨A, hA⟩ := Buffered.assemble (b := b) (z := v) (fun i => E i (P.prec T))
    (fun j => by rw [hst, labels.target]) ha
  refine ⟨L, y, b, A, ?_, hA⟩
  rw [pow_add]
  exact hc.trans (Nat.mul_le_mul_right _ hp)

end Consecutive.IntegerProxy.PrimeTransport
