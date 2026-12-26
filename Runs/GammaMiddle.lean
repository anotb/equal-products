module

public import Runs.GammaWindow

@[expose] public section

/-! Integration with the integer proxy network.
A proxy is chosen before the network is built. For any common repetition
of the buffer list, we can insert the required identity-congruent middle
matrix with half of the second leg's cost and error allowances. -/

noncomputable section

namespace Consecutive.Gamma.Network

open Real NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
  Consecutive.Fibre Consecutive.Flat Correction
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Transport (EvenFibers Box)

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {d W : ℕ} {L : ℝ}

/-- The matrix witness on an arbitrary repetition of the intermediate box. -/
def Middle (P : ProbeParameters) (d W : ℕ) (L : ℝ) (q T : ℕ)
    (Q : Families P.s P.s) (i : P.I) [Fact (P.prime i).Prime]
    (z : ℤ_[P.prime i]) (y : ℤ) (Y : 𝓞 (GroupField z)) : Prop :=
  ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (buf : τ → Box P.s L),
    EvenFibers buf → extra P d W L q ∣ Fintype.card τ →
    ∃ V : Matrix τ τ (𝓞 (GroupField z)),
      Good (GroupField z) Q
        (fun j => central P.s (y : 𝓞 (GroupField z)) *
          Unitriangular.map (Int.castRingHom _) (buf j).val)
        (fun j => central P.s Y * Unitriangular.map (Int.castRingHom _) (buf j).val)
        V (allowance P T i / 2) (error P / 2) ∧
      V.map (groupReduction z (P.prec T)) = 1

/-- The concrete Γ move, including the arithmetic choice of the proxy. -/
theorem middle (C : Setup P) (w : Window P d W) (hL : span P 300 ≤ L)
    {Q : Families P.s P.s} (str : Q.Strong (fullFlag P.s) P.σ.a C.q)
    {i : P.I} [hl : Fact (P.prime i).Prime] (hi : i ≠ P.star)
    (hlo : exp (4 * P.X) * d ≤ P.prime i) (hhi : P.prime i ≤ W)
    {x c u k : ℤ} {z : ℤ_[P.prime i]} (place : Place (P.prime i) d P.s x c u k z)
    {U : Polynomial ℤ} (hU : U.natDegree ≤ d) (hraw : (mass U : ℝ) ≤ exp (span P 390)) :
    let F := fibrePolynomial ℤ d c
    let Y := scaleAt F u k (P.prime i) P.s place.beta * atRoot U place.beta
    ∃ y : ℤ, |(y : ℝ)| ≤ exp (span P 388) ∧
      (P.prime i : ℤ) ^ (2 * P.s) ∣ y - U.eval x ∧
      Middle P d W L C.q C.T Q i z y Y := by
  intro F Y
  have hm := count_le_prime (i := i) w.positive hlo
  obtain ⟨hf, hν⟩ := fit C (degree P d)
  have hB := w.mass_ok hl.out.pos hhi hraw
  have hstep := group_transport place C.precision_lo hm hf (count_pos P _) hν
    str (w.widths hL) le_rfl hU hB
  obtain ⟨y₀, _, _, hproxy, hsmall, ride⟩ := hstep
  let y := (multiplier F u (P.prime i) P.s : ℤ) * y₀
  refine ⟨y, w.proxy_ok hl.out.pos hhi hsmall, hproxy, ?_⟩
  intro τ _ _ buf heven hcard
  let cast := Int.castRingHom (𝓞 (GroupField z))
  let src (a : Box P.s L) := central P.s (y : 𝓞 (GroupField z)) * Unitriangular.map cast a.val
  let dst (a : Box P.s L) := central P.s Y * Unitriangular.map cast a.val
  let proj := projection (s := P.s) (L := L) (N := degree P d) (B := radiusBase P) (r := W^6)
    (m := count P (degree P d)) (ν := orders P C.q)
  have h := FixedRide.enlarge (x := src) (y := dst) (f := proj) ride projection_even heven hcard
  obtain ⟨V, good, congr⟩ := (h.mono (cost_ok C hi (w.small hhi) hm) (loss_ok C)).forward
  exact ⟨V, good, congr⟩

end Consecutive.Gamma.Network
