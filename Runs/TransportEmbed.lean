module

public import Runs.TransportSent
public import Runs.GammaEmbed
public import Runs.GammaPullback

@[expose] public section

/-! Map a single corrected transport to an arbitrary common field. -/

noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder Real
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Transport (red red_mul)
open OAI.NumberTheory.ABC.Witt (W)

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {L : ℝ} {T : ℕ} {Q : Families P.s P.s}
    {y : P.I → P.Target × Fin P.σ.n → ℤ}
    {K : Type} [Field K]


namespace Buffered

variable {b : Buffered P L T Q.onInt y}
    {i : P.I} {j : P.Target × Fin P.σ.n}
    {E : 𝓞 K → 𝓞 K → Prop}
    {F : Type} [Field F] {u : 𝓞 F}

theorem sent_map (f : F →+* K) (g : 𝓞 F →+* 𝓞 K)
    (hg : ∀ x, (g x : K) = f x)
    (h : b.Sent i j u (fun x y => E (g x) (g y))) :
    b.Sent i j (g u) E := by
  obtain ⟨U, hU, he⟩ := h
  unfold Ready at hU
  refine ⟨U.map g, ?_, ?_⟩
  · have H := Gamma.good_map f g hg hU
    have hc : g.comp (Int.castRingHom (𝓞 F)) = Int.castRingHom (𝓞 K) := Subsingleton.elim _ _
    unfold Ready
    simpa only [Function.comp_def, castMask, map_mul, map_central, ← Unitriangular.map_comp,
      hc] using! H
  intro r t
  have eq : (U * castMatrix F b.via).map g = U.map g * castMatrix K b.via := by
    rw [Matrix.map_mul]
    congr 1
    ext a c
    simp [castMatrix]
  rw [← eq, Matrix.map_apply]
  simpa only [map_intCast] using he r t

open Gamma Gamma.Correction

theorem sent_from_ride [CharZero F]
    (hi : i ≠ P.star)
    (f : F →+* K) (g : 𝓞 F →+* 𝓞 K)
    (hg : ∀ x, (g x : K) = f x)
    (φ : 𝓞 F →+* ZMod (P.prime i ^ P.prec T))
    (matchφ : ∀ x z, φ x = φ z → E (g x) (g z))
    {N B r m ν : ℕ} {h δ : ℝ}
    (hh : h ≤ allowance P T i / 2) (hd : δ ≤ error P / 2)
    (dv : Gamma.length P.s L N B r m ν ∣ Fintype.card b.D)
    (ride : let masks := expanded P.s L N B r m ν (Int.castRingHom (𝓞 F))
            FixedRide φ Q (central P.s (y i j : 𝓞 F) * masks ·)
              (central P.s u * masks ·) h δ) :
    b.Sent i j (g u) E := by
  apply sent_map f g hg
  let source : OAI.NumberTheory.ABC.Transport.Box P.s L → G P.s (𝓞 F) :=
    fun a => central P.s (y i j : 𝓞 F) * castMask F a.val
  let dest : OAI.NumberTheory.ABC.Transport.Box P.s L → G P.s (𝓞 F) :=
    fun a => central P.s u * castMask F a.val
  have t : FixedRide φ Q (source ∘ b.buffer) (dest ∘ b.buffer) h δ :=
    FixedRide.enlarge (x := source) (y := dest)
      (f := projection (s := P.s) (L := L) (N := N) (B := B) (r := r) (m := m) (ν := ν))
      ride projection_even b.buffer_even dv
  obtain ⟨V, hv, same⟩ := (t.mono hh hd).forward
  exact sent_middle hi φ matchφ (V := V) hv same

end Buffered
end Consecutive.IntegerProxy.PrimeTransport
