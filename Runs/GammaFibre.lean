module

public import Runs.GammaBudget
public import Runs.GammaPullback
public import Runs.FlatField

@[expose] public section

/-! Transport from the integral proxy label to the corresponding algebraic label
for a rising-product fibre. The flat polynomial is provided by Place.flatten. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
  Consecutive.Flat Consecutive.Fibre Correction

variable {s t N m ν B r A q b ℓ d : ℕ}
    {L a σ : ℝ} {R K : Type} [CommRing R] [Field K] [Algebra (𝓞 K) R]

theorem target_eq (F U : ℤ[X]) (u k y : ℤ) (ℓ s : ℕ) (α : R) :
    target (Int.castRingHom R) s (denominator F u ℓ s) F (C k * U) α y =
      scaleAt F u k ℓ s α * atRoot U α - (((multiplier F u ℓ s : ℤ) * y : ℤ) : R) := by
  simp only [target, scaleAt, atRoot, multiplier, Polynomial.map_mul, map_C,
    eval_mul, eval_C, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    Nat.cast_pow, Int.cast_pow]
  ring

variable [hℓ : Fact ℓ.Prime] [NeZero s] [NeZero t] {P : Family s t} {S : Shape s t}
    {x u k c : ℤ} {z : ℤ_[ℓ]} {β : 𝓞 K} {U : ℤ[X]}

/-- The two-point certificate is constructed inside the proof. All coordinate
polynomials with the stated size limits share the same expanded mask list. -/
theorem fibre_transport (place : Place ℓ d s x c u k z)
    (hβ : atRoot (fibrePolynomial ℤ d c) β = 0)
    (φ : 𝓞 K →+* ZMod (ℓ^b)) (hb : 0 < b) (hl : m ≤ ℓ)
    (hφ : (ℓ : ZMod (ℓ^b)) ∣ φ (β - (u : 𝓞 K)))
    (fit : Fits s a σ q (N+s) m ν) (hm : 0 < m) (hν : 0 < ν)
    (str : Families.Strong S P a q) (w : Widths s L N B r m A)
    (hd : degreeCost s * d ≤ N) (hU : U.natDegree ≤ d)
    (hB : ℓ ^ (fibreCost s * d * totalCost s) * (1 + mass U) ≤ B) :
    let F := fibrePolynomial ℤ d c
    let α := algebraMap (𝓞 K) R β
    let Xs := expanded s L N B r m ν (Int.castRingHom R)
    ∃ y : ℤ, 0 ≤ y ∧ y < (ℓ : ℤ) ^ (2*s) ∧
      (ℓ : ℤ) ^ (2*s) ∣ (multiplier F u ℓ s : ℤ) * y - U.eval x ∧
      ((multiplier F u ℓ s : ℤ) * y).natAbs ≤ ℓ ^ (proxyCost s * d) ∧
      FixedRide φ P
        (central s (((multiplier F u ℓ s : ℤ) * y : ℤ) : R) * Xs ·)
        (central s (scaleAt F u k ℓ s α * atRoot U α) * Xs ·)
        (2 * layerCost m ν (ℓ^b) (shiftCost s * log (ℓ : ℝ)))
        (10 / A + 2 * layerLoss s ν b a σ) := by
  intro F α Xs
  obtain ⟨y, Q, hy, hy', _, hproxy, cert, hdeg, hmass, _⟩ := place.flatten hU
  refine ⟨y, hy, hy', hproxy, place.proxy_bound hy hy', ?_⟩
  have hα : atRoot F α = 0 := by
    rw [show α = _ from rfl, ← map_atRoot]
    exact (congrArg _ hβ).trans (map_zero _)
  have hx : algebraMap (𝓞 K) R (β - (u : 𝓞 K)) = α - Int.castRingHom R u := by
    rw [map_sub, map_intCast]
    rfl
  have hH : 0 ≤ (shiftCost s : ℝ) * log (ℓ : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hℓ.out.pos))
  have ride := integral_transport fit hm hν str w φ hb hl hx hφ hH
    (place.transport_height hβ) cert hα (hdeg.trans hd) (hmass.trans hB)
  rw [target_eq] at ride
  have r' := ride.translate (central s (((multiplier F u ℓ s : ℤ) * y : ℤ) : R))
  simpa only [F, α, Xs, ← mul_assoc, ← central_add, add_sub_cancel] using r'

end Consecutive.Gamma
