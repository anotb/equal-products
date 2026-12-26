module

public import Runs.TransportPlan
public import Runs.TransportLocal
public import Runs.HighLabelsPoints

/-! Instantiate a simultaneous integer transport at the exact high-grid
labels from the two interval products. -/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Real Filter OAI.NumberTheory.ABC

variable {Axis : Type} [Fintype Axis]

namespace Tuning

variable (R : Tuning Axis)

/-- Only these two prime bounds enter the integer schedule. -/
structure Band (R : Tuning Axis) (H : ℝ) (S : Finset ℕ) : Prop where
  ready : R.Ready H
  prime (p) (hp : p ∈ S) : Nat.Prime p
  lo (p) (hp : p ∈ S) : exp (3 * R.X) ≤ p
  hi (p) (hp : p ∈ S) : log p ≤ exp (-399 * R.X) * H

theorem bands {A : ℝ} (hA : 0 < A) :
    ∀ᶠ H : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ A * H < p ∧ (p : ℝ) ≤ 2 * A * H) → R.Band H S := by
  filter_upwards [R.ready, R.prime_range hA] with H hr hh
  intro S hp
  have h (p : ℕ) (h : p ∈ S) := hh p (hp p h).2.1 (hp p h).2.2
  exact ⟨hr, fun p h => (hp p h).1, fun p g => (h p g).1, fun p g => (h p g).2⟩

namespace Band

variable {R} {H : ℝ} {S : Finset ℕ} (b : R.Band H S)

/-- One helper scenario per prime, one common list for the entire target set. -/
abbrev params (Λ : Type) : ProbeParameters where
  σ := R.σ
  s := R.s
  s_lo := R.s_lo
  s_hi := R.s_hi
  K := R.K
  K_lo := R.K_lo
  n_lo := R.n_lo
  H := H
  H_lo := b.ready.large
  Target := Λ
  I := Option (↥S)
  star := none
  prime := HighLabels.prime S
  prime_prime _ hi := b.prime _ (HighLabels.prime_mem _ hi)
  prime_lo _ hi := b.lo _ (HighLabels.prime_mem _ hi)
  prime_hi _ hi := b.hi _ (HighLabels.prime_mem _ hi)

theorem room (Λ : Type) : Room (b.params Λ) Axis :=
  ⟨b.ready.target, b.ready.helper⟩

def signing (Λ : Type) : Signing (b.params Λ) Axis :=
  ⟨R.M, R.sign, R.moments⟩

theorem covers (Λ : Type) : ∀ p ∈ S, ∃ i, i ≠ (b.params Λ).star ∧ (b.params Λ).prime i = p :=
  fun p hp => ⟨some ⟨p,hp⟩, by exact Option.some_ne_none _, rfl⟩

end Band
end Tuning

open HighLabels NumberField

variable {ι Λ : Type} [Fintype ι] {a : Data ι} {len : Entry ι → ℕ}
    {d : ℕ} {X : Bool → ℕ} {u : Λ → Bool → ℤ} {θ : ℕ}
    {x : Λ → Col len → ℤ} {S : Finset ℕ} {H : ℝ} {R : Tuning (Col len)}

theorem integral_points (b : R.Band H S)
    (h : HighLabels.Family a len d X u θ x)
    (hp : ∀ p ∈ S, ¬ p ∣ d)
    (hx : ∀ l j, |(x l j : ℝ)| ≤ exp (2 * H / R.K))
    (hy : ∀ p ∈ S, ∀ l j, |(a.lift (p^R.s) (x l) j : ℝ)| ≤ exp (exp (-390 * R.X) * H)) :
    Integral (b.params Λ) (points a x S R.s) := by
  refine ⟨b.room _, hx, ?_, h.point_congr (s := R.s) (fun p g => ⟨b.prime _ g, hp p g⟩)⟩
  rintro (_|p) hi
  · exact (hi rfl).elim
  exact hy _ p.property

theorem high_readers (K : Type) [Field K] [CharZero K] (b : R.Band H S)
    (h : HighLabels.Family a len d X u θ x)
    (hp : ∀ p ∈ S, ¬ p ∣ d)
    (hx : ∀ l j, |(x l j : ℝ)| ≤ exp (2 * H / R.K))
    (hy : ∀ p ∈ S, ∀ l j, |(a.lift (p^R.s) (x l) j : ℝ)| ≤ exp (exp (-390 * R.X) * H)) :
    ∃ e : ℕ, ∀ᶠ T : ℕ in atTop,
      ∃ r : Readers (b.params Λ) T ((b.signing Λ).encode
        (fun i j => (points a x S R.s i j : 𝓞 K))) (integralMod K (b.params Λ)),
        Fintype.card r.b.D ≤ T ^ e :=
  (integral_points b h hp hx hy).readers K (b.signing Λ)

end Consecutive.IntegerProxy.PrimeTransport
