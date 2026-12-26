module

public import Runs.TransportIntegral
public import OAI.NumberTheory.ABC.Polar.Signs
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Choosing the transport parameters

The master scale S and digit parameter K are independent of the number
of label coordinates. After fixing these, choose one sign matrix with
arbitrarily many channels. The target set, helper set, height H and all
further choices can vary while this same sign matrix is retained.
-/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open Real Filter OAI.NumberTheory.ABC

/-- Stage preceding the assignment of the integral instance. -/
structure Tuning (Axis : Type) [Fintype Axis] where
  σ : Scale
  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S
  K : ℝ
  K_lo : exp (exp (exp σ.S)) ≤ K
  n_lo : exp K ≤ σ.n
  M : Fin σ.n → Axis → ℤ
  sign : ∀ i x, |M i x| = 1
  moments : Polar.Moments M

variable {Axis : Type} [Fintype Axis]

namespace Tuning

variable (R : Tuning Axis)

def X := R.σ.n * R.σ.B

theorem X_pos : 0 < R.X := mul_pos (Nat.cast_pos.mpr R.σ.n_pos) R.σ.B_pos
theorem K_pos : 0 < R.K := (exp_pos _).trans_le R.K_lo

/-- The transport thresholds are reached with a fixed number of label
coordinates, independent of the target and helper counts. -/
structure Ready (R : Tuning Axis) (H : ℝ) : Prop where
  large : exp (exp R.σ.n) ≤ H
  target : Fintype.card Axis ≤ exp (H / R.K)
  helper : Fintype.card Axis ≤ exp (exp (-391 * R.X) * H)

theorem ready : ∀ᶠ H : ℝ in atTop, R.Ready H := by
  have hk := R.K_pos
  have h₁ := tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hk)
  have h₂ := tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (exp_pos (-391 * R.X)))
  filter_upwards [eventually_ge_atTop (exp (exp R.σ.n)),
    h₁.eventually (eventually_ge_atTop (Fintype.card Axis : ℝ)),
    h₂.eventually (eventually_ge_atTop (Fintype.card Axis : ℝ))]
    with H h h₁ h₂ using ⟨h, h₁, h₂⟩

/-- Keep the tuning data, specifying only the target type and height.
The trivial scenario will later be replaced by actual helper groups. -/
abbrev base (Λ : Type) {H : ℝ} (h : R.Ready H) : ProbeParameters where
  σ := R.σ
  s := R.s
  s_lo := R.s_lo
  s_hi := R.s_hi
  K := R.K
  K_lo := R.K_lo
  n_lo := R.n_lo
  H := H
  H_lo := h.large
  Target := Λ
  I := Unit
  star := ()
  prime _ := 1
  prime_prime _ hi := (hi rfl).elim
  prime_lo _ hi := (hi rfl).elim
  prime_hi _ hi := (hi rfl).elim

theorem base_room (Λ : Type) {H : ℝ} (h : R.Ready H) :
    Room (R.base Λ h) Axis := ⟨h.target, h.helper⟩

theorem moments_cast {n : ℕ} (hn : n = R.σ.n) :
    Polar.Moments (fun i : Fin n => R.M (Fin.cast hn i)) := by
  subst n
  exact R.moments

def signs (P : ProbeParameters) (he : P.σ = R.σ) : Signing P Axis :=
  let hn := congrArg Scale.n he
  ⟨fun i => R.M (Fin.cast hn i), fun i => R.sign (Fin.cast hn i), R.moments_cast hn⟩

/-- Uniform lower and upper size bounds at all primes in the dyadic interval. -/
theorem prime_range {A : ℝ} (ha : 0 < A) :
    ∀ᶠ H : ℝ in atTop, ∀ p : ℕ, A*H < p → (p : ℝ) ≤ 2*A*H →
      exp (3 * R.X) ≤ p ∧ log p ≤ exp (-399 * R.X)*H := by
  scl only [ha]

/-- Choose a number of channels at least n₀, large enough for the scale
construction, and with the divisibility needed for the sign matrix. -/
theorem choose (s : ℕ) (hs : 10^6 ≤ s) (S : ℝ) (hS : 10^10 ≤ S) (hs' : s ≤ S)
    (K : ℝ) (hk : exp (exp (exp S)) ≤ K) (Axis : Type) [Fintype Axis] (n₀ : ℕ) :
    ∃ R : Tuning Axis, R.s = s ∧ R.σ.S = S ∧ R.K = K ∧ n₀ ≤ R.σ.n := by
  let Q := 2 ^ (1 + Fintype.card Axis + n₀ + ⌈exp K⌉₊)
  have hQ : 1 + Fintype.card Axis + n₀ + ⌈exp K⌉₊ < Q := Nat.lt_two_pow_self
  have h : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) _
  have hr : exp K ≤ (↑(Q^2) : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (show ⌈exp K⌉₊ ≤ Q^2 by omega))
  obtain ⟨M, hm, mom⟩ := Polar.signs Q (by omega) ⟨_, rfl⟩ Axis (Q ^ 2)
    (by omega) (dvd_refl _)
  exact ⟨⟨⟨S, hS, Q^2, by omega⟩, s, hs, hs', K, hk, hr, M, hm, mom⟩, rfl, rfl, rfl,
    show n₀ ≤ Q^2 by omega⟩

/-- Degree, jet aperture, and positive arithmetic saving can be prescribed
first. S is fixed before the digit parameter K, and K before the axes. -/
theorem hierarchy (s : ℕ) (hs : 10^6 ≤ s) {C ρ ζ : ℝ} (hρ : 0 < ρ) (hζ : 0 < ζ) :
    ∀ᶠ S : ℝ in atTop, ∀ᶠ K : ℝ in atTop,
      ∀ (Axis : Type) [Fintype Axis] (n₀ : ℕ), ∃ R : Tuning Axis,
        R.s = s ∧ R.σ.S = S ∧ R.K = K ∧ n₀ ≤ R.σ.n ∧
        C ≤ R.σ.Cstar ∧ R.σ.rho ≤ ρ ∧ R.σ.zeta ≤ ζ := by
  have h : ∀ᶠ S : ℝ in atTop, C ≤ S^2 ∧ 1 / S^3 ≤ ρ ∧ 1 / S ≤ ζ := by
    scl only [hρ, hζ]
  filter_upwards [h, eventually_ge_atTop (10^10 : ℝ), eventually_ge_atTop (s : ℝ)]
    with S h hS hs'
  filter_upwards [eventually_ge_atTop (exp (exp (exp S)))] with K hK
  intro Axis _ n₀
  obtain ⟨r, hr, h₁, h₂, h₃⟩ := choose s hs S hS hs' K hK Axis n₀
  refine ⟨r, hr, h₁, h₂, h₃, ?_⟩
  rw [← h₁] at h
  exact h

end Tuning
end Consecutive.IntegerProxy.PrimeTransport
