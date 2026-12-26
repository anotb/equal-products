module

public import Runs.PriceBudgets

/-! Finite obstruction combining the integral height bounds, local
matched columns, prices, simultaneous decoder, rank savings and
polynomial-size residue test. -/

@[expose] public section
noncomputable section

namespace Consecutive.Price

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
open Real (exp log)

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Transport (Box)
open OAI.NumberTheory.Transcendence.MatrixApprox
open Consecutive.Rank Consecutive.Decode
open Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open Filter

attribute [local instance] s_ne_zero

namespace Readout

variable {P : ProbeParameters} {K : Type} [Field K] [NumberField K] {T : ℕ}
  {v : P.I → P.Target × Fin P.σ.n → 𝓞 K}
  {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop}
variable (r : PrimeTransport.Readers P T v E)
variable {O U H : Type} [Fintype O] [DecidableEq O] [Fintype U] [Fintype H]
    [Finite P.I] [Fintype P.Target] [DecidableEq P.Target]

variable {Axis : Type} [Fintype Axis] {M : Fin P.σ.n → Axis → ℤ}

abbrev minus := Channels P.σ.n (Box P.s r.b.start)
abbrev plus := Channels P.σ.n (Box P.s r.b.hub)
abbrev list := Channels P.σ.n r.b.D

/-- An explicit finite obstruction for the two-evaluation simulation.
The target may have shorter ordinary columns than the helpers. -/
theorem impossible (J Y : Type) (W : Tags P O U (𝓞 K)) (S : Rows P H O (𝓞 K))
    (mom : Polar.Moments M)
    (z : P.I × P.Target → Axis → 𝓞 K)
    (expr : ∀ i t j, v i (t,j) = ∑ x, (M j x : 𝓞 K) * z (i,t) x)
    (cert : Certified T S z) (i₀ : Helpers P)
    (tags : ∀ A : Finset (Helpers P), (A.card : ℝ) ≤ exp (101 * P.X) →
      SmallTags W (Nat.card (P.Target × J)) A)
    {fee : ℝ} (hf : 0 ≤ fee) (hf' : fee ≤ P.σ.n)
    (geom : ∀ p : ColdPrice K, Label.Five p (Numeric.scene P.σ) (helpersField r W S)
      (targetField r W S false) (P.Target × J) Y P.X fee)
    {primes : Finset ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    (mass : exp (500 * P.X) * weight P T ≤ (P.prec T : ℝ) * ∑ p ∈ primes, log p)
    (matchCols : Matches P T E primes W S)
    {a : ℝ} {d : ℤ} (bud : Entries T W S a d)
    (size : Numeric.Adequate P T (Nat.card (Full r O U H))) :
    False := by
  let g := Numeric.scene P.σ
  let χ := P.X
  obtain ⟨Hcold, menu, recov⟩ := exists_recovery K
  obtain ⟨hlo, hhi, hz, hl, hr⟩ := geom Hcold
  have hm : exp (500 * P.X) * weight P T ≤ log |(modulus P T primes : ℝ)| := by
    rwa [Numeric.modulus_log hp]
  have hu (i : Helpers P) : Bound ((↑(1 : 𝓞 K) : K) • helpersField r W S i)
      (5 * weight P T) := by
    rw [show ((1 : 𝓞 K) : K) = 1 from rfl, one_smul]
    exact (helper_bound r bud i).mono (Numeric.helper_limit ..)
  have hd : Bound ((↑(1 : 𝓞 K) : K) • (targetField r W S false - targetField r W S true))
      (5 * weight P T) := by
    rw [show ((1 : 𝓞 K) : K) = 1 from rfl, one_smul]
    exact (target_bound r bud).mono (Numeric.target_limit ..)
  have hζ : 0 < P.σ.zeta / 5 := div_pos P.σ.zeta_pos (by norm_num)
  have hζ' : P.σ.zeta / 5 ≤ 1 := by linarith only [P.σ.zeta_le_one]
  have gain : 100 * g.gap * χ ≤ Numeric.saving P.σ * χ :=
    mul_le_mul_of_nonneg_right (Numeric.err P.σ) (Numeric.large_X P).le
  refine (Numeric.fee_small P.σ hf').not_ge ?_
  refine g.finite_comparison (x := log (Nat.card (minus r)))
    (y := log (Nat.card (list r))) (z := log (Nat.card (plus r)) + log (Nat.card Y))
    (b := log (Nat.card (P.Target × J))) (χ := P.X) (σ := P.σ.n * P.σ.S ^ 5)
    (ε := Numeric.saving P.σ * χ) (fee := fee)
    menu recov (helpersField r W S) (targetField r W S false) (targetField r W S true) i₀
    (Numeric.geom P.σ).1 (Numeric.large_X P) hf hlo hhi hz hl hr
    (modulus P T primes) (Numeric.exponent P.X) size.scale hζ hζ' (Numeric.helper_nonneg ..)
    size.card (size.marked (Z := Full r O U H)) 1 one_ne_zero hu hd
    (Numeric.power_budget P.σ) (Numeric.mass_cost P T hm)
    (global_match r hp matchCols) 1 1 one_ne_zero one_ne_zero ?_ ?_
    (Numeric.total_cost P T bud.cost) d (Numeric.total_gain P T bud.gain) ?_
    gain (Numeric.test_premium P.σ) (Numeric.cost_small P.σ hf') (Numeric.short P.σ hf') ?_
  · intro i
    rw [one_smul]
    exact helper_bound r bud i
  · rw [one_smul]
    exact first_bound r bud
  · intro w x
    rw [one_mul]
    exact second_bound r bud w x
  · intro A hA hsize
    exact admits r g W S mom z expr cert A hA (tags A hsize)
      (Numeric.geom P.σ).2.2.2.2.2 _ _

end Readout

end Consecutive.Price
