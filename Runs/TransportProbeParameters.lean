module

/- Adapted from OpenAI, openai/math at 25d68c071b48, Apache 2.0.
   Source: OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters. Changes in this development
   permit simultaneous target labels, repeated helper primes, and prime
   sizes starting at the actual Hermite node threshold. -/

public import OAI.NumberTheory.ABC.Scale

/-!
# Parameters for the simultaneous proxy transport

`ProbeParameters` specifies the scales, the height `H` and the auxiliary primes
in the arithmetic obstruction `ProbeObstruction`.
-/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy

open Real (exp log)

/-- Fixed-scale parameters for the simultaneous proxy transport. -/
structure ProbeParameters where
  /-- `σ.S`: master scale for radii, savings, Witt length etc.;
  `σ.n`: number of channels. -/
  σ : OAI.NumberTheory.ABC.Scale
  /-- Witt length. -/
  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S
  /-- Digit parameter. -/
  K : ℝ
  K_lo : exp (exp (exp σ.S)) ≤ K
  n_lo : exp K ≤ σ.n
  /-- Height. -/
  H : ℝ
  H_lo : exp (exp σ.n) ≤ H
  /-- Independent target labels, with the same channels at each target. -/
  Target : Type
  /-- The star and all helper scenarios. Multiple helpers may use one prime. -/
  I : Type
  [decI : DecidableEq I]
  star : I
  /-- Simulation prime assigned to each helper.
  (Value at the target irrelevant.) -/
  prime : I → ℕ
  prime_prime : ∀ i, i ≠ star → (prime i).Prime
  prime_lo : ∀ i, i ≠ star → exp (3 * (σ.n * σ.B)) ≤ prime i
  prime_hi : ∀ i, i ≠ star → log (prime i) ≤ exp (-399 * (σ.n * σ.B)) * H

attribute [instance] ProbeParameters.decI

/-- Governs the helper count and activation length. -/
def ProbeParameters.X (P : ProbeParameters) : ℝ := P.σ.n * P.σ.B

/-- Simulation precision (`prime i`-adic) at degree parameter `T`. -/
def ProbeParameters.prec (P : ProbeParameters) (T : ℕ) : ℕ :=
  ⌊exp (-400 * P.X) * T⌋₊

end Consecutive.IntegerProxy
