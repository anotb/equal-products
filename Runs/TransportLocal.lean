module

public import Runs.TransportIntegral
public import Runs.GammaLocal

/-! At an integer helper, congruences hold at every extension of its
assigned prime. The local statement with the product over all simulations
uses the same helper for all targets and all channels. -/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open NumberField OAI.NumberTheory.Transcendence.Arith

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {T : ℕ} {K : Type} [Field K] [NumberField K]
    {v : P.I → Column P → 𝓞 K}

theorem integralMod_local {i : P.I} {x y : 𝓞 K} {b : ℕ}
    (h : integralMod K P i b x y) (w : FinPlace K) :
    w.abv ((y : K) - (x : K)) ≤ w.abv ((P.prime i : K) ^ b) := by
  obtain ⟨c, hc⟩ := h
  have eq : (x : K) - (y : K) = (P.prime i : K) ^ b * (c : K) := by
    simpa using congrArg (algebraMap (𝓞 K) K) hc
  rw [← neg_sub, w.abv.map_neg, eq, map_mul]
  exact mul_le_of_le_one_right (w.abv.nonneg _) (w.abv_le_one _)

theorem Readers.integral_local (r : Readers P T v (integralMod K P))
    (i : P.I) (hi : i ≠ P.star) (w : FinPlace K) (j : Column P) (x y : r.b.D) :
    w.abv ((r.A.total P.star j x y : K) - (r.A.total i j x y : K)) ≤
      w.abv ((P.prime i : K) ^ P.prec T) :=
  integralMod_local (r.cong i hi j x y) w

theorem Readers.integral_match (r : Readers P T v (integralMod K P))
    {S : Finset ℕ} (hs : ∀ p ∈ S, ∃ i, i ≠ P.star ∧ P.prime i = p)
    (w : FinPlace K)
    (hw : w.abv ((↑(∏ p ∈ S, (p : ℤ) ^ P.prec T) : K)) < 1) :
    ∃ i, i ≠ P.star ∧ w.resPrime.val = P.prime i ∧
      ∀ j x y, w.abv ((r.A.total P.star j x y : K) - (r.A.total i j x y : K)) ≤
        w.abv ((↑(∏ p ∈ S, (p : ℤ)^P.prec T) : K)) := by
  have hS : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := hs p hp
    exact P.prime_prime i hi
  obtain ⟨hp, he⟩ := Gamma.local_modulus w hS hw
  obtain ⟨i, hi, heq⟩ := hs _ hp
  refine ⟨i, hi, heq.symm, ?_⟩
  rw [he, ← heq]
  exact r.integral_local i hi w

end Consecutive.IntegerProxy.PrimeTransport
