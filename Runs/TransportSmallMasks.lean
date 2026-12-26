module

/- Adapted from OpenAI, openai/math at 25d68c071b48, Apache 2.0.
   Source: OAI.NumberTheory.EffectiveVojta.Obstruction.SmallMasks. Changes in this development
   permit simultaneous target labels, repeated helper primes, and prime
   sizes starting at the actual Hermite node threshold. -/

public import OAI.NumberTheory.ABC.Effective.Fold.SmallMasks
public import Runs.TransportPadding
import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.NumberTheory.ABC.Transport.BoxBoundary
import OAI.NumberTheory.ABC.Decoder.Group

/-!
# Small representatives of integral masks

At a helper the least residues modulo `ℓ^s` and the entries of
masks in the initial box are bounded by `exp (span P 385)`.
-/

public section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC.Effective.Fold (Tiny reduce)
open OAI.NumberTheory.ABC Decoder Transport
open Real (exp log)

variable (P : ProbeParameters)

lemma tiny_box (x : Box P.s (span P 387)) : Tiny (span P 385) x.val := by
  apply Tiny.of_entry (span_pos P _).le
  intro r
  rw [Box.entry_val, Int.cast_natCast, abs_of_nonneg (by positivity)]
  refine (x.coord_lt r).le.trans (Real.exp_le_exp.mpr ?_)
  scl unfold [span] only [scale_bounds P, r.step_le]

lemma small_mod {i : Label P} (hi : i ≠ P.star) (z : ℤ) :
    |((z % (P.prime i ^ P.s : ℕ) : ℤ) : ℝ)| ≤ exp (span P 385) := by
  have h : 0 < ((P.prime i ^ P.s : ℕ) : ℤ) := by
    exact_mod_cast pow_pos (prime_bounds P hi).1 P.s
  have lt := (abs_of_nonneg (Int.emod_nonneg z h.ne')).le.trans (Int.emod_lt_of_pos z h).le
  scl unfold [span] only [scale_bounds P, prime_bounds P hi, lt]

lemma tiny_reduce {i : Label P} (hi : i ≠ P.star) (x : Mask P) :
    Tiny (span P 385) (reduce (P.prime i) x) := by
  apply Tiny.of_entry (span_pos P _).le
  intro r
  rw [reduce, entry_ofEntry]
  exact small_mod P hi _

end Consecutive.IntegerProxy.PrimeTransport
