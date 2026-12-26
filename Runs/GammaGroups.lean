module

public import Runs.GammaAssigned
public import Runs.GammaAsymptotic
public import Runs.TransportCoordinates

@[expose] public section

/-! The finite helper index and its integral coordinates.
Only embeddings selected by some place over the simulation prime are used. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
open OAI.NumberTheory.Transcendence.Arith (PPlace FinPlace)

variable {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    [primes : ∀ p : S, Fact p.val.Prime] {d s W : ℕ}

/-- A local fibre for each selected prime, with a common splitting field. -/
structure Groups (K : Type) [Field K] (S : Finset ℕ) [∀ p : S, Fact p.val.Prime]
    (d s : ℕ) where
  x : ℤ
  c : S → ℤ
  u : S → ℤ
  k : S → ℤ
  z : ∀ p : S, ℤ_[p.val]
  place (p : S) : Place p.val d s x (c p) (u p) (k p) (z p)
  split (p : S) : (fibrePolynomial K d (c p)).Splits

namespace Groups

variable (G : Groups K S d s)

/-- Directly enumerating realized embeddings avoids counting all finite places. -/
abbrev Helpers := Σ p : S, ↥((G.place p).embeddings K)

theorem card_helpers : Fintype.card G.Helpers ≤ S.card * d := by
  classical
  unfold Helpers
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _p : S, d := Finset.sum_le_sum fun p _ =>
      by simpa only [Fintype.card_coe] using ((G.place p).embeddings_card (K := K))
    _ = _ := by simp

def prime : Option G.Helpers → ℕ
  | none => 2
  | some i => i.1.val

/-- Keep the scale and target type, and use the helper groups as scenarios. -/
abbrev params (P : ProbeParameters) (hs : P.s = s)
    (lo : ∀ p : S, exp (4*P.X) * d ≤ p.val)
    (hi : ∀ p : S, p.val ≤ W) (w : Network.Window P d W) : ProbeParameters := by
  classical
  refine { P with
    s := s
    s_lo := hs ▸ P.s_lo
    s_hi := hs ▸ P.s_hi
    I := Option G.Helpers
    decI := inferInstance
    star := none
    prime := G.prime
    prime_prime := ?_
    prime_lo := ?_
    prime_hi := ?_ }
  · rintro (_|i) h
    · exact (h rfl).elim
    · exact (primes i.1).out
  · rintro (_|i) h
    · exact (h rfl).elim
    · apply le_trans _ (lo i.1)
      have hX : 0 ≤ P.X := by unfold ProbeParameters.X OAI.NumberTheory.ABC.Scale.B; positivity
      exact (exp_le_exp.mpr (by linarith : 3 * P.X ≤ 4 * P.X)).trans
        (le_mul_of_one_le_right (exp_pos _).le (by exact_mod_cast w.positive))
  · rintro (_|i) h
    · exact (h rfl).elim
    · have hp : 0 < (i.1.val : ℝ) := Nat.cast_pos.mpr (primes i.1).out.pos
      apply le_trans _ w.budget
      exact (log_le_log hp (Nat.cast_le.mpr (hi i.1))).trans
        (le_mul_of_one_le_left (Real.log_natCast_nonneg W) (by exact_mod_cast w.positive))

/-- Test all finite places corresponding to one helper embedding. -/
def tests : Option G.Helpers → ℕ → 𝓞 K → 𝓞 K → Prop
  | none => fun _ => Eq
  | some i => TestsAt (G.z i.1) i.2.val

/-- The point in the ambient ring of integers determined by a helper. -/
def root (i : G.Helpers) : 𝓞 K :=
  RingOfIntegers.mapRingHom i.2.val.toRingHom (G.place i.1).beta

theorem root_eq (i : G.Helpers) : atRoot (fibrePolynomial ℤ d (G.c i.1)) (G.root i) = 0 := by
  rw [root, ← map_atRoot, (G.place _).beta_root, map_zero]

variable {Axis Target : Type}

def labels (T : Target → Axis → ℤ) (U : S → Target → Axis → ℤ[X]) :
    Option G.Helpers × Target → Axis → 𝓞 K
  | (none, l), a => (T l a : 𝓞 K)
  | (some i, l), a => coordinate (fibrePolynomial ℤ d (G.c i.1)) (U i.1 l a)
      (G.u i.1) (G.k i.1) i.1.val s (G.root i)

end Groups

end Consecutive.Gamma
