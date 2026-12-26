module

public import Runs.FinalPair

/-! # The moving-pair data before the detector

The only sequence test needed in the detector itself is the case
in which no fixed oblique linear form suffers cancellation. -/

@[expose] public section

namespace Consecutive.Final

open Ratio Real Filter

structure PairShape (x k y l : ℕ → ℕ) (M : ℕ → ℝ) : Prop where
  fst : Tendsto k atTop atTop
  snd : Tendsto l atTop atTop
  pos : ∀ᶠ n in atTop, 0 < x n ∧ 0 < y n
  size : ∃ U : ℝ, 1 ≤ U ∧ ∀ᶠ n in atTop, M n ≤ U*(k n * log (x n)) ∧
    k n * log (x n) ≤ U*M n ∧ M n ≤ U*(l n * log (y n)) ∧
    l n * log (y n) ≤ U*M n
  small : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
    ↑(max (k n) (l n)) * log ↑(max (k n) (l n)) < ε*M n

/-- No fixed rational relation survives on the scale of the larger
endpoint. In this range we may use the original two coordinates. -/
def NoCancellation (x y : ℕ → ℕ) : Prop :=
  ∀ A B : ℕ, 0<A → 0<B → ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
    c * max (x n : ℝ) (y n : ℝ) ≤ |(A : ℝ)*x n - (B : ℝ)*y n|

def LogDirections (x k y l : ℕ → ℕ) (M : ℕ → ℝ) : Prop :=
  ∀ A B : ℕ, 0<A → 0<B → ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,
    c*M n ≤ ↑(max (k n) (l n)) * log (apart (A*x n) (B*y n))

def BigGCD (x k y l : ℕ → ℕ) (M : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    γ*M n ≤ log (Nat.gcd (P (x n) (k n)) (P (y n) (l n)))

def CleanPair : Prop :=
  ∀ x k y l : ℕ → ℕ, ∀ M : ℕ → ℝ, PairShape x k y l M → NoCancellation x y →
    ∀ γ : ℝ, 0 < γ → BigGCD x k y l M γ → False

variable {x k y l u : ℕ → ℕ} {M : ℕ → ℝ} {γ : ℝ}

theorem PairShape.comp (h : PairShape x k y l M) (hu : Tendsto u atTop atTop) :
    PairShape (x ∘ u) (k ∘ u) (y ∘ u) (l ∘ u) (M ∘ u) := by
  obtain ⟨U,hU,hU'⟩ := h.size
  exact ⟨h.fst.comp hu, h.snd.comp hu, hu.eventually h.pos, ⟨U,hU,hu.eventually hU'⟩,
    fun ε hε => hu.eventually (h.small ε hε)⟩

theorem LogDirections.comp (h : LogDirections x k y l M) (hu : Tendsto u atTop atTop) :
    LogDirections (x ∘ u) (k ∘ u) (y ∘ u) (l ∘ u) (M ∘ u) := by
  intro A B hA hB
  obtain ⟨c,hc,hc'⟩ := h A B hA hB
  exact ⟨c,hc,hu.eventually hc'⟩

theorem BigGCD.comp (h : BigGCD x k y l M γ) (hu : Tendsto u atTop atTop) :
    BigGCD (x ∘ u) (k ∘ u) (y ∘ u) (l ∘ u) (M ∘ u) γ := hu.eventually h

theorem PairShape.mass_pos (h : PairShape x k y l M) : ∀ᶠ n in atTop, 0 < M n := by
  filter_upwards [h.small 1 zero_lt_one] with n hn
  rw [one_mul] at hn
  exact (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg _)).trans_lt hn

theorem PairShape.max_tendsto (h : PairShape x k y l M) :
    Tendsto (fun n => max (k n) (l n)) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_left _ _) h.fst

theorem PairShape.small_const (h : PairShape x k y l M) (c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (max (k n) (l n) : ℕ) * c < ε * M n := by
  filter_upwards [h.small ε hε, (log_k_tendsto.comp h.max_tendsto).eventually
    (eventually_ge_atTop c)] with n hn hc
  exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_lt hn

end Consecutive.Final
