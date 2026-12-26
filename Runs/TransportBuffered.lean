module

public import Runs.TransportParameters
public import OAI.NumberTheory.ABC.Transport.EvenFibers

/-!
# Keeping the wide intermediate masks

For the scalar proxy the middle transport can be immediately followed by
contraction back to the hub. For an algebraic label the new central move
must run before this contraction. We retain that intermediate list and
separate the cost and congruence estimates for the two halves. The first
matrix and the contraction are independent of label, channel, and target.
-/

@[expose] public section
noncomputable section

namespace Consecutive.IntegerProxy.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

attribute [local instance] s_ne_zero

variable (P : ProbeParameters)

/-- Logarithmic row budget of one leg, one channel. -/
def allowance (T : ℕ) (i : P.I) : ℝ :=
  P.σ.zeta * height P T i / (8 * P.σ.n)

/-- The error fraction allowed in the second stage. -/
def error (P : ProbeParameters) := exp (-P.σ.kappa * P.σ.B)

/-- Masks after the last expansion, and the return transport. -/
structure Buffered (L : ℝ) (T : ℕ) (W : PacketSys (G P.s ℤ))
    (y : P.I → P.Target × Fin P.σ.n → ℤ) where
  start : ℝ
  hub : ℝ
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  size_minus : log (Fintype.card (Box P.s start)) ≤ P.σ.B
  size_plus : log (Fintype.card (Box P.s hub)) ≤ P.σ.cmask * P.σ.B
  minus : D → Box P.s start
  plus : D → Box P.s hub
  buffer : D → Box P.s L
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  buffer_even : EvenFibers buffer
  via : Matrix D D ℤ
  outward : P.I → P.Target × Fin P.σ.n → Matrix D D ℤ
  back : Matrix D D ℤ
  via_good (i : P.I) :
    Good W (fun x => (minus x).val) (fun x => (plus x).val)
      via (allowance P T i) (exp (-P.σ.lam * P.σ.B))
  outward_good (i j) :
    Good W (fun x => (plus x).val) (fun x => central P.s (y i j) * (buffer x).val)
      (outward i j) (allowance P T i / 4) (error P / 4)
  back_good (i : P.I) :
    Good W (fun x => (buffer x).val) (fun x => (plus x).val)
      back (allowance P T i / 4) (error P / 4)
  outward_cong (i) (hi : i ≠ P.star) (j) :
    red (P.prime i ^ P.prec T) (outward i j) =
    red (P.prime i ^ P.prec T) (outward P.star j)

attribute [instance] Buffered.fin Buffered.dec Buffered.nonempty

/-- All integer height and congruence conditions at once. -/
structure Small (y : P.I → P.Target × Fin P.σ.n → ℤ) : Prop where
  target (j) : |(y P.star j : ℝ)| ≤ exp (3 * P.H / P.K)
  helper (i) (hi : i ≠ P.star) (j) : |(y i j : ℝ)| ≤ exp (exp (-388 * P.X) * P.H)
  congr (i) (hi : i ≠ P.star) (j) : (P.prime i : ℤ) ^ P.s ∣ y P.star j - y i j

/-- The radius and growth exponent depend only on fixed parameters.
The extra positive repetition factor is an input chosen after the radius. -/
def BufferedExist : Prop :=
  ∀ P : ProbeParameters, ∃ (L : ℝ) (e : ℕ), span P 300 ≤ L ∧ L ≤ 2 * span P 300 ∧
    ∀ᶠ q : ℕ in atTop, ∀ (T : ℕ) (W : PacketSys (G P.s ℤ)) (y)
      (extra : ℕ), 0 < extra →
      P.σ.gamma * P.σ.n * q ≤ T →
      (T : ℝ) ≤ 2 * P.σ.gamma * P.σ.n * q →
      W.Strong P.σ.a q → Small P y →
      ∃ b : Buffered P L T W y, extra ∣ Fintype.card b.D ∧ Fintype.card b.D ≤ extra * q ^ e

end Consecutive.IntegerProxy.PrimeTransport
