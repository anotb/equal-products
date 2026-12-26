module

public import Runs.GammaBounds
public import Runs.TransportBuffered
public import OAI.NumberTheory.Transcendence.Arith.Scl

@[expose] public section

/-! Aligning the algebraic Hermite layers with the integer proxy network. -/

noncomputable section

namespace Consecutive.Gamma.Network

open Real OAI.NumberTheory.ABC Consecutive.IntegerProxy
  Consecutive.IntegerProxy.PrimeTransport Consecutive.Flat Correction
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

def step (P : ProbeParameters) := exp (-P.X)
def accuracy (P : ProbeParameters) := ⌈exp P.X⌉₊
def count (P : ProbeParameters) (N : ℕ) := Hermite.nodes (step P) (N + P.s)
def orders (P : ProbeParameters) (q : ℕ) := Hermite.copies (step P) q

variable {P : ProbeParameters} {N : ℕ}

theorem step_one (P : ProbeParameters) : step P ≤ 1 := by
  scl unfold [step] only [scale_bounds P]

theorem aperture (P : ProbeParameters) : 0 < P.σ.a ∧ P.σ.a ≤ 1/4 ∧
    step P ≤ P.σ.a / (2 * (P.s : ℝ)^3) := by
  scl unfold [step, Scale.a] only [scale_bounds P]

theorem enough (C : Setup P) : (P.s : ℝ)^3 ≤ step P * C.q := by
  scl unfold [step] only [scale_bounds P, C.huge]

theorem order_bound (C : Setup P) : step P * C.q / 2 ≤ orders P C.q ∧
    (orders P C.q : ℝ) ≤ step P * C.q := by
  have h1 : 1 ≤ step P * C.q := by scl only [scale_bounds P, enough C]
  exact ⟨(Nat.div_two_lt_floor h1).le, Nat.floor_le (zero_le_one.trans h1)⟩

theorem fit (C : Setup P) (N : ℕ) :
    Fits P.s P.σ.a (step P) C.q (N + P.s) (count P N) (orders P C.q) ∧
    0 < orders P C.q := by
  obtain ⟨ha, ha', hσ'⟩ := aperture P
  exact fits_standard (by have := P.s_lo; omega) ha ha' (exp_pos _) hσ' (enough C) _

theorem count_pos (P : ProbeParameters) (N : ℕ) : 0 < count P N := by
  have := P.s_lo
  unfold count Hermite.nodes step
  positivity

theorem count_upper (P : ProbeParameters) (N : ℕ) :
    (count P N : ℝ) ≤ exp (3*P.X) * (N + P.s) := by
  have hu := nodes_le (N := N + P.s) (hσ := exp_pos (-P.X))
    (by have := P.s_lo; omega)
  push_cast at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (by scl only [scale_bounds P]) (by positivity))

theorem loss_ok (C : Setup P) :
    10 / (accuracy P : ℝ) + 2 * layerLoss P.s (orders P C.q) (P.prec C.T) P.σ.a (step P)
      ≤ error P / 2 := by
  have hdim : (8 * (P.s : ℝ)^2 / P.σ.a) ^ (P.s^3 : ℕ) ≤ exp P.X := by
    scl unfold [Scale.a] only [scale_bounds P]
  have ha : exp P.X ≤ accuracy P := Nat.le_ceil _
  have ho := (order_bound C).1
  have h := C.precision_hi
  have hcap : exp (-P.X) ≤ error P / 100 := by
    scl unfold [error, Scale.kappa, Scale.B] only [scale_bounds P]
  have he : (P.prec C.T : ℝ) / orders P C.q * (8 * (P.s : ℝ)^2 / P.σ.a) ^ (P.s^3 : ℕ) ≤
      exp (-P.X) := by
    scl unfold [step] only [scale_bounds P, C.q_pos, ho, h, hdim]
  have hi : interpolationLoss P.s P.σ.a (step P) ≤ error P / 10 := by
    scl unfold [interpolationLoss, Scale.a, step, error, Scale.kappa, Scale.B] only [scale_bounds P]
  unfold layerLoss
  have hb : 10 / (accuracy P : ℝ) ≤ 10 * exp (-P.X) := by scl only [ha]
  linarith only [exp_pos (-P.X), hcap, he, hi, hb]

theorem cost_ok (C : Setup P) {i : Label P} (hi : i ≠ P.star)
    (hN : ((N : ℝ) + P.s) * log (P.prime i) ≤ span P 380)
    (hl : count P N ≤ P.prime i) :
    2 * layerCost (count P N) (orders P C.q) (P.prime i ^ P.prec C.T)
        (shiftCost P.s * log (P.prime i)) ≤ allowance P C.T i / 2 := by
  obtain ⟨hp, hlo, hhi⟩ := prime_bounds P hi
  have hlog : 1 ≤ log (P.prime i) := by scl only [scale_bounds P, hlo]
  have hh : 0 ≤ (shiftCost P.s : ℝ) * log (P.prime i) :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hlog)
  apply (rowCost_linear (m := count P N) hp hh (order_bound C).2 C.precision_hi).trans
  have h1 : log (2 + (count P N : ℝ)) ≤ 2 * log (P.prime i) := by
    scl only [scale_bounds P, hlo, hl]
  have h2 : (shiftCost P.s : ℝ) ≤ exp P.X := by
    scl unfold [shiftCost, rootCost] only [scale_bounds P]
  have h3 : (count P N : ℝ) * log (P.prime i) ≤ span P 370 := by
    scl unfold [span] only [scale_bounds P, count_upper P N, hlog, hN]
  change _ ≤ C.rate i / 2
  scl unfold [step, span] only [scale_bounds P, hlog, h1, h2, h3, C.q_pos, C.rate_lo i, hhi]

end Consecutive.Gamma.Network
