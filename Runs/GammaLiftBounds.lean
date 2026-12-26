module

public import Runs.GammaLabels

@[expose] public section

/-! Costs of the translated digit labels and their transport interface. -/

noncomputable section

namespace Consecutive.Gamma.Groups

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.Realize Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport

variable {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
    {d s N L J W D : ℕ} {B : ℝ} {par : Params}
    {ι : Type} {len : Entry L J → ℕ} {δ : ι → ℤ}
    {K : Type} [Field K] (G : Groups K S d s)
    (lifts : ∀ (p : S) (i : ι), Lift par (δ i) (G.c p) p.val s d N L J B)
    (T : ι → Slot len → ℤ)

theorem inputs_mass {P : ProbeParameters} (w : Network.Window P d W)
    (hi : ∀ p : S, p.val ≤ W)
    (hk : ∀ p : S, par.k < p.val) (hl : ∀ p : S, par.l ≤ p.val)
    (hlen : ∀ e, len e ≤ D) (hc : labelCost par s J D ≤ d)
    (hB : B ≤ span P 392) (p : S) (i : ι) (a : Option (Slot len)) :
    (mass (G.inputs lifts T p i a) : ℝ) ≤ exp (span P 391) := by
  cases a with
  | none => simpa [inputs, Detect.homogeneous] using Real.one_le_exp (span_pos P 391).le
  | some a =>
    simp only [inputs, Detect.homogeneous, one_mul, polynomials]
    apply Network.mass_bound
    apply ((lifts p i).label_log (hk p) (hl p) hlen a).trans
    have hlog : log (p.val : ℝ) ≤ log (W : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (primes p).out.pos) (Nat.cast_le.mpr (hi p))
    have hcost := (mul_le_mul (Nat.cast_le.mpr hc) hlog
      (Real.log_natCast_nonneg p.val) (Nat.cast_nonneg _)).trans w.budget
    exact (add_le_add hB hcost).trans (by scl unfold [span] only [scale_bounds P])


theorem target_small {P : ProbeParameters}
    (hT : ∀ i a, |(T i a : ℝ)| ≤ exp (2 * P.H / P.K))
    (i : ι) (a : Option (Slot len)) :
    |(target T i a : ℝ)| ≤ exp (2 * P.H / P.K) := by
  cases a with
  | none =>
    have hH := (exp_pos _).trans_le P.H_lo
    have hK := (exp_pos _).trans_le P.K_lo
    simpa [target, Detect.homogeneous] using
      Real.one_le_exp (show 0 ≤ 2 * P.H / P.K by positivity)
  | some a => simpa [target, Detect.homogeneous] using hT i a

variable [NumberField K] (P : ProbeParameters) {u : P.Target → ℤ}
    (H : ∀ (p : S) (i : P.Target), Lift par (u i) (G.c p) p.val s d N L J B)
    (t : P.Target → Slot len → ℤ)

theorem lift_coordinates (hs : P.s = s)
    (lo : ∀ p : S, exp (4 * P.X) * d ≤ p.val) (hi : ∀ p : S, p.val ≤ W)
    (w : Network.Window P d W) (hx : G.x = (par.x : ℤ))
    (ht : ∀ i, Target par (u i) (t i))
    (hk : ∀ p : S, par.k < p.val) (hl : ∀ p : S, par.l ≤ p.val)
    (hlen : ∀ e, len e ≤ D) (hc : labelCost par s J D ≤ d)
    (hB : B ≤ span P 392) (room : Room P (Option (Slot len)))
    (hT : ∀ i a, |(t i a : ℝ)| ≤ exp (2 * P.H / P.K)) :
    Coordinates (G.params P hs lo hi w) d W (target t)
      (fun i => Detect.homogeneous (G.factor i) (G.raw H t i)) G.tests := by
  rw [← G.homogeneous_labels H t]
  exact G.coordinates P hs lo hi w (target t) (G.inputs H t) room
    (target_small t hT) (G.inputs_degree H t)
    (G.inputs_mass H t w hi hk hl hlen hc hB) (G.inputs_congr H t hx ht)

end Consecutive.Gamma.Groups
