module

public import Runs.GammaFrame
public import Runs.FinalReady

@[expose] public section

/-! Specialization of the algebraic obstruction to the finite family
of translated centers and its calibrated length bounds. -/

noncomputable section

namespace Consecutive.Gamma

open NumberField Real Filter Consecutive.Fibre Consecutive.Realize
  Consecutive.IntegerProxy.PrimeTransport Consecutive.Price.Readout
open Consecutive.Final.Fixed (Ready Label)

variable {l d W s : ℕ} {f : Final.Fixed.Frame l} {par : Params}
    {ω M H ε : ℝ} {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
    {A B χ : ℝ}

/-- The entire coefficient overhead is fixed before the endpoints. -/
def overhead (f : Final.Fixed.Frame l) (ω : ℝ) (s : ℕ) : ℕ :=
  2*s*(2*l+1+(f.b+f.J*⌊f.g/ω⌋₊+f.z+2)+2*f.digits ω+2)

theorem overhead_eq (r : Ready f par ω M) (s : ℕ) :
    labelCost par s f.J (f.digits ω) = overhead f ω s := by
  unfold labelCost stringCost entryCost overhead
  rw [r.length, r.power, r.projected, r.regime.twidth]

theorem eventually_overhead (f : Final.Fixed.Frame l) (ω : ℝ) (s : ℕ) (he : ε < 1) :
    ∀ᶠ k : ℕ in atTop, l ≤ k ∧ overhead f ω s ≤ fibreDegree ε k := by
  filter_upwards [eventually_ge_atTop l,
    (tendsto_fibreDegree he).eventually_ge_atTop (overhead f ω s : ℝ)] with k hk hh
  exact ⟨hk, Nat.cast_le.mp hh⟩

theorem ready_targets (r : Ready f par ω M) {C : ℝ}
    (hMH : M ≤ H) (hC : 0 < C) (hω : ω ≤ 1/C)
    {T : Final.Fixed.Index f par → Label f par ω M → ℤ}
    (ht : ∀ i, Target par (Final.Fixed.offset i) (T i)) (i : Final.Fixed.Index f par) (a : Label f par ω M) :
    |(T i a : ℝ)| ≤ exp (2 * H / C) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rcases Nat.eq_zero_or_pos (T i a).natAbs with hz | hp
  · rw [hz, Nat.cast_zero]
    exact (exp_pos _).le
  apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hp)).mp
  apply (r.target_bound (ht i) a).trans
  calc
    _ ≤ 2*(1/C)*M := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hω (by norm_num)) r.regime.m_pos.le
    _ = 2*M/C := by ring
    _ ≤ 2*H/C := by gcongr

theorem ready_lifts (r : Ready f par ω M)
    (hS : SimulationSet S χ A H (4*par.k) B par.x par.D d (f.U*par.k) s)
    (hc : par.B₀ = clearing d (f.U*par.k)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (G : Groups K S d s),
      (∃ u : 𝓞 K, u ^ 2 = -1) ∧ G.x = (par.x : ℤ) ∧
      Nonempty G.Helpers ∧ Fintype.card G.Helpers ≤ S.card * d ∧
      Nonempty (∀ (p : S) (i : Final.Fixed.Index f par),
        Lift par (Final.Fixed.offset i) (G.c p) p.val s d (f.U*par.k) f.L f.J B) := by

  apply simulation_lifts f.J hS r.regime.adm r.offset_bound hc
  · rw [← r.cutoff_eq]
    exact r.setup.cutoff_center
  · rw [← r.cutoff_eq]
    exact r.setup.cutoff_n
  · rw [← r.cutoff_eq]
    exact r.setup.cutoff_table
  · have hk : (1:ℝ) ≤ par.k := by exact_mod_cast r.regime.kpos
    linarith

variable {R : Tuning (Option (Label f par ω M))} (fr : Frame R H d W S)
    {K : Type} [Field K] [NumberField K] (G : Groups K S d R.s)
    (lifts : ∀ (p : S) (i : Final.Fixed.Index f par),
      Lift par (Final.Fixed.offset i) (G.c p) p.val R.s d (f.U*par.k) f.L f.J B)
    (T : Final.Fixed.Index f par → Label f par ω M → ℤ)

theorem ready_obstruction (r : Ready f par ω M)
    (hS : SimulationSet S R.X A H (4*par.k) B par.x par.D d (f.U*par.k) R.s)
    (hx : G.x = (par.x : ℤ)) (ht : ∀ i, Target par (Final.Fixed.offset i) (T i))
    (hl : l ≤ par.k) (hc : overhead f ω R.s ≤ d)
    (hMH : M ≤ H) (hB : B ≤ exp (-392*R.X) * H) (hω : ω ≤ 1/R.K) (i j k : ℕ) :
    ∀ᶠ n : ℕ in atTop, IsEmpty
      (Plan (fr.params G (Final.Fixed.Index f par)) n
        (fun i => Detect.homogeneous (G.factor i) (G.raw lifts T i)) G.tests S i j k) := by

  have hk : par.k ≤ f.U*par.k := Nat.le_mul_of_pos_left _ f.Upos
  exact G.obstruction fr lifts T hS hx ht hk (r.length.trans_le (hl.trans hk))
    r.digits ((overhead_eq r R.s).trans_le hc) hB
    (ready_targets r hMH R.K_pos hω ht) i j k

end Consecutive.Gamma
