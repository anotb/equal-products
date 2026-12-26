module

public import Runs.DecodeReady
public import Runs.TransportFrameRestrict
public import Runs.GammaReady
public import Runs.FibreTiny

@[expose] public section

/-!
# One prime scale for the whole sequence of putative exceptions

The unrestricted signs and the simulation threshold are chosen before
the sequence index. Restricting the signs leaves the same prime set,
observation height, fibre degree and arithmetic bounds.
-/

noncomputable section
namespace Consecutive.Final.Fixed.Frame.Schedule

open Real Filter Ratio Realize Detect Fibre IntegerProxy

variable {l : ℕ} {f : Frame l} (s : f.Schedule)

def primes (A : ℝ) (p : Params) (M : ℝ) :=
  simPrimes ⌊A*f.height M⌋₊ (excluded p.D p.x (fibreDegree s.ε p.k))

/-- Simultaneous detector, fibre and transport data on one pair. -/
structure Observation (A : ℝ) (p : Params) (M : ℝ) : Prop where
  ready : Ready f p s.ω M
  slack : Slack f p s.ω M
  frame : PrimeTransport.Frame (s.tuning ready) (f.height M) (fibreDegree s.ε p.k)
    ⌈2*A*f.height M⌉₊ (s.primes A p M)
  sim : SimulationSet (s.primes A p M) s.R.X A (f.height M) (4*p.k) (s.B (f.height M))
    p.x p.D (fibreDegree s.ε p.k) (f.U*p.k) s.R.s
  helpers : HelperScale p.k f.U (fibreDegree s.ε p.k) s.R.s s.R.X A (f.height M) (s.B (f.height M))
  length : l ≤ p.k
  overhead : Gamma.overhead f s.ω s.R.s ≤ fibreDegree s.ε p.k
  cleared : p.B₀ = Fibre.clearing (fibreDegree s.ε p.k) (f.U*p.k)

variable {b₀ : ℕ} {x k y : ℕ → ℕ}

theorem simulation (h : Source b₀ l x k y) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ i in atTop,
      s.Observation A (f.inst s.ω s.ε b₀ (x i) (k i) (y i)) (mass (x i) (k i)) := by
  obtain ⟨A,hA,hf⟩ := s.R.choose_simulation 4 f.Upos s.exponent s.half s.τ_pos
  refine ⟨A,hA,?_⟩
  filter_upwards [h.eventually_ready f s.precision s.exponent s.half s.allowance,
    h.eventually_slack f s.precision s.ε,h.grows.eventually hf,
    h.grows.eventually (eventually_helperScale hA f.Upos s.R.s s.exponent s.half s.τ_pos
      s.τ_bound),h.mass_tendsto.eventually (eventually_ge_atTop (2*A)),
    h.grows.eventually (Gamma.eventually_overhead f s.ω s.R.s
      (by linarith only [s.half] : s.ε < 1))] with i r hs hsim hhelp hA' hc
  let p := f.inst s.ω s.ε b₀ (x i) (k i) (y i)
  obtain ⟨ht,he⟩ := hsim p.x p.D (f.height (mass (x i) (k i))) r.regime.xge p.D_pos
    r.D_le r.log_magnitude
  exact ⟨r,hs,he.restrict (s.embedding r),ht,
    hhelp _ (hA'.trans r.observer) (r.log_mass.trans r.observer),hc.1,hc.2,rfl⟩

end Consecutive.Final.Fixed.Frame.Schedule
