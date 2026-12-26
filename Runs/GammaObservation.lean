module

public import Runs.GammaModel
public import Runs.DecodeSimulation

@[expose] public section

/-! The obstruction for a single calibrated observation from a putative
unbounded family. The dimensions and all auxiliary fields are fixed
before taking the limit in the ordinary degree. -/

noncomputable section

namespace Consecutive.Gamma

open NumberField Real Filter Consecutive.Fibre Consecutive.Realize
  Consecutive.IntegerProxy.PrimeTransport Consecutive.Price
open Consecutive.Final.Fixed (Label)

variable {l : ℕ} {f : Final.Fixed.Frame l} {s : f.Schedule} {A M : ℝ}
    {p : Params} [primes : ∀ a : s.primes A p M, Fact a.val.Prime]
    (o : s.Observation A p M)

include o in
theorem observation_lifts :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (G : Groups K (s.primes A p M) (fibreDegree s.ε p.k) s.R.s),
      (∃ u : 𝓞 K, u ^ 2 = -1) ∧ G.x = (p.x : ℤ) ∧ Nonempty G.Helpers ∧
      Fintype.card G.Helpers ≤ (s.primes A p M).card * fibreDegree s.ε p.k ∧
      Nonempty (∀ (a : s.primes A p M) (i : Final.Fixed.Index f p),
        Lift p (Final.Fixed.offset i) (G.c a) a.val s.R.s (fibreDegree s.ε p.k)
          (f.U*p.k) f.L f.J (s.B (f.height M))) :=
  ready_lifts o.ready o.sim o.cleared

variable {K : Type} [Field K] [NumberField K]
    (G : Groups K (s.primes A p M) (fibreDegree s.ε p.k) s.R.s)
    (lifts : ∀ (a : s.primes A p M) (i : Final.Fixed.Index f p),
      Lift p (Final.Fixed.offset i) (G.c a) a.val s.R.s (fibreDegree s.ε p.k)
        (f.U*p.k) f.L f.J (s.B (f.height M)))
    (t : Final.Fixed.Index f p → Label f p s.ω M → ℤ)

theorem observation_conflict (hx : G.x = (p.x : ℤ))
    (ht : ∀ i, Target p (Final.Fixed.offset i) (t i))
    (entries : ∀ᶠ T : ℕ in atTop, ∀ D : o.ready.GroupModel o.frame G lifts t T ⌊s.ρ*T⌋₊,
      ∃ a b, Readout.Entries T D.W D.S a b) : False :=
  model_conflict o.ready o.frame G lifts t ht hx o.sim o.length o.overhead entries

end Consecutive.Gamma
