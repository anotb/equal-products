module

public import Runs.FibreGroup
public import Runs.DecodeSimulation

@[expose] public section

/-! # Both sides of the ordinary arithmetic readout at every large degree -/

noncomputable section

namespace Consecutive.Fibre

open Realize Detect Final.Fixed Real NumberField IntegerProxy Price Filter

variable {l : ℕ} {f : Frame l} {s : f.Schedule} {p : Params} {A M : ℝ}
    [primes : ∀ q : s.primes A p M, Fact q.val.Prime]
    {K : Type} [Field K] [NumberField K]

theorem entries (o : s.Observation A p M)
    (G : Gamma.Groups K (s.primes A p M) (fibreDegree s.ε p.k) s.R.s)
    (lifts : ∀ (q : s.primes A p M) (i : Index f p),
      Lift p (offset i) (G.c q) q.val s.R.s (fibreDegree s.ε p.k) (f.U*p.k) f.L f.J
        (s.B (f.height M)))
    (t : Index f p → Label f p s.ω M → ℤ)
    (ht : ∀ i, Target p (offset i) (t i)) :
    ∀ᶠ T : ℕ in atTop, ∀ D : o.ready.GroupModel o.frame G lifts t T ⌊s.ρ*T⌋₊,
      ∃ a b, Readout.Entries T D.W D.S a b := by
  filter_upwards [eventually_ge_atTop 6] with T hT
  exact group_entries o.ready o.slack o.helpers o.sim o.length o.overhead G lifts t o.frame ht hT

end Consecutive.Fibre
