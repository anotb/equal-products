module

public import Runs.CRTFixedGroups
public import Runs.TransportFrameRestrict
public import Runs.FibreTiny

@[expose] public section

/-! A contradiction at the calibrated height from joint arithmetic bounds
on the ordinary matrices. -/

noncomputable section

namespace Consecutive.Gamma

open NumberField Real Filter Consecutive.Fibre Consecutive.Realize
  Consecutive.IntegerProxy.PrimeTransport Consecutive.Price
open Consecutive.Final.Fixed (Ready Label)

variable {l d W : ℕ} {f : Final.Fixed.Frame l} {s : f.Schedule}
    {p : Params} {A M : ℝ} (r : Ready f p s.ω M)
    {S : Finset ℕ} [primes : ∀ q : S, Fact q.val.Prime]
    {K : Type} [Field K] [NumberField K]
    (fr : Frame (s.tuning r) (f.height M) d W S)
    (G : Groups K S d s.R.s)
    (lifts : ∀ (q : S) (i : Final.Fixed.Index f p),
      Lift p (Final.Fixed.offset i) (G.c q) q.val s.R.s d (f.U*p.k) f.L f.J
        (s.B (f.height M)))
    (t : Final.Fixed.Index f p → Label f p s.ω M → ℤ)

theorem model_conflict (ht : ∀ i, Target p (Final.Fixed.offset i) (t i))
    (hx : G.x = (p.x : ℤ))
    (hS : SimulationSet S s.R.X A (f.height M) (4*p.k) (s.B (f.height M))
      p.x p.D d (f.U*p.k) s.R.s) (hl : l ≤ p.k) (hc : overhead f s.ω s.R.s ≤ d)
    (entries : ∀ᶠ T : ℕ in atTop, ∀ D : r.GroupModel fr G lifts t T ⌊s.ρ*T⌋₊,
      ∃ a b, Readout.Entries T D.W D.S a b) : False := by

  have hp (a : ℕ) (ha : a ∈ S) : f.U*p.k < a := simulation_index_lt hS ⟨a,ha⟩
  have plans := s.plans r fr G lifts t ht hx hp entries
  rw [G.homogeneous_labels] at plans
  have hM : M ≤ f.height M := r.observer
  have hB := s.B_bound (r.regime.m_pos.le.trans hM)
  let c := 2*Fintype.card (Label f p s.ω M)
  have empty := ready_obstruction fr G lifts t r hS hx ht hl hc hM hB s.digits c 3 (c+1)
  obtain ⟨T,h₀,⟨q⟩⟩ := (empty.and plans).exists
  exact h₀.false q

end Consecutive.Gamma
