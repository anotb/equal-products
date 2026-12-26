module

public import Runs.GammaObservation
public import Runs.FibreEntries

@[expose] public section

/-! The fixed-right-length exclusion. The horizontal and binomial
arguments apply to the same translated labels in one common field. -/

noncomputable section

namespace Consecutive.Gamma

open Filter NumberField Consecutive.Fibre Consecutive.Realize

variable {l : ℕ} {f : Final.Fixed.Frame l} {s : f.Schedule} {A M : ℝ} {p : Params}

/-- No calibrated observation survives both bounds at large ordinary degree. -/
theorem no_observation (o : s.Observation A p M) : False := by
  let : ∀ a : s.primes A p M, Fact a.val.Prime := simulation_primes o.sim
  obtain ⟨K, fld, nf, G, _, hx, _, _, ⟨lifts⟩⟩ := observation_lifts o
  obtain ⟨t,ht⟩ := o.ready.target
  exact observation_conflict o G lifts t hx ht
    (Fibre.entries o G lifts t ht)

theorem no_source {b₀ : ℕ} {x k y : ℕ → ℕ}
    (h : Final.Fixed.Source b₀ l x k y) : False := by
  have hl : 0 < l := lt_trans (by decide) h.length
  obtain ⟨f⟩ := Final.Fixed.frame_exists hl
  obtain ⟨s⟩ := f.schedule_exists hl
  obtain ⟨_, _, ho⟩ := s.simulation h
  obtain ⟨_,o⟩ := ho.exists
  exact no_observation o

/-- Proposition 10.1 for every positive fixed multiplier. -/
theorem fixed_exclusion {b₀ : ℕ} (hb : 0 < b₀) : Final.FixedExclusion b₀ :=
  Final.Fixed.fixedExclusion_of_source hb fun _ _ _ _ h => no_source h

end Consecutive.Gamma
