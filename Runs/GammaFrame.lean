module

public import Runs.GammaLiftBounds
public import Runs.TransportFrame

@[expose] public section

/-! The algebraic obstruction instantiated at the translated digit labels. -/

noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real Filter Consecutive.Flat Consecutive.Fibre
  Consecutive.Realize Consecutive.IntegerProxy Consecutive.IntegerProxy.PrimeTransport
  Consecutive.Price.Readout

theorem room (P : ProbeParameters) {Axis : Type} [Fintype Axis]
    (h : Fintype.card Axis ≤ P.σ.n) : Room P Axis := by
  have hc : (Fintype.card Axis : ℝ) ≤ P.σ.n := by exact_mod_cast h
  have hx := hc.trans (n_le P)
  have h1 : P.X ≤ P.H / P.K := by
    rw [le_div_iff₀ ((exp_pos _).trans_le P.K_lo)]
    scl only [scale_bounds P, K_le P]
  have h2 : P.X ≤ span P 391 := by scl unfold [span] only [scale_bounds P]
  have exp_bound (x : ℝ) : x ≤ exp x :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
  exact ⟨(hx.trans h1).trans (exp_bound _), (hx.trans h2).trans (exp_bound _)⟩

variable {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
    {d N L J W D : ℕ} {A H V B : ℝ} {par : Params}
    {ι : Type} {len : Entry L J → ℕ} {δ : ι → ℤ}
    {R : Tuning (Option (Slot len))} (f : Frame R H d W S)
    {K : Type} [Field K] [NumberField K] (G : Groups K S d R.s)
    (lifts : ∀ (p : S) (i : ι), Lift par (δ i) (G.c p) p.val R.s d N L J B)
    (T : ι → Slot len → ℤ)

theorem simulation_index_lt {χ : ℝ} {s x a : ℕ}
    (h : SimulationSet S χ A H V B x a d N s) (p : S) : N < p.val := by
  obtain ⟨_,_,_,_,hl⟩ := h.local_data p.val p.property
  exact hl.index_lt

namespace Groups

theorem frame_coordinates
    (hS : SimulationSet S R.X A H V B par.x par.D d N R.s)
    (hx : G.x = (par.x : ℤ)) (ht : ∀ i, Target par (δ i) (T i))
    (hk : par.k ≤ N) (hl : par.l ≤ N) (hlen : ∀ e, len e ≤ D)
    (hc : labelCost par R.s J D ≤ d) (hB : B ≤ exp (-392*R.X) * H)
    (hT : ∀ i a, |(T i a : ℝ)| ≤ exp (2 * H / R.K)) :
    Coordinates (f.params G ι) d W (target T)
      (fun i => Detect.homogeneous (G.factor i) (G.raw lifts T i)) G.tests :=
  G.lift_coordinates (R.base ι f.ready) lifts T rfl f.lo f.hi (f.window ι) hx ht
    (fun p => hk.trans_lt (simulation_index_lt hS p))
    (fun p => hl.trans (simulation_index_lt hS p).le) hlen hc hB
    (R.base_room ι f.ready) hT

theorem obstruction [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hS : SimulationSet S R.X A H V B par.x par.D d N R.s)
    (hx : G.x = (par.x : ℤ)) (ht : ∀ i, Target par (δ i) (T i))
    (hk : par.k ≤ N) (hl : par.l ≤ N) (hlen : ∀ e, len e ≤ D)
    (hc : labelCost par R.s J D ≤ d) (hB : B ≤ exp (-392*R.X) * H)
    (hT : ∀ i a, |(T i a : ℝ)| ≤ exp (2 * H / R.K)) (i j k : ℕ) :
    ∀ᶠ n : ℕ in atTop, IsEmpty
      (Plan (f.params G ι) n (fun i => Detect.homogeneous (G.factor i) (G.raw lifts T i))
        G.tests S i j k) :=
  f.obstruction_data G (G.frame_coordinates f lifts T hS hx ht hk hl hlen hc hB hT) i j k

end Groups

end Consecutive.Gamma
