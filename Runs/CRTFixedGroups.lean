module

public import Runs.CRTFixedLayout
public import Runs.DetectGroups
public import Runs.GammaSelection

@[expose] public section

/-! # The integral readout at the chosen auxiliary primes

The compensated projective decoder, the local shifts and the heights
use the same pair of integral matrices at every ordinary degree.
-/

noncomputable section

namespace Consecutive.Final.Fixed.Frame.Schedule

open NumberField Realize Detect IntegerProxy Price Real Filter

variable {l d W : ℕ} {f : Frame l} (s : f.Schedule) {p : Params} {M B : ℝ}
    (r : Ready f p s.ω M)
    {S : Finset ℕ} [primes : ∀ q : S, Fact q.val.Prime]
    {K : Type} [Field K] [NumberField K]
    (F : PrimeTransport.Frame (s.tuning r) (f.height M) d W S)
    (G : Gamma.Groups K S d (s.tuning r).s)
    (lifts : ∀ (q : S) (i : Index f p),
      Lift p (offset i) (G.c q) q.val (s.tuning r).s d (f.U*p.k) f.L f.J B)
    (t : Index f p → Label f p s.ω M → ℤ)

theorem plans (ht : ∀ i, Target p (offset i) (t i))
    (hx : G.x = (p.x : ℤ)) (hp : ∀ ℓ ∈ S, f.U*p.k < ℓ)
    (entries : ∀ᶠ T : ℕ in atTop, ∀ D : r.GroupModel F G lifts t T ⌊s.ρ*T⌋₊,
      ∃ a d, Readout.Entries T D.W D.S a d) :
    ∀ᶠ T : ℕ in atTop, Nonempty (Readout.Plan (F.params G (Index f p)) T
      (G.labels (Gamma.Groups.target t) (G.inputs lifts t)) G.tests S
      (2*Fintype.card (Label f p s.ω M)) 3 (2*Fintype.card (Label f p s.ω M)+1)) := by
  have hi := G.raw_injective lifts t r.regime.adm r.offset_bound ht (offset_inj _)
  have hr := s.layouts r (Q := F.params G (Index f p)) (x := G.raw lifts t)
    (z := G.labels (Gamma.Groups.target t) (G.inputs lifts t)) (E := G.tests)
    (S := S) rfl rfl hi
  have hρ : ∀ᶠ T : ℕ in atTop, 1 ≤ s.ρ*T :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/s.ρ))).mono
      fun _ h => (div_le_iff₀' s.aperture).mp h
  filter_upwards [hr,hρ,entries,eventually_gt_atTop 0,eventually_ge_atTop (f.dim s.ω)]
    with T hw hT he ht' hdim
  let D := r.groupModel F G lifts t s.aperture s.small hT
  have hL := r.group_tags F G s.aperture s.small hT
  have hc := r.group_certified F G lifts t s.aperture s.small hT ht s.depth
    s.degree s.radius hdim D
  have hm := s.layout_matches r (Q := F.params G (Index f p)) (x := G.raw lifts t)
    (E := G.tests) D s.radius ht' hL hp (G.raw_tests F lifts t hx ht T)
  exact hw hT hL D hc hm (he D)

end Consecutive.Final.Fixed.Frame.Schedule
