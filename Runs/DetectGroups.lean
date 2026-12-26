module

public import Runs.FinalReady
public import Runs.DecodeModel
public import Runs.GammaLabels
public import Runs.TransportAlgebraicObstruction

@[expose] public section

/-!
# The projective detector at the actual helper groups

The algebraic centers and their projective coordinates are the ones
used by the two horizontal sweeps. Each integral probe matrix has
one row register for the basis chosen by the fixed detector.
-/

noncomputable section

namespace Consecutive.Final.Fixed.Ready

open NumberField Realize Detect IntegerProxy
open OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.Price.Readout

variable {l d W T : ℕ} {f : Frame l} {P : Params} {ω M B H ρ : ℝ}
  {S : Finset ℕ} [primes : ∀ p : S, Fact p.val.Prime]
  {K : Type} [Field K] [NumberField K]
  {A : PrimeTransport.Tuning (Option (Label f P ω M))}
  (r : Ready f P ω M)
  (F : PrimeTransport.Frame A H d W S)
  (G : Gamma.Groups K S d A.s)
  (lifts : ∀ (p : S) (i : Index f P),
    Lift P (offset i) (G.c p) p.val A.s d (f.U*P.k) f.L f.J B)
  (t : Index f P → Label f P ω M → ℤ)

abbrev GroupModel (T J₀ : ℕ) :=
  r.setup.Matrices (F.params G (Index f P)) (f.U*P.k) T J₀ (G.raw lifts t)

include r in
theorem group_plan (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit f.C f.g) :
    Decode.Plan (fixedΓ P (xWeight P M) (yWeight P M) (gain P M)) f.g
      (fixedC P f.A f.C₀ f.W₀ f.N f.R) 3 ρ := by
  apply r.setup.plan hρ
  rwa [r.cap_eq]

theorem group_cutoff (r : Ready f P ω M) :
    fixedC P f.A f.C₀ f.W₀ f.N f.R + 2 < ↑(f.U*P.k : ℕ)*xWeight P M := by
  rw [← r.cutoff_eq]
  exact r.setup.cutoff_degree

theorem group_leading (r : Ready f P ω M) : P.n ≤ f.U*P.k := by
  rw [← r.cutoff_eq]
  exact r.setup.cutoff_n

include r in
theorem group_tags (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit f.C f.g) (hT : 1 ≤ ρ*T) :
    FixedSetup.tagSize (F.params G (Index f P)) ⌊ρ*T⌋₊ ≤ (f.U*P.k)*T := by
  rw [← r.cutoff_eq]
  exact r.setup.cutoff_tags r.offset_bound (offset_inj _) hρ (by rwa [r.cap_eq]) hT rfl

/-- Construct both integral matrices using the normalized X factors. -/
def groupModel (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit f.C f.g) (hT : 1 ≤ ρ*T) :
    r.GroupModel F G lifts t T ⌊ρ*T⌋₊ := by
  have ht : 0 < T := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht,Nat.cast_zero,mul_zero] at hT
    exact one_pos.not_ge hT
  exact r.setup.model (r.group_plan hρ hr) ht r.group_cutoff r.group_leading
    (r.group_tags F G hρ hr hT) (G.raw_point lifts t)

theorem group_certified
    (hρ : 0 < ρ) (hr : ρ ≤ rhoLimit f.C f.g) (hT : 1 ≤ ρ*T)
    (ht : ∀ i, Target P (offset i) (t i))
    (hs : A.s = f.m + 1)
    (hdeg : ((f.m:ℝ)+3)*(f.C+3)+1 ≤ A.σ.Cstar)
    (hrad : A.σ.rho ≤ ρ/2)
    (hdim : f.dim ω ≤ T)
    (D : r.GroupModel F G lifts t T ⌊ρ*T⌋₊) :
    Certified T D.S (G.labels (Gamma.Groups.target t) (G.inputs lifts t)) := by
  rw [G.homogeneous_labels]
  exact r.setup.model_certified (Q:=F.params G (Index f P)) (x:=G.raw lifts t)
    (μ:=G.factor) hs (by rw [r.cap_eq]; exact hdeg) hrad
    ht r.offset_bound (offset_inj _) (fun _ => rfl)
    (G.raw_integral lifts t r.regime.adm r.offset_bound ht len_pos)
    (r.group_plan hρ hr) (r.setup.separator r.offset_bound (offset_inj _))
    hT (r.dim.trans hdim) rfl r.group_cutoff r.group_leading G.factor_ne (fun _ => rfl) D

end Consecutive.Final.Fixed.Ready
