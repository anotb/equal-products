module

public import Runs.FibreLift
public import Runs.FibreReadout
public import Runs.CRTFixedReady
public import Runs.GammaReady
public import Runs.DetectGroups

@[expose] public section

/-! # Uniform ordinary heights for the simultaneous helper groups -/

noncomputable section

namespace Consecutive.Fibre

open Realize Detect Final.Fixed IntegerProbe Real NumberField IntegerProxy Price Filter
open OAI.NumberTheory.Transcendence.PolyAction

variable {l d T W : ℕ} {f : Frame l} {s : f.Schedule} {p : Params} {M A B : ℝ}
    {S : Finset ℕ} [primes : ∀ q : S, Fact q.val.Prime]
    {K : Type} [Field K] [NumberField K]
    (r : Ready f p s.ω M) (hs : Slack f p s.ω M)
    (hscale : HelperScale p.k f.U d s.R.s s.R.X A (f.height M) B)
    (hS : SimulationSet S s.R.X A (f.height M) (4*p.k) B p.x p.D d (f.U*p.k) s.R.s)
    (hl : l ≤ p.k) (hc : Gamma.overhead f s.ω s.R.s ≤ d)
    (G : Gamma.Groups K S d s.R.s)
    (lifts : ∀ (q : S) (i : Index f p),
      Lift p (offset i) (G.c q) q.val s.R.s d (f.U*p.k) f.L f.J B)
    (t : Index f p → Label f p s.ω M → ℤ)

include r in
theorem height_nonneg : 0 ≤ f.height M := by
  have hM := r.regime.m_pos
  have hC := f.Cpos
  unfold Frame.height
  positivity

include r hs hscale hS hl hc

set_option maxHeartbeats 500000 in
theorem group_helper_bound {V : ℕ} (hT : 6 ≤ T)
    (hV : V = registerWidth p f.g (⌊s.ρ*T⌋₊/2))
    (g : G.Helpers) (w : InfinitePlace K) (i : Index f p)
    (o : Mon (Label f p s.ω M) ⌊s.ρ*T⌋₊) (v v' : Fin V)
    (e : Decode.Row (r.setup.rows T)) (a : Bool) :
    w (Binomial.entry K .x p.B₀ (f.U*p.k) T ⌊s.ρ*T⌋₊ p.n p.b p.m
      (digitPoly _ .D) (digitPoly _ .Y)
      (Readout.coefficient ∘ G.raw lifts t (some g,i)) a v v' e o)
      ≤ exp (exp (-140 * s.R.X) * (T * f.height M)) := by
  subst V
  have hw : helperWeight f.C (f.C + 2) s.ω p.b p.m ≤ exp (350 * s.R.X) := by
    rw [r.power, r.projected]
    exact s.helpers
  have hle : p.l ≤ g.1.val := by
    rw [r.length]
    exact hl.trans ((Nat.le_mul_of_pos_left p.k f.Upos).trans (Gamma.simulation_index_lt hS g.1).le)
  have hℓ := (hS.primes _ g.1.property).2.2.1
  exact (s.margins r hs hT).lifted_entry_bound
    (K := K) (p := p) (L := f.L) (R := f.J) (P := s.prices r T) (ω := s.ω)
    (I := r.setup.rows T) (z := t i) (a := G.c g.1) (u := offset i)
    (β := G.root g) (F := f.digits s.ω)
    hscale s.R.X_pos.le (height_nonneg r) hw (s.rows r T)
    (G.place g.1).degree_lt hℓ (G.place g.1).parameter hle r.digits
    ((Gamma.overhead_eq r s.R.s).trans_le hc) (lifts g.1 i)
    (G.root_eq g) w a v v' e o

set_option maxHeartbeats 600000 in
theorem group_entries
    (F : PrimeTransport.Frame (s.tuning r) (f.height M) d W S)
    (ht : ∀ i, Target p (offset i) (t i))
    (hT : 6 ≤ T) (D : r.GroupModel F G lifts t T ⌊s.ρ*T⌋₊) :
    ∃ a b, Readout.Entries T D.W D.S a b := by
  have hV : FixedSetup.tagSize (F.params G (Index f p)) ⌊s.ρ*T⌋₊ =
      registerWidth p f.g (⌊s.ρ*T⌋₊/2) := by
    change Fintype.card (Fin (2 * radius f.g p.k + 1)) * _ = _
    rw [Fintype.card_fin, registerWidth]
  refine ⟨_, _, (s.margins r hs hT).readout (Q := F.params G (Index f p))
    (p := p) (K := K) (P := s.prices r T) (ω := s.ω) (L := f.L) (R := f.J)
    (I := r.setup.rows T) (x := G.raw lifts t) (G := D.W) (S := D.S)
    (z := t) (u := fun i => offset i) hV (s.on_fibre r D) rfl le_rfl
    (height_nonneg r) (fun _ _ => rfl) (fun i => offset_abs i) ht (s.rows r T) ?_⟩
  rintro ⟨g,hg⟩ w i o v v' e a
  change Option G.Helpers at g
  cases g with
  | none => exact (hg rfl).elim
  | some g =>
    exact group_helper_bound r hs hscale hS hl hc G lifts t hT hV g w i o v v' e a

end Consecutive.Fibre
